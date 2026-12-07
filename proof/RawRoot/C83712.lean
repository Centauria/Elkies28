import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block83712
theorem hp1073143 : Nat.Prime 1073143 := by norm_num
theorem hc11073143 : (K28Cubic.c1 : ZMod 1073143) ≠ 0 := by decide
theorem hpExp1073143 : ¬ 1073143 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1073143 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1073147 : Nat.Prime 1073147 := by norm_num
theorem hc11073147 : (K28Cubic.c1 : ZMod 1073147) ≠ 0 := by decide
theorem hpExp1073147 : ¬ 1073147 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1073147 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1073183 : Nat.Prime 1073183 := by norm_num
theorem hc11073183 : (K28Cubic.c1 : ZMod 1073183) ≠ 0 := by decide
theorem hpExp1073183 : ¬ 1073183 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1073183 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1073209 : Nat.Prime 1073209 := by norm_num
theorem hc11073209 : (K28Cubic.c1 : ZMod 1073209) ≠ 0 := by decide
theorem hpExp1073209 : ¬ 1073209 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1073209 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1073221 : Nat.Prime 1073221 := by norm_num
theorem hc11073221 : (K28Cubic.c1 : ZMod 1073221) ≠ 0 := by decide
theorem hpExp1073221 : ¬ 1073221 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1073221 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1073239 : Nat.Prime 1073239 := by norm_num
theorem hc11073239 : (K28Cubic.c1 : ZMod 1073239) ≠ 0 := by decide
theorem hpExp1073239 : ¬ 1073239 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1073239 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1073243 : Nat.Prime 1073243 := by norm_num
theorem hc11073243 : (K28Cubic.c1 : ZMod 1073243) ≠ 0 := by decide
theorem hpExp1073243 : ¬ 1073243 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1073243 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1073263 : Nat.Prime 1073263 := by norm_num
theorem hc11073263 : (K28Cubic.c1 : ZMod 1073263) ≠ 0 := by decide
theorem hpExp1073263 : ¬ 1073263 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1073263 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1073279 : Nat.Prime 1073279 := by norm_num
theorem hc11073279 : (K28Cubic.c1 : ZMod 1073279) ≠ 0 := by decide
theorem hpExp1073279 : ¬ 1073279 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1073279 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1073311 : Nat.Prime 1073311 := by norm_num
theorem hc11073311 : (K28Cubic.c1 : ZMod 1073311) ≠ 0 := by decide
theorem hpExp1073311 : ¬ 1073311 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1073311 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1073321 : Nat.Prime 1073321 := by norm_num
theorem hc11073321 : (K28Cubic.c1 : ZMod 1073321) ≠ 0 := by decide
theorem hpExp1073321 : ¬ 1073321 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1073321 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1073353 : Nat.Prime 1073353 := by norm_num
theorem hc11073353 : (K28Cubic.c1 : ZMod 1073353) ≠ 0 := by decide
theorem hpExp1073353 : ¬ 1073353 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1073353 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1073381 : Nat.Prime 1073381 := by norm_num
theorem hc11073381 : (K28Cubic.c1 : ZMod 1073381) ≠ 0 := by decide
theorem hpExp1073381 : ¬ 1073381 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1073381 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1073383 : Nat.Prime 1073383 := by norm_num
theorem hc11073383 : (K28Cubic.c1 : ZMod 1073383) ≠ 0 := by decide
theorem hpExp1073383 : ¬ 1073383 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1073383 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1073393 : Nat.Prime 1073393 := by norm_num
theorem hc11073393 : (K28Cubic.c1 : ZMod 1073393) ≠ 0 := by decide
theorem hpExp1073393 : ¬ 1073393 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1073393 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1073399 : Nat.Prime 1073399 := by norm_num
theorem hc11073399 : (K28Cubic.c1 : ZMod 1073399) ≠ 0 := by decide
theorem hpExp1073399 : ¬ 1073399 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1073399 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1073447 : Nat.Prime 1073447 := by norm_num
theorem hc11073447 : (K28Cubic.c1 : ZMod 1073447) ≠ 0 := by decide
theorem hpExp1073447 : ¬ 1073447 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1073447 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1073491 : Nat.Prime 1073491 := by norm_num
theorem hc11073491 : (K28Cubic.c1 : ZMod 1073491) ≠ 0 := by decide
theorem hpExp1073491 : ¬ 1073491 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1073491 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1073509 : Nat.Prime 1073509 := by norm_num
theorem hc11073509 : (K28Cubic.c1 : ZMod 1073509) ≠ 0 := by decide
theorem hpExp1073509 : ¬ 1073509 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1073509 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1073537 : Nat.Prime 1073537 := by norm_num
theorem hc11073537 : (K28Cubic.c1 : ZMod 1073537) ≠ 0 := by decide
theorem hpExp1073537 : ¬ 1073537 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1073537 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1073563 : Nat.Prime 1073563 := by norm_num
theorem hc11073563 : (K28Cubic.c1 : ZMod 1073563) ≠ 0 := by decide
theorem hpExp1073563 : ¬ 1073563 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1073563 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1073573 : Nat.Prime 1073573 := by norm_num
theorem hc11073573 : (K28Cubic.c1 : ZMod 1073573) ≠ 0 := by decide
theorem hpExp1073573 : ¬ 1073573 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1073573 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1073587 : Nat.Prime 1073587 := by norm_num
theorem hc11073587 : (K28Cubic.c1 : ZMod 1073587) ≠ 0 := by decide
theorem hpExp1073587 : ¬ 1073587 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1073587 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1073593 : Nat.Prime 1073593 := by norm_num
theorem hc11073593 : (K28Cubic.c1 : ZMod 1073593) ≠ 0 := by decide
theorem hpExp1073593 : ¬ 1073593 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1073593 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1073603 : Nat.Prime 1073603 := by norm_num
theorem hc11073603 : (K28Cubic.c1 : ZMod 1073603) ≠ 0 := by decide
theorem hpExp1073603 : ¬ 1073603 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1073603 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1073627 : Nat.Prime 1073627 := by norm_num
theorem hc11073627 : (K28Cubic.c1 : ZMod 1073627) ≠ 0 := by decide
theorem hpExp1073627 : ¬ 1073627 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1073627 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1073647 : Nat.Prime 1073647 := by norm_num
theorem hc11073647 : (K28Cubic.c1 : ZMod 1073647) ≠ 0 := by decide
theorem hpExp1073647 : ¬ 1073647 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1073647 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1073651 : Nat.Prime 1073651 := by norm_num
theorem hc11073651 : (K28Cubic.c1 : ZMod 1073651) ≠ 0 := by decide
theorem hpExp1073651 : ¬ 1073651 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1073651 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1073711 : Nat.Prime 1073711 := by norm_num
theorem hc11073711 : (K28Cubic.c1 : ZMod 1073711) ≠ 0 := by decide
theorem hpExp1073711 : ¬ 1073711 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1073711 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1073717 : Nat.Prime 1073717 := by norm_num
theorem hc11073717 : (K28Cubic.c1 : ZMod 1073717) ≠ 0 := by decide
theorem hpExp1073717 : ¬ 1073717 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1073717 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1073729 : Nat.Prime 1073729 := by norm_num
theorem hc11073729 : (K28Cubic.c1 : ZMod 1073729) ≠ 0 := by decide
theorem hpExp1073729 : ¬ 1073729 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1073729 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1073773 : Nat.Prime 1073773 := by norm_num
theorem hc11073773 : (K28Cubic.c1 : ZMod 1073773) ≠ 0 := by decide
theorem hpExp1073773 : ¬ 1073773 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1073773 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1073791 : Nat.Prime 1073791 := by norm_num
theorem hc11073791 : (K28Cubic.c1 : ZMod 1073791) ≠ 0 := by decide
theorem hpExp1073791 : ¬ 1073791 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1073791 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1073803 : Nat.Prime 1073803 := by norm_num
theorem hc11073803 : (K28Cubic.c1 : ZMod 1073803) ≠ 0 := by decide
theorem hpExp1073803 : ¬ 1073803 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1073803 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1073837 : Nat.Prime 1073837 := by norm_num
theorem hc11073837 : (K28Cubic.c1 : ZMod 1073837) ≠ 0 := by decide
theorem hpExp1073837 : ¬ 1073837 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1073837 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1073857 : Nat.Prime 1073857 := by norm_num
theorem hc11073857 : (K28Cubic.c1 : ZMod 1073857) ≠ 0 := by decide
theorem hpExp1073857 : ¬ 1073857 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1073857 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1073869 : Nat.Prime 1073869 := by norm_num
theorem hc11073869 : (K28Cubic.c1 : ZMod 1073869) ≠ 0 := by decide
theorem hpExp1073869 : ¬ 1073869 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1073869 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1073879 : Nat.Prime 1073879 := by norm_num
theorem hc11073879 : (K28Cubic.c1 : ZMod 1073879) ≠ 0 := by decide
theorem hpExp1073879 : ¬ 1073879 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1073879 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1073881 : Nat.Prime 1073881 := by norm_num
theorem hc11073881 : (K28Cubic.c1 : ZMod 1073881) ≠ 0 := by decide
theorem hpExp1073881 : ¬ 1073881 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1073881 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1073909 : Nat.Prime 1073909 := by norm_num
theorem hc11073909 : (K28Cubic.c1 : ZMod 1073909) ≠ 0 := by decide
theorem hpExp1073909 : ¬ 1073909 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1073909 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1073911 : Nat.Prime 1073911 := by norm_num
theorem hc11073911 : (K28Cubic.c1 : ZMod 1073911) ≠ 0 := by decide
theorem hpExp1073911 : ¬ 1073911 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1073911 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1073921 : Nat.Prime 1073921 := by norm_num
theorem hc11073921 : (K28Cubic.c1 : ZMod 1073921) ≠ 0 := by decide
theorem hpExp1073921 : ¬ 1073921 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1073921 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1073951 : Nat.Prime 1073951 := by norm_num
theorem hc11073951 : (K28Cubic.c1 : ZMod 1073951) ≠ 0 := by decide
theorem hpExp1073951 : ¬ 1073951 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1073951 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1073983 : Nat.Prime 1073983 := by norm_num
theorem hc11073983 : (K28Cubic.c1 : ZMod 1073983) ≠ 0 := by decide
theorem hpExp1073983 : ¬ 1073983 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1073983 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1074001 : Nat.Prime 1074001 := by norm_num
theorem hc11074001 : (K28Cubic.c1 : ZMod 1074001) ≠ 0 := by decide
theorem hpExp1074001 : ¬ 1074001 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1074001 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1074023 : Nat.Prime 1074023 := by norm_num
theorem hc11074023 : (K28Cubic.c1 : ZMod 1074023) ≠ 0 := by decide
theorem hpExp1074023 : ¬ 1074023 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1074023 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1074041 : Nat.Prime 1074041 := by norm_num
theorem hc11074041 : (K28Cubic.c1 : ZMod 1074041) ≠ 0 := by decide
theorem hpExp1074041 : ¬ 1074041 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1074041 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1074061 : Nat.Prime 1074061 := by norm_num
theorem hc11074061 : (K28Cubic.c1 : ZMod 1074061) ≠ 0 := by decide
theorem hpExp1074061 : ¬ 1074061 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1074061 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1074079 : Nat.Prime 1074079 := by norm_num
theorem hc11074079 : (K28Cubic.c1 : ZMod 1074079) ≠ 0 := by decide
theorem hpExp1074079 : ¬ 1074079 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1074079 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1074083 : Nat.Prime 1074083 := by norm_num
theorem hc11074083 : (K28Cubic.c1 : ZMod 1074083) ≠ 0 := by decide
theorem hpExp1074083 : ¬ 1074083 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1074083 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1074107 : Nat.Prime 1074107 := by norm_num
theorem hc11074107 : (K28Cubic.c1 : ZMod 1074107) ≠ 0 := by decide
theorem hpExp1074107 : ¬ 1074107 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1074107 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1074113 : Nat.Prime 1074113 := by norm_num
theorem hc11074113 : (K28Cubic.c1 : ZMod 1074113) ≠ 0 := by decide
theorem hpExp1074113 : ¬ 1074113 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1074113 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1074121 : Nat.Prime 1074121 := by norm_num
theorem hc11074121 : (K28Cubic.c1 : ZMod 1074121) ≠ 0 := by decide
theorem hpExp1074121 : ¬ 1074121 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1074121 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1074167 : Nat.Prime 1074167 := by norm_num
theorem hc11074167 : (K28Cubic.c1 : ZMod 1074167) ≠ 0 := by decide
theorem hpExp1074167 : ¬ 1074167 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1074167 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1074223 : Nat.Prime 1074223 := by norm_num
theorem hc11074223 : (K28Cubic.c1 : ZMod 1074223) ≠ 0 := by decide
theorem hpExp1074223 : ¬ 1074223 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1074223 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1074251 : Nat.Prime 1074251 := by norm_num
theorem hc11074251 : (K28Cubic.c1 : ZMod 1074251) ≠ 0 := by decide
theorem hpExp1074251 : ¬ 1074251 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1074251 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1074253 : Nat.Prime 1074253 := by norm_num
theorem hc11074253 : (K28Cubic.c1 : ZMod 1074253) ≠ 0 := by decide
theorem hpExp1074253 : ¬ 1074253 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1074253 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1074277 : Nat.Prime 1074277 := by norm_num
theorem hc11074277 : (K28Cubic.c1 : ZMod 1074277) ≠ 0 := by decide
theorem hpExp1074277 : ¬ 1074277 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1074277 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1074289 : Nat.Prime 1074289 := by norm_num
theorem hc11074289 : (K28Cubic.c1 : ZMod 1074289) ≠ 0 := by decide
theorem hpExp1074289 : ¬ 1074289 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1074289 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1074299 : Nat.Prime 1074299 := by norm_num
theorem hc11074299 : (K28Cubic.c1 : ZMod 1074299) ≠ 0 := by decide
theorem hpExp1074299 : ¬ 1074299 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1074299 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1074329 : Nat.Prime 1074329 := by norm_num
theorem hc11074329 : (K28Cubic.c1 : ZMod 1074329) ≠ 0 := by decide
theorem hpExp1074329 : ¬ 1074329 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1074329 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1074343 : Nat.Prime 1074343 := by norm_num
theorem hc11074343 : (K28Cubic.c1 : ZMod 1074343) ≠ 0 := by decide
theorem hpExp1074343 : ¬ 1074343 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1074343 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1074371 : Nat.Prime 1074371 := by norm_num
theorem hc11074371 : (K28Cubic.c1 : ZMod 1074371) ≠ 0 := by decide
theorem hpExp1074371 : ¬ 1074371 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1074371 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1074377 : Nat.Prime 1074377 := by norm_num
theorem hc11074377 : (K28Cubic.c1 : ZMod 1074377) ≠ 0 := by decide
theorem hpExp1074377 : ¬ 1074377 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1074377 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1074379 : Nat.Prime 1074379 := by norm_num
theorem hc11074379 : (K28Cubic.c1 : ZMod 1074379) ≠ 0 := by decide
theorem hpExp1074379 : ¬ 1074379 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1074379 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1074389 : Nat.Prime 1074389 := by norm_num
theorem hc11074389 : (K28Cubic.c1 : ZMod 1074389) ≠ 0 := by decide
theorem hpExp1074389 : ¬ 1074389 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1074389 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1074427 : Nat.Prime 1074427 := by norm_num
theorem hc11074427 : (K28Cubic.c1 : ZMod 1074427) ≠ 0 := by decide
theorem hpExp1074427 : ¬ 1074427 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1074427 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1074433 : Nat.Prime 1074433 := by norm_num
theorem hc11074433 : (K28Cubic.c1 : ZMod 1074433) ≠ 0 := by decide
theorem hpExp1074433 : ¬ 1074433 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1074433 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1074461 : Nat.Prime 1074461 := by norm_num
theorem hc11074461 : (K28Cubic.c1 : ZMod 1074461) ≠ 0 := by decide
theorem hpExp1074461 : ¬ 1074461 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1074461 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1074473 : Nat.Prime 1074473 := by norm_num
theorem hc11074473 : (K28Cubic.c1 : ZMod 1074473) ≠ 0 := by decide
theorem hpExp1074473 : ¬ 1074473 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1074473 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1074481 : Nat.Prime 1074481 := by norm_num
theorem hc11074481 : (K28Cubic.c1 : ZMod 1074481) ≠ 0 := by decide
theorem hpExp1074481 : ¬ 1074481 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1074481 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1074509 : Nat.Prime 1074509 := by norm_num
theorem hc11074509 : (K28Cubic.c1 : ZMod 1074509) ≠ 0 := by decide
theorem hpExp1074509 : ¬ 1074509 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1074509 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1074511 : Nat.Prime 1074511 := by norm_num
theorem hc11074511 : (K28Cubic.c1 : ZMod 1074511) ≠ 0 := by decide
theorem hpExp1074511 : ¬ 1074511 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1074511 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1074533 : Nat.Prime 1074533 := by norm_num
theorem hc11074533 : (K28Cubic.c1 : ZMod 1074533) ≠ 0 := by decide
theorem hpExp1074533 : ¬ 1074533 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1074533 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1074581 : Nat.Prime 1074581 := by norm_num
theorem hc11074581 : (K28Cubic.c1 : ZMod 1074581) ≠ 0 := by decide
theorem hpExp1074581 : ¬ 1074581 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1074581 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1074607 : Nat.Prime 1074607 := by norm_num
theorem hc11074607 : (K28Cubic.c1 : ZMod 1074607) ≠ 0 := by decide
theorem hpExp1074607 : ¬ 1074607 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1074607 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1074617 : Nat.Prime 1074617 := by norm_num
theorem hc11074617 : (K28Cubic.c1 : ZMod 1074617) ≠ 0 := by decide
theorem hpExp1074617 : ¬ 1074617 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1074617 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1074643 : Nat.Prime 1074643 := by norm_num
theorem hc11074643 : (K28Cubic.c1 : ZMod 1074643) ≠ 0 := by decide
theorem hpExp1074643 : ¬ 1074643 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1074643 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1074649 : Nat.Prime 1074649 := by norm_num
theorem hc11074649 : (K28Cubic.c1 : ZMod 1074649) ≠ 0 := by decide
theorem hpExp1074649 : ¬ 1074649 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1074649 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1074673 : Nat.Prime 1074673 := by norm_num
theorem hc11074673 : (K28Cubic.c1 : ZMod 1074673) ≠ 0 := by decide
theorem hpExp1074673 : ¬ 1074673 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1074673 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1074701 : Nat.Prime 1074701 := by norm_num
theorem hc11074701 : (K28Cubic.c1 : ZMod 1074701) ≠ 0 := by decide
theorem hpExp1074701 : ¬ 1074701 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1074701 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1074709 : Nat.Prime 1074709 := by norm_num
theorem hc11074709 : (K28Cubic.c1 : ZMod 1074709) ≠ 0 := by decide
theorem hpExp1074709 : ¬ 1074709 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1074709 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1074713 : Nat.Prime 1074713 := by norm_num
theorem hc11074713 : (K28Cubic.c1 : ZMod 1074713) ≠ 0 := by decide
theorem hpExp1074713 : ¬ 1074713 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1074713 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1074761 : Nat.Prime 1074761 := by norm_num
theorem hc11074761 : (K28Cubic.c1 : ZMod 1074761) ≠ 0 := by decide
theorem hpExp1074761 : ¬ 1074761 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1074761 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1074763 : Nat.Prime 1074763 := by norm_num
theorem hc11074763 : (K28Cubic.c1 : ZMod 1074763) ≠ 0 := by decide
theorem hpExp1074763 : ¬ 1074763 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1074763 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1074833 : Nat.Prime 1074833 := by norm_num
theorem hc11074833 : (K28Cubic.c1 : ZMod 1074833) ≠ 0 := by decide
theorem hpExp1074833 : ¬ 1074833 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1074833 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1074839 : Nat.Prime 1074839 := by norm_num
theorem hc11074839 : (K28Cubic.c1 : ZMod 1074839) ≠ 0 := by decide
theorem hpExp1074839 : ¬ 1074839 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1074839 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1074847 : Nat.Prime 1074847 := by norm_num
theorem hc11074847 : (K28Cubic.c1 : ZMod 1074847) ≠ 0 := by decide
theorem hpExp1074847 : ¬ 1074847 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1074847 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1074851 : Nat.Prime 1074851 := by norm_num
theorem hc11074851 : (K28Cubic.c1 : ZMod 1074851) ≠ 0 := by decide
theorem hpExp1074851 : ¬ 1074851 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1074851 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1074877 : Nat.Prime 1074877 := by norm_num
theorem hc11074877 : (K28Cubic.c1 : ZMod 1074877) ≠ 0 := by decide
theorem hpExp1074877 : ¬ 1074877 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1074877 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1074883 : Nat.Prime 1074883 := by norm_num
theorem hc11074883 : (K28Cubic.c1 : ZMod 1074883) ≠ 0 := by decide
theorem hpExp1074883 : ¬ 1074883 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1074883 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1074889 : Nat.Prime 1074889 := by norm_num
theorem hc11074889 : (K28Cubic.c1 : ZMod 1074889) ≠ 0 := by decide
theorem hpExp1074889 : ¬ 1074889 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1074889 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1074901 : Nat.Prime 1074901 := by norm_num
theorem hc11074901 : (K28Cubic.c1 : ZMod 1074901) ≠ 0 := by decide
theorem hpExp1074901 : ¬ 1074901 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1074901 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1074907 : Nat.Prime 1074907 := by norm_num
theorem hc11074907 : (K28Cubic.c1 : ZMod 1074907) ≠ 0 := by decide
theorem hpExp1074907 : ¬ 1074907 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1074907 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1074917 : Nat.Prime 1074917 := by norm_num
theorem hc11074917 : (K28Cubic.c1 : ZMod 1074917) ≠ 0 := by decide
theorem hpExp1074917 : ¬ 1074917 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1074917 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1074919 : Nat.Prime 1074919 := by norm_num
theorem hc11074919 : (K28Cubic.c1 : ZMod 1074919) ≠ 0 := by decide
theorem hpExp1074919 : ¬ 1074919 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1074919 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1074923 : Nat.Prime 1074923 := by norm_num
theorem hc11074923 : (K28Cubic.c1 : ZMod 1074923) ≠ 0 := by decide
theorem hpExp1074923 : ¬ 1074923 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1074923 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1074929 : Nat.Prime 1074929 := by norm_num
theorem hc11074929 : (K28Cubic.c1 : ZMod 1074929) ≠ 0 := by decide
theorem hpExp1074929 : ¬ 1074929 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1074929 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1074949 : Nat.Prime 1074949 := by norm_num
theorem hc11074949 : (K28Cubic.c1 : ZMod 1074949) ≠ 0 := by decide
theorem hpExp1074949 : ¬ 1074949 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1074949 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1074971 : Nat.Prime 1074971 := by norm_num
theorem hc11074971 : (K28Cubic.c1 : ZMod 1074971) ≠ 0 := by decide
theorem hpExp1074971 : ¬ 1074971 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1074971 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1074973 : Nat.Prime 1074973 := by norm_num
theorem hc11074973 : (K28Cubic.c1 : ZMod 1074973) ≠ 0 := by decide
theorem hpExp1074973 : ¬ 1074973 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1074973 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1074977 : Nat.Prime 1074977 := by norm_num
theorem hc11074977 : (K28Cubic.c1 : ZMod 1074977) ≠ 0 := by decide
theorem hpExp1074977 : ¬ 1074977 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1074977 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1074989 : Nat.Prime 1074989 := by norm_num
theorem hc11074989 : (K28Cubic.c1 : ZMod 1074989) ≠ 0 := by decide
theorem hpExp1074989 : ¬ 1074989 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1074989 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1074991 : Nat.Prime 1074991 := by norm_num
theorem hc11074991 : (K28Cubic.c1 : ZMod 1074991) ≠ 0 := by decide
theorem hpExp1074991 : ¬ 1074991 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1074991 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1075013 : Nat.Prime 1075013 := by norm_num
theorem hc11075013 : (K28Cubic.c1 : ZMod 1075013) ≠ 0 := by decide
theorem hpExp1075013 : ¬ 1075013 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1075013 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1075021 : Nat.Prime 1075021 := by norm_num
theorem hc11075021 : (K28Cubic.c1 : ZMod 1075021) ≠ 0 := by decide
theorem hpExp1075021 : ¬ 1075021 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1075021 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1075027 : Nat.Prime 1075027 := by norm_num
theorem hc11075027 : (K28Cubic.c1 : ZMod 1075027) ≠ 0 := by decide
theorem hpExp1075027 : ¬ 1075027 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1075027 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1075069 : Nat.Prime 1075069 := by norm_num
theorem hc11075069 : (K28Cubic.c1 : ZMod 1075069) ≠ 0 := by decide
theorem hpExp1075069 : ¬ 1075069 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1075069 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1075073 : Nat.Prime 1075073 := by norm_num
theorem hc11075073 : (K28Cubic.c1 : ZMod 1075073) ≠ 0 := by decide
theorem hpExp1075073 : ¬ 1075073 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1075073 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1075079 : Nat.Prime 1075079 := by norm_num
theorem hc11075079 : (K28Cubic.c1 : ZMod 1075079) ≠ 0 := by decide
theorem hpExp1075079 : ¬ 1075079 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1075079 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1075133 : Nat.Prime 1075133 := by norm_num
theorem hc11075133 : (K28Cubic.c1 : ZMod 1075133) ≠ 0 := by decide
theorem hpExp1075133 : ¬ 1075133 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1075133 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1075141 : Nat.Prime 1075141 := by norm_num
theorem hc11075141 : (K28Cubic.c1 : ZMod 1075141) ≠ 0 := by decide
theorem hpExp1075141 : ¬ 1075141 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1075141 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1075163 : Nat.Prime 1075163 := by norm_num
theorem hc11075163 : (K28Cubic.c1 : ZMod 1075163) ≠ 0 := by decide
theorem hpExp1075163 : ¬ 1075163 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1075163 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1075177 : Nat.Prime 1075177 := by norm_num
theorem hc11075177 : (K28Cubic.c1 : ZMod 1075177) ≠ 0 := by decide
theorem hpExp1075177 : ¬ 1075177 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1075177 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1075187 : Nat.Prime 1075187 := by norm_num
theorem hc11075187 : (K28Cubic.c1 : ZMod 1075187) ≠ 0 := by decide
theorem hpExp1075187 : ¬ 1075187 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1075187 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1075201 : Nat.Prime 1075201 := by norm_num
theorem hc11075201 : (K28Cubic.c1 : ZMod 1075201) ≠ 0 := by decide
theorem hpExp1075201 : ¬ 1075201 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1075201 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1075231 : Nat.Prime 1075231 := by norm_num
theorem hc11075231 : (K28Cubic.c1 : ZMod 1075231) ≠ 0 := by decide
theorem hpExp1075231 : ¬ 1075231 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1075231 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1075237 : Nat.Prime 1075237 := by norm_num
theorem hc11075237 : (K28Cubic.c1 : ZMod 1075237) ≠ 0 := by decide
theorem hpExp1075237 : ¬ 1075237 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1075237 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1075279 : Nat.Prime 1075279 := by norm_num
theorem hc11075279 : (K28Cubic.c1 : ZMod 1075279) ≠ 0 := by decide
theorem hpExp1075279 : ¬ 1075279 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1075279 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1075289 : Nat.Prime 1075289 := by norm_num
theorem hc11075289 : (K28Cubic.c1 : ZMod 1075289) ≠ 0 := by decide
theorem hpExp1075289 : ¬ 1075289 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1075289 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1075303 : Nat.Prime 1075303 := by norm_num
theorem hc11075303 : (K28Cubic.c1 : ZMod 1075303) ≠ 0 := by decide
theorem hpExp1075303 : ¬ 1075303 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1075303 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1075337 : Nat.Prime 1075337 := by norm_num
theorem hc11075337 : (K28Cubic.c1 : ZMod 1075337) ≠ 0 := by decide
theorem hpExp1075337 : ¬ 1075337 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1075337 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1075351 : Nat.Prime 1075351 := by norm_num
theorem hc11075351 : (K28Cubic.c1 : ZMod 1075351) ≠ 0 := by decide
theorem hpExp1075351 : ¬ 1075351 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1075351 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1075357 : Nat.Prime 1075357 := by norm_num
theorem hc11075357 : (K28Cubic.c1 : ZMod 1075357) ≠ 0 := by decide
theorem hpExp1075357 : ¬ 1075357 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1075357 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1075391 : Nat.Prime 1075391 := by norm_num
theorem hc11075391 : (K28Cubic.c1 : ZMod 1075391) ≠ 0 := by decide
theorem hpExp1075391 : ¬ 1075391 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1075391 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1075397 : Nat.Prime 1075397 := by norm_num
theorem hc11075397 : (K28Cubic.c1 : ZMod 1075397) ≠ 0 := by decide
theorem hpExp1075397 : ¬ 1075397 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1075397 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1075433 : Nat.Prime 1075433 := by norm_num
theorem hc11075433 : (K28Cubic.c1 : ZMod 1075433) ≠ 0 := by decide
theorem hpExp1075433 : ¬ 1075433 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1075433 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1075441 : Nat.Prime 1075441 := by norm_num
theorem hc11075441 : (K28Cubic.c1 : ZMod 1075441) ≠ 0 := by decide
theorem hpExp1075441 : ¬ 1075441 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1075441 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1075453 : Nat.Prime 1075453 := by norm_num
theorem hc11075453 : (K28Cubic.c1 : ZMod 1075453) ≠ 0 := by decide
theorem hpExp1075453 : ¬ 1075453 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1075453 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1075469 : Nat.Prime 1075469 := by norm_num
theorem hc11075469 : (K28Cubic.c1 : ZMod 1075469) ≠ 0 := by decide
theorem hpExp1075469 : ¬ 1075469 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1075469 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1075489 : Nat.Prime 1075489 := by norm_num
theorem hc11075489 : (K28Cubic.c1 : ZMod 1075489) ≠ 0 := by decide
theorem hpExp1075489 : ¬ 1075489 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1075489 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1075499 : Nat.Prime 1075499 := by norm_num
theorem hc11075499 : (K28Cubic.c1 : ZMod 1075499) ≠ 0 := by decide
theorem hpExp1075499 : ¬ 1075499 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1075499 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1075507 : Nat.Prime 1075507 := by norm_num
theorem hc11075507 : (K28Cubic.c1 : ZMod 1075507) ≠ 0 := by decide
theorem hpExp1075507 : ¬ 1075507 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1075507 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1075519 : Nat.Prime 1075519 := by norm_num
theorem hc11075519 : (K28Cubic.c1 : ZMod 1075519) ≠ 0 := by decide
theorem hpExp1075519 : ¬ 1075519 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1075519 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1075531 : Nat.Prime 1075531 := by norm_num
theorem hc11075531 : (K28Cubic.c1 : ZMod 1075531) ≠ 0 := by decide
theorem hpExp1075531 : ¬ 1075531 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1075531 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1075537 : Nat.Prime 1075537 := by norm_num
theorem hc11075537 : (K28Cubic.c1 : ZMod 1075537) ≠ 0 := by decide
theorem hpExp1075537 : ¬ 1075537 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1075537 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1075561 : Nat.Prime 1075561 := by norm_num
theorem hc11075561 : (K28Cubic.c1 : ZMod 1075561) ≠ 0 := by decide
theorem hpExp1075561 : ¬ 1075561 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1075561 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1075577 : Nat.Prime 1075577 := by norm_num
theorem hc11075577 : (K28Cubic.c1 : ZMod 1075577) ≠ 0 := by decide
theorem hpExp1075577 : ¬ 1075577 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1075577 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1075601 : Nat.Prime 1075601 := by norm_num
theorem hc11075601 : (K28Cubic.c1 : ZMod 1075601) ≠ 0 := by decide
theorem hpExp1075601 : ¬ 1075601 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1075601 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1075621 : Nat.Prime 1075621 := by norm_num
theorem hc11075621 : (K28Cubic.c1 : ZMod 1075621) ≠ 0 := by decide
theorem hpExp1075621 : ¬ 1075621 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1075621 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1075643 : Nat.Prime 1075643 := by norm_num
theorem hc11075643 : (K28Cubic.c1 : ZMod 1075643) ≠ 0 := by decide
theorem hpExp1075643 : ¬ 1075643 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1075643 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1075649 : Nat.Prime 1075649 := by norm_num
theorem hc11075649 : (K28Cubic.c1 : ZMod 1075649) ≠ 0 := by decide
theorem hpExp1075649 : ¬ 1075649 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1075649 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1075651 : Nat.Prime 1075651 := by norm_num
theorem hc11075651 : (K28Cubic.c1 : ZMod 1075651) ≠ 0 := by decide
theorem hpExp1075651 : ¬ 1075651 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1075651 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1075663 : Nat.Prime 1075663 := by norm_num
theorem hc11075663 : (K28Cubic.c1 : ZMod 1075663) ≠ 0 := by decide
theorem hpExp1075663 : ¬ 1075663 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1075663 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1075667 : Nat.Prime 1075667 := by norm_num
theorem hc11075667 : (K28Cubic.c1 : ZMod 1075667) ≠ 0 := by decide
theorem hpExp1075667 : ¬ 1075667 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1075667 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1075681 : Nat.Prime 1075681 := by norm_num
theorem hc11075681 : (K28Cubic.c1 : ZMod 1075681) ≠ 0 := by decide
theorem hpExp1075681 : ¬ 1075681 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1075681 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1075703 : Nat.Prime 1075703 := by norm_num
theorem hc11075703 : (K28Cubic.c1 : ZMod 1075703) ≠ 0 := by decide
theorem hpExp1075703 : ¬ 1075703 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1075703 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1075727 : Nat.Prime 1075727 := by norm_num
theorem hc11075727 : (K28Cubic.c1 : ZMod 1075727) ≠ 0 := by decide
theorem hpExp1075727 : ¬ 1075727 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1075727 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1075757 : Nat.Prime 1075757 := by norm_num
theorem hc11075757 : (K28Cubic.c1 : ZMod 1075757) ≠ 0 := by decide
theorem hpExp1075757 : ¬ 1075757 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1075757 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1075769 : Nat.Prime 1075769 := by norm_num
theorem hc11075769 : (K28Cubic.c1 : ZMod 1075769) ≠ 0 := by decide
theorem hpExp1075769 : ¬ 1075769 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1075769 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1075771 : Nat.Prime 1075771 := by norm_num
theorem hc11075771 : (K28Cubic.c1 : ZMod 1075771) ≠ 0 := by decide
theorem hpExp1075771 : ¬ 1075771 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1075771 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1075807 : Nat.Prime 1075807 := by norm_num
theorem hc11075807 : (K28Cubic.c1 : ZMod 1075807) ≠ 0 := by decide
theorem hpExp1075807 : ¬ 1075807 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1075807 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1075843 : Nat.Prime 1075843 := by norm_num
theorem hc11075843 : (K28Cubic.c1 : ZMod 1075843) ≠ 0 := by decide
theorem hpExp1075843 : ¬ 1075843 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1075843 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1075853 : Nat.Prime 1075853 := by norm_num
theorem hc11075853 : (K28Cubic.c1 : ZMod 1075853) ≠ 0 := by decide
theorem hpExp1075853 : ¬ 1075853 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1075853 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1075897 : Nat.Prime 1075897 := by norm_num
theorem hc11075897 : (K28Cubic.c1 : ZMod 1075897) ≠ 0 := by decide
theorem hpExp1075897 : ¬ 1075897 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1075897 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1075973 : Nat.Prime 1075973 := by norm_num
theorem hc11075973 : (K28Cubic.c1 : ZMod 1075973) ≠ 0 := by decide
theorem hpExp1075973 : ¬ 1075973 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1075973 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1076003 : Nat.Prime 1076003 := by norm_num
theorem hc11076003 : (K28Cubic.c1 : ZMod 1076003) ≠ 0 := by decide
theorem hpExp1076003 : ¬ 1076003 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1076003 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1076011 : Nat.Prime 1076011 := by norm_num
theorem hc11076011 : (K28Cubic.c1 : ZMod 1076011) ≠ 0 := by decide
theorem hpExp1076011 : ¬ 1076011 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1076011 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1076017 : Nat.Prime 1076017 := by norm_num
theorem hc11076017 : (K28Cubic.c1 : ZMod 1076017) ≠ 0 := by decide
theorem hpExp1076017 : ¬ 1076017 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1076017 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1076039 : Nat.Prime 1076039 := by norm_num
theorem hc11076039 : (K28Cubic.c1 : ZMod 1076039) ≠ 0 := by decide
theorem hpExp1076039 : ¬ 1076039 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1076039 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1076057 : Nat.Prime 1076057 := by norm_num
theorem hc11076057 : (K28Cubic.c1 : ZMod 1076057) ≠ 0 := by decide
theorem hpExp1076057 : ¬ 1076057 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1076057 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1076113 : Nat.Prime 1076113 := by norm_num
theorem hc11076113 : (K28Cubic.c1 : ZMod 1076113) ≠ 0 := by decide
theorem hpExp1076113 : ¬ 1076113 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1076113 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1076123 : Nat.Prime 1076123 := by norm_num
theorem hc11076123 : (K28Cubic.c1 : ZMod 1076123) ≠ 0 := by decide
theorem hpExp1076123 : ¬ 1076123 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1076123 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1076129 : Nat.Prime 1076129 := by norm_num
theorem hc11076129 : (K28Cubic.c1 : ZMod 1076129) ≠ 0 := by decide
theorem hpExp1076129 : ¬ 1076129 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1076129 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1076137 : Nat.Prime 1076137 := by norm_num
theorem hc11076137 : (K28Cubic.c1 : ZMod 1076137) ≠ 0 := by decide
theorem hpExp1076137 : ¬ 1076137 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1076137 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1076167 : Nat.Prime 1076167 := by norm_num
theorem hc11076167 : (K28Cubic.c1 : ZMod 1076167) ≠ 0 := by decide
theorem hpExp1076167 : ¬ 1076167 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1076167 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1076171 : Nat.Prime 1076171 := by norm_num
theorem hc11076171 : (K28Cubic.c1 : ZMod 1076171) ≠ 0 := by decide
theorem hpExp1076171 : ¬ 1076171 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1076171 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1076191 : Nat.Prime 1076191 := by norm_num
theorem hc11076191 : (K28Cubic.c1 : ZMod 1076191) ≠ 0 := by decide
theorem hpExp1076191 : ¬ 1076191 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1076191 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1076237 : Nat.Prime 1076237 := by norm_num
theorem hc11076237 : (K28Cubic.c1 : ZMod 1076237) ≠ 0 := by decide
theorem hpExp1076237 : ¬ 1076237 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1076237 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1076263 : Nat.Prime 1076263 := by norm_num
theorem hc11076263 : (K28Cubic.c1 : ZMod 1076263) ≠ 0 := by decide
theorem hpExp1076263 : ¬ 1076263 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1076263 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1076279 : Nat.Prime 1076279 := by norm_num
theorem hc11076279 : (K28Cubic.c1 : ZMod 1076279) ≠ 0 := by decide
theorem hpExp1076279 : ¬ 1076279 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1076279 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1076303 : Nat.Prime 1076303 := by norm_num
theorem hc11076303 : (K28Cubic.c1 : ZMod 1076303) ≠ 0 := by decide
theorem hpExp1076303 : ¬ 1076303 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1076303 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1076329 : Nat.Prime 1076329 := by norm_num
theorem hc11076329 : (K28Cubic.c1 : ZMod 1076329) ≠ 0 := by decide
theorem hpExp1076329 : ¬ 1076329 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1076329 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1076353 : Nat.Prime 1076353 := by norm_num
theorem hc11076353 : (K28Cubic.c1 : ZMod 1076353) ≠ 0 := by decide
theorem hpExp1076353 : ¬ 1076353 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1076353 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block83712

/-- Raw-root certificates 83712 through 83967; original columns are stored explicitly. -/
def cert83712 : Fin 256 → RootCert := ![
  { original := ⟨83729, by norm_num⟩, p := 1073143, hp := Block83712.hp1073143, r := 440659, t := 701964, hrt := by decide, hc1 := Block83712.hc11073143, hpExp := Block83712.hpExp1073143, ht := by decide },
  { original := ⟨83730, by norm_num⟩, p := 1073143, hp := Block83712.hp1073143, r := 637405, t := 730074, hrt := by decide, hc1 := Block83712.hc11073143, hpExp := Block83712.hpExp1073143, ht := by decide },
  { original := ⟨83731, by norm_num⟩, p := 1073143, hp := Block83712.hp1073143, r := 953145, t := 714248, hrt := by decide, hc1 := Block83712.hc11073143, hpExp := Block83712.hpExp1073143, ht := by decide },
  { original := ⟨83732, by norm_num⟩, p := 1073147, hp := Block83712.hp1073147, r := 577250, t := 1068823, hrt := by decide, hc1 := Block83712.hc11073147, hpExp := Block83712.hpExp1073147, ht := by decide },
  { original := ⟨83733, by norm_num⟩, p := 1073183, hp := Block83712.hp1073183, r := 283775, t := 30043, hrt := by decide, hc1 := Block83712.hc11073183, hpExp := Block83712.hpExp1073183, ht := by decide },
  { original := ⟨83734, by norm_num⟩, p := 1073209, hp := Block83712.hp1073209, r := 93627, t := 911702, hrt := by decide, hc1 := Block83712.hc11073209, hpExp := Block83712.hpExp1073209, ht := by decide },
  { original := ⟨83735, by norm_num⟩, p := 1073209, hp := Block83712.hp1073209, r := 355980, t := 77094, hrt := by decide, hc1 := Block83712.hc11073209, hpExp := Block83712.hpExp1073209, ht := by decide },
  { original := ⟨83736, by norm_num⟩, p := 1073209, hp := Block83712.hp1073209, r := 697760, t := 84413, hrt := by decide, hc1 := Block83712.hc11073209, hpExp := Block83712.hpExp1073209, ht := by decide },
  { original := ⟨83737, by norm_num⟩, p := 1073221, hp := Block83712.hp1073221, r := 388817, t := 1031026, hrt := by decide, hc1 := Block83712.hc11073221, hpExp := Block83712.hpExp1073221, ht := by decide },
  { original := ⟨83738, by norm_num⟩, p := 1073239, hp := Block83712.hp1073239, r := 763962, t := 905994, hrt := by decide, hc1 := Block83712.hc11073239, hpExp := Block83712.hpExp1073239, ht := by decide },
  { original := ⟨83739, by norm_num⟩, p := 1073239, hp := Block83712.hp1073239, r := 1015051, t := 772075, hrt := by decide, hc1 := Block83712.hc11073239, hpExp := Block83712.hpExp1073239, ht := by decide },
  { original := ⟨83740, by norm_num⟩, p := 1073239, hp := Block83712.hp1073239, r := 1044623, t := 468409, hrt := by decide, hc1 := Block83712.hc11073239, hpExp := Block83712.hpExp1073239, ht := by decide },
  { original := ⟨83741, by norm_num⟩, p := 1073243, hp := Block83712.hp1073243, r := 339356, t := 679993, hrt := by decide, hc1 := Block83712.hc11073243, hpExp := Block83712.hpExp1073243, ht := by decide },
  { original := ⟨83742, by norm_num⟩, p := 1073263, hp := Block83712.hp1073263, r := 128038, t := 446556, hrt := by decide, hc1 := Block83712.hc11073263, hpExp := Block83712.hpExp1073263, ht := by decide },
  { original := ⟨83743, by norm_num⟩, p := 1073263, hp := Block83712.hp1073263, r := 1034854, t := 256171, hrt := by decide, hc1 := Block83712.hc11073263, hpExp := Block83712.hpExp1073263, ht := by decide },
  { original := ⟨83744, by norm_num⟩, p := 1073263, hp := Block83712.hp1073263, r := 1041006, t := 370536, hrt := by decide, hc1 := Block83712.hc11073263, hpExp := Block83712.hpExp1073263, ht := by decide },
  { original := ⟨83745, by norm_num⟩, p := 1073279, hp := Block83712.hp1073279, r := 833717, t := 780336, hrt := by decide, hc1 := Block83712.hc11073279, hpExp := Block83712.hpExp1073279, ht := by decide },
  { original := ⟨83746, by norm_num⟩, p := 1073311, hp := Block83712.hp1073311, r := 853241, t := 711606, hrt := by decide, hc1 := Block83712.hc11073311, hpExp := Block83712.hpExp1073311, ht := by decide },
  { original := ⟨83747, by norm_num⟩, p := 1073321, hp := Block83712.hp1073321, r := 146337, t := 169513, hrt := by decide, hc1 := Block83712.hc11073321, hpExp := Block83712.hpExp1073321, ht := by decide },
  { original := ⟨83748, by norm_num⟩, p := 1073321, hp := Block83712.hp1073321, r := 203599, t := 177916, hrt := by decide, hc1 := Block83712.hc11073321, hpExp := Block83712.hpExp1073321, ht := by decide },
  { original := ⟨83749, by norm_num⟩, p := 1073321, hp := Block83712.hp1073321, r := 458637, t := 725892, hrt := by decide, hc1 := Block83712.hc11073321, hpExp := Block83712.hpExp1073321, ht := by decide },
  { original := ⟨83750, by norm_num⟩, p := 1073353, hp := Block83712.hp1073353, r := 1006028, t := 365015, hrt := by decide, hc1 := Block83712.hc11073353, hpExp := Block83712.hpExp1073353, ht := by decide },
  { original := ⟨83751, by norm_num⟩, p := 1073381, hp := Block83712.hp1073381, r := 104873, t := 899585, hrt := by decide, hc1 := Block83712.hc11073381, hpExp := Block83712.hpExp1073381, ht := by decide },
  { original := ⟨83752, by norm_num⟩, p := 1073381, hp := Block83712.hp1073381, r := 551244, t := 142543, hrt := by decide, hc1 := Block83712.hc11073381, hpExp := Block83712.hpExp1073381, ht := by decide },
  { original := ⟨83753, by norm_num⟩, p := 1073381, hp := Block83712.hp1073381, r := 587939, t := 31253, hrt := by decide, hc1 := Block83712.hc11073381, hpExp := Block83712.hpExp1073381, ht := by decide },
  { original := ⟨83754, by norm_num⟩, p := 1073383, hp := Block83712.hp1073383, r := 335668, t := 666968, hrt := by decide, hc1 := Block83712.hc11073383, hpExp := Block83712.hpExp1073383, ht := by decide },
  { original := ⟨83755, by norm_num⟩, p := 1073383, hp := Block83712.hp1073383, r := 339598, t := 852218, hrt := by decide, hc1 := Block83712.hc11073383, hpExp := Block83712.hpExp1073383, ht := by decide },
  { original := ⟨83756, by norm_num⟩, p := 1073383, hp := Block83712.hp1073383, r := 454947, t := 627580, hrt := by decide, hc1 := Block83712.hc11073383, hpExp := Block83712.hpExp1073383, ht := by decide },
  { original := ⟨83757, by norm_num⟩, p := 1073393, hp := Block83712.hp1073393, r := 413102, t := 830395, hrt := by decide, hc1 := Block83712.hc11073393, hpExp := Block83712.hpExp1073393, ht := by decide },
  { original := ⟨83758, by norm_num⟩, p := 1073399, hp := Block83712.hp1073399, r := 73345, t := 749891, hrt := by decide, hc1 := Block83712.hc11073399, hpExp := Block83712.hpExp1073399, ht := by decide },
  { original := ⟨83759, by norm_num⟩, p := 1073447, hp := Block83712.hp1073447, r := 946601, t := 114381, hrt := by decide, hc1 := Block83712.hc11073447, hpExp := Block83712.hpExp1073447, ht := by decide },
  { original := ⟨83760, by norm_num⟩, p := 1073491, hp := Block83712.hp1073491, r := 869993, t := 275450, hrt := by decide, hc1 := Block83712.hc11073491, hpExp := Block83712.hpExp1073491, ht := by decide },
  { original := ⟨83761, by norm_num⟩, p := 1073509, hp := Block83712.hp1073509, r := 189470, t := 923640, hrt := by decide, hc1 := Block83712.hc11073509, hpExp := Block83712.hpExp1073509, ht := by decide },
  { original := ⟨83762, by norm_num⟩, p := 1073537, hp := Block83712.hp1073537, r := 157972, t := 490113, hrt := by decide, hc1 := Block83712.hc11073537, hpExp := Block83712.hpExp1073537, ht := by decide },
  { original := ⟨83763, by norm_num⟩, p := 1073537, hp := Block83712.hp1073537, r := 408489, t := 388763, hrt := by decide, hc1 := Block83712.hc11073537, hpExp := Block83712.hpExp1073537, ht := by decide },
  { original := ⟨83764, by norm_num⟩, p := 1073537, hp := Block83712.hp1073537, r := 669199, t := 194661, hrt := by decide, hc1 := Block83712.hc11073537, hpExp := Block83712.hpExp1073537, ht := by decide },
  { original := ⟨83765, by norm_num⟩, p := 1073563, hp := Block83712.hp1073563, r := 603190, t := 858372, hrt := by decide, hc1 := Block83712.hc11073563, hpExp := Block83712.hpExp1073563, ht := by decide },
  { original := ⟨83766, by norm_num⟩, p := 1073573, hp := Block83712.hp1073573, r := 941340, t := 621712, hrt := by decide, hc1 := Block83712.hc11073573, hpExp := Block83712.hpExp1073573, ht := by decide },
  { original := ⟨83767, by norm_num⟩, p := 1073587, hp := Block83712.hp1073587, r := 245987, t := 459062, hrt := by decide, hc1 := Block83712.hc11073587, hpExp := Block83712.hpExp1073587, ht := by decide },
  { original := ⟨83768, by norm_num⟩, p := 1073593, hp := Block83712.hp1073593, r := 75330, t := 981382, hrt := by decide, hc1 := Block83712.hc11073593, hpExp := Block83712.hpExp1073593, ht := by decide },
  { original := ⟨83769, by norm_num⟩, p := 1073603, hp := Block83712.hp1073603, r := 529362, t := 647312, hrt := by decide, hc1 := Block83712.hc11073603, hpExp := Block83712.hpExp1073603, ht := by decide },
  { original := ⟨83770, by norm_num⟩, p := 1073627, hp := Block83712.hp1073627, r := 330150, t := 334734, hrt := by decide, hc1 := Block83712.hc11073627, hpExp := Block83712.hpExp1073627, ht := by decide },
  { original := ⟨83771, by norm_num⟩, p := 1073627, hp := Block83712.hp1073627, r := 387072, t := 302599, hrt := by decide, hc1 := Block83712.hc11073627, hpExp := Block83712.hpExp1073627, ht := by decide },
  { original := ⟨83772, by norm_num⟩, p := 1073627, hp := Block83712.hp1073627, r := 917511, t := 436294, hrt := by decide, hc1 := Block83712.hc11073627, hpExp := Block83712.hpExp1073627, ht := by decide },
  { original := ⟨83773, by norm_num⟩, p := 1073647, hp := Block83712.hp1073647, r := 222338, t := 233081, hrt := by decide, hc1 := Block83712.hc11073647, hpExp := Block83712.hpExp1073647, ht := by decide },
  { original := ⟨83774, by norm_num⟩, p := 1073647, hp := Block83712.hp1073647, r := 232875, t := 1028705, hrt := by decide, hc1 := Block83712.hc11073647, hpExp := Block83712.hpExp1073647, ht := by decide },
  { original := ⟨83775, by norm_num⟩, p := 1073647, hp := Block83712.hp1073647, r := 542401, t := 885508, hrt := by decide, hc1 := Block83712.hc11073647, hpExp := Block83712.hpExp1073647, ht := by decide },
  { original := ⟨83776, by norm_num⟩, p := 1073651, hp := Block83712.hp1073651, r := 460490, t := 547538, hrt := by decide, hc1 := Block83712.hc11073651, hpExp := Block83712.hpExp1073651, ht := by decide },
  { original := ⟨83777, by norm_num⟩, p := 1073711, hp := Block83712.hp1073711, r := 255838, t := 821630, hrt := by decide, hc1 := Block83712.hc11073711, hpExp := Block83712.hpExp1073711, ht := by decide },
  { original := ⟨83778, by norm_num⟩, p := 1073717, hp := Block83712.hp1073717, r := 123449, t := 246990, hrt := by decide, hc1 := Block83712.hc11073717, hpExp := Block83712.hpExp1073717, ht := by decide },
  { original := ⟨83779, by norm_num⟩, p := 1073717, hp := Block83712.hp1073717, r := 462508, t := 210311, hrt := by decide, hc1 := Block83712.hc11073717, hpExp := Block83712.hpExp1073717, ht := by decide },
  { original := ⟨83780, by norm_num⟩, p := 1073717, hp := Block83712.hp1073717, r := 695902, t := 616416, hrt := by decide, hc1 := Block83712.hc11073717, hpExp := Block83712.hpExp1073717, ht := by decide },
  { original := ⟨83781, by norm_num⟩, p := 1073729, hp := Block83712.hp1073729, r := 398548, t := 939497, hrt := by decide, hc1 := Block83712.hc11073729, hpExp := Block83712.hpExp1073729, ht := by decide },
  { original := ⟨83782, by norm_num⟩, p := 1073729, hp := Block83712.hp1073729, r := 541804, t := 1021910, hrt := by decide, hc1 := Block83712.hc11073729, hpExp := Block83712.hpExp1073729, ht := by decide },
  { original := ⟨83783, by norm_num⟩, p := 1073729, hp := Block83712.hp1073729, r := 717722, t := 186051, hrt := by decide, hc1 := Block83712.hc11073729, hpExp := Block83712.hpExp1073729, ht := by decide },
  { original := ⟨83784, by norm_num⟩, p := 1073773, hp := Block83712.hp1073773, r := 143114, t := 204898, hrt := by decide, hc1 := Block83712.hc11073773, hpExp := Block83712.hpExp1073773, ht := by decide },
  { original := ⟨83785, by norm_num⟩, p := 1073791, hp := Block83712.hp1073791, r := 85053, t := 375555, hrt := by decide, hc1 := Block83712.hc11073791, hpExp := Block83712.hpExp1073791, ht := by decide },
  { original := ⟨83786, by norm_num⟩, p := 1073803, hp := Block83712.hp1073803, r := 456559, t := 1060188, hrt := by decide, hc1 := Block83712.hc11073803, hpExp := Block83712.hpExp1073803, ht := by decide },
  { original := ⟨83787, by norm_num⟩, p := 1073837, hp := Block83712.hp1073837, r := 64973, t := 170760, hrt := by decide, hc1 := Block83712.hc11073837, hpExp := Block83712.hpExp1073837, ht := by decide },
  { original := ⟨83788, by norm_num⟩, p := 1073837, hp := Block83712.hp1073837, r := 143882, t := 158817, hrt := by decide, hc1 := Block83712.hc11073837, hpExp := Block83712.hpExp1073837, ht := by decide },
  { original := ⟨83789, by norm_num⟩, p := 1073837, hp := Block83712.hp1073837, r := 541728, t := 744260, hrt := by decide, hc1 := Block83712.hc11073837, hpExp := Block83712.hpExp1073837, ht := by decide },
  { original := ⟨83790, by norm_num⟩, p := 1073857, hp := Block83712.hp1073857, r := 86648, t := 652180, hrt := by decide, hc1 := Block83712.hc11073857, hpExp := Block83712.hpExp1073857, ht := by decide },
  { original := ⟨83791, by norm_num⟩, p := 1073857, hp := Block83712.hp1073857, r := 288259, t := 1065801, hrt := by decide, hc1 := Block83712.hc11073857, hpExp := Block83712.hpExp1073857, ht := by decide },
  { original := ⟨83792, by norm_num⟩, p := 1073857, hp := Block83712.hp1073857, r := 330252, t := 429733, hrt := by decide, hc1 := Block83712.hc11073857, hpExp := Block83712.hpExp1073857, ht := by decide },
  { original := ⟨83793, by norm_num⟩, p := 1073869, hp := Block83712.hp1073869, r := 744303, t := 710847, hrt := by decide, hc1 := Block83712.hc11073869, hpExp := Block83712.hpExp1073869, ht := by decide },
  { original := ⟨83794, by norm_num⟩, p := 1073879, hp := Block83712.hp1073879, r := 256188, t := 375145, hrt := by decide, hc1 := Block83712.hc11073879, hpExp := Block83712.hpExp1073879, ht := by decide },
  { original := ⟨83795, by norm_num⟩, p := 1073881, hp := Block83712.hp1073881, r := 15629, t := 257920, hrt := by decide, hc1 := Block83712.hc11073881, hpExp := Block83712.hpExp1073881, ht := by decide },
  { original := ⟨83796, by norm_num⟩, p := 1073881, hp := Block83712.hp1073881, r := 498985, t := 400537, hrt := by decide, hc1 := Block83712.hc11073881, hpExp := Block83712.hpExp1073881, ht := by decide },
  { original := ⟨83797, by norm_num⟩, p := 1073881, hp := Block83712.hp1073881, r := 511226, t := 415424, hrt := by decide, hc1 := Block83712.hc11073881, hpExp := Block83712.hpExp1073881, ht := by decide },
  { original := ⟨83798, by norm_num⟩, p := 1073909, hp := Block83712.hp1073909, r := 144306, t := 197231, hrt := by decide, hc1 := Block83712.hc11073909, hpExp := Block83712.hpExp1073909, ht := by decide },
  { original := ⟨83799, by norm_num⟩, p := 1073911, hp := Block83712.hp1073911, r := 1030490, t := 363492, hrt := by decide, hc1 := Block83712.hc11073911, hpExp := Block83712.hpExp1073911, ht := by decide },
  { original := ⟨83800, by norm_num⟩, p := 1073921, hp := Block83712.hp1073921, r := 985984, t := 1071805, hrt := by decide, hc1 := Block83712.hc11073921, hpExp := Block83712.hpExp1073921, ht := by decide },
  { original := ⟨83801, by norm_num⟩, p := 1073951, hp := Block83712.hp1073951, r := 426806, t := 1041227, hrt := by decide, hc1 := Block83712.hc11073951, hpExp := Block83712.hpExp1073951, ht := by decide },
  { original := ⟨83802, by norm_num⟩, p := 1073951, hp := Block83712.hp1073951, r := 728205, t := 883463, hrt := by decide, hc1 := Block83712.hc11073951, hpExp := Block83712.hpExp1073951, ht := by decide },
  { original := ⟨83803, by norm_num⟩, p := 1073951, hp := Block83712.hp1073951, r := 1010254, t := 223212, hrt := by decide, hc1 := Block83712.hc11073951, hpExp := Block83712.hpExp1073951, ht := by decide },
  { original := ⟨83804, by norm_num⟩, p := 1073983, hp := Block83712.hp1073983, r := 667826, t := 1033567, hrt := by decide, hc1 := Block83712.hc11073983, hpExp := Block83712.hpExp1073983, ht := by decide },
  { original := ⟨83805, by norm_num⟩, p := 1074001, hp := Block83712.hp1074001, r := 15863, t := 563454, hrt := by decide, hc1 := Block83712.hc11074001, hpExp := Block83712.hpExp1074001, ht := by decide },
  { original := ⟨83806, by norm_num⟩, p := 1074023, hp := Block83712.hp1074023, r := 632545, t := 505220, hrt := by decide, hc1 := Block83712.hc11074023, hpExp := Block83712.hpExp1074023, ht := by decide },
  { original := ⟨83807, by norm_num⟩, p := 1074041, hp := Block83712.hp1074041, r := 178947, t := 838762, hrt := by decide, hc1 := Block83712.hc11074041, hpExp := Block83712.hpExp1074041, ht := by decide },
  { original := ⟨83808, by norm_num⟩, p := 1074061, hp := Block83712.hp1074061, r := 362364, t := 574311, hrt := by decide, hc1 := Block83712.hc11074061, hpExp := Block83712.hpExp1074061, ht := by decide },
  { original := ⟨83809, by norm_num⟩, p := 1074079, hp := Block83712.hp1074079, r := 365251, t := 776925, hrt := by decide, hc1 := Block83712.hc11074079, hpExp := Block83712.hpExp1074079, ht := by decide },
  { original := ⟨83810, by norm_num⟩, p := 1074083, hp := Block83712.hp1074083, r := 512043, t := 57674, hrt := by decide, hc1 := Block83712.hc11074083, hpExp := Block83712.hpExp1074083, ht := by decide },
  { original := ⟨83811, by norm_num⟩, p := 1074107, hp := Block83712.hp1074107, r := 777621, t := 656217, hrt := by decide, hc1 := Block83712.hc11074107, hpExp := Block83712.hpExp1074107, ht := by decide },
  { original := ⟨83812, by norm_num⟩, p := 1074113, hp := Block83712.hp1074113, r := 733755, t := 887422, hrt := by decide, hc1 := Block83712.hc11074113, hpExp := Block83712.hpExp1074113, ht := by decide },
  { original := ⟨83813, by norm_num⟩, p := 1074121, hp := Block83712.hp1074121, r := 821755, t := 886186, hrt := by decide, hc1 := Block83712.hc11074121, hpExp := Block83712.hpExp1074121, ht := by decide },
  { original := ⟨83814, by norm_num⟩, p := 1074167, hp := Block83712.hp1074167, r := 877445, t := 62432, hrt := by decide, hc1 := Block83712.hc11074167, hpExp := Block83712.hpExp1074167, ht := by decide },
  { original := ⟨83815, by norm_num⟩, p := 1074223, hp := Block83712.hp1074223, r := 507867, t := 407393, hrt := by decide, hc1 := Block83712.hc11074223, hpExp := Block83712.hpExp1074223, ht := by decide },
  { original := ⟨83816, by norm_num⟩, p := 1074251, hp := Block83712.hp1074251, r := 544187, t := 1005680, hrt := by decide, hc1 := Block83712.hc11074251, hpExp := Block83712.hpExp1074251, ht := by decide },
  { original := ⟨83817, by norm_num⟩, p := 1074253, hp := Block83712.hp1074253, r := 123835, t := 586188, hrt := by decide, hc1 := Block83712.hc11074253, hpExp := Block83712.hpExp1074253, ht := by decide },
  { original := ⟨83818, by norm_num⟩, p := 1074253, hp := Block83712.hp1074253, r := 913585, t := 1058881, hrt := by decide, hc1 := Block83712.hc11074253, hpExp := Block83712.hpExp1074253, ht := by decide },
  { original := ⟨83819, by norm_num⟩, p := 1074253, hp := Block83712.hp1074253, r := 1010198, t := 503437, hrt := by decide, hc1 := Block83712.hc11074253, hpExp := Block83712.hpExp1074253, ht := by decide },
  { original := ⟨83820, by norm_num⟩, p := 1074277, hp := Block83712.hp1074277, r := 888619, t := 873439, hrt := by decide, hc1 := Block83712.hc11074277, hpExp := Block83712.hpExp1074277, ht := by decide },
  { original := ⟨83821, by norm_num⟩, p := 1074289, hp := Block83712.hp1074289, r := 174328, t := 295999, hrt := by decide, hc1 := Block83712.hc11074289, hpExp := Block83712.hpExp1074289, ht := by decide },
  { original := ⟨83822, by norm_num⟩, p := 1074299, hp := Block83712.hp1074299, r := 788584, t := 698509, hrt := by decide, hc1 := Block83712.hc11074299, hpExp := Block83712.hpExp1074299, ht := by decide },
  { original := ⟨83823, by norm_num⟩, p := 1074329, hp := Block83712.hp1074329, r := 973933, t := 732475, hrt := by decide, hc1 := Block83712.hc11074329, hpExp := Block83712.hpExp1074329, ht := by decide },
  { original := ⟨83824, by norm_num⟩, p := 1074343, hp := Block83712.hp1074343, r := 957803, t := 965002, hrt := by decide, hc1 := Block83712.hc11074343, hpExp := Block83712.hpExp1074343, ht := by decide },
  { original := ⟨83825, by norm_num⟩, p := 1074371, hp := Block83712.hp1074371, r := 3499, t := 989479, hrt := by decide, hc1 := Block83712.hc11074371, hpExp := Block83712.hpExp1074371, ht := by decide },
  { original := ⟨83826, by norm_num⟩, p := 1074371, hp := Block83712.hp1074371, r := 245467, t := 456536, hrt := by decide, hc1 := Block83712.hc11074371, hpExp := Block83712.hpExp1074371, ht := by decide },
  { original := ⟨83827, by norm_num⟩, p := 1074371, hp := Block83712.hp1074371, r := 315416, t := 702727, hrt := by decide, hc1 := Block83712.hc11074371, hpExp := Block83712.hpExp1074371, ht := by decide },
  { original := ⟨83828, by norm_num⟩, p := 1074377, hp := Block83712.hp1074377, r := 593918, t := 400199, hrt := by decide, hc1 := Block83712.hc11074377, hpExp := Block83712.hpExp1074377, ht := by decide },
  { original := ⟨83829, by norm_num⟩, p := 1074379, hp := Block83712.hp1074379, r := 569352, t := 315591, hrt := by decide, hc1 := Block83712.hc11074379, hpExp := Block83712.hpExp1074379, ht := by decide },
  { original := ⟨83830, by norm_num⟩, p := 1074389, hp := Block83712.hp1074389, r := 135621, t := 231530, hrt := by decide, hc1 := Block83712.hc11074389, hpExp := Block83712.hpExp1074389, ht := by decide },
  { original := ⟨83831, by norm_num⟩, p := 1074389, hp := Block83712.hp1074389, r := 707686, t := 341453, hrt := by decide, hc1 := Block83712.hc11074389, hpExp := Block83712.hpExp1074389, ht := by decide },
  { original := ⟨83832, by norm_num⟩, p := 1074389, hp := Block83712.hp1074389, r := 734222, t := 501406, hrt := by decide, hc1 := Block83712.hc11074389, hpExp := Block83712.hpExp1074389, ht := by decide },
  { original := ⟨83833, by norm_num⟩, p := 1074427, hp := Block83712.hp1074427, r := 603276, t := 495455, hrt := by decide, hc1 := Block83712.hc11074427, hpExp := Block83712.hpExp1074427, ht := by decide },
  { original := ⟨83834, by norm_num⟩, p := 1074433, hp := Block83712.hp1074433, r := 851261, t := 100930, hrt := by decide, hc1 := Block83712.hc11074433, hpExp := Block83712.hpExp1074433, ht := by decide },
  { original := ⟨83835, by norm_num⟩, p := 1074461, hp := Block83712.hp1074461, r := 140997, t := 133292, hrt := by decide, hc1 := Block83712.hc11074461, hpExp := Block83712.hpExp1074461, ht := by decide },
  { original := ⟨83836, by norm_num⟩, p := 1074473, hp := Block83712.hp1074473, r := 204324, t := 830698, hrt := by decide, hc1 := Block83712.hc11074473, hpExp := Block83712.hpExp1074473, ht := by decide },
  { original := ⟨83837, by norm_num⟩, p := 1074481, hp := Block83712.hp1074481, r := 456919, t := 377368, hrt := by decide, hc1 := Block83712.hc11074481, hpExp := Block83712.hpExp1074481, ht := by decide },
  { original := ⟨83838, by norm_num⟩, p := 1074509, hp := Block83712.hp1074509, r := 290124, t := 908368, hrt := by decide, hc1 := Block83712.hc11074509, hpExp := Block83712.hpExp1074509, ht := by decide },
  { original := ⟨83839, by norm_num⟩, p := 1074509, hp := Block83712.hp1074509, r := 429203, t := 17546, hrt := by decide, hc1 := Block83712.hc11074509, hpExp := Block83712.hpExp1074509, ht := by decide },
  { original := ⟨83840, by norm_num⟩, p := 1074509, hp := Block83712.hp1074509, r := 962660, t := 148595, hrt := by decide, hc1 := Block83712.hc11074509, hpExp := Block83712.hpExp1074509, ht := by decide },
  { original := ⟨83841, by norm_num⟩, p := 1074511, hp := Block83712.hp1074511, r := 57381, t := 384375, hrt := by decide, hc1 := Block83712.hc11074511, hpExp := Block83712.hpExp1074511, ht := by decide },
  { original := ⟨83842, by norm_num⟩, p := 1074533, hp := Block83712.hp1074533, r := 187131, t := 834926, hrt := by decide, hc1 := Block83712.hc11074533, hpExp := Block83712.hpExp1074533, ht := by decide },
  { original := ⟨83843, by norm_num⟩, p := 1074581, hp := Block83712.hp1074581, r := 51602, t := 315057, hrt := by decide, hc1 := Block83712.hc11074581, hpExp := Block83712.hpExp1074581, ht := by decide },
  { original := ⟨83844, by norm_num⟩, p := 1074607, hp := Block83712.hp1074607, r := 66150, t := 527356, hrt := by decide, hc1 := Block83712.hc11074607, hpExp := Block83712.hpExp1074607, ht := by decide },
  { original := ⟨83845, by norm_num⟩, p := 1074617, hp := Block83712.hp1074617, r := 186031, t := 124060, hrt := by decide, hc1 := Block83712.hc11074617, hpExp := Block83712.hpExp1074617, ht := by decide },
  { original := ⟨83846, by norm_num⟩, p := 1074643, hp := Block83712.hp1074643, r := 217863, t := 877100, hrt := by decide, hc1 := Block83712.hc11074643, hpExp := Block83712.hpExp1074643, ht := by decide },
  { original := ⟨83847, by norm_num⟩, p := 1074649, hp := Block83712.hp1074649, r := 321344, t := 662191, hrt := by decide, hc1 := Block83712.hc11074649, hpExp := Block83712.hpExp1074649, ht := by decide },
  { original := ⟨83848, by norm_num⟩, p := 1074673, hp := Block83712.hp1074673, r := 835760, t := 99323, hrt := by decide, hc1 := Block83712.hc11074673, hpExp := Block83712.hpExp1074673, ht := by decide },
  { original := ⟨83849, by norm_num⟩, p := 1074701, hp := Block83712.hp1074701, r := 385001, t := 711084, hrt := by decide, hc1 := Block83712.hc11074701, hpExp := Block83712.hpExp1074701, ht := by decide },
  { original := ⟨83850, by norm_num⟩, p := 1074709, hp := Block83712.hp1074709, r := 728212, t := 102291, hrt := by decide, hc1 := Block83712.hc11074709, hpExp := Block83712.hpExp1074709, ht := by decide },
  { original := ⟨83851, by norm_num⟩, p := 1074713, hp := Block83712.hp1074713, r := 270764, t := 781777, hrt := by decide, hc1 := Block83712.hc11074713, hpExp := Block83712.hpExp1074713, ht := by decide },
  { original := ⟨83852, by norm_num⟩, p := 1074761, hp := Block83712.hp1074761, r := 742205, t := 282929, hrt := by decide, hc1 := Block83712.hc11074761, hpExp := Block83712.hpExp1074761, ht := by decide },
  { original := ⟨83853, by norm_num⟩, p := 1074761, hp := Block83712.hp1074761, r := 871542, t := 728611, hrt := by decide, hc1 := Block83712.hc11074761, hpExp := Block83712.hpExp1074761, ht := by decide },
  { original := ⟨83854, by norm_num⟩, p := 1074761, hp := Block83712.hp1074761, r := 1059443, t := 63221, hrt := by decide, hc1 := Block83712.hc11074761, hpExp := Block83712.hpExp1074761, ht := by decide },
  { original := ⟨83855, by norm_num⟩, p := 1074763, hp := Block83712.hp1074763, r := 558333, t := 132568, hrt := by decide, hc1 := Block83712.hc11074763, hpExp := Block83712.hpExp1074763, ht := by decide },
  { original := ⟨83856, by norm_num⟩, p := 1074833, hp := Block83712.hp1074833, r := 5352, t := 184777, hrt := by decide, hc1 := Block83712.hc11074833, hpExp := Block83712.hpExp1074833, ht := by decide },
  { original := ⟨83857, by norm_num⟩, p := 1074839, hp := Block83712.hp1074839, r := 428655, t := 896351, hrt := by decide, hc1 := Block83712.hc11074839, hpExp := Block83712.hpExp1074839, ht := by decide },
  { original := ⟨83858, by norm_num⟩, p := 1074839, hp := Block83712.hp1074839, r := 651653, t := 447651, hrt := by decide, hc1 := Block83712.hc11074839, hpExp := Block83712.hpExp1074839, ht := by decide },
  { original := ⟨83859, by norm_num⟩, p := 1074839, hp := Block83712.hp1074839, r := 1052101, t := 805676, hrt := by decide, hc1 := Block83712.hc11074839, hpExp := Block83712.hpExp1074839, ht := by decide },
  { original := ⟨83860, by norm_num⟩, p := 1074847, hp := Block83712.hp1074847, r := 227120, t := 608618, hrt := by decide, hc1 := Block83712.hc11074847, hpExp := Block83712.hpExp1074847, ht := by decide },
  { original := ⟨83861, by norm_num⟩, p := 1074851, hp := Block83712.hp1074851, r := 564579, t := 515, hrt := by decide, hc1 := Block83712.hc11074851, hpExp := Block83712.hpExp1074851, ht := by decide },
  { original := ⟨83862, by norm_num⟩, p := 1074877, hp := Block83712.hp1074877, r := 126945, t := 722032, hrt := by decide, hc1 := Block83712.hc11074877, hpExp := Block83712.hpExp1074877, ht := by decide },
  { original := ⟨83863, by norm_num⟩, p := 1074877, hp := Block83712.hp1074877, r := 236607, t := 556782, hrt := by decide, hc1 := Block83712.hc11074877, hpExp := Block83712.hpExp1074877, ht := by decide },
  { original := ⟨83864, by norm_num⟩, p := 1074877, hp := Block83712.hp1074877, r := 961843, t := 870940, hrt := by decide, hc1 := Block83712.hc11074877, hpExp := Block83712.hpExp1074877, ht := by decide },
  { original := ⟨83865, by norm_num⟩, p := 1074883, hp := Block83712.hp1074883, r := 492737, t := 527253, hrt := by decide, hc1 := Block83712.hc11074883, hpExp := Block83712.hpExp1074883, ht := by decide },
  { original := ⟨83866, by norm_num⟩, p := 1074889, hp := Block83712.hp1074889, r := 693314, t := 83904, hrt := by decide, hc1 := Block83712.hc11074889, hpExp := Block83712.hpExp1074889, ht := by decide },
  { original := ⟨83867, by norm_num⟩, p := 1074901, hp := Block83712.hp1074901, r := 907143, t := 774183, hrt := by decide, hc1 := Block83712.hc11074901, hpExp := Block83712.hpExp1074901, ht := by decide },
  { original := ⟨83868, by norm_num⟩, p := 1074907, hp := Block83712.hp1074907, r := 23398, t := 766935, hrt := by decide, hc1 := Block83712.hc11074907, hpExp := Block83712.hpExp1074907, ht := by decide },
  { original := ⟨83869, by norm_num⟩, p := 1074907, hp := Block83712.hp1074907, r := 97716, t := 649231, hrt := by decide, hc1 := Block83712.hc11074907, hpExp := Block83712.hpExp1074907, ht := by decide },
  { original := ⟨83870, by norm_num⟩, p := 1074907, hp := Block83712.hp1074907, r := 349379, t := 733648, hrt := by decide, hc1 := Block83712.hc11074907, hpExp := Block83712.hpExp1074907, ht := by decide },
  { original := ⟨83871, by norm_num⟩, p := 1074917, hp := Block83712.hp1074917, r := 104573, t := 939061, hrt := by decide, hc1 := Block83712.hc11074917, hpExp := Block83712.hpExp1074917, ht := by decide },
  { original := ⟨83872, by norm_num⟩, p := 1074917, hp := Block83712.hp1074917, r := 496165, t := 568329, hrt := by decide, hc1 := Block83712.hc11074917, hpExp := Block83712.hpExp1074917, ht := by decide },
  { original := ⟨83873, by norm_num⟩, p := 1074917, hp := Block83712.hp1074917, r := 814663, t := 642444, hrt := by decide, hc1 := Block83712.hc11074917, hpExp := Block83712.hpExp1074917, ht := by decide },
  { original := ⟨83874, by norm_num⟩, p := 1074919, hp := Block83712.hp1074919, r := 565398, t := 196376, hrt := by decide, hc1 := Block83712.hc11074919, hpExp := Block83712.hpExp1074919, ht := by decide },
  { original := ⟨83875, by norm_num⟩, p := 1074923, hp := Block83712.hp1074923, r := 797299, t := 444772, hrt := by decide, hc1 := Block83712.hc11074923, hpExp := Block83712.hpExp1074923, ht := by decide },
  { original := ⟨83876, by norm_num⟩, p := 1074929, hp := Block83712.hp1074929, r := 241164, t := 919991, hrt := by decide, hc1 := Block83712.hc11074929, hpExp := Block83712.hpExp1074929, ht := by decide },
  { original := ⟨83877, by norm_num⟩, p := 1074949, hp := Block83712.hp1074949, r := 400214, t := 205782, hrt := by decide, hc1 := Block83712.hc11074949, hpExp := Block83712.hpExp1074949, ht := by decide },
  { original := ⟨83878, by norm_num⟩, p := 1074971, hp := Block83712.hp1074971, r := 418093, t := 141202, hrt := by decide, hc1 := Block83712.hc11074971, hpExp := Block83712.hpExp1074971, ht := by decide },
  { original := ⟨83879, by norm_num⟩, p := 1074973, hp := Block83712.hp1074973, r := 51638, t := 152676, hrt := by decide, hc1 := Block83712.hc11074973, hpExp := Block83712.hpExp1074973, ht := by decide },
  { original := ⟨83880, by norm_num⟩, p := 1074977, hp := Block83712.hp1074977, r := 998793, t := 590597, hrt := by decide, hc1 := Block83712.hc11074977, hpExp := Block83712.hpExp1074977, ht := by decide },
  { original := ⟨83881, by norm_num⟩, p := 1074989, hp := Block83712.hp1074989, r := 114434, t := 883746, hrt := by decide, hc1 := Block83712.hc11074989, hpExp := Block83712.hpExp1074989, ht := by decide },
  { original := ⟨83882, by norm_num⟩, p := 1074989, hp := Block83712.hp1074989, r := 117305, t := 949433, hrt := by decide, hc1 := Block83712.hc11074989, hpExp := Block83712.hpExp1074989, ht := by decide },
  { original := ⟨83883, by norm_num⟩, p := 1074989, hp := Block83712.hp1074989, r := 290555, t := 316799, hrt := by decide, hc1 := Block83712.hc11074989, hpExp := Block83712.hpExp1074989, ht := by decide },
  { original := ⟨83884, by norm_num⟩, p := 1074991, hp := Block83712.hp1074991, r := 49828, t := 317949, hrt := by decide, hc1 := Block83712.hc11074991, hpExp := Block83712.hpExp1074991, ht := by decide },
  { original := ⟨83885, by norm_num⟩, p := 1075013, hp := Block83712.hp1075013, r := 31762, t := 548192, hrt := by decide, hc1 := Block83712.hc11075013, hpExp := Block83712.hpExp1075013, ht := by decide },
  { original := ⟨83886, by norm_num⟩, p := 1075013, hp := Block83712.hp1075013, r := 284053, t := 854500, hrt := by decide, hc1 := Block83712.hc11075013, hpExp := Block83712.hpExp1075013, ht := by decide },
  { original := ⟨83887, by norm_num⟩, p := 1075013, hp := Block83712.hp1075013, r := 499947, t := 747334, hrt := by decide, hc1 := Block83712.hc11075013, hpExp := Block83712.hpExp1075013, ht := by decide },
  { original := ⟨83888, by norm_num⟩, p := 1075021, hp := Block83712.hp1075021, r := 668200, t := 550601, hrt := by decide, hc1 := Block83712.hc11075021, hpExp := Block83712.hpExp1075021, ht := by decide },
  { original := ⟨83889, by norm_num⟩, p := 1075027, hp := Block83712.hp1075027, r := 16454, t := 961669, hrt := by decide, hc1 := Block83712.hc11075027, hpExp := Block83712.hpExp1075027, ht := by decide },
  { original := ⟨83890, by norm_num⟩, p := 1075027, hp := Block83712.hp1075027, r := 676948, t := 939499, hrt := by decide, hc1 := Block83712.hc11075027, hpExp := Block83712.hpExp1075027, ht := by decide },
  { original := ⟨83891, by norm_num⟩, p := 1075027, hp := Block83712.hp1075027, r := 848359, t := 248886, hrt := by decide, hc1 := Block83712.hc11075027, hpExp := Block83712.hpExp1075027, ht := by decide },
  { original := ⟨83892, by norm_num⟩, p := 1075069, hp := Block83712.hp1075069, r := 889505, t := 24327, hrt := by decide, hc1 := Block83712.hc11075069, hpExp := Block83712.hpExp1075069, ht := by decide },
  { original := ⟨83893, by norm_num⟩, p := 1075073, hp := Block83712.hp1075073, r := 114872, t := 998858, hrt := by decide, hc1 := Block83712.hc11075073, hpExp := Block83712.hpExp1075073, ht := by decide },
  { original := ⟨83894, by norm_num⟩, p := 1075079, hp := Block83712.hp1075079, r := 842579, t := 604550, hrt := by decide, hc1 := Block83712.hc11075079, hpExp := Block83712.hpExp1075079, ht := by decide },
  { original := ⟨83895, by norm_num⟩, p := 1075133, hp := Block83712.hp1075133, r := 933534, t := 218461, hrt := by decide, hc1 := Block83712.hc11075133, hpExp := Block83712.hpExp1075133, ht := by decide },
  { original := ⟨83896, by norm_num⟩, p := 1075141, hp := Block83712.hp1075141, r := 481506, t := 314685, hrt := by decide, hc1 := Block83712.hc11075141, hpExp := Block83712.hpExp1075141, ht := by decide },
  { original := ⟨83897, by norm_num⟩, p := 1075163, hp := Block83712.hp1075163, r := 59057, t := 215540, hrt := by decide, hc1 := Block83712.hc11075163, hpExp := Block83712.hpExp1075163, ht := by decide },
  { original := ⟨83898, by norm_num⟩, p := 1075177, hp := Block83712.hp1075177, r := 114874, t := 676480, hrt := by decide, hc1 := Block83712.hc11075177, hpExp := Block83712.hpExp1075177, ht := by decide },
  { original := ⟨83899, by norm_num⟩, p := 1075187, hp := Block83712.hp1075187, r := 376402, t := 476645, hrt := by decide, hc1 := Block83712.hc11075187, hpExp := Block83712.hpExp1075187, ht := by decide },
  { original := ⟨83900, by norm_num⟩, p := 1075201, hp := Block83712.hp1075201, r := 505185, t := 194076, hrt := by decide, hc1 := Block83712.hc11075201, hpExp := Block83712.hpExp1075201, ht := by decide },
  { original := ⟨83901, by norm_num⟩, p := 1075201, hp := Block83712.hp1075201, r := 756773, t := 240275, hrt := by decide, hc1 := Block83712.hc11075201, hpExp := Block83712.hpExp1075201, ht := by decide },
  { original := ⟨83902, by norm_num⟩, p := 1075201, hp := Block83712.hp1075201, r := 1005708, t := 640850, hrt := by decide, hc1 := Block83712.hc11075201, hpExp := Block83712.hpExp1075201, ht := by decide },
  { original := ⟨83903, by norm_num⟩, p := 1075231, hp := Block83712.hp1075231, r := 432797, t := 845059, hrt := by decide, hc1 := Block83712.hc11075231, hpExp := Block83712.hpExp1075231, ht := by decide },
  { original := ⟨83904, by norm_num⟩, p := 1075237, hp := Block83712.hp1075237, r := 666714, t := 981895, hrt := by decide, hc1 := Block83712.hc11075237, hpExp := Block83712.hpExp1075237, ht := by decide },
  { original := ⟨83905, by norm_num⟩, p := 1075279, hp := Block83712.hp1075279, r := 40653, t := 238304, hrt := by decide, hc1 := Block83712.hc11075279, hpExp := Block83712.hpExp1075279, ht := by decide },
  { original := ⟨83906, by norm_num⟩, p := 1075279, hp := Block83712.hp1075279, r := 312665, t := 255620, hrt := by decide, hc1 := Block83712.hc11075279, hpExp := Block83712.hpExp1075279, ht := by decide },
  { original := ⟨83907, by norm_num⟩, p := 1075279, hp := Block83712.hp1075279, r := 579484, t := 581355, hrt := by decide, hc1 := Block83712.hc11075279, hpExp := Block83712.hpExp1075279, ht := by decide },
  { original := ⟨83908, by norm_num⟩, p := 1075289, hp := Block83712.hp1075289, r := 94208, t := 744391, hrt := by decide, hc1 := Block83712.hc11075289, hpExp := Block83712.hpExp1075289, ht := by decide },
  { original := ⟨83909, by norm_num⟩, p := 1075289, hp := Block83712.hp1075289, r := 320990, t := 613787, hrt := by decide, hc1 := Block83712.hc11075289, hpExp := Block83712.hpExp1075289, ht := by decide },
  { original := ⟨83910, by norm_num⟩, p := 1075289, hp := Block83712.hp1075289, r := 919609, t := 792400, hrt := by decide, hc1 := Block83712.hc11075289, hpExp := Block83712.hpExp1075289, ht := by decide },
  { original := ⟨83911, by norm_num⟩, p := 1075303, hp := Block83712.hp1075303, r := 577207, t := 839086, hrt := by decide, hc1 := Block83712.hc11075303, hpExp := Block83712.hpExp1075303, ht := by decide },
  { original := ⟨83912, by norm_num⟩, p := 1075303, hp := Block83712.hp1075303, r := 671365, t := 371558, hrt := by decide, hc1 := Block83712.hc11075303, hpExp := Block83712.hpExp1075303, ht := by decide },
  { original := ⟨83913, by norm_num⟩, p := 1075303, hp := Block83712.hp1075303, r := 1012967, t := 939962, hrt := by decide, hc1 := Block83712.hc11075303, hpExp := Block83712.hpExp1075303, ht := by decide },
  { original := ⟨83914, by norm_num⟩, p := 1075337, hp := Block83712.hp1075337, r := 107335, t := 524108, hrt := by decide, hc1 := Block83712.hc11075337, hpExp := Block83712.hpExp1075337, ht := by decide },
  { original := ⟨83915, by norm_num⟩, p := 1075337, hp := Block83712.hp1075337, r := 967381, t := 538230, hrt := by decide, hc1 := Block83712.hc11075337, hpExp := Block83712.hpExp1075337, ht := by decide },
  { original := ⟨83916, by norm_num⟩, p := 1075337, hp := Block83712.hp1075337, r := 1046300, t := 12999, hrt := by decide, hc1 := Block83712.hc11075337, hpExp := Block83712.hpExp1075337, ht := by decide },
  { original := ⟨83917, by norm_num⟩, p := 1075351, hp := Block83712.hp1075351, r := 308154, t := 701502, hrt := by decide, hc1 := Block83712.hc11075351, hpExp := Block83712.hpExp1075351, ht := by decide },
  { original := ⟨83918, by norm_num⟩, p := 1075357, hp := Block83712.hp1075357, r := 390410, t := 132689, hrt := by decide, hc1 := Block83712.hc11075357, hpExp := Block83712.hpExp1075357, ht := by decide },
  { original := ⟨83919, by norm_num⟩, p := 1075391, hp := Block83712.hp1075391, r := 920793, t := 856228, hrt := by decide, hc1 := Block83712.hc11075391, hpExp := Block83712.hpExp1075391, ht := by decide },
  { original := ⟨83920, by norm_num⟩, p := 1075397, hp := Block83712.hp1075397, r := 106477, t := 655660, hrt := by decide, hc1 := Block83712.hc11075397, hpExp := Block83712.hpExp1075397, ht := by decide },
  { original := ⟨83921, by norm_num⟩, p := 1075433, hp := Block83712.hp1075433, r := 1046179, t := 43277, hrt := by decide, hc1 := Block83712.hc11075433, hpExp := Block83712.hpExp1075433, ht := by decide },
  { original := ⟨83922, by norm_num⟩, p := 1075441, hp := Block83712.hp1075441, r := 32225, t := 656232, hrt := by decide, hc1 := Block83712.hc11075441, hpExp := Block83712.hpExp1075441, ht := by decide },
  { original := ⟨83923, by norm_num⟩, p := 1075441, hp := Block83712.hp1075441, r := 616142, t := 584307, hrt := by decide, hc1 := Block83712.hc11075441, hpExp := Block83712.hpExp1075441, ht := by decide },
  { original := ⟨83924, by norm_num⟩, p := 1075441, hp := Block83712.hp1075441, r := 838689, t := 910343, hrt := by decide, hc1 := Block83712.hc11075441, hpExp := Block83712.hpExp1075441, ht := by decide },
  { original := ⟨83925, by norm_num⟩, p := 1075453, hp := Block83712.hp1075453, r := 451915, t := 228209, hrt := by decide, hc1 := Block83712.hc11075453, hpExp := Block83712.hpExp1075453, ht := by decide },
  { original := ⟨83926, by norm_num⟩, p := 1075469, hp := Block83712.hp1075469, r := 854467, t := 463539, hrt := by decide, hc1 := Block83712.hc11075469, hpExp := Block83712.hpExp1075469, ht := by decide },
  { original := ⟨83927, by norm_num⟩, p := 1075489, hp := Block83712.hp1075489, r := 620211, t := 873299, hrt := by decide, hc1 := Block83712.hc11075489, hpExp := Block83712.hpExp1075489, ht := by decide },
  { original := ⟨83928, by norm_num⟩, p := 1075499, hp := Block83712.hp1075499, r := 356560, t := 22755, hrt := by decide, hc1 := Block83712.hc11075499, hpExp := Block83712.hpExp1075499, ht := by decide },
  { original := ⟨83929, by norm_num⟩, p := 1075507, hp := Block83712.hp1075507, r := 172616, t := 282696, hrt := by decide, hc1 := Block83712.hc11075507, hpExp := Block83712.hpExp1075507, ht := by decide },
  { original := ⟨83930, by norm_num⟩, p := 1075519, hp := Block83712.hp1075519, r := 757868, t := 363550, hrt := by decide, hc1 := Block83712.hc11075519, hpExp := Block83712.hpExp1075519, ht := by decide },
  { original := ⟨83931, by norm_num⟩, p := 1075531, hp := Block83712.hp1075531, r := 86409, t := 905171, hrt := by decide, hc1 := Block83712.hc11075531, hpExp := Block83712.hpExp1075531, ht := by decide },
  { original := ⟨83932, by norm_num⟩, p := 1075537, hp := Block83712.hp1075537, r := 218430, t := 1030163, hrt := by decide, hc1 := Block83712.hc11075537, hpExp := Block83712.hpExp1075537, ht := by decide },
  { original := ⟨83933, by norm_num⟩, p := 1075561, hp := Block83712.hp1075561, r := 15354, t := 790223, hrt := by decide, hc1 := Block83712.hc11075561, hpExp := Block83712.hpExp1075561, ht := by decide },
  { original := ⟨83934, by norm_num⟩, p := 1075577, hp := Block83712.hp1075577, r := 81216, t := 1074106, hrt := by decide, hc1 := Block83712.hc11075577, hpExp := Block83712.hpExp1075577, ht := by decide },
  { original := ⟨83935, by norm_num⟩, p := 1075601, hp := Block83712.hp1075601, r := 445022, t := 744477, hrt := by decide, hc1 := Block83712.hc11075601, hpExp := Block83712.hpExp1075601, ht := by decide },
  { original := ⟨83936, by norm_num⟩, p := 1075621, hp := Block83712.hp1075621, r := 267917, t := 324213, hrt := by decide, hc1 := Block83712.hc11075621, hpExp := Block83712.hpExp1075621, ht := by decide },
  { original := ⟨83937, by norm_num⟩, p := 1075643, hp := Block83712.hp1075643, r := 566064, t := 818372, hrt := by decide, hc1 := Block83712.hc11075643, hpExp := Block83712.hpExp1075643, ht := by decide },
  { original := ⟨83938, by norm_num⟩, p := 1075649, hp := Block83712.hp1075649, r := 482870, t := 152073, hrt := by decide, hc1 := Block83712.hc11075649, hpExp := Block83712.hpExp1075649, ht := by decide },
  { original := ⟨83939, by norm_num⟩, p := 1075651, hp := Block83712.hp1075651, r := 883570, t := 77664, hrt := by decide, hc1 := Block83712.hc11075651, hpExp := Block83712.hpExp1075651, ht := by decide },
  { original := ⟨83940, by norm_num⟩, p := 1075651, hp := Block83712.hp1075651, r := 937626, t := 712678, hrt := by decide, hc1 := Block83712.hc11075651, hpExp := Block83712.hpExp1075651, ht := by decide },
  { original := ⟨83941, by norm_num⟩, p := 1075651, hp := Block83712.hp1075651, r := 1032320, t := 285309, hrt := by decide, hc1 := Block83712.hc11075651, hpExp := Block83712.hpExp1075651, ht := by decide },
  { original := ⟨83942, by norm_num⟩, p := 1075663, hp := Block83712.hp1075663, r := 103012, t := 547492, hrt := by decide, hc1 := Block83712.hc11075663, hpExp := Block83712.hpExp1075663, ht := by decide },
  { original := ⟨83943, by norm_num⟩, p := 1075667, hp := Block83712.hp1075667, r := 459114, t := 729942, hrt := by decide, hc1 := Block83712.hc11075667, hpExp := Block83712.hpExp1075667, ht := by decide },
  { original := ⟨83944, by norm_num⟩, p := 1075667, hp := Block83712.hp1075667, r := 805682, t := 778749, hrt := by decide, hc1 := Block83712.hc11075667, hpExp := Block83712.hpExp1075667, ht := by decide },
  { original := ⟨83945, by norm_num⟩, p := 1075667, hp := Block83712.hp1075667, r := 1069186, t := 642643, hrt := by decide, hc1 := Block83712.hc11075667, hpExp := Block83712.hpExp1075667, ht := by decide },
  { original := ⟨83946, by norm_num⟩, p := 1075681, hp := Block83712.hp1075681, r := 387117, t := 756373, hrt := by decide, hc1 := Block83712.hc11075681, hpExp := Block83712.hpExp1075681, ht := by decide },
  { original := ⟨83947, by norm_num⟩, p := 1075703, hp := Block83712.hp1075703, r := 88249, t := 142388, hrt := by decide, hc1 := Block83712.hc11075703, hpExp := Block83712.hpExp1075703, ht := by decide },
  { original := ⟨83948, by norm_num⟩, p := 1075703, hp := Block83712.hp1075703, r := 363466, t := 839072, hrt := by decide, hc1 := Block83712.hc11075703, hpExp := Block83712.hpExp1075703, ht := by decide },
  { original := ⟨83949, by norm_num⟩, p := 1075703, hp := Block83712.hp1075703, r := 564832, t := 94243, hrt := by decide, hc1 := Block83712.hc11075703, hpExp := Block83712.hpExp1075703, ht := by decide },
  { original := ⟨83950, by norm_num⟩, p := 1075727, hp := Block83712.hp1075727, r := 947321, t := 452831, hrt := by decide, hc1 := Block83712.hc11075727, hpExp := Block83712.hpExp1075727, ht := by decide },
  { original := ⟨83951, by norm_num⟩, p := 1075757, hp := Block83712.hp1075757, r := 1012841, t := 429310, hrt := by decide, hc1 := Block83712.hc11075757, hpExp := Block83712.hpExp1075757, ht := by decide },
  { original := ⟨83952, by norm_num⟩, p := 1075769, hp := Block83712.hp1075769, r := 86130, t := 654599, hrt := by decide, hc1 := Block83712.hc11075769, hpExp := Block83712.hpExp1075769, ht := by decide },
  { original := ⟨83953, by norm_num⟩, p := 1075769, hp := Block83712.hp1075769, r := 884297, t := 199744, hrt := by decide, hc1 := Block83712.hc11075769, hpExp := Block83712.hpExp1075769, ht := by decide },
  { original := ⟨83954, by norm_num⟩, p := 1075769, hp := Block83712.hp1075769, r := 958712, t := 221426, hrt := by decide, hc1 := Block83712.hc11075769, hpExp := Block83712.hpExp1075769, ht := by decide },
  { original := ⟨83955, by norm_num⟩, p := 1075771, hp := Block83712.hp1075771, r := 203790, t := 908388, hrt := by decide, hc1 := Block83712.hc11075771, hpExp := Block83712.hpExp1075771, ht := by decide },
  { original := ⟨83956, by norm_num⟩, p := 1075807, hp := Block83712.hp1075807, r := 425851, t := 560869, hrt := by decide, hc1 := Block83712.hc11075807, hpExp := Block83712.hpExp1075807, ht := by decide },
  { original := ⟨83957, by norm_num⟩, p := 1075843, hp := Block83712.hp1075843, r := 224264, t := 1012238, hrt := by decide, hc1 := Block83712.hc11075843, hpExp := Block83712.hpExp1075843, ht := by decide },
  { original := ⟨83958, by norm_num⟩, p := 1075853, hp := Block83712.hp1075853, r := 1033542, t := 8307, hrt := by decide, hc1 := Block83712.hc11075853, hpExp := Block83712.hpExp1075853, ht := by decide },
  { original := ⟨83959, by norm_num⟩, p := 1075897, hp := Block83712.hp1075897, r := 872573, t := 253564, hrt := by decide, hc1 := Block83712.hc11075897, hpExp := Block83712.hpExp1075897, ht := by decide },
  { original := ⟨83960, by norm_num⟩, p := 1075973, hp := Block83712.hp1075973, r := 1036013, t := 203426, hrt := by decide, hc1 := Block83712.hc11075973, hpExp := Block83712.hpExp1075973, ht := by decide },
  { original := ⟨83961, by norm_num⟩, p := 1076003, hp := Block83712.hp1076003, r := 14798, t := 718325, hrt := by decide, hc1 := Block83712.hc11076003, hpExp := Block83712.hpExp1076003, ht := by decide },
  { original := ⟨83962, by norm_num⟩, p := 1076011, hp := Block83712.hp1076011, r := 1045549, t := 210224, hrt := by decide, hc1 := Block83712.hc11076011, hpExp := Block83712.hpExp1076011, ht := by decide },
  { original := ⟨83963, by norm_num⟩, p := 1076017, hp := Block83712.hp1076017, r := 763496, t := 832746, hrt := by decide, hc1 := Block83712.hc11076017, hpExp := Block83712.hpExp1076017, ht := by decide },
  { original := ⟨83964, by norm_num⟩, p := 1076039, hp := Block83712.hp1076039, r := 265958, t := 501562, hrt := by decide, hc1 := Block83712.hc11076039, hpExp := Block83712.hpExp1076039, ht := by decide },
  { original := ⟨83965, by norm_num⟩, p := 1076039, hp := Block83712.hp1076039, r := 432794, t := 841022, hrt := by decide, hc1 := Block83712.hc11076039, hpExp := Block83712.hpExp1076039, ht := by decide },
  { original := ⟨83966, by norm_num⟩, p := 1076039, hp := Block83712.hp1076039, r := 745924, t := 809494, hrt := by decide, hc1 := Block83712.hc11076039, hpExp := Block83712.hpExp1076039, ht := by decide },
  { original := ⟨83967, by norm_num⟩, p := 1076057, hp := Block83712.hp1076057, r := 222345, t := 8173, hrt := by decide, hc1 := Block83712.hc11076057, hpExp := Block83712.hpExp1076057, ht := by decide },
  { original := ⟨83968, by norm_num⟩, p := 1076057, hp := Block83712.hp1076057, r := 638445, t := 249077, hrt := by decide, hc1 := Block83712.hc11076057, hpExp := Block83712.hpExp1076057, ht := by decide },
  { original := ⟨83969, by norm_num⟩, p := 1076057, hp := Block83712.hp1076057, r := 837897, t := 818807, hrt := by decide, hc1 := Block83712.hc11076057, hpExp := Block83712.hpExp1076057, ht := by decide },
  { original := ⟨83970, by norm_num⟩, p := 1076113, hp := Block83712.hp1076113, r := 818255, t := 173843, hrt := by decide, hc1 := Block83712.hc11076113, hpExp := Block83712.hpExp1076113, ht := by decide },
  { original := ⟨83971, by norm_num⟩, p := 1076123, hp := Block83712.hp1076123, r := 635613, t := 850355, hrt := by decide, hc1 := Block83712.hc11076123, hpExp := Block83712.hpExp1076123, ht := by decide },
  { original := ⟨83972, by norm_num⟩, p := 1076129, hp := Block83712.hp1076129, r := 106758, t := 51297, hrt := by decide, hc1 := Block83712.hc11076129, hpExp := Block83712.hpExp1076129, ht := by decide },
  { original := ⟨83973, by norm_num⟩, p := 1076129, hp := Block83712.hp1076129, r := 209545, t := 257465, hrt := by decide, hc1 := Block83712.hc11076129, hpExp := Block83712.hpExp1076129, ht := by decide },
  { original := ⟨83974, by norm_num⟩, p := 1076129, hp := Block83712.hp1076129, r := 453771, t := 767367, hrt := by decide, hc1 := Block83712.hc11076129, hpExp := Block83712.hpExp1076129, ht := by decide },
  { original := ⟨83975, by norm_num⟩, p := 1076137, hp := Block83712.hp1076137, r := 495212, t := 800035, hrt := by decide, hc1 := Block83712.hc11076137, hpExp := Block83712.hpExp1076137, ht := by decide },
  { original := ⟨83976, by norm_num⟩, p := 1076167, hp := Block83712.hp1076167, r := 332497, t := 901528, hrt := by decide, hc1 := Block83712.hc11076167, hpExp := Block83712.hpExp1076167, ht := by decide },
  { original := ⟨83977, by norm_num⟩, p := 1076171, hp := Block83712.hp1076171, r := 494530, t := 953743, hrt := by decide, hc1 := Block83712.hc11076171, hpExp := Block83712.hpExp1076171, ht := by decide },
  { original := ⟨83978, by norm_num⟩, p := 1076191, hp := Block83712.hp1076191, r := 48963, t := 50792, hrt := by decide, hc1 := Block83712.hc11076191, hpExp := Block83712.hpExp1076191, ht := by decide },
  { original := ⟨83979, by norm_num⟩, p := 1076237, hp := Block83712.hp1076237, r := 596520, t := 998168, hrt := by decide, hc1 := Block83712.hc11076237, hpExp := Block83712.hpExp1076237, ht := by decide },
  { original := ⟨83980, by norm_num⟩, p := 1076263, hp := Block83712.hp1076263, r := 824648, t := 283675, hrt := by decide, hc1 := Block83712.hc11076263, hpExp := Block83712.hpExp1076263, ht := by decide },
  { original := ⟨83981, by norm_num⟩, p := 1076279, hp := Block83712.hp1076279, r := 260785, t := 736285, hrt := by decide, hc1 := Block83712.hc11076279, hpExp := Block83712.hpExp1076279, ht := by decide },
  { original := ⟨83982, by norm_num⟩, p := 1076303, hp := Block83712.hp1076303, r := 844389, t := 661264, hrt := by decide, hc1 := Block83712.hc11076303, hpExp := Block83712.hpExp1076303, ht := by decide },
  { original := ⟨83983, by norm_num⟩, p := 1076329, hp := Block83712.hp1076329, r := 61033, t := 633888, hrt := by decide, hc1 := Block83712.hc11076329, hpExp := Block83712.hpExp1076329, ht := by decide },
  { original := ⟨83984, by norm_num⟩, p := 1076353, hp := Block83712.hp1076353, r := 422687, t := 828117, hrt := by decide, hc1 := Block83712.hc11076353, hpExp := Block83712.hpExp1076353, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime83712 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert83712 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert83712_original : CertSeq 83712 cert83712 := by intro i; fin_cases i <;> rfl

theorem cert83712_rawRoot (i : Fin 256) : rawEval (cert83712 i).p (cert83712 i).r = 0 := by
  exact cert_rawRoot (cert83712 i)

@[simp] theorem prime83712_absNorm (i : Fin 256) :
    (prime83712 i).asIdeal.absNorm = (cert83712 i).p := by
  simp [prime83712]

@[simp] theorem prime83712_inertiaDeg (i : Fin 256) :
    (prime83712 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime83712]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert83712_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert83712_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime83712_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime83712_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
