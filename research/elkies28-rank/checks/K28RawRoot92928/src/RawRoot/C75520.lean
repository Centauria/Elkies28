import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block75520
theorem hp960077 : Nat.Prime 960077 := by norm_num
theorem hc1960077 : (K28Cubic.c1 : ZMod 960077) ≠ 0 := by decide
theorem hpExp960077 : ¬ 960077 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 960077 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp960119 : Nat.Prime 960119 := by norm_num
theorem hc1960119 : (K28Cubic.c1 : ZMod 960119) ≠ 0 := by decide
theorem hpExp960119 : ¬ 960119 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 960119 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp960121 : Nat.Prime 960121 := by norm_num
theorem hc1960121 : (K28Cubic.c1 : ZMod 960121) ≠ 0 := by decide
theorem hpExp960121 : ¬ 960121 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 960121 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp960131 : Nat.Prime 960131 := by norm_num
theorem hc1960131 : (K28Cubic.c1 : ZMod 960131) ≠ 0 := by decide
theorem hpExp960131 : ¬ 960131 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 960131 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp960139 : Nat.Prime 960139 := by norm_num
theorem hc1960139 : (K28Cubic.c1 : ZMod 960139) ≠ 0 := by decide
theorem hpExp960139 : ¬ 960139 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 960139 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp960151 : Nat.Prime 960151 := by norm_num
theorem hc1960151 : (K28Cubic.c1 : ZMod 960151) ≠ 0 := by decide
theorem hpExp960151 : ¬ 960151 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 960151 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp960173 : Nat.Prime 960173 := by norm_num
theorem hc1960173 : (K28Cubic.c1 : ZMod 960173) ≠ 0 := by decide
theorem hpExp960173 : ¬ 960173 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 960173 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp960217 : Nat.Prime 960217 := by norm_num
theorem hc1960217 : (K28Cubic.c1 : ZMod 960217) ≠ 0 := by decide
theorem hpExp960217 : ¬ 960217 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 960217 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp960229 : Nat.Prime 960229 := by norm_num
theorem hc1960229 : (K28Cubic.c1 : ZMod 960229) ≠ 0 := by decide
theorem hpExp960229 : ¬ 960229 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 960229 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp960251 : Nat.Prime 960251 := by norm_num
theorem hc1960251 : (K28Cubic.c1 : ZMod 960251) ≠ 0 := by decide
theorem hpExp960251 : ¬ 960251 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 960251 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp960259 : Nat.Prime 960259 := by norm_num
theorem hc1960259 : (K28Cubic.c1 : ZMod 960259) ≠ 0 := by decide
theorem hpExp960259 : ¬ 960259 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 960259 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp960329 : Nat.Prime 960329 := by norm_num
theorem hc1960329 : (K28Cubic.c1 : ZMod 960329) ≠ 0 := by decide
theorem hpExp960329 : ¬ 960329 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 960329 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp960331 : Nat.Prime 960331 := by norm_num
theorem hc1960331 : (K28Cubic.c1 : ZMod 960331) ≠ 0 := by decide
theorem hpExp960331 : ¬ 960331 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 960331 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp960341 : Nat.Prime 960341 := by norm_num
theorem hc1960341 : (K28Cubic.c1 : ZMod 960341) ≠ 0 := by decide
theorem hpExp960341 : ¬ 960341 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 960341 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp960353 : Nat.Prime 960353 := by norm_num
theorem hc1960353 : (K28Cubic.c1 : ZMod 960353) ≠ 0 := by decide
theorem hpExp960353 : ¬ 960353 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 960353 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp960373 : Nat.Prime 960373 := by norm_num
theorem hc1960373 : (K28Cubic.c1 : ZMod 960373) ≠ 0 := by decide
theorem hpExp960373 : ¬ 960373 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 960373 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp960383 : Nat.Prime 960383 := by norm_num
theorem hc1960383 : (K28Cubic.c1 : ZMod 960383) ≠ 0 := by decide
theorem hpExp960383 : ¬ 960383 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 960383 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp960389 : Nat.Prime 960389 := by norm_num
theorem hc1960389 : (K28Cubic.c1 : ZMod 960389) ≠ 0 := by decide
theorem hpExp960389 : ¬ 960389 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 960389 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp960419 : Nat.Prime 960419 := by norm_num
theorem hc1960419 : (K28Cubic.c1 : ZMod 960419) ≠ 0 := by decide
theorem hpExp960419 : ¬ 960419 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 960419 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp960467 : Nat.Prime 960467 := by norm_num
theorem hc1960467 : (K28Cubic.c1 : ZMod 960467) ≠ 0 := by decide
theorem hpExp960467 : ¬ 960467 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 960467 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp960497 : Nat.Prime 960497 := by norm_num
theorem hc1960497 : (K28Cubic.c1 : ZMod 960497) ≠ 0 := by decide
theorem hpExp960497 : ¬ 960497 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 960497 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp960521 : Nat.Prime 960521 := by norm_num
theorem hc1960521 : (K28Cubic.c1 : ZMod 960521) ≠ 0 := by decide
theorem hpExp960521 : ¬ 960521 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 960521 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp960523 : Nat.Prime 960523 := by norm_num
theorem hc1960523 : (K28Cubic.c1 : ZMod 960523) ≠ 0 := by decide
theorem hpExp960523 : ¬ 960523 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 960523 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp960569 : Nat.Prime 960569 := by norm_num
theorem hc1960569 : (K28Cubic.c1 : ZMod 960569) ≠ 0 := by decide
theorem hpExp960569 : ¬ 960569 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 960569 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp960581 : Nat.Prime 960581 := by norm_num
theorem hc1960581 : (K28Cubic.c1 : ZMod 960581) ≠ 0 := by decide
theorem hpExp960581 : ¬ 960581 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 960581 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp960593 : Nat.Prime 960593 := by norm_num
theorem hc1960593 : (K28Cubic.c1 : ZMod 960593) ≠ 0 := by decide
theorem hpExp960593 : ¬ 960593 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 960593 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp960643 : Nat.Prime 960643 := by norm_num
theorem hc1960643 : (K28Cubic.c1 : ZMod 960643) ≠ 0 := by decide
theorem hpExp960643 : ¬ 960643 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 960643 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp960667 : Nat.Prime 960667 := by norm_num
theorem hc1960667 : (K28Cubic.c1 : ZMod 960667) ≠ 0 := by decide
theorem hpExp960667 : ¬ 960667 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 960667 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp960677 : Nat.Prime 960677 := by norm_num
theorem hc1960677 : (K28Cubic.c1 : ZMod 960677) ≠ 0 := by decide
theorem hpExp960677 : ¬ 960677 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 960677 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp960691 : Nat.Prime 960691 := by norm_num
theorem hc1960691 : (K28Cubic.c1 : ZMod 960691) ≠ 0 := by decide
theorem hpExp960691 : ¬ 960691 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 960691 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp960703 : Nat.Prime 960703 := by norm_num
theorem hc1960703 : (K28Cubic.c1 : ZMod 960703) ≠ 0 := by decide
theorem hpExp960703 : ¬ 960703 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 960703 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp960709 : Nat.Prime 960709 := by norm_num
theorem hc1960709 : (K28Cubic.c1 : ZMod 960709) ≠ 0 := by decide
theorem hpExp960709 : ¬ 960709 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 960709 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp960737 : Nat.Prime 960737 := by norm_num
theorem hc1960737 : (K28Cubic.c1 : ZMod 960737) ≠ 0 := by decide
theorem hpExp960737 : ¬ 960737 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 960737 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp960763 : Nat.Prime 960763 := by norm_num
theorem hc1960763 : (K28Cubic.c1 : ZMod 960763) ≠ 0 := by decide
theorem hpExp960763 : ¬ 960763 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 960763 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp960833 : Nat.Prime 960833 := by norm_num
theorem hc1960833 : (K28Cubic.c1 : ZMod 960833) ≠ 0 := by decide
theorem hpExp960833 : ¬ 960833 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 960833 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp960889 : Nat.Prime 960889 := by norm_num
theorem hc1960889 : (K28Cubic.c1 : ZMod 960889) ≠ 0 := by decide
theorem hpExp960889 : ¬ 960889 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 960889 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp960937 : Nat.Prime 960937 := by norm_num
theorem hc1960937 : (K28Cubic.c1 : ZMod 960937) ≠ 0 := by decide
theorem hpExp960937 : ¬ 960937 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 960937 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp960941 : Nat.Prime 960941 := by norm_num
theorem hc1960941 : (K28Cubic.c1 : ZMod 960941) ≠ 0 := by decide
theorem hpExp960941 : ¬ 960941 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 960941 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp960977 : Nat.Prime 960977 := by norm_num
theorem hc1960977 : (K28Cubic.c1 : ZMod 960977) ≠ 0 := by decide
theorem hpExp960977 : ¬ 960977 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 960977 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp960983 : Nat.Prime 960983 := by norm_num
theorem hc1960983 : (K28Cubic.c1 : ZMod 960983) ≠ 0 := by decide
theorem hpExp960983 : ¬ 960983 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 960983 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp960989 : Nat.Prime 960989 := by norm_num
theorem hc1960989 : (K28Cubic.c1 : ZMod 960989) ≠ 0 := by decide
theorem hpExp960989 : ¬ 960989 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 960989 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp960991 : Nat.Prime 960991 := by norm_num
theorem hc1960991 : (K28Cubic.c1 : ZMod 960991) ≠ 0 := by decide
theorem hpExp960991 : ¬ 960991 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 960991 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp961003 : Nat.Prime 961003 := by norm_num
theorem hc1961003 : (K28Cubic.c1 : ZMod 961003) ≠ 0 := by decide
theorem hpExp961003 : ¬ 961003 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 961003 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp961021 : Nat.Prime 961021 := by norm_num
theorem hc1961021 : (K28Cubic.c1 : ZMod 961021) ≠ 0 := by decide
theorem hpExp961021 : ¬ 961021 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 961021 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp961033 : Nat.Prime 961033 := by norm_num
theorem hc1961033 : (K28Cubic.c1 : ZMod 961033) ≠ 0 := by decide
theorem hpExp961033 : ¬ 961033 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 961033 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp961063 : Nat.Prime 961063 := by norm_num
theorem hc1961063 : (K28Cubic.c1 : ZMod 961063) ≠ 0 := by decide
theorem hpExp961063 : ¬ 961063 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 961063 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp961067 : Nat.Prime 961067 := by norm_num
theorem hc1961067 : (K28Cubic.c1 : ZMod 961067) ≠ 0 := by decide
theorem hpExp961067 : ¬ 961067 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 961067 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp961069 : Nat.Prime 961069 := by norm_num
theorem hc1961069 : (K28Cubic.c1 : ZMod 961069) ≠ 0 := by decide
theorem hpExp961069 : ¬ 961069 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 961069 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp961073 : Nat.Prime 961073 := by norm_num
theorem hc1961073 : (K28Cubic.c1 : ZMod 961073) ≠ 0 := by decide
theorem hpExp961073 : ¬ 961073 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 961073 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp961087 : Nat.Prime 961087 := by norm_num
theorem hc1961087 : (K28Cubic.c1 : ZMod 961087) ≠ 0 := by decide
theorem hpExp961087 : ¬ 961087 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 961087 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp961091 : Nat.Prime 961091 := by norm_num
theorem hc1961091 : (K28Cubic.c1 : ZMod 961091) ≠ 0 := by decide
theorem hpExp961091 : ¬ 961091 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 961091 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp961097 : Nat.Prime 961097 := by norm_num
theorem hc1961097 : (K28Cubic.c1 : ZMod 961097) ≠ 0 := by decide
theorem hpExp961097 : ¬ 961097 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 961097 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp961099 : Nat.Prime 961099 := by norm_num
theorem hc1961099 : (K28Cubic.c1 : ZMod 961099) ≠ 0 := by decide
theorem hpExp961099 : ¬ 961099 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 961099 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp961109 : Nat.Prime 961109 := by norm_num
theorem hc1961109 : (K28Cubic.c1 : ZMod 961109) ≠ 0 := by decide
theorem hpExp961109 : ¬ 961109 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 961109 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp961133 : Nat.Prime 961133 := by norm_num
theorem hc1961133 : (K28Cubic.c1 : ZMod 961133) ≠ 0 := by decide
theorem hpExp961133 : ¬ 961133 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 961133 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp961139 : Nat.Prime 961139 := by norm_num
theorem hc1961139 : (K28Cubic.c1 : ZMod 961139) ≠ 0 := by decide
theorem hpExp961139 : ¬ 961139 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 961139 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp961151 : Nat.Prime 961151 := by norm_num
theorem hc1961151 : (K28Cubic.c1 : ZMod 961151) ≠ 0 := by decide
theorem hpExp961151 : ¬ 961151 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 961151 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp961157 : Nat.Prime 961157 := by norm_num
theorem hc1961157 : (K28Cubic.c1 : ZMod 961157) ≠ 0 := by decide
theorem hpExp961157 : ¬ 961157 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 961157 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp961159 : Nat.Prime 961159 := by norm_num
theorem hc1961159 : (K28Cubic.c1 : ZMod 961159) ≠ 0 := by decide
theorem hpExp961159 : ¬ 961159 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 961159 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp961187 : Nat.Prime 961187 := by norm_num
theorem hc1961187 : (K28Cubic.c1 : ZMod 961187) ≠ 0 := by decide
theorem hpExp961187 : ¬ 961187 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 961187 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp961201 : Nat.Prime 961201 := by norm_num
theorem hc1961201 : (K28Cubic.c1 : ZMod 961201) ≠ 0 := by decide
theorem hpExp961201 : ¬ 961201 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 961201 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp961243 : Nat.Prime 961243 := by norm_num
theorem hc1961243 : (K28Cubic.c1 : ZMod 961243) ≠ 0 := by decide
theorem hpExp961243 : ¬ 961243 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 961243 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp961273 : Nat.Prime 961273 := by norm_num
theorem hc1961273 : (K28Cubic.c1 : ZMod 961273) ≠ 0 := by decide
theorem hpExp961273 : ¬ 961273 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 961273 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp961319 : Nat.Prime 961319 := by norm_num
theorem hc1961319 : (K28Cubic.c1 : ZMod 961319) ≠ 0 := by decide
theorem hpExp961319 : ¬ 961319 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 961319 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp961339 : Nat.Prime 961339 := by norm_num
theorem hc1961339 : (K28Cubic.c1 : ZMod 961339) ≠ 0 := by decide
theorem hpExp961339 : ¬ 961339 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 961339 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp961397 : Nat.Prime 961397 := by norm_num
theorem hc1961397 : (K28Cubic.c1 : ZMod 961397) ≠ 0 := by decide
theorem hpExp961397 : ¬ 961397 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 961397 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp961399 : Nat.Prime 961399 := by norm_num
theorem hc1961399 : (K28Cubic.c1 : ZMod 961399) ≠ 0 := by decide
theorem hpExp961399 : ¬ 961399 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 961399 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp961427 : Nat.Prime 961427 := by norm_num
theorem hc1961427 : (K28Cubic.c1 : ZMod 961427) ≠ 0 := by decide
theorem hpExp961427 : ¬ 961427 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 961427 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp961447 : Nat.Prime 961447 := by norm_num
theorem hc1961447 : (K28Cubic.c1 : ZMod 961447) ≠ 0 := by decide
theorem hpExp961447 : ¬ 961447 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 961447 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp961451 : Nat.Prime 961451 := by norm_num
theorem hc1961451 : (K28Cubic.c1 : ZMod 961451) ≠ 0 := by decide
theorem hpExp961451 : ¬ 961451 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 961451 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp961453 : Nat.Prime 961453 := by norm_num
theorem hc1961453 : (K28Cubic.c1 : ZMod 961453) ≠ 0 := by decide
theorem hpExp961453 : ¬ 961453 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 961453 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp961459 : Nat.Prime 961459 := by norm_num
theorem hc1961459 : (K28Cubic.c1 : ZMod 961459) ≠ 0 := by decide
theorem hpExp961459 : ¬ 961459 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 961459 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp961487 : Nat.Prime 961487 := by norm_num
theorem hc1961487 : (K28Cubic.c1 : ZMod 961487) ≠ 0 := by decide
theorem hpExp961487 : ¬ 961487 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 961487 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp961511 : Nat.Prime 961511 := by norm_num
theorem hc1961511 : (K28Cubic.c1 : ZMod 961511) ≠ 0 := by decide
theorem hpExp961511 : ¬ 961511 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 961511 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp961529 : Nat.Prime 961529 := by norm_num
theorem hc1961529 : (K28Cubic.c1 : ZMod 961529) ≠ 0 := by decide
theorem hpExp961529 : ¬ 961529 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 961529 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp961531 : Nat.Prime 961531 := by norm_num
theorem hc1961531 : (K28Cubic.c1 : ZMod 961531) ≠ 0 := by decide
theorem hpExp961531 : ¬ 961531 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 961531 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp961547 : Nat.Prime 961547 := by norm_num
theorem hc1961547 : (K28Cubic.c1 : ZMod 961547) ≠ 0 := by decide
theorem hpExp961547 : ¬ 961547 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 961547 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp961601 : Nat.Prime 961601 := by norm_num
theorem hc1961601 : (K28Cubic.c1 : ZMod 961601) ≠ 0 := by decide
theorem hpExp961601 : ¬ 961601 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 961601 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp961613 : Nat.Prime 961613 := by norm_num
theorem hc1961613 : (K28Cubic.c1 : ZMod 961613) ≠ 0 := by decide
theorem hpExp961613 : ¬ 961613 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 961613 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp961619 : Nat.Prime 961619 := by norm_num
theorem hc1961619 : (K28Cubic.c1 : ZMod 961619) ≠ 0 := by decide
theorem hpExp961619 : ¬ 961619 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 961619 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp961627 : Nat.Prime 961627 := by norm_num
theorem hc1961627 : (K28Cubic.c1 : ZMod 961627) ≠ 0 := by decide
theorem hpExp961627 : ¬ 961627 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 961627 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp961633 : Nat.Prime 961633 := by norm_num
theorem hc1961633 : (K28Cubic.c1 : ZMod 961633) ≠ 0 := by decide
theorem hpExp961633 : ¬ 961633 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 961633 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp961643 : Nat.Prime 961643 := by norm_num
theorem hc1961643 : (K28Cubic.c1 : ZMod 961643) ≠ 0 := by decide
theorem hpExp961643 : ¬ 961643 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 961643 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp961657 : Nat.Prime 961657 := by norm_num
theorem hc1961657 : (K28Cubic.c1 : ZMod 961657) ≠ 0 := by decide
theorem hpExp961657 : ¬ 961657 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 961657 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp961663 : Nat.Prime 961663 := by norm_num
theorem hc1961663 : (K28Cubic.c1 : ZMod 961663) ≠ 0 := by decide
theorem hpExp961663 : ¬ 961663 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 961663 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp961679 : Nat.Prime 961679 := by norm_num
theorem hc1961679 : (K28Cubic.c1 : ZMod 961679) ≠ 0 := by decide
theorem hpExp961679 : ¬ 961679 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 961679 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp961687 : Nat.Prime 961687 := by norm_num
theorem hc1961687 : (K28Cubic.c1 : ZMod 961687) ≠ 0 := by decide
theorem hpExp961687 : ¬ 961687 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 961687 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp961691 : Nat.Prime 961691 := by norm_num
theorem hc1961691 : (K28Cubic.c1 : ZMod 961691) ≠ 0 := by decide
theorem hpExp961691 : ¬ 961691 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 961691 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp961703 : Nat.Prime 961703 := by norm_num
theorem hc1961703 : (K28Cubic.c1 : ZMod 961703) ≠ 0 := by decide
theorem hpExp961703 : ¬ 961703 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 961703 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp961729 : Nat.Prime 961729 := by norm_num
theorem hc1961729 : (K28Cubic.c1 : ZMod 961729) ≠ 0 := by decide
theorem hpExp961729 : ¬ 961729 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 961729 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp961733 : Nat.Prime 961733 := by norm_num
theorem hc1961733 : (K28Cubic.c1 : ZMod 961733) ≠ 0 := by decide
theorem hpExp961733 : ¬ 961733 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 961733 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp961747 : Nat.Prime 961747 := by norm_num
theorem hc1961747 : (K28Cubic.c1 : ZMod 961747) ≠ 0 := by decide
theorem hpExp961747 : ¬ 961747 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 961747 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp961757 : Nat.Prime 961757 := by norm_num
theorem hc1961757 : (K28Cubic.c1 : ZMod 961757) ≠ 0 := by decide
theorem hpExp961757 : ¬ 961757 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 961757 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp961769 : Nat.Prime 961769 := by norm_num
theorem hc1961769 : (K28Cubic.c1 : ZMod 961769) ≠ 0 := by decide
theorem hpExp961769 : ¬ 961769 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 961769 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp961777 : Nat.Prime 961777 := by norm_num
theorem hc1961777 : (K28Cubic.c1 : ZMod 961777) ≠ 0 := by decide
theorem hpExp961777 : ¬ 961777 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 961777 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp961783 : Nat.Prime 961783 := by norm_num
theorem hc1961783 : (K28Cubic.c1 : ZMod 961783) ≠ 0 := by decide
theorem hpExp961783 : ¬ 961783 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 961783 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp961789 : Nat.Prime 961789 := by norm_num
theorem hc1961789 : (K28Cubic.c1 : ZMod 961789) ≠ 0 := by decide
theorem hpExp961789 : ¬ 961789 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 961789 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp961811 : Nat.Prime 961811 := by norm_num
theorem hc1961811 : (K28Cubic.c1 : ZMod 961811) ≠ 0 := by decide
theorem hpExp961811 : ¬ 961811 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 961811 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp961813 : Nat.Prime 961813 := by norm_num
theorem hc1961813 : (K28Cubic.c1 : ZMod 961813) ≠ 0 := by decide
theorem hpExp961813 : ¬ 961813 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 961813 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp961841 : Nat.Prime 961841 := by norm_num
theorem hc1961841 : (K28Cubic.c1 : ZMod 961841) ≠ 0 := by decide
theorem hpExp961841 : ¬ 961841 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 961841 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp961847 : Nat.Prime 961847 := by norm_num
theorem hc1961847 : (K28Cubic.c1 : ZMod 961847) ≠ 0 := by decide
theorem hpExp961847 : ¬ 961847 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 961847 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp961861 : Nat.Prime 961861 := by norm_num
theorem hc1961861 : (K28Cubic.c1 : ZMod 961861) ≠ 0 := by decide
theorem hpExp961861 : ¬ 961861 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 961861 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp961937 : Nat.Prime 961937 := by norm_num
theorem hc1961937 : (K28Cubic.c1 : ZMod 961937) ≠ 0 := by decide
theorem hpExp961937 : ¬ 961937 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 961937 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp961943 : Nat.Prime 961943 := by norm_num
theorem hc1961943 : (K28Cubic.c1 : ZMod 961943) ≠ 0 := by decide
theorem hpExp961943 : ¬ 961943 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 961943 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp961957 : Nat.Prime 961957 := by norm_num
theorem hc1961957 : (K28Cubic.c1 : ZMod 961957) ≠ 0 := by decide
theorem hpExp961957 : ¬ 961957 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 961957 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp961973 : Nat.Prime 961973 := by norm_num
theorem hc1961973 : (K28Cubic.c1 : ZMod 961973) ≠ 0 := by decide
theorem hpExp961973 : ¬ 961973 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 961973 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp961981 : Nat.Prime 961981 := by norm_num
theorem hc1961981 : (K28Cubic.c1 : ZMod 961981) ≠ 0 := by decide
theorem hpExp961981 : ¬ 961981 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 961981 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp961993 : Nat.Prime 961993 := by norm_num
theorem hc1961993 : (K28Cubic.c1 : ZMod 961993) ≠ 0 := by decide
theorem hpExp961993 : ¬ 961993 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 961993 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp962009 : Nat.Prime 962009 := by norm_num
theorem hc1962009 : (K28Cubic.c1 : ZMod 962009) ≠ 0 := by decide
theorem hpExp962009 : ¬ 962009 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 962009 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp962011 : Nat.Prime 962011 := by norm_num
theorem hc1962011 : (K28Cubic.c1 : ZMod 962011) ≠ 0 := by decide
theorem hpExp962011 : ¬ 962011 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 962011 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp962033 : Nat.Prime 962033 := by norm_num
theorem hc1962033 : (K28Cubic.c1 : ZMod 962033) ≠ 0 := by decide
theorem hpExp962033 : ¬ 962033 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 962033 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp962041 : Nat.Prime 962041 := by norm_num
theorem hc1962041 : (K28Cubic.c1 : ZMod 962041) ≠ 0 := by decide
theorem hpExp962041 : ¬ 962041 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 962041 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp962051 : Nat.Prime 962051 := by norm_num
theorem hc1962051 : (K28Cubic.c1 : ZMod 962051) ≠ 0 := by decide
theorem hpExp962051 : ¬ 962051 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 962051 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp962077 : Nat.Prime 962077 := by norm_num
theorem hc1962077 : (K28Cubic.c1 : ZMod 962077) ≠ 0 := by decide
theorem hpExp962077 : ¬ 962077 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 962077 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp962119 : Nat.Prime 962119 := by norm_num
theorem hc1962119 : (K28Cubic.c1 : ZMod 962119) ≠ 0 := by decide
theorem hpExp962119 : ¬ 962119 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 962119 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp962177 : Nat.Prime 962177 := by norm_num
theorem hc1962177 : (K28Cubic.c1 : ZMod 962177) ≠ 0 := by decide
theorem hpExp962177 : ¬ 962177 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 962177 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp962197 : Nat.Prime 962197 := by norm_num
theorem hc1962197 : (K28Cubic.c1 : ZMod 962197) ≠ 0 := by decide
theorem hpExp962197 : ¬ 962197 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 962197 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp962233 : Nat.Prime 962233 := by norm_num
theorem hc1962233 : (K28Cubic.c1 : ZMod 962233) ≠ 0 := by decide
theorem hpExp962233 : ¬ 962233 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 962233 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp962237 : Nat.Prime 962237 := by norm_num
theorem hc1962237 : (K28Cubic.c1 : ZMod 962237) ≠ 0 := by decide
theorem hpExp962237 : ¬ 962237 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 962237 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp962243 : Nat.Prime 962243 := by norm_num
theorem hc1962243 : (K28Cubic.c1 : ZMod 962243) ≠ 0 := by decide
theorem hpExp962243 : ¬ 962243 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 962243 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp962303 : Nat.Prime 962303 := by norm_num
theorem hc1962303 : (K28Cubic.c1 : ZMod 962303) ≠ 0 := by decide
theorem hpExp962303 : ¬ 962303 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 962303 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp962309 : Nat.Prime 962309 := by norm_num
theorem hc1962309 : (K28Cubic.c1 : ZMod 962309) ≠ 0 := by decide
theorem hpExp962309 : ¬ 962309 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 962309 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp962413 : Nat.Prime 962413 := by norm_num
theorem hc1962413 : (K28Cubic.c1 : ZMod 962413) ≠ 0 := by decide
theorem hpExp962413 : ¬ 962413 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 962413 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp962431 : Nat.Prime 962431 := by norm_num
theorem hc1962431 : (K28Cubic.c1 : ZMod 962431) ≠ 0 := by decide
theorem hpExp962431 : ¬ 962431 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 962431 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp962441 : Nat.Prime 962441 := by norm_num
theorem hc1962441 : (K28Cubic.c1 : ZMod 962441) ≠ 0 := by decide
theorem hpExp962441 : ¬ 962441 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 962441 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp962447 : Nat.Prime 962447 := by norm_num
theorem hc1962447 : (K28Cubic.c1 : ZMod 962447) ≠ 0 := by decide
theorem hpExp962447 : ¬ 962447 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 962447 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp962471 : Nat.Prime 962471 := by norm_num
theorem hc1962471 : (K28Cubic.c1 : ZMod 962471) ≠ 0 := by decide
theorem hpExp962471 : ¬ 962471 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 962471 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp962497 : Nat.Prime 962497 := by norm_num
theorem hc1962497 : (K28Cubic.c1 : ZMod 962497) ≠ 0 := by decide
theorem hpExp962497 : ¬ 962497 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 962497 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp962537 : Nat.Prime 962537 := by norm_num
theorem hc1962537 : (K28Cubic.c1 : ZMod 962537) ≠ 0 := by decide
theorem hpExp962537 : ¬ 962537 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 962537 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp962543 : Nat.Prime 962543 := by norm_num
theorem hc1962543 : (K28Cubic.c1 : ZMod 962543) ≠ 0 := by decide
theorem hpExp962543 : ¬ 962543 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 962543 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp962561 : Nat.Prime 962561 := by norm_num
theorem hc1962561 : (K28Cubic.c1 : ZMod 962561) ≠ 0 := by decide
theorem hpExp962561 : ¬ 962561 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 962561 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp962569 : Nat.Prime 962569 := by norm_num
theorem hc1962569 : (K28Cubic.c1 : ZMod 962569) ≠ 0 := by decide
theorem hpExp962569 : ¬ 962569 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 962569 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp962587 : Nat.Prime 962587 := by norm_num
theorem hc1962587 : (K28Cubic.c1 : ZMod 962587) ≠ 0 := by decide
theorem hpExp962587 : ¬ 962587 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 962587 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp962603 : Nat.Prime 962603 := by norm_num
theorem hc1962603 : (K28Cubic.c1 : ZMod 962603) ≠ 0 := by decide
theorem hpExp962603 : ¬ 962603 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 962603 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp962617 : Nat.Prime 962617 := by norm_num
theorem hc1962617 : (K28Cubic.c1 : ZMod 962617) ≠ 0 := by decide
theorem hpExp962617 : ¬ 962617 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 962617 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp962623 : Nat.Prime 962623 := by norm_num
theorem hc1962623 : (K28Cubic.c1 : ZMod 962623) ≠ 0 := by decide
theorem hpExp962623 : ¬ 962623 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 962623 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp962627 : Nat.Prime 962627 := by norm_num
theorem hc1962627 : (K28Cubic.c1 : ZMod 962627) ≠ 0 := by decide
theorem hpExp962627 : ¬ 962627 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 962627 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp962653 : Nat.Prime 962653 := by norm_num
theorem hc1962653 : (K28Cubic.c1 : ZMod 962653) ≠ 0 := by decide
theorem hpExp962653 : ¬ 962653 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 962653 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp962677 : Nat.Prime 962677 := by norm_num
theorem hc1962677 : (K28Cubic.c1 : ZMod 962677) ≠ 0 := by decide
theorem hpExp962677 : ¬ 962677 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 962677 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp962681 : Nat.Prime 962681 := by norm_num
theorem hc1962681 : (K28Cubic.c1 : ZMod 962681) ≠ 0 := by decide
theorem hpExp962681 : ¬ 962681 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 962681 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp962683 : Nat.Prime 962683 := by norm_num
theorem hc1962683 : (K28Cubic.c1 : ZMod 962683) ≠ 0 := by decide
theorem hpExp962683 : ¬ 962683 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 962683 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp962737 : Nat.Prime 962737 := by norm_num
theorem hc1962737 : (K28Cubic.c1 : ZMod 962737) ≠ 0 := by decide
theorem hpExp962737 : ¬ 962737 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 962737 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp962743 : Nat.Prime 962743 := by norm_num
theorem hc1962743 : (K28Cubic.c1 : ZMod 962743) ≠ 0 := by decide
theorem hpExp962743 : ¬ 962743 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 962743 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp962747 : Nat.Prime 962747 := by norm_num
theorem hc1962747 : (K28Cubic.c1 : ZMod 962747) ≠ 0 := by decide
theorem hpExp962747 : ¬ 962747 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 962747 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp962783 : Nat.Prime 962783 := by norm_num
theorem hc1962783 : (K28Cubic.c1 : ZMod 962783) ≠ 0 := by decide
theorem hpExp962783 : ¬ 962783 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 962783 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp962789 : Nat.Prime 962789 := by norm_num
theorem hc1962789 : (K28Cubic.c1 : ZMod 962789) ≠ 0 := by decide
theorem hpExp962789 : ¬ 962789 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 962789 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp962791 : Nat.Prime 962791 := by norm_num
theorem hc1962791 : (K28Cubic.c1 : ZMod 962791) ≠ 0 := by decide
theorem hpExp962791 : ¬ 962791 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 962791 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp962839 : Nat.Prime 962839 := by norm_num
theorem hc1962839 : (K28Cubic.c1 : ZMod 962839) ≠ 0 := by decide
theorem hpExp962839 : ¬ 962839 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 962839 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp962861 : Nat.Prime 962861 := by norm_num
theorem hc1962861 : (K28Cubic.c1 : ZMod 962861) ≠ 0 := by decide
theorem hpExp962861 : ¬ 962861 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 962861 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp962867 : Nat.Prime 962867 := by norm_num
theorem hc1962867 : (K28Cubic.c1 : ZMod 962867) ≠ 0 := by decide
theorem hpExp962867 : ¬ 962867 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 962867 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp962909 : Nat.Prime 962909 := by norm_num
theorem hc1962909 : (K28Cubic.c1 : ZMod 962909) ≠ 0 := by decide
theorem hpExp962909 : ¬ 962909 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 962909 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp962911 : Nat.Prime 962911 := by norm_num
theorem hc1962911 : (K28Cubic.c1 : ZMod 962911) ≠ 0 := by decide
theorem hpExp962911 : ¬ 962911 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 962911 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp962959 : Nat.Prime 962959 := by norm_num
theorem hc1962959 : (K28Cubic.c1 : ZMod 962959) ≠ 0 := by decide
theorem hpExp962959 : ¬ 962959 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 962959 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp962971 : Nat.Prime 962971 := by norm_num
theorem hc1962971 : (K28Cubic.c1 : ZMod 962971) ≠ 0 := by decide
theorem hpExp962971 : ¬ 962971 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 962971 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp962993 : Nat.Prime 962993 := by norm_num
theorem hc1962993 : (K28Cubic.c1 : ZMod 962993) ≠ 0 := by decide
theorem hpExp962993 : ¬ 962993 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 962993 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp963019 : Nat.Prime 963019 := by norm_num
theorem hc1963019 : (K28Cubic.c1 : ZMod 963019) ≠ 0 := by decide
theorem hpExp963019 : ¬ 963019 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 963019 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp963031 : Nat.Prime 963031 := by norm_num
theorem hc1963031 : (K28Cubic.c1 : ZMod 963031) ≠ 0 := by decide
theorem hpExp963031 : ¬ 963031 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 963031 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp963043 : Nat.Prime 963043 := by norm_num
theorem hc1963043 : (K28Cubic.c1 : ZMod 963043) ≠ 0 := by decide
theorem hpExp963043 : ¬ 963043 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 963043 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp963097 : Nat.Prime 963097 := by norm_num
theorem hc1963097 : (K28Cubic.c1 : ZMod 963097) ≠ 0 := by decide
theorem hpExp963097 : ¬ 963097 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 963097 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp963103 : Nat.Prime 963103 := by norm_num
theorem hc1963103 : (K28Cubic.c1 : ZMod 963103) ≠ 0 := by decide
theorem hpExp963103 : ¬ 963103 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 963103 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp963143 : Nat.Prime 963143 := by norm_num
theorem hc1963143 : (K28Cubic.c1 : ZMod 963143) ≠ 0 := by decide
theorem hpExp963143 : ¬ 963143 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 963143 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp963173 : Nat.Prime 963173 := by norm_num
theorem hc1963173 : (K28Cubic.c1 : ZMod 963173) ≠ 0 := by decide
theorem hpExp963173 : ¬ 963173 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 963173 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp963181 : Nat.Prime 963181 := by norm_num
theorem hc1963181 : (K28Cubic.c1 : ZMod 963181) ≠ 0 := by decide
theorem hpExp963181 : ¬ 963181 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 963181 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp963187 : Nat.Prime 963187 := by norm_num
theorem hc1963187 : (K28Cubic.c1 : ZMod 963187) ≠ 0 := by decide
theorem hpExp963187 : ¬ 963187 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 963187 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp963191 : Nat.Prime 963191 := by norm_num
theorem hc1963191 : (K28Cubic.c1 : ZMod 963191) ≠ 0 := by decide
theorem hpExp963191 : ¬ 963191 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 963191 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp963223 : Nat.Prime 963223 := by norm_num
theorem hc1963223 : (K28Cubic.c1 : ZMod 963223) ≠ 0 := by decide
theorem hpExp963223 : ¬ 963223 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 963223 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp963227 : Nat.Prime 963227 := by norm_num
theorem hc1963227 : (K28Cubic.c1 : ZMod 963227) ≠ 0 := by decide
theorem hpExp963227 : ¬ 963227 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 963227 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp963239 : Nat.Prime 963239 := by norm_num
theorem hc1963239 : (K28Cubic.c1 : ZMod 963239) ≠ 0 := by decide
theorem hpExp963239 : ¬ 963239 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 963239 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp963241 : Nat.Prime 963241 := by norm_num
theorem hc1963241 : (K28Cubic.c1 : ZMod 963241) ≠ 0 := by decide
theorem hpExp963241 : ¬ 963241 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 963241 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp963253 : Nat.Prime 963253 := by norm_num
theorem hc1963253 : (K28Cubic.c1 : ZMod 963253) ≠ 0 := by decide
theorem hpExp963253 : ¬ 963253 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 963253 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp963299 : Nat.Prime 963299 := by norm_num
theorem hc1963299 : (K28Cubic.c1 : ZMod 963299) ≠ 0 := by decide
theorem hpExp963299 : ¬ 963299 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 963299 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp963301 : Nat.Prime 963301 := by norm_num
theorem hc1963301 : (K28Cubic.c1 : ZMod 963301) ≠ 0 := by decide
theorem hpExp963301 : ¬ 963301 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 963301 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp963323 : Nat.Prime 963323 := by norm_num
theorem hc1963323 : (K28Cubic.c1 : ZMod 963323) ≠ 0 := by decide
theorem hpExp963323 : ¬ 963323 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 963323 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp963331 : Nat.Prime 963331 := by norm_num
theorem hc1963331 : (K28Cubic.c1 : ZMod 963331) ≠ 0 := by decide
theorem hpExp963331 : ¬ 963331 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 963331 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block75520

/-- Raw-root certificates 75520 through 75775; original columns are stored explicitly. -/
def cert75520 : Fin 256 → RootCert := ![
  { original := ⟨75537, by norm_num⟩, p := 960077, hp := Block75520.hp960077, r := 771815, t := 690312, hrt := by decide, hc1 := Block75520.hc1960077, hpExp := Block75520.hpExp960077, ht := by decide },
  { original := ⟨75538, by norm_num⟩, p := 960119, hp := Block75520.hp960119, r := 6369, t := 66791, hrt := by decide, hc1 := Block75520.hc1960119, hpExp := Block75520.hpExp960119, ht := by decide },
  { original := ⟨75539, by norm_num⟩, p := 960121, hp := Block75520.hp960121, r := 435190, t := 286520, hrt := by decide, hc1 := Block75520.hc1960121, hpExp := Block75520.hpExp960121, ht := by decide },
  { original := ⟨75540, by norm_num⟩, p := 960131, hp := Block75520.hp960131, r := 776535, t := 784427, hrt := by decide, hc1 := Block75520.hc1960131, hpExp := Block75520.hpExp960131, ht := by decide },
  { original := ⟨75541, by norm_num⟩, p := 960139, hp := Block75520.hp960139, r := 227912, t := 587980, hrt := by decide, hc1 := Block75520.hc1960139, hpExp := Block75520.hpExp960139, ht := by decide },
  { original := ⟨75542, by norm_num⟩, p := 960151, hp := Block75520.hp960151, r := 585776, t := 140369, hrt := by decide, hc1 := Block75520.hc1960151, hpExp := Block75520.hpExp960151, ht := by decide },
  { original := ⟨75543, by norm_num⟩, p := 960173, hp := Block75520.hp960173, r := 596239, t := 831608, hrt := by decide, hc1 := Block75520.hc1960173, hpExp := Block75520.hpExp960173, ht := by decide },
  { original := ⟨75544, by norm_num⟩, p := 960173, hp := Block75520.hp960173, r := 721839, t := 523199, hrt := by decide, hc1 := Block75520.hc1960173, hpExp := Block75520.hpExp960173, ht := by decide },
  { original := ⟨75545, by norm_num⟩, p := 960173, hp := Block75520.hp960173, r := 905473, t := 565539, hrt := by decide, hc1 := Block75520.hc1960173, hpExp := Block75520.hpExp960173, ht := by decide },
  { original := ⟨75546, by norm_num⟩, p := 960217, hp := Block75520.hp960217, r := 257456, t := 715795, hrt := by decide, hc1 := Block75520.hc1960217, hpExp := Block75520.hpExp960217, ht := by decide },
  { original := ⟨75547, by norm_num⟩, p := 960217, hp := Block75520.hp960217, r := 261094, t := 808731, hrt := by decide, hc1 := Block75520.hc1960217, hpExp := Block75520.hpExp960217, ht := by decide },
  { original := ⟨75548, by norm_num⟩, p := 960217, hp := Block75520.hp960217, r := 828590, t := 395908, hrt := by decide, hc1 := Block75520.hc1960217, hpExp := Block75520.hpExp960217, ht := by decide },
  { original := ⟨75549, by norm_num⟩, p := 960229, hp := Block75520.hp960229, r := 504649, t := 920095, hrt := by decide, hc1 := Block75520.hc1960229, hpExp := Block75520.hpExp960229, ht := by decide },
  { original := ⟨75550, by norm_num⟩, p := 960229, hp := Block75520.hp960229, r := 538728, t := 12550, hrt := by decide, hc1 := Block75520.hc1960229, hpExp := Block75520.hpExp960229, ht := by decide },
  { original := ⟨75551, by norm_num⟩, p := 960229, hp := Block75520.hp960229, r := 641370, t := 27584, hrt := by decide, hc1 := Block75520.hc1960229, hpExp := Block75520.hpExp960229, ht := by decide },
  { original := ⟨75552, by norm_num⟩, p := 960251, hp := Block75520.hp960251, r := 374192, t := 161757, hrt := by decide, hc1 := Block75520.hc1960251, hpExp := Block75520.hpExp960251, ht := by decide },
  { original := ⟨75553, by norm_num⟩, p := 960259, hp := Block75520.hp960259, r := 410712, t := 641857, hrt := by decide, hc1 := Block75520.hc1960259, hpExp := Block75520.hpExp960259, ht := by decide },
  { original := ⟨75554, by norm_num⟩, p := 960259, hp := Block75520.hp960259, r := 476526, t := 167509, hrt := by decide, hc1 := Block75520.hc1960259, hpExp := Block75520.hpExp960259, ht := by decide },
  { original := ⟨75555, by norm_num⟩, p := 960259, hp := Block75520.hp960259, r := 691561, t := 150893, hrt := by decide, hc1 := Block75520.hc1960259, hpExp := Block75520.hpExp960259, ht := by decide },
  { original := ⟨75556, by norm_num⟩, p := 960329, hp := Block75520.hp960329, r := 843483, t := 814629, hrt := by decide, hc1 := Block75520.hc1960329, hpExp := Block75520.hpExp960329, ht := by decide },
  { original := ⟨75557, by norm_num⟩, p := 960331, hp := Block75520.hp960331, r := 14684, t := 434475, hrt := by decide, hc1 := Block75520.hc1960331, hpExp := Block75520.hpExp960331, ht := by decide },
  { original := ⟨75558, by norm_num⟩, p := 960341, hp := Block75520.hp960341, r := 785440, t := 792581, hrt := by decide, hc1 := Block75520.hc1960341, hpExp := Block75520.hpExp960341, ht := by decide },
  { original := ⟨75559, by norm_num⟩, p := 960353, hp := Block75520.hp960353, r := 189072, t := 885364, hrt := by decide, hc1 := Block75520.hc1960353, hpExp := Block75520.hpExp960353, ht := by decide },
  { original := ⟨75560, by norm_num⟩, p := 960353, hp := Block75520.hp960353, r := 286876, t := 811487, hrt := by decide, hc1 := Block75520.hc1960353, hpExp := Block75520.hpExp960353, ht := by decide },
  { original := ⟨75561, by norm_num⟩, p := 960353, hp := Block75520.hp960353, r := 744771, t := 223855, hrt := by decide, hc1 := Block75520.hc1960353, hpExp := Block75520.hpExp960353, ht := by decide },
  { original := ⟨75562, by norm_num⟩, p := 960373, hp := Block75520.hp960373, r := 189747, t := 899160, hrt := by decide, hc1 := Block75520.hc1960373, hpExp := Block75520.hpExp960373, ht := by decide },
  { original := ⟨75563, by norm_num⟩, p := 960383, hp := Block75520.hp960383, r := 690392, t := 136054, hrt := by decide, hc1 := Block75520.hc1960383, hpExp := Block75520.hpExp960383, ht := by decide },
  { original := ⟨75564, by norm_num⟩, p := 960389, hp := Block75520.hp960389, r := 479956, t := 404530, hrt := by decide, hc1 := Block75520.hc1960389, hpExp := Block75520.hpExp960389, ht := by decide },
  { original := ⟨75565, by norm_num⟩, p := 960419, hp := Block75520.hp960419, r := 358822, t := 733171, hrt := by decide, hc1 := Block75520.hc1960419, hpExp := Block75520.hpExp960419, ht := by decide },
  { original := ⟨75566, by norm_num⟩, p := 960467, hp := Block75520.hp960467, r := 271861, t := 579278, hrt := by decide, hc1 := Block75520.hc1960467, hpExp := Block75520.hpExp960467, ht := by decide },
  { original := ⟨75567, by norm_num⟩, p := 960467, hp := Block75520.hp960467, r := 888222, t := 248473, hrt := by decide, hc1 := Block75520.hc1960467, hpExp := Block75520.hpExp960467, ht := by decide },
  { original := ⟨75568, by norm_num⟩, p := 960467, hp := Block75520.hp960467, r := 953081, t := 132716, hrt := by decide, hc1 := Block75520.hc1960467, hpExp := Block75520.hpExp960467, ht := by decide },
  { original := ⟨75569, by norm_num⟩, p := 960497, hp := Block75520.hp960497, r := 81688, t := 611477, hrt := by decide, hc1 := Block75520.hc1960497, hpExp := Block75520.hpExp960497, ht := by decide },
  { original := ⟨75570, by norm_num⟩, p := 960521, hp := Block75520.hp960521, r := 866799, t := 216370, hrt := by decide, hc1 := Block75520.hc1960521, hpExp := Block75520.hpExp960521, ht := by decide },
  { original := ⟨75571, by norm_num⟩, p := 960523, hp := Block75520.hp960523, r := 543449, t := 370711, hrt := by decide, hc1 := Block75520.hc1960523, hpExp := Block75520.hpExp960523, ht := by decide },
  { original := ⟨75572, by norm_num⟩, p := 960569, hp := Block75520.hp960569, r := 897450, t := 654923, hrt := by decide, hc1 := Block75520.hc1960569, hpExp := Block75520.hpExp960569, ht := by decide },
  { original := ⟨75573, by norm_num⟩, p := 960581, hp := Block75520.hp960581, r := 213559, t := 67145, hrt := by decide, hc1 := Block75520.hc1960581, hpExp := Block75520.hpExp960581, ht := by decide },
  { original := ⟨75574, by norm_num⟩, p := 960593, hp := Block75520.hp960593, r := 776305, t := 342273, hrt := by decide, hc1 := Block75520.hc1960593, hpExp := Block75520.hpExp960593, ht := by decide },
  { original := ⟨75575, by norm_num⟩, p := 960643, hp := Block75520.hp960643, r := 580014, t := 60141, hrt := by decide, hc1 := Block75520.hc1960643, hpExp := Block75520.hpExp960643, ht := by decide },
  { original := ⟨75576, by norm_num⟩, p := 960667, hp := Block75520.hp960667, r := 577934, t := 689054, hrt := by decide, hc1 := Block75520.hc1960667, hpExp := Block75520.hpExp960667, ht := by decide },
  { original := ⟨75577, by norm_num⟩, p := 960667, hp := Block75520.hp960667, r := 716202, t := 457195, hrt := by decide, hc1 := Block75520.hc1960667, hpExp := Block75520.hpExp960667, ht := by decide },
  { original := ⟨75578, by norm_num⟩, p := 960667, hp := Block75520.hp960667, r := 948934, t := 775085, hrt := by decide, hc1 := Block75520.hc1960667, hpExp := Block75520.hpExp960667, ht := by decide },
  { original := ⟨75579, by norm_num⟩, p := 960677, hp := Block75520.hp960677, r := 145554, t := 497723, hrt := by decide, hc1 := Block75520.hc1960677, hpExp := Block75520.hpExp960677, ht := by decide },
  { original := ⟨75580, by norm_num⟩, p := 960677, hp := Block75520.hp960677, r := 661116, t := 541209, hrt := by decide, hc1 := Block75520.hc1960677, hpExp := Block75520.hpExp960677, ht := by decide },
  { original := ⟨75581, by norm_num⟩, p := 960677, hp := Block75520.hp960677, r := 795680, t := 882422, hrt := by decide, hc1 := Block75520.hc1960677, hpExp := Block75520.hpExp960677, ht := by decide },
  { original := ⟨75582, by norm_num⟩, p := 960691, hp := Block75520.hp960691, r := 468097, t := 477021, hrt := by decide, hc1 := Block75520.hc1960691, hpExp := Block75520.hpExp960691, ht := by decide },
  { original := ⟨75583, by norm_num⟩, p := 960703, hp := Block75520.hp960703, r := 610201, t := 525830, hrt := by decide, hc1 := Block75520.hc1960703, hpExp := Block75520.hpExp960703, ht := by decide },
  { original := ⟨75584, by norm_num⟩, p := 960709, hp := Block75520.hp960709, r := 714722, t := 302524, hrt := by decide, hc1 := Block75520.hc1960709, hpExp := Block75520.hpExp960709, ht := by decide },
  { original := ⟨75585, by norm_num⟩, p := 960737, hp := Block75520.hp960737, r := 635240, t := 240807, hrt := by decide, hc1 := Block75520.hc1960737, hpExp := Block75520.hpExp960737, ht := by decide },
  { original := ⟨75586, by norm_num⟩, p := 960737, hp := Block75520.hp960737, r := 662948, t := 90942, hrt := by decide, hc1 := Block75520.hc1960737, hpExp := Block75520.hpExp960737, ht := by decide },
  { original := ⟨75587, by norm_num⟩, p := 960737, hp := Block75520.hp960737, r := 677959, t := 628988, hrt := by decide, hc1 := Block75520.hc1960737, hpExp := Block75520.hpExp960737, ht := by decide },
  { original := ⟨75588, by norm_num⟩, p := 960763, hp := Block75520.hp960763, r := 218954, t := 272106, hrt := by decide, hc1 := Block75520.hc1960763, hpExp := Block75520.hpExp960763, ht := by decide },
  { original := ⟨75589, by norm_num⟩, p := 960833, hp := Block75520.hp960833, r := 559117, t := 927894, hrt := by decide, hc1 := Block75520.hc1960833, hpExp := Block75520.hpExp960833, ht := by decide },
  { original := ⟨75590, by norm_num⟩, p := 960889, hp := Block75520.hp960889, r := 736103, t := 184915, hrt := by decide, hc1 := Block75520.hc1960889, hpExp := Block75520.hpExp960889, ht := by decide },
  { original := ⟨75591, by norm_num⟩, p := 960937, hp := Block75520.hp960937, r := 220189, t := 313669, hrt := by decide, hc1 := Block75520.hc1960937, hpExp := Block75520.hpExp960937, ht := by decide },
  { original := ⟨75592, by norm_num⟩, p := 960937, hp := Block75520.hp960937, r := 279927, t := 905944, hrt := by decide, hc1 := Block75520.hc1960937, hpExp := Block75520.hpExp960937, ht := by decide },
  { original := ⟨75593, by norm_num⟩, p := 960937, hp := Block75520.hp960937, r := 490975, t := 702261, hrt := by decide, hc1 := Block75520.hc1960937, hpExp := Block75520.hpExp960937, ht := by decide },
  { original := ⟨75594, by norm_num⟩, p := 960941, hp := Block75520.hp960941, r := 79167, t := 709716, hrt := by decide, hc1 := Block75520.hc1960941, hpExp := Block75520.hpExp960941, ht := by decide },
  { original := ⟨75595, by norm_num⟩, p := 960977, hp := Block75520.hp960977, r := 202236, t := 840812, hrt := by decide, hc1 := Block75520.hc1960977, hpExp := Block75520.hpExp960977, ht := by decide },
  { original := ⟨75596, by norm_num⟩, p := 960983, hp := Block75520.hp960983, r := 833349, t := 935321, hrt := by decide, hc1 := Block75520.hc1960983, hpExp := Block75520.hpExp960983, ht := by decide },
  { original := ⟨75597, by norm_num⟩, p := 960989, hp := Block75520.hp960989, r := 523357, t := 473630, hrt := by decide, hc1 := Block75520.hc1960989, hpExp := Block75520.hpExp960989, ht := by decide },
  { original := ⟨75598, by norm_num⟩, p := 960991, hp := Block75520.hp960991, r := 338824, t := 466294, hrt := by decide, hc1 := Block75520.hc1960991, hpExp := Block75520.hpExp960991, ht := by decide },
  { original := ⟨75599, by norm_num⟩, p := 960991, hp := Block75520.hp960991, r := 432943, t := 169393, hrt := by decide, hc1 := Block75520.hc1960991, hpExp := Block75520.hpExp960991, ht := by decide },
  { original := ⟨75600, by norm_num⟩, p := 960991, hp := Block75520.hp960991, r := 685011, t := 325304, hrt := by decide, hc1 := Block75520.hc1960991, hpExp := Block75520.hpExp960991, ht := by decide },
  { original := ⟨75601, by norm_num⟩, p := 961003, hp := Block75520.hp961003, r := 253, t := 627032, hrt := by decide, hc1 := Block75520.hc1961003, hpExp := Block75520.hpExp961003, ht := by decide },
  { original := ⟨75602, by norm_num⟩, p := 961021, hp := Block75520.hp961021, r := 187540, t := 215461, hrt := by decide, hc1 := Block75520.hc1961021, hpExp := Block75520.hpExp961021, ht := by decide },
  { original := ⟨75603, by norm_num⟩, p := 961021, hp := Block75520.hp961021, r := 763573, t := 476598, hrt := by decide, hc1 := Block75520.hc1961021, hpExp := Block75520.hpExp961021, ht := by decide },
  { original := ⟨75604, by norm_num⟩, p := 961021, hp := Block75520.hp961021, r := 817114, t := 268962, hrt := by decide, hc1 := Block75520.hc1961021, hpExp := Block75520.hpExp961021, ht := by decide },
  { original := ⟨75605, by norm_num⟩, p := 961033, hp := Block75520.hp961033, r := 376054, t := 129126, hrt := by decide, hc1 := Block75520.hc1961033, hpExp := Block75520.hpExp961033, ht := by decide },
  { original := ⟨75606, by norm_num⟩, p := 961063, hp := Block75520.hp961063, r := 581504, t := 607557, hrt := by decide, hc1 := Block75520.hc1961063, hpExp := Block75520.hpExp961063, ht := by decide },
  { original := ⟨75607, by norm_num⟩, p := 961067, hp := Block75520.hp961067, r := 551665, t := 43364, hrt := by decide, hc1 := Block75520.hc1961067, hpExp := Block75520.hpExp961067, ht := by decide },
  { original := ⟨75608, by norm_num⟩, p := 961069, hp := Block75520.hp961069, r := 96696, t := 568788, hrt := by decide, hc1 := Block75520.hc1961069, hpExp := Block75520.hpExp961069, ht := by decide },
  { original := ⟨75609, by norm_num⟩, p := 961073, hp := Block75520.hp961073, r := 328185, t := 846312, hrt := by decide, hc1 := Block75520.hc1961073, hpExp := Block75520.hpExp961073, ht := by decide },
  { original := ⟨75610, by norm_num⟩, p := 961087, hp := Block75520.hp961087, r := 928427, t := 387297, hrt := by decide, hc1 := Block75520.hc1961087, hpExp := Block75520.hpExp961087, ht := by decide },
  { original := ⟨75611, by norm_num⟩, p := 961091, hp := Block75520.hp961091, r := 911575, t := 715305, hrt := by decide, hc1 := Block75520.hc1961091, hpExp := Block75520.hpExp961091, ht := by decide },
  { original := ⟨75612, by norm_num⟩, p := 961097, hp := Block75520.hp961097, r := 132661, t := 819858, hrt := by decide, hc1 := Block75520.hc1961097, hpExp := Block75520.hpExp961097, ht := by decide },
  { original := ⟨75613, by norm_num⟩, p := 961097, hp := Block75520.hp961097, r := 458612, t := 427801, hrt := by decide, hc1 := Block75520.hc1961097, hpExp := Block75520.hpExp961097, ht := by decide },
  { original := ⟨75614, by norm_num⟩, p := 961097, hp := Block75520.hp961097, r := 800861, t := 674535, hrt := by decide, hc1 := Block75520.hc1961097, hpExp := Block75520.hpExp961097, ht := by decide },
  { original := ⟨75615, by norm_num⟩, p := 961099, hp := Block75520.hp961099, r := 10401, t := 314014, hrt := by decide, hc1 := Block75520.hc1961099, hpExp := Block75520.hpExp961099, ht := by decide },
  { original := ⟨75616, by norm_num⟩, p := 961109, hp := Block75520.hp961109, r := 107010, t := 373407, hrt := by decide, hc1 := Block75520.hc1961109, hpExp := Block75520.hpExp961109, ht := by decide },
  { original := ⟨75617, by norm_num⟩, p := 961133, hp := Block75520.hp961133, r := 950253, t := 860203, hrt := by decide, hc1 := Block75520.hc1961133, hpExp := Block75520.hpExp961133, ht := by decide },
  { original := ⟨75618, by norm_num⟩, p := 961139, hp := Block75520.hp961139, r := 369890, t := 586458, hrt := by decide, hc1 := Block75520.hc1961139, hpExp := Block75520.hpExp961139, ht := by decide },
  { original := ⟨75619, by norm_num⟩, p := 961151, hp := Block75520.hp961151, r := 32687, t := 829362, hrt := by decide, hc1 := Block75520.hc1961151, hpExp := Block75520.hpExp961151, ht := by decide },
  { original := ⟨75620, by norm_num⟩, p := 961157, hp := Block75520.hp961157, r := 146696, t := 506704, hrt := by decide, hc1 := Block75520.hc1961157, hpExp := Block75520.hpExp961157, ht := by decide },
  { original := ⟨75621, by norm_num⟩, p := 961157, hp := Block75520.hp961157, r := 217006, t := 184416, hrt := by decide, hc1 := Block75520.hc1961157, hpExp := Block75520.hpExp961157, ht := by decide },
  { original := ⟨75622, by norm_num⟩, p := 961157, hp := Block75520.hp961157, r := 411209, t := 270037, hrt := by decide, hc1 := Block75520.hc1961157, hpExp := Block75520.hpExp961157, ht := by decide },
  { original := ⟨75623, by norm_num⟩, p := 961159, hp := Block75520.hp961159, r := 46645, t := 522008, hrt := by decide, hc1 := Block75520.hc1961159, hpExp := Block75520.hpExp961159, ht := by decide },
  { original := ⟨75624, by norm_num⟩, p := 961187, hp := Block75520.hp961187, r := 12070, t := 839911, hrt := by decide, hc1 := Block75520.hc1961187, hpExp := Block75520.hpExp961187, ht := by decide },
  { original := ⟨75625, by norm_num⟩, p := 961201, hp := Block75520.hp961201, r := 106789, t := 816724, hrt := by decide, hc1 := Block75520.hc1961201, hpExp := Block75520.hpExp961201, ht := by decide },
  { original := ⟨75626, by norm_num⟩, p := 961201, hp := Block75520.hp961201, r := 453706, t := 46215, hrt := by decide, hc1 := Block75520.hc1961201, hpExp := Block75520.hpExp961201, ht := by decide },
  { original := ⟨75627, by norm_num⟩, p := 961201, hp := Block75520.hp961201, r := 487467, t := 98262, hrt := by decide, hc1 := Block75520.hc1961201, hpExp := Block75520.hpExp961201, ht := by decide },
  { original := ⟨75628, by norm_num⟩, p := 961243, hp := Block75520.hp961243, r := 484143, t := 770292, hrt := by decide, hc1 := Block75520.hc1961243, hpExp := Block75520.hpExp961243, ht := by decide },
  { original := ⟨75629, by norm_num⟩, p := 961243, hp := Block75520.hp961243, r := 595040, t := 396994, hrt := by decide, hc1 := Block75520.hc1961243, hpExp := Block75520.hpExp961243, ht := by decide },
  { original := ⟨75630, by norm_num⟩, p := 961243, hp := Block75520.hp961243, r := 953646, t := 755200, hrt := by decide, hc1 := Block75520.hc1961243, hpExp := Block75520.hpExp961243, ht := by decide },
  { original := ⟨75631, by norm_num⟩, p := 961273, hp := Block75520.hp961273, r := 933214, t := 143443, hrt := by decide, hc1 := Block75520.hc1961273, hpExp := Block75520.hpExp961273, ht := by decide },
  { original := ⟨75632, by norm_num⟩, p := 961319, hp := Block75520.hp961319, r := 886781, t := 708431, hrt := by decide, hc1 := Block75520.hc1961319, hpExp := Block75520.hpExp961319, ht := by decide },
  { original := ⟨75633, by norm_num⟩, p := 961339, hp := Block75520.hp961339, r := 353330, t := 948615, hrt := by decide, hc1 := Block75520.hc1961339, hpExp := Block75520.hpExp961339, ht := by decide },
  { original := ⟨75634, by norm_num⟩, p := 961339, hp := Block75520.hp961339, r := 497974, t := 731854, hrt := by decide, hc1 := Block75520.hc1961339, hpExp := Block75520.hpExp961339, ht := by decide },
  { original := ⟨75635, by norm_num⟩, p := 961339, hp := Block75520.hp961339, r := 722011, t := 242209, hrt := by decide, hc1 := Block75520.hc1961339, hpExp := Block75520.hpExp961339, ht := by decide },
  { original := ⟨75636, by norm_num⟩, p := 961397, hp := Block75520.hp961397, r := 121954, t := 845560, hrt := by decide, hc1 := Block75520.hc1961397, hpExp := Block75520.hpExp961397, ht := by decide },
  { original := ⟨75637, by norm_num⟩, p := 961399, hp := Block75520.hp961399, r := 227572, t := 99196, hrt := by decide, hc1 := Block75520.hc1961399, hpExp := Block75520.hpExp961399, ht := by decide },
  { original := ⟨75638, by norm_num⟩, p := 961427, hp := Block75520.hp961427, r := 243963, t := 404754, hrt := by decide, hc1 := Block75520.hc1961427, hpExp := Block75520.hpExp961427, ht := by decide },
  { original := ⟨75639, by norm_num⟩, p := 961447, hp := Block75520.hp961447, r := 226632, t := 812220, hrt := by decide, hc1 := Block75520.hc1961447, hpExp := Block75520.hpExp961447, ht := by decide },
  { original := ⟨75640, by norm_num⟩, p := 961451, hp := Block75520.hp961451, r := 520987, t := 122377, hrt := by decide, hc1 := Block75520.hc1961451, hpExp := Block75520.hpExp961451, ht := by decide },
  { original := ⟨75641, by norm_num⟩, p := 961453, hp := Block75520.hp961453, r := 45060, t := 915281, hrt := by decide, hc1 := Block75520.hc1961453, hpExp := Block75520.hpExp961453, ht := by decide },
  { original := ⟨75642, by norm_num⟩, p := 961459, hp := Block75520.hp961459, r := 301755, t := 120790, hrt := by decide, hc1 := Block75520.hc1961459, hpExp := Block75520.hpExp961459, ht := by decide },
  { original := ⟨75643, by norm_num⟩, p := 961487, hp := Block75520.hp961487, r := 308496, t := 410386, hrt := by decide, hc1 := Block75520.hc1961487, hpExp := Block75520.hpExp961487, ht := by decide },
  { original := ⟨75644, by norm_num⟩, p := 961511, hp := Block75520.hp961511, r := 427245, t := 516761, hrt := by decide, hc1 := Block75520.hc1961511, hpExp := Block75520.hpExp961511, ht := by decide },
  { original := ⟨75645, by norm_num⟩, p := 961529, hp := Block75520.hp961529, r := 885738, t := 560740, hrt := by decide, hc1 := Block75520.hc1961529, hpExp := Block75520.hpExp961529, ht := by decide },
  { original := ⟨75646, by norm_num⟩, p := 961531, hp := Block75520.hp961531, r := 36900, t := 273615, hrt := by decide, hc1 := Block75520.hc1961531, hpExp := Block75520.hpExp961531, ht := by decide },
  { original := ⟨75647, by norm_num⟩, p := 961547, hp := Block75520.hp961547, r := 218084, t := 742098, hrt := by decide, hc1 := Block75520.hc1961547, hpExp := Block75520.hpExp961547, ht := by decide },
  { original := ⟨75648, by norm_num⟩, p := 961547, hp := Block75520.hp961547, r := 234057, t := 208248, hrt := by decide, hc1 := Block75520.hc1961547, hpExp := Block75520.hpExp961547, ht := by decide },
  { original := ⟨75649, by norm_num⟩, p := 961547, hp := Block75520.hp961547, r := 812949, t := 11201, hrt := by decide, hc1 := Block75520.hc1961547, hpExp := Block75520.hpExp961547, ht := by decide },
  { original := ⟨75650, by norm_num⟩, p := 961601, hp := Block75520.hp961601, r := 60800, t := 779568, hrt := by decide, hc1 := Block75520.hc1961601, hpExp := Block75520.hpExp961601, ht := by decide },
  { original := ⟨75651, by norm_num⟩, p := 961613, hp := Block75520.hp961613, r := 259791, t := 137333, hrt := by decide, hc1 := Block75520.hc1961613, hpExp := Block75520.hpExp961613, ht := by decide },
  { original := ⟨75652, by norm_num⟩, p := 961619, hp := Block75520.hp961619, r := 33619, t := 502458, hrt := by decide, hc1 := Block75520.hc1961619, hpExp := Block75520.hpExp961619, ht := by decide },
  { original := ⟨75653, by norm_num⟩, p := 961619, hp := Block75520.hp961619, r := 61695, t := 917024, hrt := by decide, hc1 := Block75520.hc1961619, hpExp := Block75520.hpExp961619, ht := by decide },
  { original := ⟨75654, by norm_num⟩, p := 961619, hp := Block75520.hp961619, r := 311973, t := 503756, hrt := by decide, hc1 := Block75520.hc1961619, hpExp := Block75520.hpExp961619, ht := by decide },
  { original := ⟨75655, by norm_num⟩, p := 961627, hp := Block75520.hp961627, r := 553370, t := 832311, hrt := by decide, hc1 := Block75520.hc1961627, hpExp := Block75520.hpExp961627, ht := by decide },
  { original := ⟨75656, by norm_num⟩, p := 961633, hp := Block75520.hp961633, r := 387078, t := 475459, hrt := by decide, hc1 := Block75520.hc1961633, hpExp := Block75520.hpExp961633, ht := by decide },
  { original := ⟨75657, by norm_num⟩, p := 961643, hp := Block75520.hp961643, r := 151156, t := 438878, hrt := by decide, hc1 := Block75520.hc1961643, hpExp := Block75520.hpExp961643, ht := by decide },
  { original := ⟨75658, by norm_num⟩, p := 961657, hp := Block75520.hp961657, r := 150442, t := 520984, hrt := by decide, hc1 := Block75520.hc1961657, hpExp := Block75520.hpExp961657, ht := by decide },
  { original := ⟨75659, by norm_num⟩, p := 961663, hp := Block75520.hp961663, r := 648589, t := 349535, hrt := by decide, hc1 := Block75520.hc1961663, hpExp := Block75520.hpExp961663, ht := by decide },
  { original := ⟨75660, by norm_num⟩, p := 961679, hp := Block75520.hp961679, r := 643748, t := 645791, hrt := by decide, hc1 := Block75520.hc1961679, hpExp := Block75520.hpExp961679, ht := by decide },
  { original := ⟨75661, by norm_num⟩, p := 961687, hp := Block75520.hp961687, r := 258176, t := 727945, hrt := by decide, hc1 := Block75520.hc1961687, hpExp := Block75520.hpExp961687, ht := by decide },
  { original := ⟨75662, by norm_num⟩, p := 961691, hp := Block75520.hp961691, r := 890789, t := 388575, hrt := by decide, hc1 := Block75520.hc1961691, hpExp := Block75520.hpExp961691, ht := by decide },
  { original := ⟨75663, by norm_num⟩, p := 961703, hp := Block75520.hp961703, r := 550273, t := 667104, hrt := by decide, hc1 := Block75520.hc1961703, hpExp := Block75520.hpExp961703, ht := by decide },
  { original := ⟨75664, by norm_num⟩, p := 961729, hp := Block75520.hp961729, r := 687746, t := 608488, hrt := by decide, hc1 := Block75520.hc1961729, hpExp := Block75520.hpExp961729, ht := by decide },
  { original := ⟨75665, by norm_num⟩, p := 961733, hp := Block75520.hp961733, r := 551327, t := 591023, hrt := by decide, hc1 := Block75520.hc1961733, hpExp := Block75520.hpExp961733, ht := by decide },
  { original := ⟨75666, by norm_num⟩, p := 961747, hp := Block75520.hp961747, r := 52420, t := 266392, hrt := by decide, hc1 := Block75520.hc1961747, hpExp := Block75520.hpExp961747, ht := by decide },
  { original := ⟨75667, by norm_num⟩, p := 961747, hp := Block75520.hp961747, r := 548210, t := 939955, hrt := by decide, hc1 := Block75520.hc1961747, hpExp := Block75520.hpExp961747, ht := by decide },
  { original := ⟨75668, by norm_num⟩, p := 961747, hp := Block75520.hp961747, r := 953420, t := 717147, hrt := by decide, hc1 := Block75520.hc1961747, hpExp := Block75520.hpExp961747, ht := by decide },
  { original := ⟨75669, by norm_num⟩, p := 961757, hp := Block75520.hp961757, r := 391392, t := 497837, hrt := by decide, hc1 := Block75520.hc1961757, hpExp := Block75520.hpExp961757, ht := by decide },
  { original := ⟨75670, by norm_num⟩, p := 961769, hp := Block75520.hp961769, r := 288667, t := 648278, hrt := by decide, hc1 := Block75520.hc1961769, hpExp := Block75520.hpExp961769, ht := by decide },
  { original := ⟨75671, by norm_num⟩, p := 961777, hp := Block75520.hp961777, r := 162882, t := 538229, hrt := by decide, hc1 := Block75520.hc1961777, hpExp := Block75520.hpExp961777, ht := by decide },
  { original := ⟨75672, by norm_num⟩, p := 961783, hp := Block75520.hp961783, r := 14377, t := 338342, hrt := by decide, hc1 := Block75520.hc1961783, hpExp := Block75520.hpExp961783, ht := by decide },
  { original := ⟨75673, by norm_num⟩, p := 961789, hp := Block75520.hp961789, r := 267687, t := 117697, hrt := by decide, hc1 := Block75520.hc1961789, hpExp := Block75520.hpExp961789, ht := by decide },
  { original := ⟨75674, by norm_num⟩, p := 961811, hp := Block75520.hp961811, r := 502318, t := 94922, hrt := by decide, hc1 := Block75520.hc1961811, hpExp := Block75520.hpExp961811, ht := by decide },
  { original := ⟨75675, by norm_num⟩, p := 961813, hp := Block75520.hp961813, r := 266105, t := 765790, hrt := by decide, hc1 := Block75520.hc1961813, hpExp := Block75520.hpExp961813, ht := by decide },
  { original := ⟨75676, by norm_num⟩, p := 961813, hp := Block75520.hp961813, r := 528167, t := 539052, hrt := by decide, hc1 := Block75520.hc1961813, hpExp := Block75520.hpExp961813, ht := by decide },
  { original := ⟨75677, by norm_num⟩, p := 961813, hp := Block75520.hp961813, r := 844200, t := 618784, hrt := by decide, hc1 := Block75520.hc1961813, hpExp := Block75520.hpExp961813, ht := by decide },
  { original := ⟨75678, by norm_num⟩, p := 961841, hp := Block75520.hp961841, r := 6705, t := 760144, hrt := by decide, hc1 := Block75520.hc1961841, hpExp := Block75520.hpExp961841, ht := by decide },
  { original := ⟨75679, by norm_num⟩, p := 961841, hp := Block75520.hp961841, r := 251057, t := 865605, hrt := by decide, hc1 := Block75520.hc1961841, hpExp := Block75520.hpExp961841, ht := by decide },
  { original := ⟨75680, by norm_num⟩, p := 961841, hp := Block75520.hp961841, r := 954474, t := 297933, hrt := by decide, hc1 := Block75520.hc1961841, hpExp := Block75520.hpExp961841, ht := by decide },
  { original := ⟨75681, by norm_num⟩, p := 961847, hp := Block75520.hp961847, r := 691540, t := 921014, hrt := by decide, hc1 := Block75520.hc1961847, hpExp := Block75520.hpExp961847, ht := by decide },
  { original := ⟨75682, by norm_num⟩, p := 961861, hp := Block75520.hp961861, r := 129378, t := 216092, hrt := by decide, hc1 := Block75520.hc1961861, hpExp := Block75520.hpExp961861, ht := by decide },
  { original := ⟨75683, by norm_num⟩, p := 961937, hp := Block75520.hp961937, r := 202943, t := 263829, hrt := by decide, hc1 := Block75520.hc1961937, hpExp := Block75520.hpExp961937, ht := by decide },
  { original := ⟨75684, by norm_num⟩, p := 961937, hp := Block75520.hp961937, r := 660019, t := 25579, hrt := by decide, hc1 := Block75520.hc1961937, hpExp := Block75520.hpExp961937, ht := by decide },
  { original := ⟨75685, by norm_num⟩, p := 961937, hp := Block75520.hp961937, r := 824321, t := 672529, hrt := by decide, hc1 := Block75520.hc1961937, hpExp := Block75520.hpExp961937, ht := by decide },
  { original := ⟨75686, by norm_num⟩, p := 961943, hp := Block75520.hp961943, r := 481794, t := 453461, hrt := by decide, hc1 := Block75520.hc1961943, hpExp := Block75520.hpExp961943, ht := by decide },
  { original := ⟨75687, by norm_num⟩, p := 961957, hp := Block75520.hp961957, r := 229319, t := 384889, hrt := by decide, hc1 := Block75520.hc1961957, hpExp := Block75520.hpExp961957, ht := by decide },
  { original := ⟨75688, by norm_num⟩, p := 961957, hp := Block75520.hp961957, r := 238130, t := 332232, hrt := by decide, hc1 := Block75520.hc1961957, hpExp := Block75520.hpExp961957, ht := by decide },
  { original := ⟨75689, by norm_num⟩, p := 961957, hp := Block75520.hp961957, r := 277069, t := 244836, hrt := by decide, hc1 := Block75520.hc1961957, hpExp := Block75520.hpExp961957, ht := by decide },
  { original := ⟨75690, by norm_num⟩, p := 961973, hp := Block75520.hp961973, r := 616590, t := 4354, hrt := by decide, hc1 := Block75520.hc1961973, hpExp := Block75520.hpExp961973, ht := by decide },
  { original := ⟨75691, by norm_num⟩, p := 961981, hp := Block75520.hp961981, r := 725040, t := 691930, hrt := by decide, hc1 := Block75520.hc1961981, hpExp := Block75520.hpExp961981, ht := by decide },
  { original := ⟨75692, by norm_num⟩, p := 961993, hp := Block75520.hp961993, r := 288364, t := 819842, hrt := by decide, hc1 := Block75520.hc1961993, hpExp := Block75520.hpExp961993, ht := by decide },
  { original := ⟨75693, by norm_num⟩, p := 962009, hp := Block75520.hp962009, r := 917563, t := 258657, hrt := by decide, hc1 := Block75520.hc1962009, hpExp := Block75520.hpExp962009, ht := by decide },
  { original := ⟨75694, by norm_num⟩, p := 962011, hp := Block75520.hp962011, r := 460442, t := 135818, hrt := by decide, hc1 := Block75520.hc1962011, hpExp := Block75520.hpExp962011, ht := by decide },
  { original := ⟨75695, by norm_num⟩, p := 962033, hp := Block75520.hp962033, r := 202400, t := 397760, hrt := by decide, hc1 := Block75520.hc1962033, hpExp := Block75520.hpExp962033, ht := by decide },
  { original := ⟨75696, by norm_num⟩, p := 962041, hp := Block75520.hp962041, r := 179298, t := 574698, hrt := by decide, hc1 := Block75520.hc1962041, hpExp := Block75520.hpExp962041, ht := by decide },
  { original := ⟨75697, by norm_num⟩, p := 962051, hp := Block75520.hp962051, r := 297409, t := 653577, hrt := by decide, hc1 := Block75520.hc1962051, hpExp := Block75520.hpExp962051, ht := by decide },
  { original := ⟨75698, by norm_num⟩, p := 962077, hp := Block75520.hp962077, r := 718942, t := 187535, hrt := by decide, hc1 := Block75520.hc1962077, hpExp := Block75520.hpExp962077, ht := by decide },
  { original := ⟨75699, by norm_num⟩, p := 962119, hp := Block75520.hp962119, r := 54008, t := 799813, hrt := by decide, hc1 := Block75520.hc1962119, hpExp := Block75520.hpExp962119, ht := by decide },
  { original := ⟨75700, by norm_num⟩, p := 962119, hp := Block75520.hp962119, r := 414981, t := 487821, hrt := by decide, hc1 := Block75520.hc1962119, hpExp := Block75520.hpExp962119, ht := by decide },
  { original := ⟨75701, by norm_num⟩, p := 962119, hp := Block75520.hp962119, r := 644760, t := 636604, hrt := by decide, hc1 := Block75520.hc1962119, hpExp := Block75520.hpExp962119, ht := by decide },
  { original := ⟨75702, by norm_num⟩, p := 962177, hp := Block75520.hp962177, r := 780690, t := 928763, hrt := by decide, hc1 := Block75520.hc1962177, hpExp := Block75520.hpExp962177, ht := by decide },
  { original := ⟨75703, by norm_num⟩, p := 962197, hp := Block75520.hp962197, r := 543822, t := 351665, hrt := by decide, hc1 := Block75520.hc1962197, hpExp := Block75520.hpExp962197, ht := by decide },
  { original := ⟨75704, by norm_num⟩, p := 962233, hp := Block75520.hp962233, r := 842372, t := 812022, hrt := by decide, hc1 := Block75520.hc1962233, hpExp := Block75520.hpExp962233, ht := by decide },
  { original := ⟨75705, by norm_num⟩, p := 962237, hp := Block75520.hp962237, r := 112911, t := 355218, hrt := by decide, hc1 := Block75520.hc1962237, hpExp := Block75520.hpExp962237, ht := by decide },
  { original := ⟨75706, by norm_num⟩, p := 962243, hp := Block75520.hp962243, r := 27283, t := 803470, hrt := by decide, hc1 := Block75520.hc1962243, hpExp := Block75520.hpExp962243, ht := by decide },
  { original := ⟨75707, by norm_num⟩, p := 962243, hp := Block75520.hp962243, r := 127637, t := 434529, hrt := by decide, hc1 := Block75520.hc1962243, hpExp := Block75520.hpExp962243, ht := by decide },
  { original := ⟨75708, by norm_num⟩, p := 962243, hp := Block75520.hp962243, r := 878241, t := 686487, hrt := by decide, hc1 := Block75520.hc1962243, hpExp := Block75520.hpExp962243, ht := by decide },
  { original := ⟨75709, by norm_num⟩, p := 962303, hp := Block75520.hp962303, r := 146052, t := 712492, hrt := by decide, hc1 := Block75520.hc1962303, hpExp := Block75520.hpExp962303, ht := by decide },
  { original := ⟨75710, by norm_num⟩, p := 962303, hp := Block75520.hp962303, r := 378948, t := 189056, hrt := by decide, hc1 := Block75520.hc1962303, hpExp := Block75520.hpExp962303, ht := by decide },
  { original := ⟨75711, by norm_num⟩, p := 962303, hp := Block75520.hp962303, r := 490503, t := 60755, hrt := by decide, hc1 := Block75520.hc1962303, hpExp := Block75520.hpExp962303, ht := by decide },
  { original := ⟨75712, by norm_num⟩, p := 962309, hp := Block75520.hp962309, r := 115638, t := 651751, hrt := by decide, hc1 := Block75520.hc1962309, hpExp := Block75520.hpExp962309, ht := by decide },
  { original := ⟨75713, by norm_num⟩, p := 962413, hp := Block75520.hp962413, r := 288661, t := 868376, hrt := by decide, hc1 := Block75520.hc1962413, hpExp := Block75520.hpExp962413, ht := by decide },
  { original := ⟨75714, by norm_num⟩, p := 962431, hp := Block75520.hp962431, r := 4321, t := 438, hrt := by decide, hc1 := Block75520.hc1962431, hpExp := Block75520.hpExp962431, ht := by decide },
  { original := ⟨75715, by norm_num⟩, p := 962441, hp := Block75520.hp962441, r := 905520, t := 510920, hrt := by decide, hc1 := Block75520.hc1962441, hpExp := Block75520.hpExp962441, ht := by decide },
  { original := ⟨75716, by norm_num⟩, p := 962447, hp := Block75520.hp962447, r := 61983, t := 616770, hrt := by decide, hc1 := Block75520.hc1962447, hpExp := Block75520.hpExp962447, ht := by decide },
  { original := ⟨75717, by norm_num⟩, p := 962447, hp := Block75520.hp962447, r := 514031, t := 456985, hrt := by decide, hc1 := Block75520.hc1962447, hpExp := Block75520.hpExp962447, ht := by decide },
  { original := ⟨75718, by norm_num⟩, p := 962447, hp := Block75520.hp962447, r := 667009, t := 851139, hrt := by decide, hc1 := Block75520.hc1962447, hpExp := Block75520.hpExp962447, ht := by decide },
  { original := ⟨75719, by norm_num⟩, p := 962471, hp := Block75520.hp962471, r := 280740, t := 768385, hrt := by decide, hc1 := Block75520.hc1962471, hpExp := Block75520.hpExp962471, ht := by decide },
  { original := ⟨75720, by norm_num⟩, p := 962471, hp := Block75520.hp962471, r := 463860, t := 643876, hrt := by decide, hc1 := Block75520.hc1962471, hpExp := Block75520.hpExp962471, ht := by decide },
  { original := ⟨75721, by norm_num⟩, p := 962471, hp := Block75520.hp962471, r := 661034, t := 512681, hrt := by decide, hc1 := Block75520.hc1962471, hpExp := Block75520.hpExp962471, ht := by decide },
  { original := ⟨75722, by norm_num⟩, p := 962497, hp := Block75520.hp962497, r := 552746, t := 157391, hrt := by decide, hc1 := Block75520.hc1962497, hpExp := Block75520.hpExp962497, ht := by decide },
  { original := ⟨75723, by norm_num⟩, p := 962537, hp := Block75520.hp962537, r := 751413, t := 485075, hrt := by decide, hc1 := Block75520.hc1962537, hpExp := Block75520.hpExp962537, ht := by decide },
  { original := ⟨75724, by norm_num⟩, p := 962543, hp := Block75520.hp962543, r := 74513, t := 242191, hrt := by decide, hc1 := Block75520.hc1962543, hpExp := Block75520.hpExp962543, ht := by decide },
  { original := ⟨75725, by norm_num⟩, p := 962561, hp := Block75520.hp962561, r := 693539, t := 618085, hrt := by decide, hc1 := Block75520.hc1962561, hpExp := Block75520.hpExp962561, ht := by decide },
  { original := ⟨75726, by norm_num⟩, p := 962569, hp := Block75520.hp962569, r := 67634, t := 883430, hrt := by decide, hc1 := Block75520.hc1962569, hpExp := Block75520.hpExp962569, ht := by decide },
  { original := ⟨75727, by norm_num⟩, p := 962587, hp := Block75520.hp962587, r := 861090, t := 294833, hrt := by decide, hc1 := Block75520.hc1962587, hpExp := Block75520.hpExp962587, ht := by decide },
  { original := ⟨75728, by norm_num⟩, p := 962603, hp := Block75520.hp962603, r := 710573, t := 804835, hrt := by decide, hc1 := Block75520.hc1962603, hpExp := Block75520.hpExp962603, ht := by decide },
  { original := ⟨75729, by norm_num⟩, p := 962617, hp := Block75520.hp962617, r := 461967, t := 297864, hrt := by decide, hc1 := Block75520.hc1962617, hpExp := Block75520.hpExp962617, ht := by decide },
  { original := ⟨75730, by norm_num⟩, p := 962617, hp := Block75520.hp962617, r := 896703, t := 222866, hrt := by decide, hc1 := Block75520.hc1962617, hpExp := Block75520.hpExp962617, ht := by decide },
  { original := ⟨75731, by norm_num⟩, p := 962617, hp := Block75520.hp962617, r := 900348, t := 441887, hrt := by decide, hc1 := Block75520.hc1962617, hpExp := Block75520.hpExp962617, ht := by decide },
  { original := ⟨75732, by norm_num⟩, p := 962623, hp := Block75520.hp962623, r := 43381, t := 487888, hrt := by decide, hc1 := Block75520.hc1962623, hpExp := Block75520.hpExp962623, ht := by decide },
  { original := ⟨75733, by norm_num⟩, p := 962623, hp := Block75520.hp962623, r := 611511, t := 471123, hrt := by decide, hc1 := Block75520.hc1962623, hpExp := Block75520.hpExp962623, ht := by decide },
  { original := ⟨75734, by norm_num⟩, p := 962623, hp := Block75520.hp962623, r := 786930, t := 3612, hrt := by decide, hc1 := Block75520.hc1962623, hpExp := Block75520.hpExp962623, ht := by decide },
  { original := ⟨75735, by norm_num⟩, p := 962627, hp := Block75520.hp962627, r := 275093, t := 378865, hrt := by decide, hc1 := Block75520.hc1962627, hpExp := Block75520.hpExp962627, ht := by decide },
  { original := ⟨75736, by norm_num⟩, p := 962627, hp := Block75520.hp962627, r := 292613, t := 811135, hrt := by decide, hc1 := Block75520.hc1962627, hpExp := Block75520.hpExp962627, ht := by decide },
  { original := ⟨75737, by norm_num⟩, p := 962627, hp := Block75520.hp962627, r := 801549, t := 735254, hrt := by decide, hc1 := Block75520.hc1962627, hpExp := Block75520.hpExp962627, ht := by decide },
  { original := ⟨75738, by norm_num⟩, p := 962653, hp := Block75520.hp962653, r := 116181, t := 535673, hrt := by decide, hc1 := Block75520.hc1962653, hpExp := Block75520.hpExp962653, ht := by decide },
  { original := ⟨75739, by norm_num⟩, p := 962653, hp := Block75520.hp962653, r := 320106, t := 809381, hrt := by decide, hc1 := Block75520.hc1962653, hpExp := Block75520.hpExp962653, ht := by decide },
  { original := ⟨75740, by norm_num⟩, p := 962653, hp := Block75520.hp962653, r := 509561, t := 580252, hrt := by decide, hc1 := Block75520.hc1962653, hpExp := Block75520.hpExp962653, ht := by decide },
  { original := ⟨75741, by norm_num⟩, p := 962677, hp := Block75520.hp962677, r := 903120, t := 627433, hrt := by decide, hc1 := Block75520.hc1962677, hpExp := Block75520.hpExp962677, ht := by decide },
  { original := ⟨75742, by norm_num⟩, p := 962681, hp := Block75520.hp962681, r := 887690, t := 53475, hrt := by decide, hc1 := Block75520.hc1962681, hpExp := Block75520.hpExp962681, ht := by decide },
  { original := ⟨75743, by norm_num⟩, p := 962683, hp := Block75520.hp962683, r := 107306, t := 90480, hrt := by decide, hc1 := Block75520.hc1962683, hpExp := Block75520.hpExp962683, ht := by decide },
  { original := ⟨75744, by norm_num⟩, p := 962737, hp := Block75520.hp962737, r := 54366, t := 962272, hrt := by decide, hc1 := Block75520.hc1962737, hpExp := Block75520.hpExp962737, ht := by decide },
  { original := ⟨75745, by norm_num⟩, p := 962737, hp := Block75520.hp962737, r := 449209, t := 595645, hrt := by decide, hc1 := Block75520.hc1962737, hpExp := Block75520.hpExp962737, ht := by decide },
  { original := ⟨75746, by norm_num⟩, p := 962737, hp := Block75520.hp962737, r := 940336, t := 367557, hrt := by decide, hc1 := Block75520.hc1962737, hpExp := Block75520.hpExp962737, ht := by decide },
  { original := ⟨75747, by norm_num⟩, p := 962743, hp := Block75520.hp962743, r := 705497, t := 279707, hrt := by decide, hc1 := Block75520.hc1962743, hpExp := Block75520.hpExp962743, ht := by decide },
  { original := ⟨75748, by norm_num⟩, p := 962747, hp := Block75520.hp962747, r := 183047, t := 933425, hrt := by decide, hc1 := Block75520.hc1962747, hpExp := Block75520.hpExp962747, ht := by decide },
  { original := ⟨75749, by norm_num⟩, p := 962783, hp := Block75520.hp962783, r := 123356, t := 788330, hrt := by decide, hc1 := Block75520.hc1962783, hpExp := Block75520.hpExp962783, ht := by decide },
  { original := ⟨75750, by norm_num⟩, p := 962783, hp := Block75520.hp962783, r := 354635, t := 565302, hrt := by decide, hc1 := Block75520.hc1962783, hpExp := Block75520.hpExp962783, ht := by decide },
  { original := ⟨75751, by norm_num⟩, p := 962783, hp := Block75520.hp962783, r := 938271, t := 571934, hrt := by decide, hc1 := Block75520.hc1962783, hpExp := Block75520.hpExp962783, ht := by decide },
  { original := ⟨75752, by norm_num⟩, p := 962789, hp := Block75520.hp962789, r := 142082, t := 408580, hrt := by decide, hc1 := Block75520.hc1962789, hpExp := Block75520.hpExp962789, ht := by decide },
  { original := ⟨75753, by norm_num⟩, p := 962791, hp := Block75520.hp962791, r := 423768, t := 165170, hrt := by decide, hc1 := Block75520.hc1962791, hpExp := Block75520.hpExp962791, ht := by decide },
  { original := ⟨75754, by norm_num⟩, p := 962839, hp := Block75520.hp962839, r := 677921, t := 393032, hrt := by decide, hc1 := Block75520.hc1962839, hpExp := Block75520.hpExp962839, ht := by decide },
  { original := ⟨75755, by norm_num⟩, p := 962861, hp := Block75520.hp962861, r := 629971, t := 827179, hrt := by decide, hc1 := Block75520.hc1962861, hpExp := Block75520.hpExp962861, ht := by decide },
  { original := ⟨75756, by norm_num⟩, p := 962867, hp := Block75520.hp962867, r := 5398, t := 363824, hrt := by decide, hc1 := Block75520.hc1962867, hpExp := Block75520.hpExp962867, ht := by decide },
  { original := ⟨75757, by norm_num⟩, p := 962867, hp := Block75520.hp962867, r := 632836, t := 364593, hrt := by decide, hc1 := Block75520.hc1962867, hpExp := Block75520.hpExp962867, ht := by decide },
  { original := ⟨75758, by norm_num⟩, p := 962867, hp := Block75520.hp962867, r := 903596, t := 234450, hrt := by decide, hc1 := Block75520.hc1962867, hpExp := Block75520.hpExp962867, ht := by decide },
  { original := ⟨75759, by norm_num⟩, p := 962909, hp := Block75520.hp962909, r := 134827, t := 774395, hrt := by decide, hc1 := Block75520.hc1962909, hpExp := Block75520.hpExp962909, ht := by decide },
  { original := ⟨75760, by norm_num⟩, p := 962911, hp := Block75520.hp962911, r := 606257, t := 185672, hrt := by decide, hc1 := Block75520.hc1962911, hpExp := Block75520.hpExp962911, ht := by decide },
  { original := ⟨75761, by norm_num⟩, p := 962959, hp := Block75520.hp962959, r := 207341, t := 736284, hrt := by decide, hc1 := Block75520.hc1962959, hpExp := Block75520.hpExp962959, ht := by decide },
  { original := ⟨75762, by norm_num⟩, p := 962971, hp := Block75520.hp962971, r := 497621, t := 599447, hrt := by decide, hc1 := Block75520.hc1962971, hpExp := Block75520.hpExp962971, ht := by decide },
  { original := ⟨75763, by norm_num⟩, p := 962971, hp := Block75520.hp962971, r := 577549, t := 271616, hrt := by decide, hc1 := Block75520.hc1962971, hpExp := Block75520.hpExp962971, ht := by decide },
  { original := ⟨75764, by norm_num⟩, p := 962971, hp := Block75520.hp962971, r := 849711, t := 91908, hrt := by decide, hc1 := Block75520.hc1962971, hpExp := Block75520.hpExp962971, ht := by decide },
  { original := ⟨75765, by norm_num⟩, p := 962993, hp := Block75520.hp962993, r := 817855, t := 691475, hrt := by decide, hc1 := Block75520.hc1962993, hpExp := Block75520.hpExp962993, ht := by decide },
  { original := ⟨75766, by norm_num⟩, p := 963019, hp := Block75520.hp963019, r := 386524, t := 795791, hrt := by decide, hc1 := Block75520.hc1963019, hpExp := Block75520.hpExp963019, ht := by decide },
  { original := ⟨75767, by norm_num⟩, p := 963031, hp := Block75520.hp963031, r := 1958, t := 948260, hrt := by decide, hc1 := Block75520.hc1963031, hpExp := Block75520.hpExp963031, ht := by decide },
  { original := ⟨75768, by norm_num⟩, p := 963043, hp := Block75520.hp963043, r := 952288, t := 746983, hrt := by decide, hc1 := Block75520.hc1963043, hpExp := Block75520.hpExp963043, ht := by decide },
  { original := ⟨75769, by norm_num⟩, p := 963097, hp := Block75520.hp963097, r := 743989, t := 577287, hrt := by decide, hc1 := Block75520.hc1963097, hpExp := Block75520.hpExp963097, ht := by decide },
  { original := ⟨75770, by norm_num⟩, p := 963103, hp := Block75520.hp963103, r := 192973, t := 924856, hrt := by decide, hc1 := Block75520.hc1963103, hpExp := Block75520.hpExp963103, ht := by decide },
  { original := ⟨75771, by norm_num⟩, p := 963143, hp := Block75520.hp963143, r := 498542, t := 849753, hrt := by decide, hc1 := Block75520.hc1963143, hpExp := Block75520.hpExp963143, ht := by decide },
  { original := ⟨75772, by norm_num⟩, p := 963173, hp := Block75520.hp963173, r := 158700, t := 7806, hrt := by decide, hc1 := Block75520.hc1963173, hpExp := Block75520.hpExp963173, ht := by decide },
  { original := ⟨75773, by norm_num⟩, p := 963173, hp := Block75520.hp963173, r := 219951, t := 234146, hrt := by decide, hc1 := Block75520.hc1963173, hpExp := Block75520.hpExp963173, ht := by decide },
  { original := ⟨75774, by norm_num⟩, p := 963173, hp := Block75520.hp963173, r := 790559, t := 721221, hrt := by decide, hc1 := Block75520.hc1963173, hpExp := Block75520.hpExp963173, ht := by decide },
  { original := ⟨75775, by norm_num⟩, p := 963181, hp := Block75520.hp963181, r := 274843, t := 618682, hrt := by decide, hc1 := Block75520.hc1963181, hpExp := Block75520.hpExp963181, ht := by decide },
  { original := ⟨75776, by norm_num⟩, p := 963187, hp := Block75520.hp963187, r := 97390, t := 834665, hrt := by decide, hc1 := Block75520.hc1963187, hpExp := Block75520.hpExp963187, ht := by decide },
  { original := ⟨75777, by norm_num⟩, p := 963187, hp := Block75520.hp963187, r := 351621, t := 867501, hrt := by decide, hc1 := Block75520.hc1963187, hpExp := Block75520.hpExp963187, ht := by decide },
  { original := ⟨75778, by norm_num⟩, p := 963187, hp := Block75520.hp963187, r := 671274, t := 224208, hrt := by decide, hc1 := Block75520.hc1963187, hpExp := Block75520.hpExp963187, ht := by decide },
  { original := ⟨75779, by norm_num⟩, p := 963191, hp := Block75520.hp963191, r := 394845, t := 229129, hrt := by decide, hc1 := Block75520.hc1963191, hpExp := Block75520.hpExp963191, ht := by decide },
  { original := ⟨75780, by norm_num⟩, p := 963223, hp := Block75520.hp963223, r := 658596, t := 291083, hrt := by decide, hc1 := Block75520.hc1963223, hpExp := Block75520.hpExp963223, ht := by decide },
  { original := ⟨75781, by norm_num⟩, p := 963227, hp := Block75520.hp963227, r := 132616, t := 124244, hrt := by decide, hc1 := Block75520.hc1963227, hpExp := Block75520.hpExp963227, ht := by decide },
  { original := ⟨75782, by norm_num⟩, p := 963227, hp := Block75520.hp963227, r := 348516, t := 90630, hrt := by decide, hc1 := Block75520.hc1963227, hpExp := Block75520.hpExp963227, ht := by decide },
  { original := ⟨75783, by norm_num⟩, p := 963227, hp := Block75520.hp963227, r := 723399, t := 748353, hrt := by decide, hc1 := Block75520.hc1963227, hpExp := Block75520.hpExp963227, ht := by decide },
  { original := ⟨75784, by norm_num⟩, p := 963239, hp := Block75520.hp963239, r := 7546, t := 434427, hrt := by decide, hc1 := Block75520.hc1963239, hpExp := Block75520.hpExp963239, ht := by decide },
  { original := ⟨75785, by norm_num⟩, p := 963239, hp := Block75520.hp963239, r := 57810, t := 95757, hrt := by decide, hc1 := Block75520.hc1963239, hpExp := Block75520.hpExp963239, ht := by decide },
  { original := ⟨75786, by norm_num⟩, p := 963239, hp := Block75520.hp963239, r := 163406, t := 433055, hrt := by decide, hc1 := Block75520.hc1963239, hpExp := Block75520.hpExp963239, ht := by decide },
  { original := ⟨75787, by norm_num⟩, p := 963241, hp := Block75520.hp963241, r := 405400, t := 202000, hrt := by decide, hc1 := Block75520.hc1963241, hpExp := Block75520.hpExp963241, ht := by decide },
  { original := ⟨75788, by norm_num⟩, p := 963253, hp := Block75520.hp963253, r := 396256, t := 529766, hrt := by decide, hc1 := Block75520.hc1963253, hpExp := Block75520.hpExp963253, ht := by decide },
  { original := ⟨75789, by norm_num⟩, p := 963299, hp := Block75520.hp963299, r := 792146, t := 932343, hrt := by decide, hc1 := Block75520.hc1963299, hpExp := Block75520.hpExp963299, ht := by decide },
  { original := ⟨75790, by norm_num⟩, p := 963301, hp := Block75520.hp963301, r := 871586, t := 580672, hrt := by decide, hc1 := Block75520.hc1963301, hpExp := Block75520.hpExp963301, ht := by decide },
  { original := ⟨75791, by norm_num⟩, p := 963323, hp := Block75520.hp963323, r := 156131, t := 717913, hrt := by decide, hc1 := Block75520.hc1963323, hpExp := Block75520.hpExp963323, ht := by decide },
  { original := ⟨75792, by norm_num⟩, p := 963331, hp := Block75520.hp963331, r := 800310, t := 865847, hrt := by decide, hc1 := Block75520.hc1963331, hpExp := Block75520.hpExp963331, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime75520 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert75520 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert75520_original : CertSeq 75520 cert75520 := by intro i; fin_cases i <;> rfl

theorem cert75520_rawRoot (i : Fin 256) : rawEval (cert75520 i).p (cert75520 i).r = 0 := by
  exact cert_rawRoot (cert75520 i)

@[simp] theorem prime75520_absNorm (i : Fin 256) :
    (prime75520 i).asIdeal.absNorm = (cert75520 i).p := by
  simp [prime75520]

@[simp] theorem prime75520_inertiaDeg (i : Fin 256) :
    (prime75520 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime75520]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert75520_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert75520_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime75520_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime75520_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
