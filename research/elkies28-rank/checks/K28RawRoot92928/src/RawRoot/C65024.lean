import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block65024
theorem hp817913 : Nat.Prime 817913 := by norm_num
theorem hc1817913 : (K28Cubic.c1 : ZMod 817913) ≠ 0 := by decide
theorem hpExp817913 : ¬ 817913 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 817913 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp817919 : Nat.Prime 817919 := by norm_num
theorem hc1817919 : (K28Cubic.c1 : ZMod 817919) ≠ 0 := by decide
theorem hpExp817919 : ¬ 817919 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 817919 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp817933 : Nat.Prime 817933 := by norm_num
theorem hc1817933 : (K28Cubic.c1 : ZMod 817933) ≠ 0 := by decide
theorem hpExp817933 : ¬ 817933 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 817933 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp817951 : Nat.Prime 817951 := by norm_num
theorem hc1817951 : (K28Cubic.c1 : ZMod 817951) ≠ 0 := by decide
theorem hpExp817951 : ¬ 817951 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 817951 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp817987 : Nat.Prime 817987 := by norm_num
theorem hc1817987 : (K28Cubic.c1 : ZMod 817987) ≠ 0 := by decide
theorem hpExp817987 : ¬ 817987 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 817987 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp818011 : Nat.Prime 818011 := by norm_num
theorem hc1818011 : (K28Cubic.c1 : ZMod 818011) ≠ 0 := by decide
theorem hpExp818011 : ¬ 818011 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 818011 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp818021 : Nat.Prime 818021 := by norm_num
theorem hc1818021 : (K28Cubic.c1 : ZMod 818021) ≠ 0 := by decide
theorem hpExp818021 : ¬ 818021 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 818021 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp818093 : Nat.Prime 818093 := by norm_num
theorem hc1818093 : (K28Cubic.c1 : ZMod 818093) ≠ 0 := by decide
theorem hpExp818093 : ¬ 818093 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 818093 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp818099 : Nat.Prime 818099 := by norm_num
theorem hc1818099 : (K28Cubic.c1 : ZMod 818099) ≠ 0 := by decide
theorem hpExp818099 : ¬ 818099 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 818099 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp818101 : Nat.Prime 818101 := by norm_num
theorem hc1818101 : (K28Cubic.c1 : ZMod 818101) ≠ 0 := by decide
theorem hpExp818101 : ¬ 818101 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 818101 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp818113 : Nat.Prime 818113 := by norm_num
theorem hc1818113 : (K28Cubic.c1 : ZMod 818113) ≠ 0 := by decide
theorem hpExp818113 : ¬ 818113 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 818113 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp818123 : Nat.Prime 818123 := by norm_num
theorem hc1818123 : (K28Cubic.c1 : ZMod 818123) ≠ 0 := by decide
theorem hpExp818123 : ¬ 818123 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 818123 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp818171 : Nat.Prime 818171 := by norm_num
theorem hc1818171 : (K28Cubic.c1 : ZMod 818171) ≠ 0 := by decide
theorem hpExp818171 : ¬ 818171 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 818171 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp818219 : Nat.Prime 818219 := by norm_num
theorem hc1818219 : (K28Cubic.c1 : ZMod 818219) ≠ 0 := by decide
theorem hpExp818219 : ¬ 818219 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 818219 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp818239 : Nat.Prime 818239 := by norm_num
theorem hc1818239 : (K28Cubic.c1 : ZMod 818239) ≠ 0 := by decide
theorem hpExp818239 : ¬ 818239 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 818239 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp818249 : Nat.Prime 818249 := by norm_num
theorem hc1818249 : (K28Cubic.c1 : ZMod 818249) ≠ 0 := by decide
theorem hpExp818249 : ¬ 818249 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 818249 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp818281 : Nat.Prime 818281 := by norm_num
theorem hc1818281 : (K28Cubic.c1 : ZMod 818281) ≠ 0 := by decide
theorem hpExp818281 : ¬ 818281 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 818281 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp818287 : Nat.Prime 818287 := by norm_num
theorem hc1818287 : (K28Cubic.c1 : ZMod 818287) ≠ 0 := by decide
theorem hpExp818287 : ¬ 818287 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 818287 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp818291 : Nat.Prime 818291 := by norm_num
theorem hc1818291 : (K28Cubic.c1 : ZMod 818291) ≠ 0 := by decide
theorem hpExp818291 : ¬ 818291 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 818291 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp818309 : Nat.Prime 818309 := by norm_num
theorem hc1818309 : (K28Cubic.c1 : ZMod 818309) ≠ 0 := by decide
theorem hpExp818309 : ¬ 818309 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 818309 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp818339 : Nat.Prime 818339 := by norm_num
theorem hc1818339 : (K28Cubic.c1 : ZMod 818339) ≠ 0 := by decide
theorem hpExp818339 : ¬ 818339 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 818339 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp818347 : Nat.Prime 818347 := by norm_num
theorem hc1818347 : (K28Cubic.c1 : ZMod 818347) ≠ 0 := by decide
theorem hpExp818347 : ¬ 818347 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 818347 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp818353 : Nat.Prime 818353 := by norm_num
theorem hc1818353 : (K28Cubic.c1 : ZMod 818353) ≠ 0 := by decide
theorem hpExp818353 : ¬ 818353 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 818353 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp818359 : Nat.Prime 818359 := by norm_num
theorem hc1818359 : (K28Cubic.c1 : ZMod 818359) ≠ 0 := by decide
theorem hpExp818359 : ¬ 818359 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 818359 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp818371 : Nat.Prime 818371 := by norm_num
theorem hc1818371 : (K28Cubic.c1 : ZMod 818371) ≠ 0 := by decide
theorem hpExp818371 : ¬ 818371 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 818371 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp818383 : Nat.Prime 818383 := by norm_num
theorem hc1818383 : (K28Cubic.c1 : ZMod 818383) ≠ 0 := by decide
theorem hpExp818383 : ¬ 818383 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 818383 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp818393 : Nat.Prime 818393 := by norm_num
theorem hc1818393 : (K28Cubic.c1 : ZMod 818393) ≠ 0 := by decide
theorem hpExp818393 : ¬ 818393 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 818393 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp818429 : Nat.Prime 818429 := by norm_num
theorem hc1818429 : (K28Cubic.c1 : ZMod 818429) ≠ 0 := by decide
theorem hpExp818429 : ¬ 818429 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 818429 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp818509 : Nat.Prime 818509 := by norm_num
theorem hc1818509 : (K28Cubic.c1 : ZMod 818509) ≠ 0 := by decide
theorem hpExp818509 : ¬ 818509 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 818509 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp818561 : Nat.Prime 818561 := by norm_num
theorem hc1818561 : (K28Cubic.c1 : ZMod 818561) ≠ 0 := by decide
theorem hpExp818561 : ¬ 818561 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 818561 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp818569 : Nat.Prime 818569 := by norm_num
theorem hc1818569 : (K28Cubic.c1 : ZMod 818569) ≠ 0 := by decide
theorem hpExp818569 : ¬ 818569 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 818569 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp818579 : Nat.Prime 818579 := by norm_num
theorem hc1818579 : (K28Cubic.c1 : ZMod 818579) ≠ 0 := by decide
theorem hpExp818579 : ¬ 818579 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 818579 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp818603 : Nat.Prime 818603 := by norm_num
theorem hc1818603 : (K28Cubic.c1 : ZMod 818603) ≠ 0 := by decide
theorem hpExp818603 : ¬ 818603 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 818603 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp818659 : Nat.Prime 818659 := by norm_num
theorem hc1818659 : (K28Cubic.c1 : ZMod 818659) ≠ 0 := by decide
theorem hpExp818659 : ¬ 818659 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 818659 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp818683 : Nat.Prime 818683 := by norm_num
theorem hc1818683 : (K28Cubic.c1 : ZMod 818683) ≠ 0 := by decide
theorem hpExp818683 : ¬ 818683 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 818683 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp818687 : Nat.Prime 818687 := by norm_num
theorem hc1818687 : (K28Cubic.c1 : ZMod 818687) ≠ 0 := by decide
theorem hpExp818687 : ¬ 818687 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 818687 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp818689 : Nat.Prime 818689 := by norm_num
theorem hc1818689 : (K28Cubic.c1 : ZMod 818689) ≠ 0 := by decide
theorem hpExp818689 : ¬ 818689 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 818689 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp818707 : Nat.Prime 818707 := by norm_num
theorem hc1818707 : (K28Cubic.c1 : ZMod 818707) ≠ 0 := by decide
theorem hpExp818707 : ¬ 818707 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 818707 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp818723 : Nat.Prime 818723 := by norm_num
theorem hc1818723 : (K28Cubic.c1 : ZMod 818723) ≠ 0 := by decide
theorem hpExp818723 : ¬ 818723 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 818723 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp818813 : Nat.Prime 818813 := by norm_num
theorem hc1818813 : (K28Cubic.c1 : ZMod 818813) ≠ 0 := by decide
theorem hpExp818813 : ¬ 818813 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 818813 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp818819 : Nat.Prime 818819 := by norm_num
theorem hc1818819 : (K28Cubic.c1 : ZMod 818819) ≠ 0 := by decide
theorem hpExp818819 : ¬ 818819 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 818819 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp818821 : Nat.Prime 818821 := by norm_num
theorem hc1818821 : (K28Cubic.c1 : ZMod 818821) ≠ 0 := by decide
theorem hpExp818821 : ¬ 818821 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 818821 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp818837 : Nat.Prime 818837 := by norm_num
theorem hc1818837 : (K28Cubic.c1 : ZMod 818837) ≠ 0 := by decide
theorem hpExp818837 : ¬ 818837 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 818837 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp818947 : Nat.Prime 818947 := by norm_num
theorem hc1818947 : (K28Cubic.c1 : ZMod 818947) ≠ 0 := by decide
theorem hpExp818947 : ¬ 818947 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 818947 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp818959 : Nat.Prime 818959 := by norm_num
theorem hc1818959 : (K28Cubic.c1 : ZMod 818959) ≠ 0 := by decide
theorem hpExp818959 : ¬ 818959 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 818959 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp818969 : Nat.Prime 818969 := by norm_num
theorem hc1818969 : (K28Cubic.c1 : ZMod 818969) ≠ 0 := by decide
theorem hpExp818969 : ¬ 818969 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 818969 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp819001 : Nat.Prime 819001 := by norm_num
theorem hc1819001 : (K28Cubic.c1 : ZMod 819001) ≠ 0 := by decide
theorem hpExp819001 : ¬ 819001 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 819001 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp819017 : Nat.Prime 819017 := by norm_num
theorem hc1819017 : (K28Cubic.c1 : ZMod 819017) ≠ 0 := by decide
theorem hpExp819017 : ¬ 819017 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 819017 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp819029 : Nat.Prime 819029 := by norm_num
theorem hc1819029 : (K28Cubic.c1 : ZMod 819029) ≠ 0 := by decide
theorem hpExp819029 : ¬ 819029 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 819029 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp819031 : Nat.Prime 819031 := by norm_num
theorem hc1819031 : (K28Cubic.c1 : ZMod 819031) ≠ 0 := by decide
theorem hpExp819031 : ¬ 819031 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 819031 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp819037 : Nat.Prime 819037 := by norm_num
theorem hc1819037 : (K28Cubic.c1 : ZMod 819037) ≠ 0 := by decide
theorem hpExp819037 : ¬ 819037 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 819037 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp819061 : Nat.Prime 819061 := by norm_num
theorem hc1819061 : (K28Cubic.c1 : ZMod 819061) ≠ 0 := by decide
theorem hpExp819061 : ¬ 819061 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 819061 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp819073 : Nat.Prime 819073 := by norm_num
theorem hc1819073 : (K28Cubic.c1 : ZMod 819073) ≠ 0 := by decide
theorem hpExp819073 : ¬ 819073 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 819073 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp819101 : Nat.Prime 819101 := by norm_num
theorem hc1819101 : (K28Cubic.c1 : ZMod 819101) ≠ 0 := by decide
theorem hpExp819101 : ¬ 819101 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 819101 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp819131 : Nat.Prime 819131 := by norm_num
theorem hc1819131 : (K28Cubic.c1 : ZMod 819131) ≠ 0 := by decide
theorem hpExp819131 : ¬ 819131 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 819131 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp819149 : Nat.Prime 819149 := by norm_num
theorem hc1819149 : (K28Cubic.c1 : ZMod 819149) ≠ 0 := by decide
theorem hpExp819149 : ¬ 819149 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 819149 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp819157 : Nat.Prime 819157 := by norm_num
theorem hc1819157 : (K28Cubic.c1 : ZMod 819157) ≠ 0 := by decide
theorem hpExp819157 : ¬ 819157 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 819157 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp819167 : Nat.Prime 819167 := by norm_num
theorem hc1819167 : (K28Cubic.c1 : ZMod 819167) ≠ 0 := by decide
theorem hpExp819167 : ¬ 819167 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 819167 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp819173 : Nat.Prime 819173 := by norm_num
theorem hc1819173 : (K28Cubic.c1 : ZMod 819173) ≠ 0 := by decide
theorem hpExp819173 : ¬ 819173 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 819173 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp819187 : Nat.Prime 819187 := by norm_num
theorem hc1819187 : (K28Cubic.c1 : ZMod 819187) ≠ 0 := by decide
theorem hpExp819187 : ¬ 819187 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 819187 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp819229 : Nat.Prime 819229 := by norm_num
theorem hc1819229 : (K28Cubic.c1 : ZMod 819229) ≠ 0 := by decide
theorem hpExp819229 : ¬ 819229 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 819229 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp819239 : Nat.Prime 819239 := by norm_num
theorem hc1819239 : (K28Cubic.c1 : ZMod 819239) ≠ 0 := by decide
theorem hpExp819239 : ¬ 819239 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 819239 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp819241 : Nat.Prime 819241 := by norm_num
theorem hc1819241 : (K28Cubic.c1 : ZMod 819241) ≠ 0 := by decide
theorem hpExp819241 : ¬ 819241 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 819241 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp819251 : Nat.Prime 819251 := by norm_num
theorem hc1819251 : (K28Cubic.c1 : ZMod 819251) ≠ 0 := by decide
theorem hpExp819251 : ¬ 819251 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 819251 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp819253 : Nat.Prime 819253 := by norm_num
theorem hc1819253 : (K28Cubic.c1 : ZMod 819253) ≠ 0 := by decide
theorem hpExp819253 : ¬ 819253 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 819253 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp819263 : Nat.Prime 819263 := by norm_num
theorem hc1819263 : (K28Cubic.c1 : ZMod 819263) ≠ 0 := by decide
theorem hpExp819263 : ¬ 819263 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 819263 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp819271 : Nat.Prime 819271 := by norm_num
theorem hc1819271 : (K28Cubic.c1 : ZMod 819271) ≠ 0 := by decide
theorem hpExp819271 : ¬ 819271 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 819271 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp819289 : Nat.Prime 819289 := by norm_num
theorem hc1819289 : (K28Cubic.c1 : ZMod 819289) ≠ 0 := by decide
theorem hpExp819289 : ¬ 819289 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 819289 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp819311 : Nat.Prime 819311 := by norm_num
theorem hc1819311 : (K28Cubic.c1 : ZMod 819311) ≠ 0 := by decide
theorem hpExp819311 : ¬ 819311 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 819311 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp819317 : Nat.Prime 819317 := by norm_num
theorem hc1819317 : (K28Cubic.c1 : ZMod 819317) ≠ 0 := by decide
theorem hpExp819317 : ¬ 819317 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 819317 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp819367 : Nat.Prime 819367 := by norm_num
theorem hc1819367 : (K28Cubic.c1 : ZMod 819367) ≠ 0 := by decide
theorem hpExp819367 : ¬ 819367 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 819367 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp819373 : Nat.Prime 819373 := by norm_num
theorem hc1819373 : (K28Cubic.c1 : ZMod 819373) ≠ 0 := by decide
theorem hpExp819373 : ¬ 819373 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 819373 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp819389 : Nat.Prime 819389 := by norm_num
theorem hc1819389 : (K28Cubic.c1 : ZMod 819389) ≠ 0 := by decide
theorem hpExp819389 : ¬ 819389 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 819389 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp819409 : Nat.Prime 819409 := by norm_num
theorem hc1819409 : (K28Cubic.c1 : ZMod 819409) ≠ 0 := by decide
theorem hpExp819409 : ¬ 819409 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 819409 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp819419 : Nat.Prime 819419 := by norm_num
theorem hc1819419 : (K28Cubic.c1 : ZMod 819419) ≠ 0 := by decide
theorem hpExp819419 : ¬ 819419 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 819419 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp819437 : Nat.Prime 819437 := by norm_num
theorem hc1819437 : (K28Cubic.c1 : ZMod 819437) ≠ 0 := by decide
theorem hpExp819437 : ¬ 819437 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 819437 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp819443 : Nat.Prime 819443 := by norm_num
theorem hc1819443 : (K28Cubic.c1 : ZMod 819443) ≠ 0 := by decide
theorem hpExp819443 : ¬ 819443 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 819443 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp819449 : Nat.Prime 819449 := by norm_num
theorem hc1819449 : (K28Cubic.c1 : ZMod 819449) ≠ 0 := by decide
theorem hpExp819449 : ¬ 819449 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 819449 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp819457 : Nat.Prime 819457 := by norm_num
theorem hc1819457 : (K28Cubic.c1 : ZMod 819457) ≠ 0 := by decide
theorem hpExp819457 : ¬ 819457 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 819457 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp819473 : Nat.Prime 819473 := by norm_num
theorem hc1819473 : (K28Cubic.c1 : ZMod 819473) ≠ 0 := by decide
theorem hpExp819473 : ¬ 819473 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 819473 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp819487 : Nat.Prime 819487 := by norm_num
theorem hc1819487 : (K28Cubic.c1 : ZMod 819487) ≠ 0 := by decide
theorem hpExp819487 : ¬ 819487 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 819487 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp819491 : Nat.Prime 819491 := by norm_num
theorem hc1819491 : (K28Cubic.c1 : ZMod 819491) ≠ 0 := by decide
theorem hpExp819491 : ¬ 819491 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 819491 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp819493 : Nat.Prime 819493 := by norm_num
theorem hc1819493 : (K28Cubic.c1 : ZMod 819493) ≠ 0 := by decide
theorem hpExp819493 : ¬ 819493 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 819493 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp819509 : Nat.Prime 819509 := by norm_num
theorem hc1819509 : (K28Cubic.c1 : ZMod 819509) ≠ 0 := by decide
theorem hpExp819509 : ¬ 819509 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 819509 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp819523 : Nat.Prime 819523 := by norm_num
theorem hc1819523 : (K28Cubic.c1 : ZMod 819523) ≠ 0 := by decide
theorem hpExp819523 : ¬ 819523 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 819523 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp819563 : Nat.Prime 819563 := by norm_num
theorem hc1819563 : (K28Cubic.c1 : ZMod 819563) ≠ 0 := by decide
theorem hpExp819563 : ¬ 819563 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 819563 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp819583 : Nat.Prime 819583 := by norm_num
theorem hc1819583 : (K28Cubic.c1 : ZMod 819583) ≠ 0 := by decide
theorem hpExp819583 : ¬ 819583 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 819583 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp819593 : Nat.Prime 819593 := by norm_num
theorem hc1819593 : (K28Cubic.c1 : ZMod 819593) ≠ 0 := by decide
theorem hpExp819593 : ¬ 819593 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 819593 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp819607 : Nat.Prime 819607 := by norm_num
theorem hc1819607 : (K28Cubic.c1 : ZMod 819607) ≠ 0 := by decide
theorem hpExp819607 : ¬ 819607 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 819607 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp819617 : Nat.Prime 819617 := by norm_num
theorem hc1819617 : (K28Cubic.c1 : ZMod 819617) ≠ 0 := by decide
theorem hpExp819617 : ¬ 819617 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 819617 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp819629 : Nat.Prime 819629 := by norm_num
theorem hc1819629 : (K28Cubic.c1 : ZMod 819629) ≠ 0 := by decide
theorem hpExp819629 : ¬ 819629 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 819629 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp819647 : Nat.Prime 819647 := by norm_num
theorem hc1819647 : (K28Cubic.c1 : ZMod 819647) ≠ 0 := by decide
theorem hpExp819647 : ¬ 819647 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 819647 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp819673 : Nat.Prime 819673 := by norm_num
theorem hc1819673 : (K28Cubic.c1 : ZMod 819673) ≠ 0 := by decide
theorem hpExp819673 : ¬ 819673 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 819673 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp819691 : Nat.Prime 819691 := by norm_num
theorem hc1819691 : (K28Cubic.c1 : ZMod 819691) ≠ 0 := by decide
theorem hpExp819691 : ¬ 819691 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 819691 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp819701 : Nat.Prime 819701 := by norm_num
theorem hc1819701 : (K28Cubic.c1 : ZMod 819701) ≠ 0 := by decide
theorem hpExp819701 : ¬ 819701 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 819701 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp819719 : Nat.Prime 819719 := by norm_num
theorem hc1819719 : (K28Cubic.c1 : ZMod 819719) ≠ 0 := by decide
theorem hpExp819719 : ¬ 819719 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 819719 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp819761 : Nat.Prime 819761 := by norm_num
theorem hc1819761 : (K28Cubic.c1 : ZMod 819761) ≠ 0 := by decide
theorem hpExp819761 : ¬ 819761 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 819761 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp819769 : Nat.Prime 819769 := by norm_num
theorem hc1819769 : (K28Cubic.c1 : ZMod 819769) ≠ 0 := by decide
theorem hpExp819769 : ¬ 819769 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 819769 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp819773 : Nat.Prime 819773 := by norm_num
theorem hc1819773 : (K28Cubic.c1 : ZMod 819773) ≠ 0 := by decide
theorem hpExp819773 : ¬ 819773 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 819773 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp819787 : Nat.Prime 819787 := by norm_num
theorem hc1819787 : (K28Cubic.c1 : ZMod 819787) ≠ 0 := by decide
theorem hpExp819787 : ¬ 819787 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 819787 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp819811 : Nat.Prime 819811 := by norm_num
theorem hc1819811 : (K28Cubic.c1 : ZMod 819811) ≠ 0 := by decide
theorem hpExp819811 : ¬ 819811 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 819811 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp819823 : Nat.Prime 819823 := by norm_num
theorem hc1819823 : (K28Cubic.c1 : ZMod 819823) ≠ 0 := by decide
theorem hpExp819823 : ¬ 819823 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 819823 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp819827 : Nat.Prime 819827 := by norm_num
theorem hc1819827 : (K28Cubic.c1 : ZMod 819827) ≠ 0 := by decide
theorem hpExp819827 : ¬ 819827 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 819827 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp819829 : Nat.Prime 819829 := by norm_num
theorem hc1819829 : (K28Cubic.c1 : ZMod 819829) ≠ 0 := by decide
theorem hpExp819829 : ¬ 819829 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 819829 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp819853 : Nat.Prime 819853 := by norm_num
theorem hc1819853 : (K28Cubic.c1 : ZMod 819853) ≠ 0 := by decide
theorem hpExp819853 : ¬ 819853 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 819853 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp819899 : Nat.Prime 819899 := by norm_num
theorem hc1819899 : (K28Cubic.c1 : ZMod 819899) ≠ 0 := by decide
theorem hpExp819899 : ¬ 819899 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 819899 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp819913 : Nat.Prime 819913 := by norm_num
theorem hc1819913 : (K28Cubic.c1 : ZMod 819913) ≠ 0 := by decide
theorem hpExp819913 : ¬ 819913 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 819913 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp819937 : Nat.Prime 819937 := by norm_num
theorem hc1819937 : (K28Cubic.c1 : ZMod 819937) ≠ 0 := by decide
theorem hpExp819937 : ¬ 819937 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 819937 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp819989 : Nat.Prime 819989 := by norm_num
theorem hc1819989 : (K28Cubic.c1 : ZMod 819989) ≠ 0 := by decide
theorem hpExp819989 : ¬ 819989 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 819989 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp820037 : Nat.Prime 820037 := by norm_num
theorem hc1820037 : (K28Cubic.c1 : ZMod 820037) ≠ 0 := by decide
theorem hpExp820037 : ¬ 820037 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 820037 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp820073 : Nat.Prime 820073 := by norm_num
theorem hc1820073 : (K28Cubic.c1 : ZMod 820073) ≠ 0 := by decide
theorem hpExp820073 : ¬ 820073 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 820073 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp820093 : Nat.Prime 820093 := by norm_num
theorem hc1820093 : (K28Cubic.c1 : ZMod 820093) ≠ 0 := by decide
theorem hpExp820093 : ¬ 820093 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 820093 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp820117 : Nat.Prime 820117 := by norm_num
theorem hc1820117 : (K28Cubic.c1 : ZMod 820117) ≠ 0 := by decide
theorem hpExp820117 : ¬ 820117 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 820117 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp820133 : Nat.Prime 820133 := by norm_num
theorem hc1820133 : (K28Cubic.c1 : ZMod 820133) ≠ 0 := by decide
theorem hpExp820133 : ¬ 820133 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 820133 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp820163 : Nat.Prime 820163 := by norm_num
theorem hc1820163 : (K28Cubic.c1 : ZMod 820163) ≠ 0 := by decide
theorem hpExp820163 : ¬ 820163 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 820163 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp820177 : Nat.Prime 820177 := by norm_num
theorem hc1820177 : (K28Cubic.c1 : ZMod 820177) ≠ 0 := by decide
theorem hpExp820177 : ¬ 820177 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 820177 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp820187 : Nat.Prime 820187 := by norm_num
theorem hc1820187 : (K28Cubic.c1 : ZMod 820187) ≠ 0 := by decide
theorem hpExp820187 : ¬ 820187 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 820187 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp820201 : Nat.Prime 820201 := by norm_num
theorem hc1820201 : (K28Cubic.c1 : ZMod 820201) ≠ 0 := by decide
theorem hpExp820201 : ¬ 820201 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 820201 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp820223 : Nat.Prime 820223 := by norm_num
theorem hc1820223 : (K28Cubic.c1 : ZMod 820223) ≠ 0 := by decide
theorem hpExp820223 : ¬ 820223 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 820223 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp820243 : Nat.Prime 820243 := by norm_num
theorem hc1820243 : (K28Cubic.c1 : ZMod 820243) ≠ 0 := by decide
theorem hpExp820243 : ¬ 820243 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 820243 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp820271 : Nat.Prime 820271 := by norm_num
theorem hc1820271 : (K28Cubic.c1 : ZMod 820271) ≠ 0 := by decide
theorem hpExp820271 : ¬ 820271 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 820271 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp820273 : Nat.Prime 820273 := by norm_num
theorem hc1820273 : (K28Cubic.c1 : ZMod 820273) ≠ 0 := by decide
theorem hpExp820273 : ¬ 820273 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 820273 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp820279 : Nat.Prime 820279 := by norm_num
theorem hc1820279 : (K28Cubic.c1 : ZMod 820279) ≠ 0 := by decide
theorem hpExp820279 : ¬ 820279 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 820279 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp820319 : Nat.Prime 820319 := by norm_num
theorem hc1820319 : (K28Cubic.c1 : ZMod 820319) ≠ 0 := by decide
theorem hpExp820319 : ¬ 820319 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 820319 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp820331 : Nat.Prime 820331 := by norm_num
theorem hc1820331 : (K28Cubic.c1 : ZMod 820331) ≠ 0 := by decide
theorem hpExp820331 : ¬ 820331 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 820331 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp820333 : Nat.Prime 820333 := by norm_num
theorem hc1820333 : (K28Cubic.c1 : ZMod 820333) ≠ 0 := by decide
theorem hpExp820333 : ¬ 820333 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 820333 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp820343 : Nat.Prime 820343 := by norm_num
theorem hc1820343 : (K28Cubic.c1 : ZMod 820343) ≠ 0 := by decide
theorem hpExp820343 : ¬ 820343 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 820343 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp820361 : Nat.Prime 820361 := by norm_num
theorem hc1820361 : (K28Cubic.c1 : ZMod 820361) ≠ 0 := by decide
theorem hpExp820361 : ¬ 820361 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 820361 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp820367 : Nat.Prime 820367 := by norm_num
theorem hc1820367 : (K28Cubic.c1 : ZMod 820367) ≠ 0 := by decide
theorem hpExp820367 : ¬ 820367 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 820367 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp820399 : Nat.Prime 820399 := by norm_num
theorem hc1820399 : (K28Cubic.c1 : ZMod 820399) ≠ 0 := by decide
theorem hpExp820399 : ¬ 820399 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 820399 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp820429 : Nat.Prime 820429 := by norm_num
theorem hc1820429 : (K28Cubic.c1 : ZMod 820429) ≠ 0 := by decide
theorem hpExp820429 : ¬ 820429 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 820429 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp820481 : Nat.Prime 820481 := by norm_num
theorem hc1820481 : (K28Cubic.c1 : ZMod 820481) ≠ 0 := by decide
theorem hpExp820481 : ¬ 820481 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 820481 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp820489 : Nat.Prime 820489 := by norm_num
theorem hc1820489 : (K28Cubic.c1 : ZMod 820489) ≠ 0 := by decide
theorem hpExp820489 : ¬ 820489 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 820489 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp820537 : Nat.Prime 820537 := by norm_num
theorem hc1820537 : (K28Cubic.c1 : ZMod 820537) ≠ 0 := by decide
theorem hpExp820537 : ¬ 820537 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 820537 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp820559 : Nat.Prime 820559 := by norm_num
theorem hc1820559 : (K28Cubic.c1 : ZMod 820559) ≠ 0 := by decide
theorem hpExp820559 : ¬ 820559 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 820559 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp820577 : Nat.Prime 820577 := by norm_num
theorem hc1820577 : (K28Cubic.c1 : ZMod 820577) ≠ 0 := by decide
theorem hpExp820577 : ¬ 820577 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 820577 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp820597 : Nat.Prime 820597 := by norm_num
theorem hc1820597 : (K28Cubic.c1 : ZMod 820597) ≠ 0 := by decide
theorem hpExp820597 : ¬ 820597 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 820597 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp820609 : Nat.Prime 820609 := by norm_num
theorem hc1820609 : (K28Cubic.c1 : ZMod 820609) ≠ 0 := by decide
theorem hpExp820609 : ¬ 820609 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 820609 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp820643 : Nat.Prime 820643 := by norm_num
theorem hc1820643 : (K28Cubic.c1 : ZMod 820643) ≠ 0 := by decide
theorem hpExp820643 : ¬ 820643 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 820643 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp820649 : Nat.Prime 820649 := by norm_num
theorem hc1820649 : (K28Cubic.c1 : ZMod 820649) ≠ 0 := by decide
theorem hpExp820649 : ¬ 820649 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 820649 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp820657 : Nat.Prime 820657 := by norm_num
theorem hc1820657 : (K28Cubic.c1 : ZMod 820657) ≠ 0 := by decide
theorem hpExp820657 : ¬ 820657 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 820657 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp820681 : Nat.Prime 820681 := by norm_num
theorem hc1820681 : (K28Cubic.c1 : ZMod 820681) ≠ 0 := by decide
theorem hpExp820681 : ¬ 820681 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 820681 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp820691 : Nat.Prime 820691 := by norm_num
theorem hc1820691 : (K28Cubic.c1 : ZMod 820691) ≠ 0 := by decide
theorem hpExp820691 : ¬ 820691 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 820691 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp820723 : Nat.Prime 820723 := by norm_num
theorem hc1820723 : (K28Cubic.c1 : ZMod 820723) ≠ 0 := by decide
theorem hpExp820723 : ¬ 820723 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 820723 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp820733 : Nat.Prime 820733 := by norm_num
theorem hc1820733 : (K28Cubic.c1 : ZMod 820733) ≠ 0 := by decide
theorem hpExp820733 : ¬ 820733 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 820733 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp820747 : Nat.Prime 820747 := by norm_num
theorem hc1820747 : (K28Cubic.c1 : ZMod 820747) ≠ 0 := by decide
theorem hpExp820747 : ¬ 820747 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 820747 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp820753 : Nat.Prime 820753 := by norm_num
theorem hc1820753 : (K28Cubic.c1 : ZMod 820753) ≠ 0 := by decide
theorem hpExp820753 : ¬ 820753 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 820753 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp820763 : Nat.Prime 820763 := by norm_num
theorem hc1820763 : (K28Cubic.c1 : ZMod 820763) ≠ 0 := by decide
theorem hpExp820763 : ¬ 820763 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 820763 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp820789 : Nat.Prime 820789 := by norm_num
theorem hc1820789 : (K28Cubic.c1 : ZMod 820789) ≠ 0 := by decide
theorem hpExp820789 : ¬ 820789 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 820789 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp820793 : Nat.Prime 820793 := by norm_num
theorem hc1820793 : (K28Cubic.c1 : ZMod 820793) ≠ 0 := by decide
theorem hpExp820793 : ¬ 820793 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 820793 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp820873 : Nat.Prime 820873 := by norm_num
theorem hc1820873 : (K28Cubic.c1 : ZMod 820873) ≠ 0 := by decide
theorem hpExp820873 : ¬ 820873 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 820873 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp820891 : Nat.Prime 820891 := by norm_num
theorem hc1820891 : (K28Cubic.c1 : ZMod 820891) ≠ 0 := by decide
theorem hpExp820891 : ¬ 820891 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 820891 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp820901 : Nat.Prime 820901 := by norm_num
theorem hc1820901 : (K28Cubic.c1 : ZMod 820901) ≠ 0 := by decide
theorem hpExp820901 : ¬ 820901 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 820901 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp820907 : Nat.Prime 820907 := by norm_num
theorem hc1820907 : (K28Cubic.c1 : ZMod 820907) ≠ 0 := by decide
theorem hpExp820907 : ¬ 820907 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 820907 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp820909 : Nat.Prime 820909 := by norm_num
theorem hc1820909 : (K28Cubic.c1 : ZMod 820909) ≠ 0 := by decide
theorem hpExp820909 : ¬ 820909 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 820909 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp820927 : Nat.Prime 820927 := by norm_num
theorem hc1820927 : (K28Cubic.c1 : ZMod 820927) ≠ 0 := by decide
theorem hpExp820927 : ¬ 820927 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 820927 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp820957 : Nat.Prime 820957 := by norm_num
theorem hc1820957 : (K28Cubic.c1 : ZMod 820957) ≠ 0 := by decide
theorem hpExp820957 : ¬ 820957 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 820957 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp820969 : Nat.Prime 820969 := by norm_num
theorem hc1820969 : (K28Cubic.c1 : ZMod 820969) ≠ 0 := by decide
theorem hpExp820969 : ¬ 820969 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 820969 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp820991 : Nat.Prime 820991 := by norm_num
theorem hc1820991 : (K28Cubic.c1 : ZMod 820991) ≠ 0 := by decide
theorem hpExp820991 : ¬ 820991 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 820991 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp820997 : Nat.Prime 820997 := by norm_num
theorem hc1820997 : (K28Cubic.c1 : ZMod 820997) ≠ 0 := by decide
theorem hpExp820997 : ¬ 820997 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 820997 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp821003 : Nat.Prime 821003 := by norm_num
theorem hc1821003 : (K28Cubic.c1 : ZMod 821003) ≠ 0 := by decide
theorem hpExp821003 : ¬ 821003 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 821003 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp821027 : Nat.Prime 821027 := by norm_num
theorem hc1821027 : (K28Cubic.c1 : ZMod 821027) ≠ 0 := by decide
theorem hpExp821027 : ¬ 821027 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 821027 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block65024

/-- Raw-root certificates 65024 through 65279; original columns are stored explicitly. -/
def cert65024 : Fin 256 → RootCert := ![
  { original := ⟨65041, by norm_num⟩, p := 817913, hp := Block65024.hp817913, r := 41921, t := 691977, hrt := by decide, hc1 := Block65024.hc1817913, hpExp := Block65024.hpExp817913, ht := by decide },
  { original := ⟨65042, by norm_num⟩, p := 817919, hp := Block65024.hp817919, r := 650950, t := 58226, hrt := by decide, hc1 := Block65024.hc1817919, hpExp := Block65024.hpExp817919, ht := by decide },
  { original := ⟨65043, by norm_num⟩, p := 817933, hp := Block65024.hp817933, r := 220352, t := 668344, hrt := by decide, hc1 := Block65024.hc1817933, hpExp := Block65024.hpExp817933, ht := by decide },
  { original := ⟨65044, by norm_num⟩, p := 817933, hp := Block65024.hp817933, r := 505134, t := 333467, hrt := by decide, hc1 := Block65024.hc1817933, hpExp := Block65024.hpExp817933, ht := by decide },
  { original := ⟨65045, by norm_num⟩, p := 817933, hp := Block65024.hp817933, r := 535058, t := 634055, hrt := by decide, hc1 := Block65024.hc1817933, hpExp := Block65024.hpExp817933, ht := by decide },
  { original := ⟨65046, by norm_num⟩, p := 817951, hp := Block65024.hp817951, r := 742041, t := 620325, hrt := by decide, hc1 := Block65024.hc1817951, hpExp := Block65024.hpExp817951, ht := by decide },
  { original := ⟨65047, by norm_num⟩, p := 817987, hp := Block65024.hp817987, r := 404207, t := 724591, hrt := by decide, hc1 := Block65024.hc1817987, hpExp := Block65024.hpExp817987, ht := by decide },
  { original := ⟨65048, by norm_num⟩, p := 818011, hp := Block65024.hp818011, r := 180772, t := 14622, hrt := by decide, hc1 := Block65024.hc1818011, hpExp := Block65024.hpExp818011, ht := by decide },
  { original := ⟨65049, by norm_num⟩, p := 818021, hp := Block65024.hp818021, r := 575697, t := 800026, hrt := by decide, hc1 := Block65024.hc1818021, hpExp := Block65024.hpExp818021, ht := by decide },
  { original := ⟨65050, by norm_num⟩, p := 818093, hp := Block65024.hp818093, r := 665398, t := 158952, hrt := by decide, hc1 := Block65024.hc1818093, hpExp := Block65024.hpExp818093, ht := by decide },
  { original := ⟨65051, by norm_num⟩, p := 818099, hp := Block65024.hp818099, r := 17731, t := 216323, hrt := by decide, hc1 := Block65024.hc1818099, hpExp := Block65024.hpExp818099, ht := by decide },
  { original := ⟨65052, by norm_num⟩, p := 818101, hp := Block65024.hp818101, r := 319898, t := 272761, hrt := by decide, hc1 := Block65024.hc1818101, hpExp := Block65024.hpExp818101, ht := by decide },
  { original := ⟨65053, by norm_num⟩, p := 818113, hp := Block65024.hp818113, r := 17945, t := 349234, hrt := by decide, hc1 := Block65024.hc1818113, hpExp := Block65024.hpExp818113, ht := by decide },
  { original := ⟨65054, by norm_num⟩, p := 818123, hp := Block65024.hp818123, r := 804955, t := 556106, hrt := by decide, hc1 := Block65024.hc1818123, hpExp := Block65024.hpExp818123, ht := by decide },
  { original := ⟨65055, by norm_num⟩, p := 818171, hp := Block65024.hp818171, r := 745679, t := 783128, hrt := by decide, hc1 := Block65024.hc1818171, hpExp := Block65024.hpExp818171, ht := by decide },
  { original := ⟨65056, by norm_num⟩, p := 818219, hp := Block65024.hp818219, r := 204554, t := 138892, hrt := by decide, hc1 := Block65024.hc1818219, hpExp := Block65024.hpExp818219, ht := by decide },
  { original := ⟨65057, by norm_num⟩, p := 818219, hp := Block65024.hp818219, r := 248155, t := 420998, hrt := by decide, hc1 := Block65024.hc1818219, hpExp := Block65024.hpExp818219, ht := by decide },
  { original := ⟨65058, by norm_num⟩, p := 818219, hp := Block65024.hp818219, r := 573976, t := 258329, hrt := by decide, hc1 := Block65024.hc1818219, hpExp := Block65024.hpExp818219, ht := by decide },
  { original := ⟨65059, by norm_num⟩, p := 818239, hp := Block65024.hp818239, r := 351061, t := 584937, hrt := by decide, hc1 := Block65024.hc1818239, hpExp := Block65024.hpExp818239, ht := by decide },
  { original := ⟨65060, by norm_num⟩, p := 818239, hp := Block65024.hp818239, r := 708116, t := 768361, hrt := by decide, hc1 := Block65024.hc1818239, hpExp := Block65024.hpExp818239, ht := by decide },
  { original := ⟨65061, by norm_num⟩, p := 818239, hp := Block65024.hp818239, r := 768314, t := 283180, hrt := by decide, hc1 := Block65024.hc1818239, hpExp := Block65024.hpExp818239, ht := by decide },
  { original := ⟨65062, by norm_num⟩, p := 818249, hp := Block65024.hp818249, r := 271135, t := 557677, hrt := by decide, hc1 := Block65024.hc1818249, hpExp := Block65024.hpExp818249, ht := by decide },
  { original := ⟨65063, by norm_num⟩, p := 818281, hp := Block65024.hp818281, r := 368379, t := 646080, hrt := by decide, hc1 := Block65024.hc1818281, hpExp := Block65024.hpExp818281, ht := by decide },
  { original := ⟨65064, by norm_num⟩, p := 818287, hp := Block65024.hp818287, r := 726209, t := 433333, hrt := by decide, hc1 := Block65024.hc1818287, hpExp := Block65024.hpExp818287, ht := by decide },
  { original := ⟨65065, by norm_num⟩, p := 818291, hp := Block65024.hp818291, r := 792432, t := 383981, hrt := by decide, hc1 := Block65024.hc1818291, hpExp := Block65024.hpExp818291, ht := by decide },
  { original := ⟨65066, by norm_num⟩, p := 818309, hp := Block65024.hp818309, r := 38562, t := 468446, hrt := by decide, hc1 := Block65024.hc1818309, hpExp := Block65024.hpExp818309, ht := by decide },
  { original := ⟨65067, by norm_num⟩, p := 818309, hp := Block65024.hp818309, r := 254703, t := 663119, hrt := by decide, hc1 := Block65024.hc1818309, hpExp := Block65024.hpExp818309, ht := by decide },
  { original := ⟨65068, by norm_num⟩, p := 818309, hp := Block65024.hp818309, r := 277645, t := 505053, hrt := by decide, hc1 := Block65024.hc1818309, hpExp := Block65024.hpExp818309, ht := by decide },
  { original := ⟨65069, by norm_num⟩, p := 818339, hp := Block65024.hp818339, r := 98665, t := 536720, hrt := by decide, hc1 := Block65024.hc1818339, hpExp := Block65024.hpExp818339, ht := by decide },
  { original := ⟨65070, by norm_num⟩, p := 818339, hp := Block65024.hp818339, r := 98748, t := 228535, hrt := by decide, hc1 := Block65024.hc1818339, hpExp := Block65024.hpExp818339, ht := by decide },
  { original := ⟨65071, by norm_num⟩, p := 818339, hp := Block65024.hp818339, r := 732768, t := 53084, hrt := by decide, hc1 := Block65024.hc1818339, hpExp := Block65024.hpExp818339, ht := by decide },
  { original := ⟨65072, by norm_num⟩, p := 818347, hp := Block65024.hp818347, r := 722026, t := 580047, hrt := by decide, hc1 := Block65024.hc1818347, hpExp := Block65024.hpExp818347, ht := by decide },
  { original := ⟨65073, by norm_num⟩, p := 818353, hp := Block65024.hp818353, r := 294461, t := 283112, hrt := by decide, hc1 := Block65024.hc1818353, hpExp := Block65024.hpExp818353, ht := by decide },
  { original := ⟨65074, by norm_num⟩, p := 818353, hp := Block65024.hp818353, r := 327286, t := 296970, hrt := by decide, hc1 := Block65024.hc1818353, hpExp := Block65024.hpExp818353, ht := by decide },
  { original := ⟨65075, by norm_num⟩, p := 818353, hp := Block65024.hp818353, r := 460776, t := 238271, hrt := by decide, hc1 := Block65024.hc1818353, hpExp := Block65024.hpExp818353, ht := by decide },
  { original := ⟨65076, by norm_num⟩, p := 818359, hp := Block65024.hp818359, r := 8359, t := 352608, hrt := by decide, hc1 := Block65024.hc1818359, hpExp := Block65024.hpExp818359, ht := by decide },
  { original := ⟨65077, by norm_num⟩, p := 818359, hp := Block65024.hp818359, r := 578609, t := 593433, hrt := by decide, hc1 := Block65024.hc1818359, hpExp := Block65024.hpExp818359, ht := by decide },
  { original := ⟨65078, by norm_num⟩, p := 818359, hp := Block65024.hp818359, r := 629536, t := 690677, hrt := by decide, hc1 := Block65024.hc1818359, hpExp := Block65024.hpExp818359, ht := by decide },
  { original := ⟨65079, by norm_num⟩, p := 818371, hp := Block65024.hp818371, r := 588573, t := 530264, hrt := by decide, hc1 := Block65024.hc1818371, hpExp := Block65024.hpExp818371, ht := by decide },
  { original := ⟨65080, by norm_num⟩, p := 818383, hp := Block65024.hp818383, r := 475314, t := 197600, hrt := by decide, hc1 := Block65024.hc1818383, hpExp := Block65024.hpExp818383, ht := by decide },
  { original := ⟨65081, by norm_num⟩, p := 818393, hp := Block65024.hp818393, r := 104836, t := 804320, hrt := by decide, hc1 := Block65024.hc1818393, hpExp := Block65024.hpExp818393, ht := by decide },
  { original := ⟨65082, by norm_num⟩, p := 818393, hp := Block65024.hp818393, r := 546236, t := 132675, hrt := by decide, hc1 := Block65024.hc1818393, hpExp := Block65024.hpExp818393, ht := by decide },
  { original := ⟨65083, by norm_num⟩, p := 818393, hp := Block65024.hp818393, r := 815207, t := 699791, hrt := by decide, hc1 := Block65024.hc1818393, hpExp := Block65024.hpExp818393, ht := by decide },
  { original := ⟨65084, by norm_num⟩, p := 818429, hp := Block65024.hp818429, r := 239770, t := 171777, hrt := by decide, hc1 := Block65024.hc1818429, hpExp := Block65024.hpExp818429, ht := by decide },
  { original := ⟨65085, by norm_num⟩, p := 818509, hp := Block65024.hp818509, r := 10577, t := 536775, hrt := by decide, hc1 := Block65024.hc1818509, hpExp := Block65024.hpExp818509, ht := by decide },
  { original := ⟨65086, by norm_num⟩, p := 818509, hp := Block65024.hp818509, r := 481742, t := 476853, hrt := by decide, hc1 := Block65024.hc1818509, hpExp := Block65024.hpExp818509, ht := by decide },
  { original := ⟨65087, by norm_num⟩, p := 818509, hp := Block65024.hp818509, r := 578844, t := 623390, hrt := by decide, hc1 := Block65024.hc1818509, hpExp := Block65024.hpExp818509, ht := by decide },
  { original := ⟨65088, by norm_num⟩, p := 818561, hp := Block65024.hp818561, r := 86483, t := 693127, hrt := by decide, hc1 := Block65024.hc1818561, hpExp := Block65024.hpExp818561, ht := by decide },
  { original := ⟨65089, by norm_num⟩, p := 818569, hp := Block65024.hp818569, r := 582236, t := 39743, hrt := by decide, hc1 := Block65024.hc1818569, hpExp := Block65024.hpExp818569, ht := by decide },
  { original := ⟨65090, by norm_num⟩, p := 818579, hp := Block65024.hp818579, r := 429921, t := 407250, hrt := by decide, hc1 := Block65024.hc1818579, hpExp := Block65024.hpExp818579, ht := by decide },
  { original := ⟨65091, by norm_num⟩, p := 818603, hp := Block65024.hp818603, r := 208145, t := 383789, hrt := by decide, hc1 := Block65024.hc1818603, hpExp := Block65024.hpExp818603, ht := by decide },
  { original := ⟨65092, by norm_num⟩, p := 818659, hp := Block65024.hp818659, r := 154099, t := 31201, hrt := by decide, hc1 := Block65024.hc1818659, hpExp := Block65024.hpExp818659, ht := by decide },
  { original := ⟨65093, by norm_num⟩, p := 818683, hp := Block65024.hp818683, r := 130722, t := 44943, hrt := by decide, hc1 := Block65024.hc1818683, hpExp := Block65024.hpExp818683, ht := by decide },
  { original := ⟨65094, by norm_num⟩, p := 818683, hp := Block65024.hp818683, r := 319684, t := 354625, hrt := by decide, hc1 := Block65024.hc1818683, hpExp := Block65024.hpExp818683, ht := by decide },
  { original := ⟨65095, by norm_num⟩, p := 818683, hp := Block65024.hp818683, r := 386634, t := 419115, hrt := by decide, hc1 := Block65024.hc1818683, hpExp := Block65024.hpExp818683, ht := by decide },
  { original := ⟨65096, by norm_num⟩, p := 818687, hp := Block65024.hp818687, r := 463497, t := 448547, hrt := by decide, hc1 := Block65024.hc1818687, hpExp := Block65024.hpExp818687, ht := by decide },
  { original := ⟨65097, by norm_num⟩, p := 818689, hp := Block65024.hp818689, r := 141622, t := 689051, hrt := by decide, hc1 := Block65024.hc1818689, hpExp := Block65024.hpExp818689, ht := by decide },
  { original := ⟨65098, by norm_num⟩, p := 818689, hp := Block65024.hp818689, r := 657853, t := 149526, hrt := by decide, hc1 := Block65024.hc1818689, hpExp := Block65024.hpExp818689, ht := by decide },
  { original := ⟨65099, by norm_num⟩, p := 818689, hp := Block65024.hp818689, r := 806059, t := 798801, hrt := by decide, hc1 := Block65024.hc1818689, hpExp := Block65024.hpExp818689, ht := by decide },
  { original := ⟨65100, by norm_num⟩, p := 818707, hp := Block65024.hp818707, r := 332528, t := 613176, hrt := by decide, hc1 := Block65024.hc1818707, hpExp := Block65024.hpExp818707, ht := by decide },
  { original := ⟨65101, by norm_num⟩, p := 818723, hp := Block65024.hp818723, r := 146977, t := 293182, hrt := by decide, hc1 := Block65024.hc1818723, hpExp := Block65024.hpExp818723, ht := by decide },
  { original := ⟨65102, by norm_num⟩, p := 818813, hp := Block65024.hp818813, r := 329417, t := 376282, hrt := by decide, hc1 := Block65024.hc1818813, hpExp := Block65024.hpExp818813, ht := by decide },
  { original := ⟨65103, by norm_num⟩, p := 818819, hp := Block65024.hp818819, r := 164981, t := 505290, hrt := by decide, hc1 := Block65024.hc1818819, hpExp := Block65024.hpExp818819, ht := by decide },
  { original := ⟨65104, by norm_num⟩, p := 818821, hp := Block65024.hp818821, r := 287122, t := 718603, hrt := by decide, hc1 := Block65024.hc1818821, hpExp := Block65024.hpExp818821, ht := by decide },
  { original := ⟨65105, by norm_num⟩, p := 818821, hp := Block65024.hp818821, r := 294686, t := 769861, hrt := by decide, hc1 := Block65024.hc1818821, hpExp := Block65024.hpExp818821, ht := by decide },
  { original := ⟨65106, by norm_num⟩, p := 818821, hp := Block65024.hp818821, r := 576194, t := 149178, hrt := by decide, hc1 := Block65024.hc1818821, hpExp := Block65024.hpExp818821, ht := by decide },
  { original := ⟨65107, by norm_num⟩, p := 818837, hp := Block65024.hp818837, r := 253026, t := 443745, hrt := by decide, hc1 := Block65024.hc1818837, hpExp := Block65024.hpExp818837, ht := by decide },
  { original := ⟨65108, by norm_num⟩, p := 818947, hp := Block65024.hp818947, r := 510791, t := 526481, hrt := by decide, hc1 := Block65024.hc1818947, hpExp := Block65024.hpExp818947, ht := by decide },
  { original := ⟨65109, by norm_num⟩, p := 818959, hp := Block65024.hp818959, r := 405190, t := 551526, hrt := by decide, hc1 := Block65024.hc1818959, hpExp := Block65024.hpExp818959, ht := by decide },
  { original := ⟨65110, by norm_num⟩, p := 818969, hp := Block65024.hp818969, r := 42059, t := 97038, hrt := by decide, hc1 := Block65024.hc1818969, hpExp := Block65024.hpExp818969, ht := by decide },
  { original := ⟨65111, by norm_num⟩, p := 818969, hp := Block65024.hp818969, r := 157461, t := 397221, hrt := by decide, hc1 := Block65024.hc1818969, hpExp := Block65024.hpExp818969, ht := by decide },
  { original := ⟨65112, by norm_num⟩, p := 818969, hp := Block65024.hp818969, r := 512446, t := 324710, hrt := by decide, hc1 := Block65024.hc1818969, hpExp := Block65024.hpExp818969, ht := by decide },
  { original := ⟨65113, by norm_num⟩, p := 819001, hp := Block65024.hp819001, r := 187851, t := 644858, hrt := by decide, hc1 := Block65024.hc1819001, hpExp := Block65024.hpExp819001, ht := by decide },
  { original := ⟨65114, by norm_num⟩, p := 819001, hp := Block65024.hp819001, r := 242158, t := 301491, hrt := by decide, hc1 := Block65024.hc1819001, hpExp := Block65024.hpExp819001, ht := by decide },
  { original := ⟨65115, by norm_num⟩, p := 819001, hp := Block65024.hp819001, r := 635125, t := 691653, hrt := by decide, hc1 := Block65024.hc1819001, hpExp := Block65024.hpExp819001, ht := by decide },
  { original := ⟨65116, by norm_num⟩, p := 819017, hp := Block65024.hp819017, r := 122854, t := 96528, hrt := by decide, hc1 := Block65024.hc1819017, hpExp := Block65024.hpExp819017, ht := by decide },
  { original := ⟨65117, by norm_num⟩, p := 819029, hp := Block65024.hp819029, r := 621980, t := 248518, hrt := by decide, hc1 := Block65024.hc1819029, hpExp := Block65024.hpExp819029, ht := by decide },
  { original := ⟨65118, by norm_num⟩, p := 819031, hp := Block65024.hp819031, r := 744119, t := 414542, hrt := by decide, hc1 := Block65024.hc1819031, hpExp := Block65024.hpExp819031, ht := by decide },
  { original := ⟨65119, by norm_num⟩, p := 819037, hp := Block65024.hp819037, r := 130140, t := 381032, hrt := by decide, hc1 := Block65024.hc1819037, hpExp := Block65024.hpExp819037, ht := by decide },
  { original := ⟨65120, by norm_num⟩, p := 819037, hp := Block65024.hp819037, r := 627338, t := 300615, hrt := by decide, hc1 := Block65024.hc1819037, hpExp := Block65024.hpExp819037, ht := by decide },
  { original := ⟨65121, by norm_num⟩, p := 819037, hp := Block65024.hp819037, r := 770986, t := 137390, hrt := by decide, hc1 := Block65024.hc1819037, hpExp := Block65024.hpExp819037, ht := by decide },
  { original := ⟨65122, by norm_num⟩, p := 819061, hp := Block65024.hp819061, r := 335635, t := 727444, hrt := by decide, hc1 := Block65024.hc1819061, hpExp := Block65024.hpExp819061, ht := by decide },
  { original := ⟨65123, by norm_num⟩, p := 819073, hp := Block65024.hp819073, r := 481876, t := 710792, hrt := by decide, hc1 := Block65024.hc1819073, hpExp := Block65024.hpExp819073, ht := by decide },
  { original := ⟨65124, by norm_num⟩, p := 819101, hp := Block65024.hp819101, r := 34115, t := 573934, hrt := by decide, hc1 := Block65024.hc1819101, hpExp := Block65024.hpExp819101, ht := by decide },
  { original := ⟨65125, by norm_num⟩, p := 819101, hp := Block65024.hp819101, r := 195892, t := 108002, hrt := by decide, hc1 := Block65024.hc1819101, hpExp := Block65024.hpExp819101, ht := by decide },
  { original := ⟨65126, by norm_num⟩, p := 819101, hp := Block65024.hp819101, r := 331417, t := 137165, hrt := by decide, hc1 := Block65024.hc1819101, hpExp := Block65024.hpExp819101, ht := by decide },
  { original := ⟨65127, by norm_num⟩, p := 819131, hp := Block65024.hp819131, r := 191989, t := 48751, hrt := by decide, hc1 := Block65024.hc1819131, hpExp := Block65024.hpExp819131, ht := by decide },
  { original := ⟨65128, by norm_num⟩, p := 819131, hp := Block65024.hp819131, r := 401119, t := 631509, hrt := by decide, hc1 := Block65024.hc1819131, hpExp := Block65024.hpExp819131, ht := by decide },
  { original := ⟨65129, by norm_num⟩, p := 819131, hp := Block65024.hp819131, r := 674932, t := 138871, hrt := by decide, hc1 := Block65024.hc1819131, hpExp := Block65024.hpExp819131, ht := by decide },
  { original := ⟨65130, by norm_num⟩, p := 819149, hp := Block65024.hp819149, r := 113613, t := 639271, hrt := by decide, hc1 := Block65024.hc1819149, hpExp := Block65024.hpExp819149, ht := by decide },
  { original := ⟨65131, by norm_num⟩, p := 819149, hp := Block65024.hp819149, r := 192387, t := 284885, hrt := by decide, hc1 := Block65024.hc1819149, hpExp := Block65024.hpExp819149, ht := by decide },
  { original := ⟨65132, by norm_num⟩, p := 819149, hp := Block65024.hp819149, r := 206848, t := 714142, hrt := by decide, hc1 := Block65024.hc1819149, hpExp := Block65024.hpExp819149, ht := by decide },
  { original := ⟨65133, by norm_num⟩, p := 819157, hp := Block65024.hp819157, r := 418801, t := 438675, hrt := by decide, hc1 := Block65024.hc1819157, hpExp := Block65024.hpExp819157, ht := by decide },
  { original := ⟨65134, by norm_num⟩, p := 819167, hp := Block65024.hp819167, r := 796830, t := 569055, hrt := by decide, hc1 := Block65024.hc1819167, hpExp := Block65024.hpExp819167, ht := by decide },
  { original := ⟨65135, by norm_num⟩, p := 819173, hp := Block65024.hp819173, r := 306325, t := 138672, hrt := by decide, hc1 := Block65024.hc1819173, hpExp := Block65024.hpExp819173, ht := by decide },
  { original := ⟨65136, by norm_num⟩, p := 819173, hp := Block65024.hp819173, r := 456766, t := 631585, hrt := by decide, hc1 := Block65024.hc1819173, hpExp := Block65024.hpExp819173, ht := by decide },
  { original := ⟨65137, by norm_num⟩, p := 819173, hp := Block65024.hp819173, r := 818758, t := 48916, hrt := by decide, hc1 := Block65024.hc1819173, hpExp := Block65024.hpExp819173, ht := by decide },
  { original := ⟨65138, by norm_num⟩, p := 819187, hp := Block65024.hp819187, r := 492759, t := 100901, hrt := by decide, hc1 := Block65024.hc1819187, hpExp := Block65024.hpExp819187, ht := by decide },
  { original := ⟨65139, by norm_num⟩, p := 819229, hp := Block65024.hp819229, r := 404016, t := 233466, hrt := by decide, hc1 := Block65024.hc1819229, hpExp := Block65024.hpExp819229, ht := by decide },
  { original := ⟨65140, by norm_num⟩, p := 819239, hp := Block65024.hp819239, r := 26602, t := 143914, hrt := by decide, hc1 := Block65024.hc1819239, hpExp := Block65024.hpExp819239, ht := by decide },
  { original := ⟨65141, by norm_num⟩, p := 819241, hp := Block65024.hp819241, r := 5842, t := 522158, hrt := by decide, hc1 := Block65024.hc1819241, hpExp := Block65024.hpExp819241, ht := by decide },
  { original := ⟨65142, by norm_num⟩, p := 819251, hp := Block65024.hp819251, r := 765144, t := 255663, hrt := by decide, hc1 := Block65024.hc1819251, hpExp := Block65024.hpExp819251, ht := by decide },
  { original := ⟨65143, by norm_num⟩, p := 819253, hp := Block65024.hp819253, r := 369803, t := 44091, hrt := by decide, hc1 := Block65024.hc1819253, hpExp := Block65024.hpExp819253, ht := by decide },
  { original := ⟨65144, by norm_num⟩, p := 819263, hp := Block65024.hp819263, r := 536060, t := 102191, hrt := by decide, hc1 := Block65024.hc1819263, hpExp := Block65024.hpExp819263, ht := by decide },
  { original := ⟨65145, by norm_num⟩, p := 819263, hp := Block65024.hp819263, r := 642609, t := 416585, hrt := by decide, hc1 := Block65024.hc1819263, hpExp := Block65024.hpExp819263, ht := by decide },
  { original := ⟨65146, by norm_num⟩, p := 819263, hp := Block65024.hp819263, r := 682460, t := 300487, hrt := by decide, hc1 := Block65024.hc1819263, hpExp := Block65024.hpExp819263, ht := by decide },
  { original := ⟨65147, by norm_num⟩, p := 819271, hp := Block65024.hp819271, r := 102382, t := 293490, hrt := by decide, hc1 := Block65024.hc1819271, hpExp := Block65024.hpExp819271, ht := by decide },
  { original := ⟨65148, by norm_num⟩, p := 819271, hp := Block65024.hp819271, r := 365481, t := 317582, hrt := by decide, hc1 := Block65024.hc1819271, hpExp := Block65024.hpExp819271, ht := by decide },
  { original := ⟨65149, by norm_num⟩, p := 819271, hp := Block65024.hp819271, r := 680919, t := 208199, hrt := by decide, hc1 := Block65024.hc1819271, hpExp := Block65024.hpExp819271, ht := by decide },
  { original := ⟨65150, by norm_num⟩, p := 819289, hp := Block65024.hp819289, r := 186809, t := 252890, hrt := by decide, hc1 := Block65024.hc1819289, hpExp := Block65024.hpExp819289, ht := by decide },
  { original := ⟨65151, by norm_num⟩, p := 819289, hp := Block65024.hp819289, r := 278275, t := 704927, hrt := by decide, hc1 := Block65024.hc1819289, hpExp := Block65024.hpExp819289, ht := by decide },
  { original := ⟨65152, by norm_num⟩, p := 819289, hp := Block65024.hp819289, r := 314098, t := 680761, hrt := by decide, hc1 := Block65024.hc1819289, hpExp := Block65024.hpExp819289, ht := by decide },
  { original := ⟨65153, by norm_num⟩, p := 819311, hp := Block65024.hp819311, r := 549633, t := 716574, hrt := by decide, hc1 := Block65024.hc1819311, hpExp := Block65024.hpExp819311, ht := by decide },
  { original := ⟨65154, by norm_num⟩, p := 819317, hp := Block65024.hp819317, r := 790527, t := 111409, hrt := by decide, hc1 := Block65024.hc1819317, hpExp := Block65024.hpExp819317, ht := by decide },
  { original := ⟨65155, by norm_num⟩, p := 819367, hp := Block65024.hp819367, r := 711666, t := 526541, hrt := by decide, hc1 := Block65024.hc1819367, hpExp := Block65024.hpExp819367, ht := by decide },
  { original := ⟨65156, by norm_num⟩, p := 819373, hp := Block65024.hp819373, r := 737853, t := 235814, hrt := by decide, hc1 := Block65024.hc1819373, hpExp := Block65024.hpExp819373, ht := by decide },
  { original := ⟨65157, by norm_num⟩, p := 819389, hp := Block65024.hp819389, r := 39305, t := 386548, hrt := by decide, hc1 := Block65024.hc1819389, hpExp := Block65024.hpExp819389, ht := by decide },
  { original := ⟨65158, by norm_num⟩, p := 819389, hp := Block65024.hp819389, r := 511388, t := 592453, hrt := by decide, hc1 := Block65024.hc1819389, hpExp := Block65024.hpExp819389, ht := by decide },
  { original := ⟨65159, by norm_num⟩, p := 819389, hp := Block65024.hp819389, r := 604786, t := 659777, hrt := by decide, hc1 := Block65024.hc1819389, hpExp := Block65024.hpExp819389, ht := by decide },
  { original := ⟨65160, by norm_num⟩, p := 819409, hp := Block65024.hp819409, r := 39328, t := 627551, hrt := by decide, hc1 := Block65024.hc1819409, hpExp := Block65024.hpExp819409, ht := by decide },
  { original := ⟨65161, by norm_num⟩, p := 819409, hp := Block65024.hp819409, r := 117171, t := 102461, hrt := by decide, hc1 := Block65024.hc1819409, hpExp := Block65024.hpExp819409, ht := by decide },
  { original := ⟨65162, by norm_num⟩, p := 819409, hp := Block65024.hp819409, r := 477810, t := 89397, hrt := by decide, hc1 := Block65024.hc1819409, hpExp := Block65024.hpExp819409, ht := by decide },
  { original := ⟨65163, by norm_num⟩, p := 819419, hp := Block65024.hp819419, r := 4140, t := 531950, hrt := by decide, hc1 := Block65024.hc1819419, hpExp := Block65024.hpExp819419, ht := by decide },
  { original := ⟨65164, by norm_num⟩, p := 819419, hp := Block65024.hp819419, r := 49272, t := 574231, hrt := by decide, hc1 := Block65024.hc1819419, hpExp := Block65024.hpExp819419, ht := by decide },
  { original := ⟨65165, by norm_num⟩, p := 819419, hp := Block65024.hp819419, r := 68559, t := 532657, hrt := by decide, hc1 := Block65024.hc1819419, hpExp := Block65024.hpExp819419, ht := by decide },
  { original := ⟨65166, by norm_num⟩, p := 819437, hp := Block65024.hp819437, r := 525362, t := 121618, hrt := by decide, hc1 := Block65024.hc1819437, hpExp := Block65024.hpExp819437, ht := by decide },
  { original := ⟨65167, by norm_num⟩, p := 819443, hp := Block65024.hp819443, r := 20611, t := 8041, hrt := by decide, hc1 := Block65024.hc1819443, hpExp := Block65024.hpExp819443, ht := by decide },
  { original := ⟨65168, by norm_num⟩, p := 819443, hp := Block65024.hp819443, r := 182589, t := 766117, hrt := by decide, hc1 := Block65024.hc1819443, hpExp := Block65024.hpExp819443, ht := by decide },
  { original := ⟨65169, by norm_num⟩, p := 819443, hp := Block65024.hp819443, r := 373068, t := 45285, hrt := by decide, hc1 := Block65024.hc1819443, hpExp := Block65024.hpExp819443, ht := by decide },
  { original := ⟨65170, by norm_num⟩, p := 819449, hp := Block65024.hp819449, r := 277689, t := 587967, hrt := by decide, hc1 := Block65024.hc1819449, hpExp := Block65024.hpExp819449, ht := by decide },
  { original := ⟨65171, by norm_num⟩, p := 819457, hp := Block65024.hp819457, r := 271564, t := 41199, hrt := by decide, hc1 := Block65024.hc1819457, hpExp := Block65024.hpExp819457, ht := by decide },
  { original := ⟨65172, by norm_num⟩, p := 819473, hp := Block65024.hp819473, r := 467622, t := 29134, hrt := by decide, hc1 := Block65024.hc1819473, hpExp := Block65024.hpExp819473, ht := by decide },
  { original := ⟨65173, by norm_num⟩, p := 819487, hp := Block65024.hp819487, r := 367310, t := 551434, hrt := by decide, hc1 := Block65024.hc1819487, hpExp := Block65024.hpExp819487, ht := by decide },
  { original := ⟨65174, by norm_num⟩, p := 819487, hp := Block65024.hp819487, r := 373794, t := 80376, hrt := by decide, hc1 := Block65024.hc1819487, hpExp := Block65024.hpExp819487, ht := by decide },
  { original := ⟨65175, by norm_num⟩, p := 819487, hp := Block65024.hp819487, r := 634197, t := 187677, hrt := by decide, hc1 := Block65024.hc1819487, hpExp := Block65024.hpExp819487, ht := by decide },
  { original := ⟨65176, by norm_num⟩, p := 819491, hp := Block65024.hp819491, r := 96890, t := 662454, hrt := by decide, hc1 := Block65024.hc1819491, hpExp := Block65024.hpExp819491, ht := by decide },
  { original := ⟨65177, by norm_num⟩, p := 819491, hp := Block65024.hp819491, r := 528587, t := 144631, hrt := by decide, hc1 := Block65024.hc1819491, hpExp := Block65024.hpExp819491, ht := by decide },
  { original := ⟨65178, by norm_num⟩, p := 819491, hp := Block65024.hp819491, r := 756245, t := 12406, hrt := by decide, hc1 := Block65024.hc1819491, hpExp := Block65024.hpExp819491, ht := by decide },
  { original := ⟨65179, by norm_num⟩, p := 819493, hp := Block65024.hp819493, r := 282638, t := 396982, hrt := by decide, hc1 := Block65024.hc1819493, hpExp := Block65024.hpExp819493, ht := by decide },
  { original := ⟨65180, by norm_num⟩, p := 819493, hp := Block65024.hp819493, r := 750012, t := 486535, hrt := by decide, hc1 := Block65024.hc1819493, hpExp := Block65024.hpExp819493, ht := by decide },
  { original := ⟨65181, by norm_num⟩, p := 819493, hp := Block65024.hp819493, r := 777892, t := 755469, hrt := by decide, hc1 := Block65024.hc1819493, hpExp := Block65024.hpExp819493, ht := by decide },
  { original := ⟨65182, by norm_num⟩, p := 819509, hp := Block65024.hp819509, r := 739555, t := 614743, hrt := by decide, hc1 := Block65024.hc1819509, hpExp := Block65024.hpExp819509, ht := by decide },
  { original := ⟨65183, by norm_num⟩, p := 819523, hp := Block65024.hp819523, r := 720281, t := 12755, hrt := by decide, hc1 := Block65024.hc1819523, hpExp := Block65024.hpExp819523, ht := by decide },
  { original := ⟨65184, by norm_num⟩, p := 819563, hp := Block65024.hp819563, r := 337386, t := 211542, hrt := by decide, hc1 := Block65024.hc1819563, hpExp := Block65024.hpExp819563, ht := by decide },
  { original := ⟨65185, by norm_num⟩, p := 819583, hp := Block65024.hp819583, r := 659727, t := 71397, hrt := by decide, hc1 := Block65024.hc1819583, hpExp := Block65024.hpExp819583, ht := by decide },
  { original := ⟨65186, by norm_num⟩, p := 819593, hp := Block65024.hp819593, r := 183240, t := 370132, hrt := by decide, hc1 := Block65024.hc1819593, hpExp := Block65024.hpExp819593, ht := by decide },
  { original := ⟨65187, by norm_num⟩, p := 819593, hp := Block65024.hp819593, r := 724625, t := 81520, hrt := by decide, hc1 := Block65024.hc1819593, hpExp := Block65024.hpExp819593, ht := by decide },
  { original := ⟨65188, by norm_num⟩, p := 819593, hp := Block65024.hp819593, r := 804538, t := 367941, hrt := by decide, hc1 := Block65024.hc1819593, hpExp := Block65024.hpExp819593, ht := by decide },
  { original := ⟨65189, by norm_num⟩, p := 819607, hp := Block65024.hp819607, r := 392882, t := 539770, hrt := by decide, hc1 := Block65024.hc1819607, hpExp := Block65024.hpExp819607, ht := by decide },
  { original := ⟨65190, by norm_num⟩, p := 819617, hp := Block65024.hp819617, r := 432988, t := 27944, hrt := by decide, hc1 := Block65024.hc1819617, hpExp := Block65024.hpExp819617, ht := by decide },
  { original := ⟨65191, by norm_num⟩, p := 819617, hp := Block65024.hp819617, r := 633980, t := 694355, hrt := by decide, hc1 := Block65024.hc1819617, hpExp := Block65024.hpExp819617, ht := by decide },
  { original := ⟨65192, by norm_num⟩, p := 819617, hp := Block65024.hp819617, r := 644944, t := 97318, hrt := by decide, hc1 := Block65024.hc1819617, hpExp := Block65024.hpExp819617, ht := by decide },
  { original := ⟨65193, by norm_num⟩, p := 819629, hp := Block65024.hp819629, r := 498790, t := 672497, hrt := by decide, hc1 := Block65024.hc1819629, hpExp := Block65024.hpExp819629, ht := by decide },
  { original := ⟨65194, by norm_num⟩, p := 819647, hp := Block65024.hp819647, r := 267553, t := 783012, hrt := by decide, hc1 := Block65024.hc1819647, hpExp := Block65024.hpExp819647, ht := by decide },
  { original := ⟨65195, by norm_num⟩, p := 819673, hp := Block65024.hp819673, r := 492079, t := 89110, hrt := by decide, hc1 := Block65024.hc1819673, hpExp := Block65024.hpExp819673, ht := by decide },
  { original := ⟨65196, by norm_num⟩, p := 819691, hp := Block65024.hp819691, r := 294311, t := 565914, hrt := by decide, hc1 := Block65024.hc1819691, hpExp := Block65024.hpExp819691, ht := by decide },
  { original := ⟨65197, by norm_num⟩, p := 819691, hp := Block65024.hp819691, r := 530212, t := 14643, hrt := by decide, hc1 := Block65024.hc1819691, hpExp := Block65024.hpExp819691, ht := by decide },
  { original := ⟨65198, by norm_num⟩, p := 819691, hp := Block65024.hp819691, r := 803847, t := 239134, hrt := by decide, hc1 := Block65024.hc1819691, hpExp := Block65024.hpExp819691, ht := by decide },
  { original := ⟨65199, by norm_num⟩, p := 819701, hp := Block65024.hp819701, r := 427891, t := 201876, hrt := by decide, hc1 := Block65024.hc1819701, hpExp := Block65024.hpExp819701, ht := by decide },
  { original := ⟨65200, by norm_num⟩, p := 819719, hp := Block65024.hp819719, r := 466197, t := 610820, hrt := by decide, hc1 := Block65024.hc1819719, hpExp := Block65024.hpExp819719, ht := by decide },
  { original := ⟨65201, by norm_num⟩, p := 819761, hp := Block65024.hp819761, r := 135246, t := 451609, hrt := by decide, hc1 := Block65024.hc1819761, hpExp := Block65024.hpExp819761, ht := by decide },
  { original := ⟨65202, by norm_num⟩, p := 819769, hp := Block65024.hp819769, r := 688279, t := 217188, hrt := by decide, hc1 := Block65024.hc1819769, hpExp := Block65024.hpExp819769, ht := by decide },
  { original := ⟨65203, by norm_num⟩, p := 819773, hp := Block65024.hp819773, r := 812820, t := 815493, hrt := by decide, hc1 := Block65024.hc1819773, hpExp := Block65024.hpExp819773, ht := by decide },
  { original := ⟨65204, by norm_num⟩, p := 819787, hp := Block65024.hp819787, r := 660594, t := 259647, hrt := by decide, hc1 := Block65024.hc1819787, hpExp := Block65024.hpExp819787, ht := by decide },
  { original := ⟨65205, by norm_num⟩, p := 819811, hp := Block65024.hp819811, r := 105527, t := 443978, hrt := by decide, hc1 := Block65024.hc1819811, hpExp := Block65024.hpExp819811, ht := by decide },
  { original := ⟨65206, by norm_num⟩, p := 819823, hp := Block65024.hp819823, r := 512471, t := 165495, hrt := by decide, hc1 := Block65024.hc1819823, hpExp := Block65024.hpExp819823, ht := by decide },
  { original := ⟨65207, by norm_num⟩, p := 819827, hp := Block65024.hp819827, r := 204527, t := 171223, hrt := by decide, hc1 := Block65024.hc1819827, hpExp := Block65024.hpExp819827, ht := by decide },
  { original := ⟨65208, by norm_num⟩, p := 819827, hp := Block65024.hp819827, r := 283043, t := 612930, hrt := by decide, hc1 := Block65024.hc1819827, hpExp := Block65024.hpExp819827, ht := by decide },
  { original := ⟨65209, by norm_num⟩, p := 819827, hp := Block65024.hp819827, r := 643992, t := 35674, hrt := by decide, hc1 := Block65024.hc1819827, hpExp := Block65024.hpExp819827, ht := by decide },
  { original := ⟨65210, by norm_num⟩, p := 819829, hp := Block65024.hp819829, r := 236525, t := 556262, hrt := by decide, hc1 := Block65024.hc1819829, hpExp := Block65024.hpExp819829, ht := by decide },
  { original := ⟨65211, by norm_num⟩, p := 819853, hp := Block65024.hp819853, r := 323753, t := 486825, hrt := by decide, hc1 := Block65024.hc1819853, hpExp := Block65024.hpExp819853, ht := by decide },
  { original := ⟨65212, by norm_num⟩, p := 819899, hp := Block65024.hp819899, r := 56508, t := 696112, hrt := by decide, hc1 := Block65024.hc1819899, hpExp := Block65024.hpExp819899, ht := by decide },
  { original := ⟨65213, by norm_num⟩, p := 819913, hp := Block65024.hp819913, r := 228294, t := 796386, hrt := by decide, hc1 := Block65024.hc1819913, hpExp := Block65024.hpExp819913, ht := by decide },
  { original := ⟨65214, by norm_num⟩, p := 819913, hp := Block65024.hp819913, r := 612299, t := 111545, hrt := by decide, hc1 := Block65024.hc1819913, hpExp := Block65024.hpExp819913, ht := by decide },
  { original := ⟨65215, by norm_num⟩, p := 819913, hp := Block65024.hp819913, r := 726552, t := 731895, hrt := by decide, hc1 := Block65024.hc1819913, hpExp := Block65024.hpExp819913, ht := by decide },
  { original := ⟨65216, by norm_num⟩, p := 819937, hp := Block65024.hp819937, r := 496234, t := 255137, hrt := by decide, hc1 := Block65024.hc1819937, hpExp := Block65024.hpExp819937, ht := by decide },
  { original := ⟨65217, by norm_num⟩, p := 819937, hp := Block65024.hp819937, r := 547754, t := 423253, hrt := by decide, hc1 := Block65024.hc1819937, hpExp := Block65024.hpExp819937, ht := by decide },
  { original := ⟨65218, by norm_num⟩, p := 819937, hp := Block65024.hp819937, r := 559046, t := 141547, hrt := by decide, hc1 := Block65024.hc1819937, hpExp := Block65024.hpExp819937, ht := by decide },
  { original := ⟨65219, by norm_num⟩, p := 819989, hp := Block65024.hp819989, r := 386657, t := 488767, hrt := by decide, hc1 := Block65024.hc1819989, hpExp := Block65024.hpExp819989, ht := by decide },
  { original := ⟨65220, by norm_num⟩, p := 820037, hp := Block65024.hp820037, r := 24562, t := 744508, hrt := by decide, hc1 := Block65024.hc1820037, hpExp := Block65024.hpExp820037, ht := by decide },
  { original := ⟨65221, by norm_num⟩, p := 820037, hp := Block65024.hp820037, r := 343707, t := 96835, hrt := by decide, hc1 := Block65024.hc1820037, hpExp := Block65024.hpExp820037, ht := by decide },
  { original := ⟨65222, by norm_num⟩, p := 820037, hp := Block65024.hp820037, r := 813502, t := 798731, hrt := by decide, hc1 := Block65024.hc1820037, hpExp := Block65024.hpExp820037, ht := by decide },
  { original := ⟨65223, by norm_num⟩, p := 820073, hp := Block65024.hp820073, r := 146132, t := 484396, hrt := by decide, hc1 := Block65024.hc1820073, hpExp := Block65024.hpExp820073, ht := by decide },
  { original := ⟨65224, by norm_num⟩, p := 820093, hp := Block65024.hp820093, r := 798147, t := 132109, hrt := by decide, hc1 := Block65024.hc1820093, hpExp := Block65024.hpExp820093, ht := by decide },
  { original := ⟨65225, by norm_num⟩, p := 820117, hp := Block65024.hp820117, r := 435897, t := 644570, hrt := by decide, hc1 := Block65024.hc1820117, hpExp := Block65024.hpExp820117, ht := by decide },
  { original := ⟨65226, by norm_num⟩, p := 820133, hp := Block65024.hp820133, r := 788112, t := 739513, hrt := by decide, hc1 := Block65024.hc1820133, hpExp := Block65024.hpExp820133, ht := by decide },
  { original := ⟨65227, by norm_num⟩, p := 820163, hp := Block65024.hp820163, r := 542318, t := 192687, hrt := by decide, hc1 := Block65024.hc1820163, hpExp := Block65024.hpExp820163, ht := by decide },
  { original := ⟨65228, by norm_num⟩, p := 820177, hp := Block65024.hp820177, r := 194043, t := 381898, hrt := by decide, hc1 := Block65024.hc1820177, hpExp := Block65024.hpExp820177, ht := by decide },
  { original := ⟨65229, by norm_num⟩, p := 820187, hp := Block65024.hp820187, r := 121096, t := 303803, hrt := by decide, hc1 := Block65024.hc1820187, hpExp := Block65024.hpExp820187, ht := by decide },
  { original := ⟨65230, by norm_num⟩, p := 820201, hp := Block65024.hp820201, r := 279839, t := 732739, hrt := by decide, hc1 := Block65024.hc1820201, hpExp := Block65024.hpExp820201, ht := by decide },
  { original := ⟨65231, by norm_num⟩, p := 820223, hp := Block65024.hp820223, r := 621709, t := 109725, hrt := by decide, hc1 := Block65024.hc1820223, hpExp := Block65024.hpExp820223, ht := by decide },
  { original := ⟨65232, by norm_num⟩, p := 820243, hp := Block65024.hp820243, r := 310009, t := 528076, hrt := by decide, hc1 := Block65024.hc1820243, hpExp := Block65024.hpExp820243, ht := by decide },
  { original := ⟨65233, by norm_num⟩, p := 820271, hp := Block65024.hp820271, r := 591510, t := 305845, hrt := by decide, hc1 := Block65024.hc1820271, hpExp := Block65024.hpExp820271, ht := by decide },
  { original := ⟨65234, by norm_num⟩, p := 820273, hp := Block65024.hp820273, r := 461849, t := 492032, hrt := by decide, hc1 := Block65024.hc1820273, hpExp := Block65024.hpExp820273, ht := by decide },
  { original := ⟨65235, by norm_num⟩, p := 820273, hp := Block65024.hp820273, r := 628849, t := 508929, hrt := by decide, hc1 := Block65024.hc1820273, hpExp := Block65024.hpExp820273, ht := by decide },
  { original := ⟨65236, by norm_num⟩, p := 820273, hp := Block65024.hp820273, r := 805863, t := 639585, hrt := by decide, hc1 := Block65024.hc1820273, hpExp := Block65024.hpExp820273, ht := by decide },
  { original := ⟨65237, by norm_num⟩, p := 820279, hp := Block65024.hp820279, r := 122437, t := 493171, hrt := by decide, hc1 := Block65024.hc1820279, hpExp := Block65024.hpExp820279, ht := by decide },
  { original := ⟨65238, by norm_num⟩, p := 820319, hp := Block65024.hp820319, r := 78493, t := 470265, hrt := by decide, hc1 := Block65024.hc1820319, hpExp := Block65024.hpExp820319, ht := by decide },
  { original := ⟨65239, by norm_num⟩, p := 820331, hp := Block65024.hp820331, r := 232672, t := 416349, hrt := by decide, hc1 := Block65024.hc1820331, hpExp := Block65024.hpExp820331, ht := by decide },
  { original := ⟨65240, by norm_num⟩, p := 820333, hp := Block65024.hp820333, r := 54136, t := 465128, hrt := by decide, hc1 := Block65024.hc1820333, hpExp := Block65024.hpExp820333, ht := by decide },
  { original := ⟨65241, by norm_num⟩, p := 820333, hp := Block65024.hp820333, r := 218052, t := 123837, hrt := by decide, hc1 := Block65024.hc1820333, hpExp := Block65024.hpExp820333, ht := by decide },
  { original := ⟨65242, by norm_num⟩, p := 820333, hp := Block65024.hp820333, r := 476060, t := 231368, hrt := by decide, hc1 := Block65024.hc1820333, hpExp := Block65024.hpExp820333, ht := by decide },
  { original := ⟨65243, by norm_num⟩, p := 820343, hp := Block65024.hp820343, r := 52531, t := 741348, hrt := by decide, hc1 := Block65024.hc1820343, hpExp := Block65024.hpExp820343, ht := by decide },
  { original := ⟨65244, by norm_num⟩, p := 820361, hp := Block65024.hp820361, r := 674510, t := 789682, hrt := by decide, hc1 := Block65024.hc1820361, hpExp := Block65024.hpExp820361, ht := by decide },
  { original := ⟨65245, by norm_num⟩, p := 820367, hp := Block65024.hp820367, r := 558038, t := 388718, hrt := by decide, hc1 := Block65024.hc1820367, hpExp := Block65024.hpExp820367, ht := by decide },
  { original := ⟨65246, by norm_num⟩, p := 820399, hp := Block65024.hp820399, r := 28721, t := 382138, hrt := by decide, hc1 := Block65024.hc1820399, hpExp := Block65024.hpExp820399, ht := by decide },
  { original := ⟨65247, by norm_num⟩, p := 820399, hp := Block65024.hp820399, r := 133103, t := 817808, hrt := by decide, hc1 := Block65024.hc1820399, hpExp := Block65024.hpExp820399, ht := by decide },
  { original := ⟨65248, by norm_num⟩, p := 820399, hp := Block65024.hp820399, r := 451148, t := 440852, hrt := by decide, hc1 := Block65024.hc1820399, hpExp := Block65024.hpExp820399, ht := by decide },
  { original := ⟨65249, by norm_num⟩, p := 820429, hp := Block65024.hp820429, r := 701262, t := 102913, hrt := by decide, hc1 := Block65024.hc1820429, hpExp := Block65024.hpExp820429, ht := by decide },
  { original := ⟨65250, by norm_num⟩, p := 820481, hp := Block65024.hp820481, r := 559851, t := 190401, hrt := by decide, hc1 := Block65024.hc1820481, hpExp := Block65024.hpExp820481, ht := by decide },
  { original := ⟨65251, by norm_num⟩, p := 820489, hp := Block65024.hp820489, r := 413651, t := 261870, hrt := by decide, hc1 := Block65024.hc1820489, hpExp := Block65024.hpExp820489, ht := by decide },
  { original := ⟨65252, by norm_num⟩, p := 820537, hp := Block65024.hp820537, r := 525517, t := 55864, hrt := by decide, hc1 := Block65024.hc1820537, hpExp := Block65024.hpExp820537, ht := by decide },
  { original := ⟨65253, by norm_num⟩, p := 820537, hp := Block65024.hp820537, r := 763104, t := 517144, hrt := by decide, hc1 := Block65024.hc1820537, hpExp := Block65024.hpExp820537, ht := by decide },
  { original := ⟨65254, by norm_num⟩, p := 820537, hp := Block65024.hp820537, r := 803266, t := 247529, hrt := by decide, hc1 := Block65024.hc1820537, hpExp := Block65024.hpExp820537, ht := by decide },
  { original := ⟨65255, by norm_num⟩, p := 820559, hp := Block65024.hp820559, r := 571552, t := 7377, hrt := by decide, hc1 := Block65024.hc1820559, hpExp := Block65024.hpExp820559, ht := by decide },
  { original := ⟨65256, by norm_num⟩, p := 820577, hp := Block65024.hp820577, r := 139999, t := 797356, hrt := by decide, hc1 := Block65024.hc1820577, hpExp := Block65024.hpExp820577, ht := by decide },
  { original := ⟨65257, by norm_num⟩, p := 820577, hp := Block65024.hp820577, r := 301281, t := 264807, hrt := by decide, hc1 := Block65024.hc1820577, hpExp := Block65024.hpExp820577, ht := by decide },
  { original := ⟨65258, by norm_num⟩, p := 820577, hp := Block65024.hp820577, r := 709501, t := 578991, hrt := by decide, hc1 := Block65024.hc1820577, hpExp := Block65024.hpExp820577, ht := by decide },
  { original := ⟨65259, by norm_num⟩, p := 820597, hp := Block65024.hp820597, r := 676327, t := 185043, hrt := by decide, hc1 := Block65024.hc1820597, hpExp := Block65024.hpExp820597, ht := by decide },
  { original := ⟨65260, by norm_num⟩, p := 820609, hp := Block65024.hp820609, r := 107614, t := 110854, hrt := by decide, hc1 := Block65024.hc1820609, hpExp := Block65024.hpExp820609, ht := by decide },
  { original := ⟨65261, by norm_num⟩, p := 820643, hp := Block65024.hp820643, r := 336332, t := 810342, hrt := by decide, hc1 := Block65024.hc1820643, hpExp := Block65024.hpExp820643, ht := by decide },
  { original := ⟨65262, by norm_num⟩, p := 820649, hp := Block65024.hp820649, r := 85607, t := 665767, hrt := by decide, hc1 := Block65024.hc1820649, hpExp := Block65024.hpExp820649, ht := by decide },
  { original := ⟨65263, by norm_num⟩, p := 820649, hp := Block65024.hp820649, r := 396557, t := 724502, hrt := by decide, hc1 := Block65024.hc1820649, hpExp := Block65024.hpExp820649, ht := by decide },
  { original := ⟨65264, by norm_num⟩, p := 820649, hp := Block65024.hp820649, r := 738070, t := 251029, hrt := by decide, hc1 := Block65024.hc1820649, hpExp := Block65024.hpExp820649, ht := by decide },
  { original := ⟨65265, by norm_num⟩, p := 820657, hp := Block65024.hp820657, r := 287738, t := 704330, hrt := by decide, hc1 := Block65024.hc1820657, hpExp := Block65024.hpExp820657, ht := by decide },
  { original := ⟨65266, by norm_num⟩, p := 820681, hp := Block65024.hp820681, r := 435432, t := 338107, hrt := by decide, hc1 := Block65024.hc1820681, hpExp := Block65024.hpExp820681, ht := by decide },
  { original := ⟨65267, by norm_num⟩, p := 820691, hp := Block65024.hp820691, r := 66740, t := 605590, hrt := by decide, hc1 := Block65024.hc1820691, hpExp := Block65024.hpExp820691, ht := by decide },
  { original := ⟨65268, by norm_num⟩, p := 820691, hp := Block65024.hp820691, r := 327955, t := 717398, hrt := by decide, hc1 := Block65024.hc1820691, hpExp := Block65024.hpExp820691, ht := by decide },
  { original := ⟨65269, by norm_num⟩, p := 820691, hp := Block65024.hp820691, r := 373452, t := 318394, hrt := by decide, hc1 := Block65024.hc1820691, hpExp := Block65024.hpExp820691, ht := by decide },
  { original := ⟨65270, by norm_num⟩, p := 820723, hp := Block65024.hp820723, r := 751921, t := 597166, hrt := by decide, hc1 := Block65024.hc1820723, hpExp := Block65024.hpExp820723, ht := by decide },
  { original := ⟨65271, by norm_num⟩, p := 820733, hp := Block65024.hp820733, r := 335703, t := 624168, hrt := by decide, hc1 := Block65024.hc1820733, hpExp := Block65024.hpExp820733, ht := by decide },
  { original := ⟨65272, by norm_num⟩, p := 820733, hp := Block65024.hp820733, r := 710452, t := 386408, hrt := by decide, hc1 := Block65024.hc1820733, hpExp := Block65024.hpExp820733, ht := by decide },
  { original := ⟨65273, by norm_num⟩, p := 820733, hp := Block65024.hp820733, r := 743987, t := 630890, hrt := by decide, hc1 := Block65024.hc1820733, hpExp := Block65024.hpExp820733, ht := by decide },
  { original := ⟨65274, by norm_num⟩, p := 820747, hp := Block65024.hp820747, r := 311175, t := 107098, hrt := by decide, hc1 := Block65024.hc1820747, hpExp := Block65024.hpExp820747, ht := by decide },
  { original := ⟨65275, by norm_num⟩, p := 820747, hp := Block65024.hp820747, r := 621437, t := 603216, hrt := by decide, hc1 := Block65024.hc1820747, hpExp := Block65024.hpExp820747, ht := by decide },
  { original := ⟨65276, by norm_num⟩, p := 820747, hp := Block65024.hp820747, r := 694847, t := 110433, hrt := by decide, hc1 := Block65024.hc1820747, hpExp := Block65024.hpExp820747, ht := by decide },
  { original := ⟨65277, by norm_num⟩, p := 820753, hp := Block65024.hp820753, r := 304745, t := 322114, hrt := by decide, hc1 := Block65024.hc1820753, hpExp := Block65024.hpExp820753, ht := by decide },
  { original := ⟨65278, by norm_num⟩, p := 820763, hp := Block65024.hp820763, r := 251543, t := 405661, hrt := by decide, hc1 := Block65024.hc1820763, hpExp := Block65024.hpExp820763, ht := by decide },
  { original := ⟨65279, by norm_num⟩, p := 820789, hp := Block65024.hp820789, r := 222148, t := 195092, hrt := by decide, hc1 := Block65024.hc1820789, hpExp := Block65024.hpExp820789, ht := by decide },
  { original := ⟨65280, by norm_num⟩, p := 820793, hp := Block65024.hp820793, r := 169878, t := 576406, hrt := by decide, hc1 := Block65024.hc1820793, hpExp := Block65024.hpExp820793, ht := by decide },
  { original := ⟨65281, by norm_num⟩, p := 820873, hp := Block65024.hp820873, r := 64182, t := 645508, hrt := by decide, hc1 := Block65024.hc1820873, hpExp := Block65024.hpExp820873, ht := by decide },
  { original := ⟨65282, by norm_num⟩, p := 820891, hp := Block65024.hp820891, r := 197557, t := 439910, hrt := by decide, hc1 := Block65024.hc1820891, hpExp := Block65024.hpExp820891, ht := by decide },
  { original := ⟨65283, by norm_num⟩, p := 820901, hp := Block65024.hp820901, r := 390063, t := 226439, hrt := by decide, hc1 := Block65024.hc1820901, hpExp := Block65024.hpExp820901, ht := by decide },
  { original := ⟨65284, by norm_num⟩, p := 820907, hp := Block65024.hp820907, r := 776065, t := 817562, hrt := by decide, hc1 := Block65024.hc1820907, hpExp := Block65024.hpExp820907, ht := by decide },
  { original := ⟨65285, by norm_num⟩, p := 820909, hp := Block65024.hp820909, r := 431456, t := 617597, hrt := by decide, hc1 := Block65024.hc1820909, hpExp := Block65024.hpExp820909, ht := by decide },
  { original := ⟨65286, by norm_num⟩, p := 820927, hp := Block65024.hp820927, r := 222800, t := 107687, hrt := by decide, hc1 := Block65024.hc1820927, hpExp := Block65024.hpExp820927, ht := by decide },
  { original := ⟨65287, by norm_num⟩, p := 820957, hp := Block65024.hp820957, r := 512208, t := 227785, hrt := by decide, hc1 := Block65024.hc1820957, hpExp := Block65024.hpExp820957, ht := by decide },
  { original := ⟨65288, by norm_num⟩, p := 820957, hp := Block65024.hp820957, r := 520734, t := 466934, hrt := by decide, hc1 := Block65024.hc1820957, hpExp := Block65024.hpExp820957, ht := by decide },
  { original := ⟨65289, by norm_num⟩, p := 820957, hp := Block65024.hp820957, r := 580859, t := 126238, hrt := by decide, hc1 := Block65024.hc1820957, hpExp := Block65024.hpExp820957, ht := by decide },
  { original := ⟨65290, by norm_num⟩, p := 820969, hp := Block65024.hp820969, r := 609963, t := 780134, hrt := by decide, hc1 := Block65024.hc1820969, hpExp := Block65024.hpExp820969, ht := by decide },
  { original := ⟨65291, by norm_num⟩, p := 820991, hp := Block65024.hp820991, r := 583212, t := 255901, hrt := by decide, hc1 := Block65024.hc1820991, hpExp := Block65024.hpExp820991, ht := by decide },
  { original := ⟨65292, by norm_num⟩, p := 820997, hp := Block65024.hp820997, r := 368689, t := 33827, hrt := by decide, hc1 := Block65024.hc1820997, hpExp := Block65024.hpExp820997, ht := by decide },
  { original := ⟨65293, by norm_num⟩, p := 821003, hp := Block65024.hp821003, r := 82463, t := 142135, hrt := by decide, hc1 := Block65024.hc1821003, hpExp := Block65024.hpExp821003, ht := by decide },
  { original := ⟨65294, by norm_num⟩, p := 821027, hp := Block65024.hp821027, r := 84593, t := 804743, hrt := by decide, hc1 := Block65024.hc1821027, hpExp := Block65024.hpExp821027, ht := by decide },
  { original := ⟨65295, by norm_num⟩, p := 821027, hp := Block65024.hp821027, r := 117795, t := 643962, hrt := by decide, hc1 := Block65024.hc1821027, hpExp := Block65024.hpExp821027, ht := by decide },
  { original := ⟨65296, by norm_num⟩, p := 821027, hp := Block65024.hp821027, r := 334870, t := 193349, hrt := by decide, hc1 := Block65024.hc1821027, hpExp := Block65024.hpExp821027, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime65024 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert65024 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert65024_original : CertSeq 65024 cert65024 := by intro i; fin_cases i <;> rfl

theorem cert65024_rawRoot (i : Fin 256) : rawEval (cert65024 i).p (cert65024 i).r = 0 := by
  exact cert_rawRoot (cert65024 i)

@[simp] theorem prime65024_absNorm (i : Fin 256) :
    (prime65024 i).asIdeal.absNorm = (cert65024 i).p := by
  simp [prime65024]

@[simp] theorem prime65024_inertiaDeg (i : Fin 256) :
    (prime65024 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime65024]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert65024_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert65024_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime65024_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime65024_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
