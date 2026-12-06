import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block68608
theorem hp866161 : Nat.Prime 866161 := by norm_num
theorem hc1866161 : (K28Cubic.c1 : ZMod 866161) ≠ 0 := by decide
theorem hpExp866161 : ¬ 866161 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 866161 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp866183 : Nat.Prime 866183 := by norm_num
theorem hc1866183 : (K28Cubic.c1 : ZMod 866183) ≠ 0 := by decide
theorem hpExp866183 : ¬ 866183 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 866183 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp866221 : Nat.Prime 866221 := by norm_num
theorem hc1866221 : (K28Cubic.c1 : ZMod 866221) ≠ 0 := by decide
theorem hpExp866221 : ¬ 866221 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 866221 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp866231 : Nat.Prime 866231 := by norm_num
theorem hc1866231 : (K28Cubic.c1 : ZMod 866231) ≠ 0 := by decide
theorem hpExp866231 : ¬ 866231 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 866231 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp866279 : Nat.Prime 866279 := by norm_num
theorem hc1866279 : (K28Cubic.c1 : ZMod 866279) ≠ 0 := by decide
theorem hpExp866279 : ¬ 866279 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 866279 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp866293 : Nat.Prime 866293 := by norm_num
theorem hc1866293 : (K28Cubic.c1 : ZMod 866293) ≠ 0 := by decide
theorem hpExp866293 : ¬ 866293 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 866293 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp866309 : Nat.Prime 866309 := by norm_num
theorem hc1866309 : (K28Cubic.c1 : ZMod 866309) ≠ 0 := by decide
theorem hpExp866309 : ¬ 866309 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 866309 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp866311 : Nat.Prime 866311 := by norm_num
theorem hc1866311 : (K28Cubic.c1 : ZMod 866311) ≠ 0 := by decide
theorem hpExp866311 : ¬ 866311 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 866311 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp866329 : Nat.Prime 866329 := by norm_num
theorem hc1866329 : (K28Cubic.c1 : ZMod 866329) ≠ 0 := by decide
theorem hpExp866329 : ¬ 866329 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 866329 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp866431 : Nat.Prime 866431 := by norm_num
theorem hc1866431 : (K28Cubic.c1 : ZMod 866431) ≠ 0 := by decide
theorem hpExp866431 : ¬ 866431 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 866431 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp866461 : Nat.Prime 866461 := by norm_num
theorem hc1866461 : (K28Cubic.c1 : ZMod 866461) ≠ 0 := by decide
theorem hpExp866461 : ¬ 866461 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 866461 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp866471 : Nat.Prime 866471 := by norm_num
theorem hc1866471 : (K28Cubic.c1 : ZMod 866471) ≠ 0 := by decide
theorem hpExp866471 : ¬ 866471 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 866471 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp866477 : Nat.Prime 866477 := by norm_num
theorem hc1866477 : (K28Cubic.c1 : ZMod 866477) ≠ 0 := by decide
theorem hpExp866477 : ¬ 866477 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 866477 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp866519 : Nat.Prime 866519 := by norm_num
theorem hc1866519 : (K28Cubic.c1 : ZMod 866519) ≠ 0 := by decide
theorem hpExp866519 : ¬ 866519 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 866519 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp866573 : Nat.Prime 866573 := by norm_num
theorem hc1866573 : (K28Cubic.c1 : ZMod 866573) ≠ 0 := by decide
theorem hpExp866573 : ¬ 866573 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 866573 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp866581 : Nat.Prime 866581 := by norm_num
theorem hc1866581 : (K28Cubic.c1 : ZMod 866581) ≠ 0 := by decide
theorem hpExp866581 : ¬ 866581 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 866581 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp866629 : Nat.Prime 866629 := by norm_num
theorem hc1866629 : (K28Cubic.c1 : ZMod 866629) ≠ 0 := by decide
theorem hpExp866629 : ¬ 866629 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 866629 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp866653 : Nat.Prime 866653 := by norm_num
theorem hc1866653 : (K28Cubic.c1 : ZMod 866653) ≠ 0 := by decide
theorem hpExp866653 : ¬ 866653 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 866653 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp866683 : Nat.Prime 866683 := by norm_num
theorem hc1866683 : (K28Cubic.c1 : ZMod 866683) ≠ 0 := by decide
theorem hpExp866683 : ¬ 866683 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 866683 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp866689 : Nat.Prime 866689 := by norm_num
theorem hc1866689 : (K28Cubic.c1 : ZMod 866689) ≠ 0 := by decide
theorem hpExp866689 : ¬ 866689 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 866689 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp866707 : Nat.Prime 866707 := by norm_num
theorem hc1866707 : (K28Cubic.c1 : ZMod 866707) ≠ 0 := by decide
theorem hpExp866707 : ¬ 866707 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 866707 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp866713 : Nat.Prime 866713 := by norm_num
theorem hc1866713 : (K28Cubic.c1 : ZMod 866713) ≠ 0 := by decide
theorem hpExp866713 : ¬ 866713 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 866713 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp866717 : Nat.Prime 866717 := by norm_num
theorem hc1866717 : (K28Cubic.c1 : ZMod 866717) ≠ 0 := by decide
theorem hpExp866717 : ¬ 866717 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 866717 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp866737 : Nat.Prime 866737 := by norm_num
theorem hc1866737 : (K28Cubic.c1 : ZMod 866737) ≠ 0 := by decide
theorem hpExp866737 : ¬ 866737 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 866737 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp866743 : Nat.Prime 866743 := by norm_num
theorem hc1866743 : (K28Cubic.c1 : ZMod 866743) ≠ 0 := by decide
theorem hpExp866743 : ¬ 866743 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 866743 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp866759 : Nat.Prime 866759 := by norm_num
theorem hc1866759 : (K28Cubic.c1 : ZMod 866759) ≠ 0 := by decide
theorem hpExp866759 : ¬ 866759 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 866759 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp866777 : Nat.Prime 866777 := by norm_num
theorem hc1866777 : (K28Cubic.c1 : ZMod 866777) ≠ 0 := by decide
theorem hpExp866777 : ¬ 866777 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 866777 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp866819 : Nat.Prime 866819 := by norm_num
theorem hc1866819 : (K28Cubic.c1 : ZMod 866819) ≠ 0 := by decide
theorem hpExp866819 : ¬ 866819 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 866819 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp866843 : Nat.Prime 866843 := by norm_num
theorem hc1866843 : (K28Cubic.c1 : ZMod 866843) ≠ 0 := by decide
theorem hpExp866843 : ¬ 866843 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 866843 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp866849 : Nat.Prime 866849 := by norm_num
theorem hc1866849 : (K28Cubic.c1 : ZMod 866849) ≠ 0 := by decide
theorem hpExp866849 : ¬ 866849 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 866849 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp866857 : Nat.Prime 866857 := by norm_num
theorem hc1866857 : (K28Cubic.c1 : ZMod 866857) ≠ 0 := by decide
theorem hpExp866857 : ¬ 866857 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 866857 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp866869 : Nat.Prime 866869 := by norm_num
theorem hc1866869 : (K28Cubic.c1 : ZMod 866869) ≠ 0 := by decide
theorem hpExp866869 : ¬ 866869 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 866869 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp866927 : Nat.Prime 866927 := by norm_num
theorem hc1866927 : (K28Cubic.c1 : ZMod 866927) ≠ 0 := by decide
theorem hpExp866927 : ¬ 866927 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 866927 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp866933 : Nat.Prime 866933 := by norm_num
theorem hc1866933 : (K28Cubic.c1 : ZMod 866933) ≠ 0 := by decide
theorem hpExp866933 : ¬ 866933 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 866933 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp866941 : Nat.Prime 866941 := by norm_num
theorem hc1866941 : (K28Cubic.c1 : ZMod 866941) ≠ 0 := by decide
theorem hpExp866941 : ¬ 866941 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 866941 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp866963 : Nat.Prime 866963 := by norm_num
theorem hc1866963 : (K28Cubic.c1 : ZMod 866963) ≠ 0 := by decide
theorem hpExp866963 : ¬ 866963 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 866963 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp866969 : Nat.Prime 866969 := by norm_num
theorem hc1866969 : (K28Cubic.c1 : ZMod 866969) ≠ 0 := by decide
theorem hpExp866969 : ¬ 866969 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 866969 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp867011 : Nat.Prime 867011 := by norm_num
theorem hc1867011 : (K28Cubic.c1 : ZMod 867011) ≠ 0 := by decide
theorem hpExp867011 : ¬ 867011 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 867011 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp867023 : Nat.Prime 867023 := by norm_num
theorem hc1867023 : (K28Cubic.c1 : ZMod 867023) ≠ 0 := by decide
theorem hpExp867023 : ¬ 867023 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 867023 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp867059 : Nat.Prime 867059 := by norm_num
theorem hc1867059 : (K28Cubic.c1 : ZMod 867059) ≠ 0 := by decide
theorem hpExp867059 : ¬ 867059 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 867059 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp867067 : Nat.Prime 867067 := by norm_num
theorem hc1867067 : (K28Cubic.c1 : ZMod 867067) ≠ 0 := by decide
theorem hpExp867067 : ¬ 867067 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 867067 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp867079 : Nat.Prime 867079 := by norm_num
theorem hc1867079 : (K28Cubic.c1 : ZMod 867079) ≠ 0 := by decide
theorem hpExp867079 : ¬ 867079 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 867079 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp867091 : Nat.Prime 867091 := by norm_num
theorem hc1867091 : (K28Cubic.c1 : ZMod 867091) ≠ 0 := by decide
theorem hpExp867091 : ¬ 867091 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 867091 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp867121 : Nat.Prime 867121 := by norm_num
theorem hc1867121 : (K28Cubic.c1 : ZMod 867121) ≠ 0 := by decide
theorem hpExp867121 : ¬ 867121 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 867121 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp867131 : Nat.Prime 867131 := by norm_num
theorem hc1867131 : (K28Cubic.c1 : ZMod 867131) ≠ 0 := by decide
theorem hpExp867131 : ¬ 867131 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 867131 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp867143 : Nat.Prime 867143 := by norm_num
theorem hc1867143 : (K28Cubic.c1 : ZMod 867143) ≠ 0 := by decide
theorem hpExp867143 : ¬ 867143 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 867143 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp867151 : Nat.Prime 867151 := by norm_num
theorem hc1867151 : (K28Cubic.c1 : ZMod 867151) ≠ 0 := by decide
theorem hpExp867151 : ¬ 867151 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 867151 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp867161 : Nat.Prime 867161 := by norm_num
theorem hc1867161 : (K28Cubic.c1 : ZMod 867161) ≠ 0 := by decide
theorem hpExp867161 : ¬ 867161 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 867161 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp867227 : Nat.Prime 867227 := by norm_num
theorem hc1867227 : (K28Cubic.c1 : ZMod 867227) ≠ 0 := by decide
theorem hpExp867227 : ¬ 867227 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 867227 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp867253 : Nat.Prime 867253 := by norm_num
theorem hc1867253 : (K28Cubic.c1 : ZMod 867253) ≠ 0 := by decide
theorem hpExp867253 : ¬ 867253 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 867253 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp867257 : Nat.Prime 867257 := by norm_num
theorem hc1867257 : (K28Cubic.c1 : ZMod 867257) ≠ 0 := by decide
theorem hpExp867257 : ¬ 867257 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 867257 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp867271 : Nat.Prime 867271 := by norm_num
theorem hc1867271 : (K28Cubic.c1 : ZMod 867271) ≠ 0 := by decide
theorem hpExp867271 : ¬ 867271 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 867271 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp867281 : Nat.Prime 867281 := by norm_num
theorem hc1867281 : (K28Cubic.c1 : ZMod 867281) ≠ 0 := by decide
theorem hpExp867281 : ¬ 867281 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 867281 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp867301 : Nat.Prime 867301 := by norm_num
theorem hc1867301 : (K28Cubic.c1 : ZMod 867301) ≠ 0 := by decide
theorem hpExp867301 : ¬ 867301 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 867301 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp867319 : Nat.Prime 867319 := by norm_num
theorem hc1867319 : (K28Cubic.c1 : ZMod 867319) ≠ 0 := by decide
theorem hpExp867319 : ¬ 867319 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 867319 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp867337 : Nat.Prime 867337 := by norm_num
theorem hc1867337 : (K28Cubic.c1 : ZMod 867337) ≠ 0 := by decide
theorem hpExp867337 : ¬ 867337 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 867337 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp867343 : Nat.Prime 867343 := by norm_num
theorem hc1867343 : (K28Cubic.c1 : ZMod 867343) ≠ 0 := by decide
theorem hpExp867343 : ¬ 867343 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 867343 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp867371 : Nat.Prime 867371 := by norm_num
theorem hc1867371 : (K28Cubic.c1 : ZMod 867371) ≠ 0 := by decide
theorem hpExp867371 : ¬ 867371 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 867371 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp867389 : Nat.Prime 867389 := by norm_num
theorem hc1867389 : (K28Cubic.c1 : ZMod 867389) ≠ 0 := by decide
theorem hpExp867389 : ¬ 867389 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 867389 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp867401 : Nat.Prime 867401 := by norm_num
theorem hc1867401 : (K28Cubic.c1 : ZMod 867401) ≠ 0 := by decide
theorem hpExp867401 : ¬ 867401 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 867401 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp867409 : Nat.Prime 867409 := by norm_num
theorem hc1867409 : (K28Cubic.c1 : ZMod 867409) ≠ 0 := by decide
theorem hpExp867409 : ¬ 867409 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 867409 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp867413 : Nat.Prime 867413 := by norm_num
theorem hc1867413 : (K28Cubic.c1 : ZMod 867413) ≠ 0 := by decide
theorem hpExp867413 : ¬ 867413 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 867413 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp867443 : Nat.Prime 867443 := by norm_num
theorem hc1867443 : (K28Cubic.c1 : ZMod 867443) ≠ 0 := by decide
theorem hpExp867443 : ¬ 867443 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 867443 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp867457 : Nat.Prime 867457 := by norm_num
theorem hc1867457 : (K28Cubic.c1 : ZMod 867457) ≠ 0 := by decide
theorem hpExp867457 : ¬ 867457 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 867457 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp867463 : Nat.Prime 867463 := by norm_num
theorem hc1867463 : (K28Cubic.c1 : ZMod 867463) ≠ 0 := by decide
theorem hpExp867463 : ¬ 867463 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 867463 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp867467 : Nat.Prime 867467 := by norm_num
theorem hc1867467 : (K28Cubic.c1 : ZMod 867467) ≠ 0 := by decide
theorem hpExp867467 : ¬ 867467 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 867467 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp867487 : Nat.Prime 867487 := by norm_num
theorem hc1867487 : (K28Cubic.c1 : ZMod 867487) ≠ 0 := by decide
theorem hpExp867487 : ¬ 867487 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 867487 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp867509 : Nat.Prime 867509 := by norm_num
theorem hc1867509 : (K28Cubic.c1 : ZMod 867509) ≠ 0 := by decide
theorem hpExp867509 : ¬ 867509 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 867509 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp867511 : Nat.Prime 867511 := by norm_num
theorem hc1867511 : (K28Cubic.c1 : ZMod 867511) ≠ 0 := by decide
theorem hpExp867511 : ¬ 867511 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 867511 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp867541 : Nat.Prime 867541 := by norm_num
theorem hc1867541 : (K28Cubic.c1 : ZMod 867541) ≠ 0 := by decide
theorem hpExp867541 : ¬ 867541 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 867541 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp867547 : Nat.Prime 867547 := by norm_num
theorem hc1867547 : (K28Cubic.c1 : ZMod 867547) ≠ 0 := by decide
theorem hpExp867547 : ¬ 867547 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 867547 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp867563 : Nat.Prime 867563 := by norm_num
theorem hc1867563 : (K28Cubic.c1 : ZMod 867563) ≠ 0 := by decide
theorem hpExp867563 : ¬ 867563 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 867563 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp867571 : Nat.Prime 867571 := by norm_num
theorem hc1867571 : (K28Cubic.c1 : ZMod 867571) ≠ 0 := by decide
theorem hpExp867571 : ¬ 867571 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 867571 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp867577 : Nat.Prime 867577 := by norm_num
theorem hc1867577 : (K28Cubic.c1 : ZMod 867577) ≠ 0 := by decide
theorem hpExp867577 : ¬ 867577 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 867577 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp867589 : Nat.Prime 867589 := by norm_num
theorem hc1867589 : (K28Cubic.c1 : ZMod 867589) ≠ 0 := by decide
theorem hpExp867589 : ¬ 867589 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 867589 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp867617 : Nat.Prime 867617 := by norm_num
theorem hc1867617 : (K28Cubic.c1 : ZMod 867617) ≠ 0 := by decide
theorem hpExp867617 : ¬ 867617 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 867617 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp867619 : Nat.Prime 867619 := by norm_num
theorem hc1867619 : (K28Cubic.c1 : ZMod 867619) ≠ 0 := by decide
theorem hpExp867619 : ¬ 867619 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 867619 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp867623 : Nat.Prime 867623 := by norm_num
theorem hc1867623 : (K28Cubic.c1 : ZMod 867623) ≠ 0 := by decide
theorem hpExp867623 : ¬ 867623 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 867623 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp867641 : Nat.Prime 867641 := by norm_num
theorem hc1867641 : (K28Cubic.c1 : ZMod 867641) ≠ 0 := by decide
theorem hpExp867641 : ¬ 867641 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 867641 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp867653 : Nat.Prime 867653 := by norm_num
theorem hc1867653 : (K28Cubic.c1 : ZMod 867653) ≠ 0 := by decide
theorem hpExp867653 : ¬ 867653 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 867653 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp867679 : Nat.Prime 867679 := by norm_num
theorem hc1867679 : (K28Cubic.c1 : ZMod 867679) ≠ 0 := by decide
theorem hpExp867679 : ¬ 867679 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 867679 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp867689 : Nat.Prime 867689 := by norm_num
theorem hc1867689 : (K28Cubic.c1 : ZMod 867689) ≠ 0 := by decide
theorem hpExp867689 : ¬ 867689 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 867689 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp867701 : Nat.Prime 867701 := by norm_num
theorem hc1867701 : (K28Cubic.c1 : ZMod 867701) ≠ 0 := by decide
theorem hpExp867701 : ¬ 867701 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 867701 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp867719 : Nat.Prime 867719 := by norm_num
theorem hc1867719 : (K28Cubic.c1 : ZMod 867719) ≠ 0 := by decide
theorem hpExp867719 : ¬ 867719 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 867719 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp867733 : Nat.Prime 867733 := by norm_num
theorem hc1867733 : (K28Cubic.c1 : ZMod 867733) ≠ 0 := by decide
theorem hpExp867733 : ¬ 867733 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 867733 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp867743 : Nat.Prime 867743 := by norm_num
theorem hc1867743 : (K28Cubic.c1 : ZMod 867743) ≠ 0 := by decide
theorem hpExp867743 : ¬ 867743 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 867743 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp867773 : Nat.Prime 867773 := by norm_num
theorem hc1867773 : (K28Cubic.c1 : ZMod 867773) ≠ 0 := by decide
theorem hpExp867773 : ¬ 867773 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 867773 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp867803 : Nat.Prime 867803 := by norm_num
theorem hc1867803 : (K28Cubic.c1 : ZMod 867803) ≠ 0 := by decide
theorem hpExp867803 : ¬ 867803 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 867803 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp867817 : Nat.Prime 867817 := by norm_num
theorem hc1867817 : (K28Cubic.c1 : ZMod 867817) ≠ 0 := by decide
theorem hpExp867817 : ¬ 867817 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 867817 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp867827 : Nat.Prime 867827 := by norm_num
theorem hc1867827 : (K28Cubic.c1 : ZMod 867827) ≠ 0 := by decide
theorem hpExp867827 : ¬ 867827 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 867827 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp867829 : Nat.Prime 867829 := by norm_num
theorem hc1867829 : (K28Cubic.c1 : ZMod 867829) ≠ 0 := by decide
theorem hpExp867829 : ¬ 867829 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 867829 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp867857 : Nat.Prime 867857 := by norm_num
theorem hc1867857 : (K28Cubic.c1 : ZMod 867857) ≠ 0 := by decide
theorem hpExp867857 : ¬ 867857 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 867857 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp867871 : Nat.Prime 867871 := by norm_num
theorem hc1867871 : (K28Cubic.c1 : ZMod 867871) ≠ 0 := by decide
theorem hpExp867871 : ¬ 867871 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 867871 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp867887 : Nat.Prime 867887 := by norm_num
theorem hc1867887 : (K28Cubic.c1 : ZMod 867887) ≠ 0 := by decide
theorem hpExp867887 : ¬ 867887 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 867887 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp867913 : Nat.Prime 867913 := by norm_num
theorem hc1867913 : (K28Cubic.c1 : ZMod 867913) ≠ 0 := by decide
theorem hpExp867913 : ¬ 867913 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 867913 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp867943 : Nat.Prime 867943 := by norm_num
theorem hc1867943 : (K28Cubic.c1 : ZMod 867943) ≠ 0 := by decide
theorem hpExp867943 : ¬ 867943 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 867943 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp867947 : Nat.Prime 867947 := by norm_num
theorem hc1867947 : (K28Cubic.c1 : ZMod 867947) ≠ 0 := by decide
theorem hpExp867947 : ¬ 867947 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 867947 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp867959 : Nat.Prime 867959 := by norm_num
theorem hc1867959 : (K28Cubic.c1 : ZMod 867959) ≠ 0 := by decide
theorem hpExp867959 : ¬ 867959 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 867959 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp867991 : Nat.Prime 867991 := by norm_num
theorem hc1867991 : (K28Cubic.c1 : ZMod 867991) ≠ 0 := by decide
theorem hpExp867991 : ¬ 867991 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 867991 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp868033 : Nat.Prime 868033 := by norm_num
theorem hc1868033 : (K28Cubic.c1 : ZMod 868033) ≠ 0 := by decide
theorem hpExp868033 : ¬ 868033 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 868033 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp868051 : Nat.Prime 868051 := by norm_num
theorem hc1868051 : (K28Cubic.c1 : ZMod 868051) ≠ 0 := by decide
theorem hpExp868051 : ¬ 868051 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 868051 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp868073 : Nat.Prime 868073 := by norm_num
theorem hc1868073 : (K28Cubic.c1 : ZMod 868073) ≠ 0 := by decide
theorem hpExp868073 : ¬ 868073 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 868073 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp868081 : Nat.Prime 868081 := by norm_num
theorem hc1868081 : (K28Cubic.c1 : ZMod 868081) ≠ 0 := by decide
theorem hpExp868081 : ¬ 868081 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 868081 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp868103 : Nat.Prime 868103 := by norm_num
theorem hc1868103 : (K28Cubic.c1 : ZMod 868103) ≠ 0 := by decide
theorem hpExp868103 : ¬ 868103 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 868103 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp868151 : Nat.Prime 868151 := by norm_num
theorem hc1868151 : (K28Cubic.c1 : ZMod 868151) ≠ 0 := by decide
theorem hpExp868151 : ¬ 868151 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 868151 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp868171 : Nat.Prime 868171 := by norm_num
theorem hc1868171 : (K28Cubic.c1 : ZMod 868171) ≠ 0 := by decide
theorem hpExp868171 : ¬ 868171 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 868171 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp868177 : Nat.Prime 868177 := by norm_num
theorem hc1868177 : (K28Cubic.c1 : ZMod 868177) ≠ 0 := by decide
theorem hpExp868177 : ¬ 868177 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 868177 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp868211 : Nat.Prime 868211 := by norm_num
theorem hc1868211 : (K28Cubic.c1 : ZMod 868211) ≠ 0 := by decide
theorem hpExp868211 : ¬ 868211 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 868211 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp868229 : Nat.Prime 868229 := by norm_num
theorem hc1868229 : (K28Cubic.c1 : ZMod 868229) ≠ 0 := by decide
theorem hpExp868229 : ¬ 868229 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 868229 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp868267 : Nat.Prime 868267 := by norm_num
theorem hc1868267 : (K28Cubic.c1 : ZMod 868267) ≠ 0 := by decide
theorem hpExp868267 : ¬ 868267 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 868267 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp868313 : Nat.Prime 868313 := by norm_num
theorem hc1868313 : (K28Cubic.c1 : ZMod 868313) ≠ 0 := by decide
theorem hpExp868313 : ¬ 868313 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 868313 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp868381 : Nat.Prime 868381 := by norm_num
theorem hc1868381 : (K28Cubic.c1 : ZMod 868381) ≠ 0 := by decide
theorem hpExp868381 : ¬ 868381 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 868381 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp868397 : Nat.Prime 868397 := by norm_num
theorem hc1868397 : (K28Cubic.c1 : ZMod 868397) ≠ 0 := by decide
theorem hpExp868397 : ¬ 868397 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 868397 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp868409 : Nat.Prime 868409 := by norm_num
theorem hc1868409 : (K28Cubic.c1 : ZMod 868409) ≠ 0 := by decide
theorem hpExp868409 : ¬ 868409 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 868409 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp868423 : Nat.Prime 868423 := by norm_num
theorem hc1868423 : (K28Cubic.c1 : ZMod 868423) ≠ 0 := by decide
theorem hpExp868423 : ¬ 868423 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 868423 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp868451 : Nat.Prime 868451 := by norm_num
theorem hc1868451 : (K28Cubic.c1 : ZMod 868451) ≠ 0 := by decide
theorem hpExp868451 : ¬ 868451 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 868451 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp868453 : Nat.Prime 868453 := by norm_num
theorem hc1868453 : (K28Cubic.c1 : ZMod 868453) ≠ 0 := by decide
theorem hpExp868453 : ¬ 868453 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 868453 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp868489 : Nat.Prime 868489 := by norm_num
theorem hc1868489 : (K28Cubic.c1 : ZMod 868489) ≠ 0 := by decide
theorem hpExp868489 : ¬ 868489 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 868489 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp868493 : Nat.Prime 868493 := by norm_num
theorem hc1868493 : (K28Cubic.c1 : ZMod 868493) ≠ 0 := by decide
theorem hpExp868493 : ¬ 868493 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 868493 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp868529 : Nat.Prime 868529 := by norm_num
theorem hc1868529 : (K28Cubic.c1 : ZMod 868529) ≠ 0 := by decide
theorem hpExp868529 : ¬ 868529 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 868529 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp868537 : Nat.Prime 868537 := by norm_num
theorem hc1868537 : (K28Cubic.c1 : ZMod 868537) ≠ 0 := by decide
theorem hpExp868537 : ¬ 868537 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 868537 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp868559 : Nat.Prime 868559 := by norm_num
theorem hc1868559 : (K28Cubic.c1 : ZMod 868559) ≠ 0 := by decide
theorem hpExp868559 : ¬ 868559 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 868559 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp868561 : Nat.Prime 868561 := by norm_num
theorem hc1868561 : (K28Cubic.c1 : ZMod 868561) ≠ 0 := by decide
theorem hpExp868561 : ¬ 868561 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 868561 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp868577 : Nat.Prime 868577 := by norm_num
theorem hc1868577 : (K28Cubic.c1 : ZMod 868577) ≠ 0 := by decide
theorem hpExp868577 : ¬ 868577 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 868577 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp868603 : Nat.Prime 868603 := by norm_num
theorem hc1868603 : (K28Cubic.c1 : ZMod 868603) ≠ 0 := by decide
theorem hpExp868603 : ¬ 868603 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 868603 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp868613 : Nat.Prime 868613 := by norm_num
theorem hc1868613 : (K28Cubic.c1 : ZMod 868613) ≠ 0 := by decide
theorem hpExp868613 : ¬ 868613 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 868613 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp868639 : Nat.Prime 868639 := by norm_num
theorem hc1868639 : (K28Cubic.c1 : ZMod 868639) ≠ 0 := by decide
theorem hpExp868639 : ¬ 868639 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 868639 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp868663 : Nat.Prime 868663 := by norm_num
theorem hc1868663 : (K28Cubic.c1 : ZMod 868663) ≠ 0 := by decide
theorem hpExp868663 : ¬ 868663 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 868663 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp868669 : Nat.Prime 868669 := by norm_num
theorem hc1868669 : (K28Cubic.c1 : ZMod 868669) ≠ 0 := by decide
theorem hpExp868669 : ¬ 868669 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 868669 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp868739 : Nat.Prime 868739 := by norm_num
theorem hc1868739 : (K28Cubic.c1 : ZMod 868739) ≠ 0 := by decide
theorem hpExp868739 : ¬ 868739 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 868739 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp868771 : Nat.Prime 868771 := by norm_num
theorem hc1868771 : (K28Cubic.c1 : ZMod 868771) ≠ 0 := by decide
theorem hpExp868771 : ¬ 868771 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 868771 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp868783 : Nat.Prime 868783 := by norm_num
theorem hc1868783 : (K28Cubic.c1 : ZMod 868783) ≠ 0 := by decide
theorem hpExp868783 : ¬ 868783 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 868783 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp868793 : Nat.Prime 868793 := by norm_num
theorem hc1868793 : (K28Cubic.c1 : ZMod 868793) ≠ 0 := by decide
theorem hpExp868793 : ¬ 868793 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 868793 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp868799 : Nat.Prime 868799 := by norm_num
theorem hc1868799 : (K28Cubic.c1 : ZMod 868799) ≠ 0 := by decide
theorem hpExp868799 : ¬ 868799 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 868799 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp868849 : Nat.Prime 868849 := by norm_num
theorem hc1868849 : (K28Cubic.c1 : ZMod 868849) ≠ 0 := by decide
theorem hpExp868849 : ¬ 868849 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 868849 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp868867 : Nat.Prime 868867 := by norm_num
theorem hc1868867 : (K28Cubic.c1 : ZMod 868867) ≠ 0 := by decide
theorem hpExp868867 : ¬ 868867 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 868867 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp868873 : Nat.Prime 868873 := by norm_num
theorem hc1868873 : (K28Cubic.c1 : ZMod 868873) ≠ 0 := by decide
theorem hpExp868873 : ¬ 868873 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 868873 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp868877 : Nat.Prime 868877 := by norm_num
theorem hc1868877 : (K28Cubic.c1 : ZMod 868877) ≠ 0 := by decide
theorem hpExp868877 : ¬ 868877 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 868877 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp868891 : Nat.Prime 868891 := by norm_num
theorem hc1868891 : (K28Cubic.c1 : ZMod 868891) ≠ 0 := by decide
theorem hpExp868891 : ¬ 868891 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 868891 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp868909 : Nat.Prime 868909 := by norm_num
theorem hc1868909 : (K28Cubic.c1 : ZMod 868909) ≠ 0 := by decide
theorem hpExp868909 : ¬ 868909 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 868909 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp868951 : Nat.Prime 868951 := by norm_num
theorem hc1868951 : (K28Cubic.c1 : ZMod 868951) ≠ 0 := by decide
theorem hpExp868951 : ¬ 868951 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 868951 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp868957 : Nat.Prime 868957 := by norm_num
theorem hc1868957 : (K28Cubic.c1 : ZMod 868957) ≠ 0 := by decide
theorem hpExp868957 : ¬ 868957 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 868957 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp868997 : Nat.Prime 868997 := by norm_num
theorem hc1868997 : (K28Cubic.c1 : ZMod 868997) ≠ 0 := by decide
theorem hpExp868997 : ¬ 868997 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 868997 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp869017 : Nat.Prime 869017 := by norm_num
theorem hc1869017 : (K28Cubic.c1 : ZMod 869017) ≠ 0 := by decide
theorem hpExp869017 : ¬ 869017 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 869017 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp869021 : Nat.Prime 869021 := by norm_num
theorem hc1869021 : (K28Cubic.c1 : ZMod 869021) ≠ 0 := by decide
theorem hpExp869021 : ¬ 869021 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 869021 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp869039 : Nat.Prime 869039 := by norm_num
theorem hc1869039 : (K28Cubic.c1 : ZMod 869039) ≠ 0 := by decide
theorem hpExp869039 : ¬ 869039 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 869039 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp869053 : Nat.Prime 869053 := by norm_num
theorem hc1869053 : (K28Cubic.c1 : ZMod 869053) ≠ 0 := by decide
theorem hpExp869053 : ¬ 869053 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 869053 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp869059 : Nat.Prime 869059 := by norm_num
theorem hc1869059 : (K28Cubic.c1 : ZMod 869059) ≠ 0 := by decide
theorem hpExp869059 : ¬ 869059 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 869059 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp869173 : Nat.Prime 869173 := by norm_num
theorem hc1869173 : (K28Cubic.c1 : ZMod 869173) ≠ 0 := by decide
theorem hpExp869173 : ¬ 869173 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 869173 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp869203 : Nat.Prime 869203 := by norm_num
theorem hc1869203 : (K28Cubic.c1 : ZMod 869203) ≠ 0 := by decide
theorem hpExp869203 : ¬ 869203 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 869203 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp869233 : Nat.Prime 869233 := by norm_num
theorem hc1869233 : (K28Cubic.c1 : ZMod 869233) ≠ 0 := by decide
theorem hpExp869233 : ¬ 869233 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 869233 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp869249 : Nat.Prime 869249 := by norm_num
theorem hc1869249 : (K28Cubic.c1 : ZMod 869249) ≠ 0 := by decide
theorem hpExp869249 : ¬ 869249 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 869249 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp869251 : Nat.Prime 869251 := by norm_num
theorem hc1869251 : (K28Cubic.c1 : ZMod 869251) ≠ 0 := by decide
theorem hpExp869251 : ¬ 869251 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 869251 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp869257 : Nat.Prime 869257 := by norm_num
theorem hc1869257 : (K28Cubic.c1 : ZMod 869257) ≠ 0 := by decide
theorem hpExp869257 : ¬ 869257 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 869257 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp869273 : Nat.Prime 869273 := by norm_num
theorem hc1869273 : (K28Cubic.c1 : ZMod 869273) ≠ 0 := by decide
theorem hpExp869273 : ¬ 869273 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 869273 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp869291 : Nat.Prime 869291 := by norm_num
theorem hc1869291 : (K28Cubic.c1 : ZMod 869291) ≠ 0 := by decide
theorem hpExp869291 : ¬ 869291 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 869291 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp869293 : Nat.Prime 869293 := by norm_num
theorem hc1869293 : (K28Cubic.c1 : ZMod 869293) ≠ 0 := by decide
theorem hpExp869293 : ¬ 869293 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 869293 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp869299 : Nat.Prime 869299 := by norm_num
theorem hc1869299 : (K28Cubic.c1 : ZMod 869299) ≠ 0 := by decide
theorem hpExp869299 : ¬ 869299 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 869299 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp869317 : Nat.Prime 869317 := by norm_num
theorem hc1869317 : (K28Cubic.c1 : ZMod 869317) ≠ 0 := by decide
theorem hpExp869317 : ¬ 869317 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 869317 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp869321 : Nat.Prime 869321 := by norm_num
theorem hc1869321 : (K28Cubic.c1 : ZMod 869321) ≠ 0 := by decide
theorem hpExp869321 : ¬ 869321 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 869321 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp869369 : Nat.Prime 869369 := by norm_num
theorem hc1869369 : (K28Cubic.c1 : ZMod 869369) ≠ 0 := by decide
theorem hpExp869369 : ¬ 869369 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 869369 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp869399 : Nat.Prime 869399 := by norm_num
theorem hc1869399 : (K28Cubic.c1 : ZMod 869399) ≠ 0 := by decide
theorem hpExp869399 : ¬ 869399 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 869399 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp869413 : Nat.Prime 869413 := by norm_num
theorem hc1869413 : (K28Cubic.c1 : ZMod 869413) ≠ 0 := by decide
theorem hpExp869413 : ¬ 869413 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 869413 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp869437 : Nat.Prime 869437 := by norm_num
theorem hc1869437 : (K28Cubic.c1 : ZMod 869437) ≠ 0 := by decide
theorem hpExp869437 : ¬ 869437 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 869437 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp869443 : Nat.Prime 869443 := by norm_num
theorem hc1869443 : (K28Cubic.c1 : ZMod 869443) ≠ 0 := by decide
theorem hpExp869443 : ¬ 869443 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 869443 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp869467 : Nat.Prime 869467 := by norm_num
theorem hc1869467 : (K28Cubic.c1 : ZMod 869467) ≠ 0 := by decide
theorem hpExp869467 : ¬ 869467 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 869467 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp869471 : Nat.Prime 869471 := by norm_num
theorem hc1869471 : (K28Cubic.c1 : ZMod 869471) ≠ 0 := by decide
theorem hpExp869471 : ¬ 869471 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 869471 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp869489 : Nat.Prime 869489 := by norm_num
theorem hc1869489 : (K28Cubic.c1 : ZMod 869489) ≠ 0 := by decide
theorem hpExp869489 : ¬ 869489 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 869489 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp869501 : Nat.Prime 869501 := by norm_num
theorem hc1869501 : (K28Cubic.c1 : ZMod 869501) ≠ 0 := by decide
theorem hpExp869501 : ¬ 869501 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 869501 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp869521 : Nat.Prime 869521 := by norm_num
theorem hc1869521 : (K28Cubic.c1 : ZMod 869521) ≠ 0 := by decide
theorem hpExp869521 : ¬ 869521 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 869521 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp869551 : Nat.Prime 869551 := by norm_num
theorem hc1869551 : (K28Cubic.c1 : ZMod 869551) ≠ 0 := by decide
theorem hpExp869551 : ¬ 869551 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 869551 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp869563 : Nat.Prime 869563 := by norm_num
theorem hc1869563 : (K28Cubic.c1 : ZMod 869563) ≠ 0 := by decide
theorem hpExp869563 : ¬ 869563 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 869563 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp869587 : Nat.Prime 869587 := by norm_num
theorem hc1869587 : (K28Cubic.c1 : ZMod 869587) ≠ 0 := by decide
theorem hpExp869587 : ¬ 869587 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 869587 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp869597 : Nat.Prime 869597 := by norm_num
theorem hc1869597 : (K28Cubic.c1 : ZMod 869597) ≠ 0 := by decide
theorem hpExp869597 : ¬ 869597 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 869597 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp869657 : Nat.Prime 869657 := by norm_num
theorem hc1869657 : (K28Cubic.c1 : ZMod 869657) ≠ 0 := by decide
theorem hpExp869657 : ¬ 869657 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 869657 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp869683 : Nat.Prime 869683 := by norm_num
theorem hc1869683 : (K28Cubic.c1 : ZMod 869683) ≠ 0 := by decide
theorem hpExp869683 : ¬ 869683 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 869683 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp869689 : Nat.Prime 869689 := by norm_num
theorem hc1869689 : (K28Cubic.c1 : ZMod 869689) ≠ 0 := by decide
theorem hpExp869689 : ¬ 869689 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 869689 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp869707 : Nat.Prime 869707 := by norm_num
theorem hc1869707 : (K28Cubic.c1 : ZMod 869707) ≠ 0 := by decide
theorem hpExp869707 : ¬ 869707 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 869707 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block68608

/-- Raw-root certificates 68608 through 68863; original columns are stored explicitly. -/
def cert68608 : Fin 256 → RootCert := ![
  { original := ⟨68625, by norm_num⟩, p := 866161, hp := Block68608.hp866161, r := 268936, t := 472386, hrt := by decide, hc1 := Block68608.hc1866161, hpExp := Block68608.hpExp866161, ht := by decide },
  { original := ⟨68626, by norm_num⟩, p := 866183, hp := Block68608.hp866183, r := 246737, t := 220625, hrt := by decide, hc1 := Block68608.hc1866183, hpExp := Block68608.hpExp866183, ht := by decide },
  { original := ⟨68627, by norm_num⟩, p := 866221, hp := Block68608.hp866221, r := 785409, t := 228054, hrt := by decide, hc1 := Block68608.hc1866221, hpExp := Block68608.hpExp866221, ht := by decide },
  { original := ⟨68628, by norm_num⟩, p := 866231, hp := Block68608.hp866231, r := 485498, t := 797330, hrt := by decide, hc1 := Block68608.hc1866231, hpExp := Block68608.hpExp866231, ht := by decide },
  { original := ⟨68629, by norm_num⟩, p := 866279, hp := Block68608.hp866279, r := 526517, t := 859914, hrt := by decide, hc1 := Block68608.hc1866279, hpExp := Block68608.hpExp866279, ht := by decide },
  { original := ⟨68630, by norm_num⟩, p := 866279, hp := Block68608.hp866279, r := 663107, t := 583930, hrt := by decide, hc1 := Block68608.hc1866279, hpExp := Block68608.hpExp866279, ht := by decide },
  { original := ⟨68631, by norm_num⟩, p := 866279, hp := Block68608.hp866279, r := 825889, t := 288714, hrt := by decide, hc1 := Block68608.hc1866279, hpExp := Block68608.hpExp866279, ht := by decide },
  { original := ⟨68632, by norm_num⟩, p := 866293, hp := Block68608.hp866293, r := 259984, t := 24097, hrt := by decide, hc1 := Block68608.hc1866293, hpExp := Block68608.hpExp866293, ht := by decide },
  { original := ⟨68633, by norm_num⟩, p := 866309, hp := Block68608.hp866309, r := 742019, t := 571720, hrt := by decide, hc1 := Block68608.hc1866309, hpExp := Block68608.hpExp866309, ht := by decide },
  { original := ⟨68634, by norm_num⟩, p := 866311, hp := Block68608.hp866311, r := 632462, t := 185733, hrt := by decide, hc1 := Block68608.hc1866311, hpExp := Block68608.hpExp866311, ht := by decide },
  { original := ⟨68635, by norm_num⟩, p := 866329, hp := Block68608.hp866329, r := 818612, t := 785796, hrt := by decide, hc1 := Block68608.hc1866329, hpExp := Block68608.hpExp866329, ht := by decide },
  { original := ⟨68636, by norm_num⟩, p := 866431, hp := Block68608.hp866431, r := 729484, t := 380324, hrt := by decide, hc1 := Block68608.hc1866431, hpExp := Block68608.hpExp866431, ht := by decide },
  { original := ⟨68637, by norm_num⟩, p := 866461, hp := Block68608.hp866461, r := 532916, t := 736624, hrt := by decide, hc1 := Block68608.hc1866461, hpExp := Block68608.hpExp866461, ht := by decide },
  { original := ⟨68638, by norm_num⟩, p := 866471, hp := Block68608.hp866471, r := 57269, t := 773198, hrt := by decide, hc1 := Block68608.hc1866471, hpExp := Block68608.hpExp866471, ht := by decide },
  { original := ⟨68639, by norm_num⟩, p := 866471, hp := Block68608.hp866471, r := 104615, t := 602586, hrt := by decide, hc1 := Block68608.hc1866471, hpExp := Block68608.hpExp866471, ht := by decide },
  { original := ⟨68640, by norm_num⟩, p := 866471, hp := Block68608.hp866471, r := 574400, t := 357158, hrt := by decide, hc1 := Block68608.hc1866471, hpExp := Block68608.hpExp866471, ht := by decide },
  { original := ⟨68641, by norm_num⟩, p := 866477, hp := Block68608.hp866477, r := 465360, t := 23575, hrt := by decide, hc1 := Block68608.hc1866477, hpExp := Block68608.hpExp866477, ht := by decide },
  { original := ⟨68642, by norm_num⟩, p := 866519, hp := Block68608.hp866519, r := 350411, t := 79687, hrt := by decide, hc1 := Block68608.hc1866519, hpExp := Block68608.hpExp866519, ht := by decide },
  { original := ⟨68643, by norm_num⟩, p := 866519, hp := Block68608.hp866519, r := 653373, t := 842380, hrt := by decide, hc1 := Block68608.hc1866519, hpExp := Block68608.hpExp866519, ht := by decide },
  { original := ⟨68644, by norm_num⟩, p := 866519, hp := Block68608.hp866519, r := 733640, t := 810971, hrt := by decide, hc1 := Block68608.hc1866519, hpExp := Block68608.hpExp866519, ht := by decide },
  { original := ⟨68645, by norm_num⟩, p := 866573, hp := Block68608.hp866573, r := 385438, t := 429249, hrt := by decide, hc1 := Block68608.hc1866573, hpExp := Block68608.hpExp866573, ht := by decide },
  { original := ⟨68646, by norm_num⟩, p := 866581, hp := Block68608.hp866581, r := 461379, t := 414530, hrt := by decide, hc1 := Block68608.hc1866581, hpExp := Block68608.hpExp866581, ht := by decide },
  { original := ⟨68647, by norm_num⟩, p := 866629, hp := Block68608.hp866629, r := 45360, t := 92426, hrt := by decide, hc1 := Block68608.hc1866629, hpExp := Block68608.hpExp866629, ht := by decide },
  { original := ⟨68648, by norm_num⟩, p := 866653, hp := Block68608.hp866653, r := 663114, t := 354688, hrt := by decide, hc1 := Block68608.hc1866653, hpExp := Block68608.hpExp866653, ht := by decide },
  { original := ⟨68649, by norm_num⟩, p := 866683, hp := Block68608.hp866683, r := 214775, t := 257698, hrt := by decide, hc1 := Block68608.hc1866683, hpExp := Block68608.hpExp866683, ht := by decide },
  { original := ⟨68650, by norm_num⟩, p := 866689, hp := Block68608.hp866689, r := 30320, t := 15913, hrt := by decide, hc1 := Block68608.hc1866689, hpExp := Block68608.hpExp866689, ht := by decide },
  { original := ⟨68651, by norm_num⟩, p := 866707, hp := Block68608.hp866707, r := 641370, t := 657763, hrt := by decide, hc1 := Block68608.hc1866707, hpExp := Block68608.hpExp866707, ht := by decide },
  { original := ⟨68652, by norm_num⟩, p := 866713, hp := Block68608.hp866713, r := 120668, t := 422180, hrt := by decide, hc1 := Block68608.hc1866713, hpExp := Block68608.hpExp866713, ht := by decide },
  { original := ⟨68653, by norm_num⟩, p := 866717, hp := Block68608.hp866717, r := 823588, t := 173410, hrt := by decide, hc1 := Block68608.hc1866717, hpExp := Block68608.hpExp866717, ht := by decide },
  { original := ⟨68654, by norm_num⟩, p := 866737, hp := Block68608.hp866737, r := 97337, t := 57955, hrt := by decide, hc1 := Block68608.hc1866737, hpExp := Block68608.hpExp866737, ht := by decide },
  { original := ⟨68655, by norm_num⟩, p := 866743, hp := Block68608.hp866743, r := 13406, t := 705331, hrt := by decide, hc1 := Block68608.hc1866743, hpExp := Block68608.hpExp866743, ht := by decide },
  { original := ⟨68656, by norm_num⟩, p := 866743, hp := Block68608.hp866743, r := 469269, t := 428900, hrt := by decide, hc1 := Block68608.hc1866743, hpExp := Block68608.hpExp866743, ht := by decide },
  { original := ⟨68657, by norm_num⟩, p := 866743, hp := Block68608.hp866743, r := 681716, t := 599255, hrt := by decide, hc1 := Block68608.hc1866743, hpExp := Block68608.hpExp866743, ht := by decide },
  { original := ⟨68658, by norm_num⟩, p := 866759, hp := Block68608.hp866759, r := 422657, t := 86030, hrt := by decide, hc1 := Block68608.hc1866759, hpExp := Block68608.hpExp866759, ht := by decide },
  { original := ⟨68659, by norm_num⟩, p := 866777, hp := Block68608.hp866777, r := 504710, t := 12443, hrt := by decide, hc1 := Block68608.hc1866777, hpExp := Block68608.hpExp866777, ht := by decide },
  { original := ⟨68660, by norm_num⟩, p := 866777, hp := Block68608.hp866777, r := 627649, t := 344533, hrt := by decide, hc1 := Block68608.hc1866777, hpExp := Block68608.hpExp866777, ht := by decide },
  { original := ⟨68661, by norm_num⟩, p := 866777, hp := Block68608.hp866777, r := 818405, t := 509801, hrt := by decide, hc1 := Block68608.hc1866777, hpExp := Block68608.hpExp866777, ht := by decide },
  { original := ⟨68662, by norm_num⟩, p := 866819, hp := Block68608.hp866819, r := 550831, t := 497617, hrt := by decide, hc1 := Block68608.hc1866819, hpExp := Block68608.hpExp866819, ht := by decide },
  { original := ⟨68663, by norm_num⟩, p := 866843, hp := Block68608.hp866843, r := 53592, t := 519158, hrt := by decide, hc1 := Block68608.hc1866843, hpExp := Block68608.hpExp866843, ht := by decide },
  { original := ⟨68664, by norm_num⟩, p := 866843, hp := Block68608.hp866843, r := 376811, t := 166365, hrt := by decide, hc1 := Block68608.hc1866843, hpExp := Block68608.hpExp866843, ht := by decide },
  { original := ⟨68665, by norm_num⟩, p := 866843, hp := Block68608.hp866843, r := 422866, t := 181320, hrt := by decide, hc1 := Block68608.hc1866843, hpExp := Block68608.hpExp866843, ht := by decide },
  { original := ⟨68666, by norm_num⟩, p := 866849, hp := Block68608.hp866849, r := 509240, t := 681769, hrt := by decide, hc1 := Block68608.hc1866849, hpExp := Block68608.hpExp866849, ht := by decide },
  { original := ⟨68667, by norm_num⟩, p := 866857, hp := Block68608.hp866857, r := 1677, t := 506591, hrt := by decide, hc1 := Block68608.hc1866857, hpExp := Block68608.hpExp866857, ht := by decide },
  { original := ⟨68668, by norm_num⟩, p := 866869, hp := Block68608.hp866869, r := 373911, t := 540923, hrt := by decide, hc1 := Block68608.hc1866869, hpExp := Block68608.hpExp866869, ht := by decide },
  { original := ⟨68669, by norm_num⟩, p := 866927, hp := Block68608.hp866927, r := 831996, t := 708372, hrt := by decide, hc1 := Block68608.hc1866927, hpExp := Block68608.hpExp866927, ht := by decide },
  { original := ⟨68670, by norm_num⟩, p := 866933, hp := Block68608.hp866933, r := 457703, t := 364023, hrt := by decide, hc1 := Block68608.hc1866933, hpExp := Block68608.hpExp866933, ht := by decide },
  { original := ⟨68671, by norm_num⟩, p := 866941, hp := Block68608.hp866941, r := 665734, t := 607715, hrt := by decide, hc1 := Block68608.hc1866941, hpExp := Block68608.hpExp866941, ht := by decide },
  { original := ⟨68672, by norm_num⟩, p := 866963, hp := Block68608.hp866963, r := 341595, t := 28369, hrt := by decide, hc1 := Block68608.hc1866963, hpExp := Block68608.hpExp866963, ht := by decide },
  { original := ⟨68673, by norm_num⟩, p := 866963, hp := Block68608.hp866963, r := 376427, t := 62097, hrt := by decide, hc1 := Block68608.hc1866963, hpExp := Block68608.hpExp866963, ht := by decide },
  { original := ⟨68674, by norm_num⟩, p := 866963, hp := Block68608.hp866963, r := 535139, t := 776497, hrt := by decide, hc1 := Block68608.hc1866963, hpExp := Block68608.hpExp866963, ht := by decide },
  { original := ⟨68675, by norm_num⟩, p := 866969, hp := Block68608.hp866969, r := 25569, t := 341252, hrt := by decide, hc1 := Block68608.hc1866969, hpExp := Block68608.hpExp866969, ht := by decide },
  { original := ⟨68676, by norm_num⟩, p := 867011, hp := Block68608.hp867011, r := 130782, t := 152850, hrt := by decide, hc1 := Block68608.hc1867011, hpExp := Block68608.hpExp867011, ht := by decide },
  { original := ⟨68677, by norm_num⟩, p := 867023, hp := Block68608.hp867023, r := 70931, t := 276255, hrt := by decide, hc1 := Block68608.hc1867023, hpExp := Block68608.hpExp867023, ht := by decide },
  { original := ⟨68678, by norm_num⟩, p := 867023, hp := Block68608.hp867023, r := 576699, t := 192853, hrt := by decide, hc1 := Block68608.hc1867023, hpExp := Block68608.hpExp867023, ht := by decide },
  { original := ⟨68679, by norm_num⟩, p := 867023, hp := Block68608.hp867023, r := 802363, t := 397915, hrt := by decide, hc1 := Block68608.hc1867023, hpExp := Block68608.hpExp867023, ht := by decide },
  { original := ⟨68680, by norm_num⟩, p := 867059, hp := Block68608.hp867059, r := 549514, t := 790134, hrt := by decide, hc1 := Block68608.hc1867059, hpExp := Block68608.hpExp867059, ht := by decide },
  { original := ⟨68681, by norm_num⟩, p := 867067, hp := Block68608.hp867067, r := 91033, t := 531353, hrt := by decide, hc1 := Block68608.hc1867067, hpExp := Block68608.hpExp867067, ht := by decide },
  { original := ⟨68682, by norm_num⟩, p := 867067, hp := Block68608.hp867067, r := 94413, t := 412801, hrt := by decide, hc1 := Block68608.hc1867067, hpExp := Block68608.hpExp867067, ht := by decide },
  { original := ⟨68683, by norm_num⟩, p := 867067, hp := Block68608.hp867067, r := 127630, t := 789980, hrt := by decide, hc1 := Block68608.hc1867067, hpExp := Block68608.hpExp867067, ht := by decide },
  { original := ⟨68684, by norm_num⟩, p := 867079, hp := Block68608.hp867079, r := 269759, t := 343623, hrt := by decide, hc1 := Block68608.hc1867079, hpExp := Block68608.hpExp867079, ht := by decide },
  { original := ⟨68685, by norm_num⟩, p := 867079, hp := Block68608.hp867079, r := 498400, t := 561301, hrt := by decide, hc1 := Block68608.hc1867079, hpExp := Block68608.hpExp867079, ht := by decide },
  { original := ⟨68686, by norm_num⟩, p := 867079, hp := Block68608.hp867079, r := 836394, t := 829234, hrt := by decide, hc1 := Block68608.hc1867079, hpExp := Block68608.hpExp867079, ht := by decide },
  { original := ⟨68687, by norm_num⟩, p := 867091, hp := Block68608.hp867091, r := 105509, t := 315889, hrt := by decide, hc1 := Block68608.hc1867091, hpExp := Block68608.hpExp867091, ht := by decide },
  { original := ⟨68688, by norm_num⟩, p := 867121, hp := Block68608.hp867121, r := 204892, t := 288956, hrt := by decide, hc1 := Block68608.hc1867121, hpExp := Block68608.hpExp867121, ht := by decide },
  { original := ⟨68689, by norm_num⟩, p := 867121, hp := Block68608.hp867121, r := 271329, t := 490997, hrt := by decide, hc1 := Block68608.hc1867121, hpExp := Block68608.hpExp867121, ht := by decide },
  { original := ⟨68690, by norm_num⟩, p := 867121, hp := Block68608.hp867121, r := 501874, t := 87168, hrt := by decide, hc1 := Block68608.hc1867121, hpExp := Block68608.hpExp867121, ht := by decide },
  { original := ⟨68691, by norm_num⟩, p := 867131, hp := Block68608.hp867131, r := 740241, t := 745397, hrt := by decide, hc1 := Block68608.hc1867131, hpExp := Block68608.hpExp867131, ht := by decide },
  { original := ⟨68692, by norm_num⟩, p := 867143, hp := Block68608.hp867143, r := 64373, t := 25727, hrt := by decide, hc1 := Block68608.hc1867143, hpExp := Block68608.hpExp867143, ht := by decide },
  { original := ⟨68693, by norm_num⟩, p := 867151, hp := Block68608.hp867151, r := 6904, t := 598416, hrt := by decide, hc1 := Block68608.hc1867151, hpExp := Block68608.hpExp867151, ht := by decide },
  { original := ⟨68694, by norm_num⟩, p := 867161, hp := Block68608.hp867161, r := 243520, t := 181704, hrt := by decide, hc1 := Block68608.hc1867161, hpExp := Block68608.hpExp867161, ht := by decide },
  { original := ⟨68695, by norm_num⟩, p := 867227, hp := Block68608.hp867227, r := 681753, t := 307090, hrt := by decide, hc1 := Block68608.hc1867227, hpExp := Block68608.hpExp867227, ht := by decide },
  { original := ⟨68696, by norm_num⟩, p := 867253, hp := Block68608.hp867253, r := 103096, t := 63834, hrt := by decide, hc1 := Block68608.hc1867253, hpExp := Block68608.hpExp867253, ht := by decide },
  { original := ⟨68697, by norm_num⟩, p := 867257, hp := Block68608.hp867257, r := 384313, t := 522199, hrt := by decide, hc1 := Block68608.hc1867257, hpExp := Block68608.hpExp867257, ht := by decide },
  { original := ⟨68698, by norm_num⟩, p := 867271, hp := Block68608.hp867271, r := 654562, t := 504094, hrt := by decide, hc1 := Block68608.hc1867271, hpExp := Block68608.hpExp867271, ht := by decide },
  { original := ⟨68699, by norm_num⟩, p := 867281, hp := Block68608.hp867281, r := 380274, t := 500749, hrt := by decide, hc1 := Block68608.hc1867281, hpExp := Block68608.hpExp867281, ht := by decide },
  { original := ⟨68700, by norm_num⟩, p := 867301, hp := Block68608.hp867301, r := 320684, t := 584352, hrt := by decide, hc1 := Block68608.hc1867301, hpExp := Block68608.hpExp867301, ht := by decide },
  { original := ⟨68701, by norm_num⟩, p := 867319, hp := Block68608.hp867319, r := 131788, t := 360216, hrt := by decide, hc1 := Block68608.hc1867319, hpExp := Block68608.hpExp867319, ht := by decide },
  { original := ⟨68702, by norm_num⟩, p := 867337, hp := Block68608.hp867337, r := 260501, t := 131795, hrt := by decide, hc1 := Block68608.hc1867337, hpExp := Block68608.hpExp867337, ht := by decide },
  { original := ⟨68703, by norm_num⟩, p := 867337, hp := Block68608.hp867337, r := 267820, t := 477266, hrt := by decide, hc1 := Block68608.hc1867337, hpExp := Block68608.hpExp867337, ht := by decide },
  { original := ⟨68704, by norm_num⟩, p := 867337, hp := Block68608.hp867337, r := 495433, t := 258276, hrt := by decide, hc1 := Block68608.hc1867337, hpExp := Block68608.hpExp867337, ht := by decide },
  { original := ⟨68705, by norm_num⟩, p := 867343, hp := Block68608.hp867343, r := 82962, t := 602111, hrt := by decide, hc1 := Block68608.hc1867343, hpExp := Block68608.hpExp867343, ht := by decide },
  { original := ⟨68706, by norm_num⟩, p := 867371, hp := Block68608.hp867371, r := 143024, t := 482744, hrt := by decide, hc1 := Block68608.hc1867371, hpExp := Block68608.hpExp867371, ht := by decide },
  { original := ⟨68707, by norm_num⟩, p := 867371, hp := Block68608.hp867371, r := 661828, t := 722154, hrt := by decide, hc1 := Block68608.hc1867371, hpExp := Block68608.hpExp867371, ht := by decide },
  { original := ⟨68708, by norm_num⟩, p := 867371, hp := Block68608.hp867371, r := 738174, t := 529844, hrt := by decide, hc1 := Block68608.hc1867371, hpExp := Block68608.hpExp867371, ht := by decide },
  { original := ⟨68709, by norm_num⟩, p := 867389, hp := Block68608.hp867389, r := 24721, t := 64346, hrt := by decide, hc1 := Block68608.hc1867389, hpExp := Block68608.hpExp867389, ht := by decide },
  { original := ⟨68710, by norm_num⟩, p := 867401, hp := Block68608.hp867401, r := 159858, t := 135468, hrt := by decide, hc1 := Block68608.hc1867401, hpExp := Block68608.hpExp867401, ht := by decide },
  { original := ⟨68711, by norm_num⟩, p := 867401, hp := Block68608.hp867401, r := 639708, t := 226240, hrt := by decide, hc1 := Block68608.hc1867401, hpExp := Block68608.hpExp867401, ht := by decide },
  { original := ⟨68712, by norm_num⟩, p := 867401, hp := Block68608.hp867401, r := 856631, t := 505693, hrt := by decide, hc1 := Block68608.hc1867401, hpExp := Block68608.hpExp867401, ht := by decide },
  { original := ⟨68713, by norm_num⟩, p := 867409, hp := Block68608.hp867409, r := 592505, t := 866295, hrt := by decide, hc1 := Block68608.hc1867409, hpExp := Block68608.hpExp867409, ht := by decide },
  { original := ⟨68714, by norm_num⟩, p := 867413, hp := Block68608.hp867413, r := 83558, t := 166068, hrt := by decide, hc1 := Block68608.hc1867413, hpExp := Block68608.hpExp867413, ht := by decide },
  { original := ⟨68715, by norm_num⟩, p := 867413, hp := Block68608.hp867413, r := 381143, t := 735902, hrt := by decide, hc1 := Block68608.hc1867413, hpExp := Block68608.hpExp867413, ht := by decide },
  { original := ⟨68716, by norm_num⟩, p := 867413, hp := Block68608.hp867413, r := 756121, t := 832856, hrt := by decide, hc1 := Block68608.hc1867413, hpExp := Block68608.hpExp867413, ht := by decide },
  { original := ⟨68717, by norm_num⟩, p := 867443, hp := Block68608.hp867443, r := 222568, t := 785638, hrt := by decide, hc1 := Block68608.hc1867443, hpExp := Block68608.hpExp867443, ht := by decide },
  { original := ⟨68718, by norm_num⟩, p := 867443, hp := Block68608.hp867443, r := 383594, t := 816187, hrt := by decide, hc1 := Block68608.hc1867443, hpExp := Block68608.hpExp867443, ht := by decide },
  { original := ⟨68719, by norm_num⟩, p := 867443, hp := Block68608.hp867443, r := 497666, t := 133061, hrt := by decide, hc1 := Block68608.hc1867443, hpExp := Block68608.hpExp867443, ht := by decide },
  { original := ⟨68720, by norm_num⟩, p := 867457, hp := Block68608.hp867457, r := 711539, t := 443464, hrt := by decide, hc1 := Block68608.hc1867457, hpExp := Block68608.hpExp867457, ht := by decide },
  { original := ⟨68721, by norm_num⟩, p := 867463, hp := Block68608.hp867463, r := 265597, t := 693752, hrt := by decide, hc1 := Block68608.hc1867463, hpExp := Block68608.hpExp867463, ht := by decide },
  { original := ⟨68722, by norm_num⟩, p := 867467, hp := Block68608.hp867467, r := 17317, t := 365654, hrt := by decide, hc1 := Block68608.hc1867467, hpExp := Block68608.hpExp867467, ht := by decide },
  { original := ⟨68723, by norm_num⟩, p := 867487, hp := Block68608.hp867487, r := 729238, t := 864425, hrt := by decide, hc1 := Block68608.hc1867487, hpExp := Block68608.hpExp867487, ht := by decide },
  { original := ⟨68724, by norm_num⟩, p := 867509, hp := Block68608.hp867509, r := 289509, t := 835995, hrt := by decide, hc1 := Block68608.hc1867509, hpExp := Block68608.hpExp867509, ht := by decide },
  { original := ⟨68725, by norm_num⟩, p := 867509, hp := Block68608.hp867509, r := 606082, t := 774679, hrt := by decide, hc1 := Block68608.hc1867509, hpExp := Block68608.hpExp867509, ht := by decide },
  { original := ⟨68726, by norm_num⟩, p := 867509, hp := Block68608.hp867509, r := 843806, t := 124344, hrt := by decide, hc1 := Block68608.hc1867509, hpExp := Block68608.hpExp867509, ht := by decide },
  { original := ⟨68727, by norm_num⟩, p := 867511, hp := Block68608.hp867511, r := 218603, t := 849817, hrt := by decide, hc1 := Block68608.hc1867511, hpExp := Block68608.hpExp867511, ht := by decide },
  { original := ⟨68728, by norm_num⟩, p := 867541, hp := Block68608.hp867541, r := 222092, t := 189201, hrt := by decide, hc1 := Block68608.hc1867541, hpExp := Block68608.hpExp867541, ht := by decide },
  { original := ⟨68729, by norm_num⟩, p := 867547, hp := Block68608.hp867547, r := 708037, t := 612018, hrt := by decide, hc1 := Block68608.hc1867547, hpExp := Block68608.hpExp867547, ht := by decide },
  { original := ⟨68730, by norm_num⟩, p := 867563, hp := Block68608.hp867563, r := 604446, t := 617768, hrt := by decide, hc1 := Block68608.hc1867563, hpExp := Block68608.hpExp867563, ht := by decide },
  { original := ⟨68731, by norm_num⟩, p := 867571, hp := Block68608.hp867571, r := 659526, t := 778788, hrt := by decide, hc1 := Block68608.hc1867571, hpExp := Block68608.hpExp867571, ht := by decide },
  { original := ⟨68732, by norm_num⟩, p := 867577, hp := Block68608.hp867577, r := 486399, t := 502296, hrt := by decide, hc1 := Block68608.hc1867577, hpExp := Block68608.hpExp867577, ht := by decide },
  { original := ⟨68733, by norm_num⟩, p := 867589, hp := Block68608.hp867589, r := 783048, t := 560608, hrt := by decide, hc1 := Block68608.hc1867589, hpExp := Block68608.hpExp867589, ht := by decide },
  { original := ⟨68734, by norm_num⟩, p := 867617, hp := Block68608.hp867617, r := 578472, t := 111568, hrt := by decide, hc1 := Block68608.hc1867617, hpExp := Block68608.hpExp867617, ht := by decide },
  { original := ⟨68735, by norm_num⟩, p := 867619, hp := Block68608.hp867619, r := 604691, t := 358159, hrt := by decide, hc1 := Block68608.hc1867619, hpExp := Block68608.hpExp867619, ht := by decide },
  { original := ⟨68736, by norm_num⟩, p := 867623, hp := Block68608.hp867623, r := 116381, t := 481540, hrt := by decide, hc1 := Block68608.hc1867623, hpExp := Block68608.hpExp867623, ht := by decide },
  { original := ⟨68737, by norm_num⟩, p := 867641, hp := Block68608.hp867641, r := 131197, t := 545589, hrt := by decide, hc1 := Block68608.hc1867641, hpExp := Block68608.hpExp867641, ht := by decide },
  { original := ⟨68738, by norm_num⟩, p := 867641, hp := Block68608.hp867641, r := 154780, t := 496934, hrt := by decide, hc1 := Block68608.hc1867641, hpExp := Block68608.hpExp867641, ht := by decide },
  { original := ⟨68739, by norm_num⟩, p := 867641, hp := Block68608.hp867641, r := 606698, t := 692759, hrt := by decide, hc1 := Block68608.hc1867641, hpExp := Block68608.hpExp867641, ht := by decide },
  { original := ⟨68740, by norm_num⟩, p := 867653, hp := Block68608.hp867653, r := 814955, t := 778038, hrt := by decide, hc1 := Block68608.hc1867653, hpExp := Block68608.hpExp867653, ht := by decide },
  { original := ⟨68741, by norm_num⟩, p := 867679, hp := Block68608.hp867679, r := 243111, t := 296246, hrt := by decide, hc1 := Block68608.hc1867679, hpExp := Block68608.hpExp867679, ht := by decide },
  { original := ⟨68742, by norm_num⟩, p := 867689, hp := Block68608.hp867689, r := 597125, t := 397023, hrt := by decide, hc1 := Block68608.hc1867689, hpExp := Block68608.hpExp867689, ht := by decide },
  { original := ⟨68743, by norm_num⟩, p := 867701, hp := Block68608.hp867701, r := 330990, t := 813769, hrt := by decide, hc1 := Block68608.hc1867701, hpExp := Block68608.hpExp867701, ht := by decide },
  { original := ⟨68744, by norm_num⟩, p := 867719, hp := Block68608.hp867719, r := 858417, t := 389368, hrt := by decide, hc1 := Block68608.hc1867719, hpExp := Block68608.hpExp867719, ht := by decide },
  { original := ⟨68745, by norm_num⟩, p := 867733, hp := Block68608.hp867733, r := 147568, t := 168947, hrt := by decide, hc1 := Block68608.hc1867733, hpExp := Block68608.hpExp867733, ht := by decide },
  { original := ⟨68746, by norm_num⟩, p := 867743, hp := Block68608.hp867743, r := 496557, t := 541134, hrt := by decide, hc1 := Block68608.hc1867743, hpExp := Block68608.hpExp867743, ht := by decide },
  { original := ⟨68747, by norm_num⟩, p := 867743, hp := Block68608.hp867743, r := 770894, t := 291763, hrt := by decide, hc1 := Block68608.hc1867743, hpExp := Block68608.hpExp867743, ht := by decide },
  { original := ⟨68748, by norm_num⟩, p := 867743, hp := Block68608.hp867743, r := 823526, t := 34846, hrt := by decide, hc1 := Block68608.hc1867743, hpExp := Block68608.hpExp867743, ht := by decide },
  { original := ⟨68749, by norm_num⟩, p := 867773, hp := Block68608.hp867773, r := 152130, t := 824423, hrt := by decide, hc1 := Block68608.hc1867773, hpExp := Block68608.hpExp867773, ht := by decide },
  { original := ⟨68750, by norm_num⟩, p := 867803, hp := Block68608.hp867803, r := 424832, t := 163065, hrt := by decide, hc1 := Block68608.hc1867803, hpExp := Block68608.hpExp867803, ht := by decide },
  { original := ⟨68751, by norm_num⟩, p := 867803, hp := Block68608.hp867803, r := 443920, t := 201126, hrt := by decide, hc1 := Block68608.hc1867803, hpExp := Block68608.hpExp867803, ht := by decide },
  { original := ⟨68752, by norm_num⟩, p := 867803, hp := Block68608.hp867803, r := 711172, t := 503612, hrt := by decide, hc1 := Block68608.hc1867803, hpExp := Block68608.hpExp867803, ht := by decide },
  { original := ⟨68753, by norm_num⟩, p := 867817, hp := Block68608.hp867817, r := 239811, t := 406181, hrt := by decide, hc1 := Block68608.hc1867817, hpExp := Block68608.hpExp867817, ht := by decide },
  { original := ⟨68754, by norm_num⟩, p := 867827, hp := Block68608.hp867827, r := 649236, t := 216891, hrt := by decide, hc1 := Block68608.hc1867827, hpExp := Block68608.hpExp867827, ht := by decide },
  { original := ⟨68755, by norm_num⟩, p := 867829, hp := Block68608.hp867829, r := 245128, t := 60772, hrt := by decide, hc1 := Block68608.hc1867829, hpExp := Block68608.hpExp867829, ht := by decide },
  { original := ⟨68756, by norm_num⟩, p := 867857, hp := Block68608.hp867857, r := 442640, t := 607212, hrt := by decide, hc1 := Block68608.hc1867857, hpExp := Block68608.hpExp867857, ht := by decide },
  { original := ⟨68757, by norm_num⟩, p := 867871, hp := Block68608.hp867871, r := 135032, t := 420668, hrt := by decide, hc1 := Block68608.hc1867871, hpExp := Block68608.hpExp867871, ht := by decide },
  { original := ⟨68758, by norm_num⟩, p := 867887, hp := Block68608.hp867887, r := 811968, t := 414899, hrt := by decide, hc1 := Block68608.hc1867887, hpExp := Block68608.hpExp867887, ht := by decide },
  { original := ⟨68759, by norm_num⟩, p := 867913, hp := Block68608.hp867913, r := 217238, t := 433352, hrt := by decide, hc1 := Block68608.hc1867913, hpExp := Block68608.hpExp867913, ht := by decide },
  { original := ⟨68760, by norm_num⟩, p := 867913, hp := Block68608.hp867913, r := 570282, t := 479400, hrt := by decide, hc1 := Block68608.hc1867913, hpExp := Block68608.hpExp867913, ht := by decide },
  { original := ⟨68761, by norm_num⟩, p := 867913, hp := Block68608.hp867913, r := 641706, t := 823074, hrt := by decide, hc1 := Block68608.hc1867913, hpExp := Block68608.hpExp867913, ht := by decide },
  { original := ⟨68762, by norm_num⟩, p := 867943, hp := Block68608.hp867943, r := 488384, t := 721411, hrt := by decide, hc1 := Block68608.hc1867943, hpExp := Block68608.hpExp867943, ht := by decide },
  { original := ⟨68763, by norm_num⟩, p := 867947, hp := Block68608.hp867947, r := 810027, t := 820676, hrt := by decide, hc1 := Block68608.hc1867947, hpExp := Block68608.hpExp867947, ht := by decide },
  { original := ⟨68764, by norm_num⟩, p := 867959, hp := Block68608.hp867959, r := 686626, t := 339844, hrt := by decide, hc1 := Block68608.hc1867959, hpExp := Block68608.hpExp867959, ht := by decide },
  { original := ⟨68765, by norm_num⟩, p := 867991, hp := Block68608.hp867991, r := 446597, t := 158227, hrt := by decide, hc1 := Block68608.hc1867991, hpExp := Block68608.hpExp867991, ht := by decide },
  { original := ⟨68766, by norm_num⟩, p := 868033, hp := Block68608.hp868033, r := 668387, t := 709471, hrt := by decide, hc1 := Block68608.hc1868033, hpExp := Block68608.hpExp868033, ht := by decide },
  { original := ⟨68767, by norm_num⟩, p := 868051, hp := Block68608.hp868051, r := 505215, t := 128041, hrt := by decide, hc1 := Block68608.hc1868051, hpExp := Block68608.hpExp868051, ht := by decide },
  { original := ⟨68768, by norm_num⟩, p := 868073, hp := Block68608.hp868073, r := 371998, t := 56012, hrt := by decide, hc1 := Block68608.hc1868073, hpExp := Block68608.hpExp868073, ht := by decide },
  { original := ⟨68769, by norm_num⟩, p := 868081, hp := Block68608.hp868081, r := 411587, t := 12170, hrt := by decide, hc1 := Block68608.hc1868081, hpExp := Block68608.hpExp868081, ht := by decide },
  { original := ⟨68770, by norm_num⟩, p := 868103, hp := Block68608.hp868103, r := 60446, t := 152584, hrt := by decide, hc1 := Block68608.hc1868103, hpExp := Block68608.hpExp868103, ht := by decide },
  { original := ⟨68771, by norm_num⟩, p := 868151, hp := Block68608.hp868151, r := 53493, t := 169706, hrt := by decide, hc1 := Block68608.hc1868151, hpExp := Block68608.hpExp868151, ht := by decide },
  { original := ⟨68772, by norm_num⟩, p := 868151, hp := Block68608.hp868151, r := 384788, t := 718682, hrt := by decide, hc1 := Block68608.hc1868151, hpExp := Block68608.hpExp868151, ht := by decide },
  { original := ⟨68773, by norm_num⟩, p := 868151, hp := Block68608.hp868151, r := 682351, t := 847914, hrt := by decide, hc1 := Block68608.hc1868151, hpExp := Block68608.hpExp868151, ht := by decide },
  { original := ⟨68774, by norm_num⟩, p := 868171, hp := Block68608.hp868171, r := 52274, t := 19917, hrt := by decide, hc1 := Block68608.hc1868171, hpExp := Block68608.hpExp868171, ht := by decide },
  { original := ⟨68775, by norm_num⟩, p := 868171, hp := Block68608.hp868171, r := 58852, t := 243178, hrt := by decide, hc1 := Block68608.hc1868171, hpExp := Block68608.hpExp868171, ht := by decide },
  { original := ⟨68776, by norm_num⟩, p := 868171, hp := Block68608.hp868171, r := 745842, t := 605076, hrt := by decide, hc1 := Block68608.hc1868171, hpExp := Block68608.hpExp868171, ht := by decide },
  { original := ⟨68777, by norm_num⟩, p := 868177, hp := Block68608.hp868177, r := 855400, t := 476488, hrt := by decide, hc1 := Block68608.hc1868177, hpExp := Block68608.hpExp868177, ht := by decide },
  { original := ⟨68778, by norm_num⟩, p := 868211, hp := Block68608.hp868211, r := 36140, t := 244246, hrt := by decide, hc1 := Block68608.hc1868211, hpExp := Block68608.hpExp868211, ht := by decide },
  { original := ⟨68779, by norm_num⟩, p := 868211, hp := Block68608.hp868211, r := 57469, t := 541422, hrt := by decide, hc1 := Block68608.hc1868211, hpExp := Block68608.hpExp868211, ht := by decide },
  { original := ⟨68780, by norm_num⟩, p := 868211, hp := Block68608.hp868211, r := 625591, t := 82543, hrt := by decide, hc1 := Block68608.hc1868211, hpExp := Block68608.hpExp868211, ht := by decide },
  { original := ⟨68781, by norm_num⟩, p := 868229, hp := Block68608.hp868229, r := 385269, t := 775770, hrt := by decide, hc1 := Block68608.hc1868229, hpExp := Block68608.hpExp868229, ht := by decide },
  { original := ⟨68782, by norm_num⟩, p := 868267, hp := Block68608.hp868267, r := 866523, t := 746114, hrt := by decide, hc1 := Block68608.hc1868267, hpExp := Block68608.hpExp868267, ht := by decide },
  { original := ⟨68783, by norm_num⟩, p := 868313, hp := Block68608.hp868313, r := 55013, t := 204437, hrt := by decide, hc1 := Block68608.hc1868313, hpExp := Block68608.hpExp868313, ht := by decide },
  { original := ⟨68784, by norm_num⟩, p := 868381, hp := Block68608.hp868381, r := 2333, t := 741293, hrt := by decide, hc1 := Block68608.hc1868381, hpExp := Block68608.hpExp868381, ht := by decide },
  { original := ⟨68785, by norm_num⟩, p := 868397, hp := Block68608.hp868397, r := 862643, t := 216479, hrt := by decide, hc1 := Block68608.hc1868397, hpExp := Block68608.hpExp868397, ht := by decide },
  { original := ⟨68786, by norm_num⟩, p := 868409, hp := Block68608.hp868409, r := 229480, t := 240359, hrt := by decide, hc1 := Block68608.hc1868409, hpExp := Block68608.hpExp868409, ht := by decide },
  { original := ⟨68787, by norm_num⟩, p := 868423, hp := Block68608.hp868423, r := 770529, t := 204457, hrt := by decide, hc1 := Block68608.hc1868423, hpExp := Block68608.hpExp868423, ht := by decide },
  { original := ⟨68788, by norm_num⟩, p := 868451, hp := Block68608.hp868451, r := 398511, t := 588025, hrt := by decide, hc1 := Block68608.hc1868451, hpExp := Block68608.hpExp868451, ht := by decide },
  { original := ⟨68789, by norm_num⟩, p := 868453, hp := Block68608.hp868453, r := 757935, t := 521616, hrt := by decide, hc1 := Block68608.hc1868453, hpExp := Block68608.hpExp868453, ht := by decide },
  { original := ⟨68790, by norm_num⟩, p := 868489, hp := Block68608.hp868489, r := 152548, t := 333762, hrt := by decide, hc1 := Block68608.hc1868489, hpExp := Block68608.hpExp868489, ht := by decide },
  { original := ⟨68791, by norm_num⟩, p := 868489, hp := Block68608.hp868489, r := 160708, t := 351968, hrt := by decide, hc1 := Block68608.hc1868489, hpExp := Block68608.hpExp868489, ht := by decide },
  { original := ⟨68792, by norm_num⟩, p := 868489, hp := Block68608.hp868489, r := 407534, t := 182759, hrt := by decide, hc1 := Block68608.hc1868489, hpExp := Block68608.hpExp868489, ht := by decide },
  { original := ⟨68793, by norm_num⟩, p := 868493, hp := Block68608.hp868493, r := 69964, t := 446557, hrt := by decide, hc1 := Block68608.hc1868493, hpExp := Block68608.hpExp868493, ht := by decide },
  { original := ⟨68794, by norm_num⟩, p := 868493, hp := Block68608.hp868493, r := 131492, t := 709577, hrt := by decide, hc1 := Block68608.hc1868493, hpExp := Block68608.hpExp868493, ht := by decide },
  { original := ⟨68795, by norm_num⟩, p := 868493, hp := Block68608.hp868493, r := 777894, t := 580852, hrt := by decide, hc1 := Block68608.hc1868493, hpExp := Block68608.hpExp868493, ht := by decide },
  { original := ⟨68796, by norm_num⟩, p := 868529, hp := Block68608.hp868529, r := 418877, t := 841798, hrt := by decide, hc1 := Block68608.hc1868529, hpExp := Block68608.hpExp868529, ht := by decide },
  { original := ⟨68797, by norm_num⟩, p := 868537, hp := Block68608.hp868537, r := 18533, t := 446406, hrt := by decide, hc1 := Block68608.hc1868537, hpExp := Block68608.hpExp868537, ht := by decide },
  { original := ⟨68798, by norm_num⟩, p := 868559, hp := Block68608.hp868559, r := 496875, t := 126286, hrt := by decide, hc1 := Block68608.hc1868559, hpExp := Block68608.hpExp868559, ht := by decide },
  { original := ⟨68799, by norm_num⟩, p := 868559, hp := Block68608.hp868559, r := 520608, t := 577703, hrt := by decide, hc1 := Block68608.hc1868559, hpExp := Block68608.hpExp868559, ht := by decide },
  { original := ⟨68800, by norm_num⟩, p := 868559, hp := Block68608.hp868559, r := 650851, t := 164570, hrt := by decide, hc1 := Block68608.hc1868559, hpExp := Block68608.hpExp868559, ht := by decide },
  { original := ⟨68801, by norm_num⟩, p := 868561, hp := Block68608.hp868561, r := 81240, t := 19124, hrt := by decide, hc1 := Block68608.hc1868561, hpExp := Block68608.hpExp868561, ht := by decide },
  { original := ⟨68802, by norm_num⟩, p := 868561, hp := Block68608.hp868561, r := 193196, t := 327575, hrt := by decide, hc1 := Block68608.hc1868561, hpExp := Block68608.hpExp868561, ht := by decide },
  { original := ⟨68803, by norm_num⟩, p := 868561, hp := Block68608.hp868561, r := 697977, t := 521862, hrt := by decide, hc1 := Block68608.hc1868561, hpExp := Block68608.hpExp868561, ht := by decide },
  { original := ⟨68804, by norm_num⟩, p := 868577, hp := Block68608.hp868577, r := 142120, t := 28984, hrt := by decide, hc1 := Block68608.hc1868577, hpExp := Block68608.hpExp868577, ht := by decide },
  { original := ⟨68805, by norm_num⟩, p := 868603, hp := Block68608.hp868603, r := 189737, t := 866751, hrt := by decide, hc1 := Block68608.hc1868603, hpExp := Block68608.hpExp868603, ht := by decide },
  { original := ⟨68806, by norm_num⟩, p := 868603, hp := Block68608.hp868603, r := 477343, t := 135887, hrt := by decide, hc1 := Block68608.hc1868603, hpExp := Block68608.hpExp868603, ht := by decide },
  { original := ⟨68807, by norm_num⟩, p := 868603, hp := Block68608.hp868603, r := 732504, t := 734568, hrt := by decide, hc1 := Block68608.hc1868603, hpExp := Block68608.hpExp868603, ht := by decide },
  { original := ⟨68808, by norm_num⟩, p := 868613, hp := Block68608.hp868613, r := 514198, t := 350171, hrt := by decide, hc1 := Block68608.hc1868613, hpExp := Block68608.hpExp868613, ht := by decide },
  { original := ⟨68809, by norm_num⟩, p := 868639, hp := Block68608.hp868639, r := 621950, t := 359820, hrt := by decide, hc1 := Block68608.hc1868639, hpExp := Block68608.hpExp868639, ht := by decide },
  { original := ⟨68810, by norm_num⟩, p := 868663, hp := Block68608.hp868663, r := 303390, t := 443178, hrt := by decide, hc1 := Block68608.hc1868663, hpExp := Block68608.hpExp868663, ht := by decide },
  { original := ⟨68811, by norm_num⟩, p := 868669, hp := Block68608.hp868669, r := 397352, t := 600015, hrt := by decide, hc1 := Block68608.hc1868669, hpExp := Block68608.hpExp868669, ht := by decide },
  { original := ⟨68812, by norm_num⟩, p := 868739, hp := Block68608.hp868739, r := 12406, t := 117599, hrt := by decide, hc1 := Block68608.hc1868739, hpExp := Block68608.hpExp868739, ht := by decide },
  { original := ⟨68813, by norm_num⟩, p := 868771, hp := Block68608.hp868771, r := 28350, t := 260814, hrt := by decide, hc1 := Block68608.hc1868771, hpExp := Block68608.hpExp868771, ht := by decide },
  { original := ⟨68814, by norm_num⟩, p := 868771, hp := Block68608.hp868771, r := 54368, t := 509731, hrt := by decide, hc1 := Block68608.hc1868771, hpExp := Block68608.hpExp868771, ht := by decide },
  { original := ⟨68815, by norm_num⟩, p := 868771, hp := Block68608.hp868771, r := 572849, t := 98226, hrt := by decide, hc1 := Block68608.hc1868771, hpExp := Block68608.hpExp868771, ht := by decide },
  { original := ⟨68816, by norm_num⟩, p := 868783, hp := Block68608.hp868783, r := 560570, t := 187243, hrt := by decide, hc1 := Block68608.hc1868783, hpExp := Block68608.hpExp868783, ht := by decide },
  { original := ⟨68817, by norm_num⟩, p := 868793, hp := Block68608.hp868793, r := 617990, t := 234032, hrt := by decide, hc1 := Block68608.hc1868793, hpExp := Block68608.hpExp868793, ht := by decide },
  { original := ⟨68818, by norm_num⟩, p := 868799, hp := Block68608.hp868799, r := 694045, t := 406411, hrt := by decide, hc1 := Block68608.hc1868799, hpExp := Block68608.hpExp868799, ht := by decide },
  { original := ⟨68819, by norm_num⟩, p := 868849, hp := Block68608.hp868849, r := 400716, t := 732456, hrt := by decide, hc1 := Block68608.hc1868849, hpExp := Block68608.hpExp868849, ht := by decide },
  { original := ⟨68820, by norm_num⟩, p := 868867, hp := Block68608.hp868867, r := 800538, t := 505666, hrt := by decide, hc1 := Block68608.hc1868867, hpExp := Block68608.hpExp868867, ht := by decide },
  { original := ⟨68821, by norm_num⟩, p := 868873, hp := Block68608.hp868873, r := 17691, t := 62312, hrt := by decide, hc1 := Block68608.hc1868873, hpExp := Block68608.hpExp868873, ht := by decide },
  { original := ⟨68822, by norm_num⟩, p := 868873, hp := Block68608.hp868873, r := 325657, t := 770943, hrt := by decide, hc1 := Block68608.hc1868873, hpExp := Block68608.hpExp868873, ht := by decide },
  { original := ⟨68823, by norm_num⟩, p := 868873, hp := Block68608.hp868873, r := 737330, t := 35618, hrt := by decide, hc1 := Block68608.hc1868873, hpExp := Block68608.hpExp868873, ht := by decide },
  { original := ⟨68824, by norm_num⟩, p := 868877, hp := Block68608.hp868877, r := 160563, t := 375422, hrt := by decide, hc1 := Block68608.hc1868877, hpExp := Block68608.hpExp868877, ht := by decide },
  { original := ⟨68825, by norm_num⟩, p := 868891, hp := Block68608.hp868891, r := 315621, t := 536886, hrt := by decide, hc1 := Block68608.hc1868891, hpExp := Block68608.hpExp868891, ht := by decide },
  { original := ⟨68826, by norm_num⟩, p := 868909, hp := Block68608.hp868909, r := 54737, t := 73518, hrt := by decide, hc1 := Block68608.hc1868909, hpExp := Block68608.hpExp868909, ht := by decide },
  { original := ⟨68827, by norm_num⟩, p := 868951, hp := Block68608.hp868951, r := 391898, t := 430895, hrt := by decide, hc1 := Block68608.hc1868951, hpExp := Block68608.hpExp868951, ht := by decide },
  { original := ⟨68828, by norm_num⟩, p := 868957, hp := Block68608.hp868957, r := 216324, t := 773268, hrt := by decide, hc1 := Block68608.hc1868957, hpExp := Block68608.hpExp868957, ht := by decide },
  { original := ⟨68829, by norm_num⟩, p := 868997, hp := Block68608.hp868997, r := 712280, t := 827188, hrt := by decide, hc1 := Block68608.hc1868997, hpExp := Block68608.hpExp868997, ht := by decide },
  { original := ⟨68830, by norm_num⟩, p := 869017, hp := Block68608.hp869017, r := 179519, t := 792258, hrt := by decide, hc1 := Block68608.hc1869017, hpExp := Block68608.hpExp869017, ht := by decide },
  { original := ⟨68831, by norm_num⟩, p := 869021, hp := Block68608.hp869021, r := 853356, t := 409645, hrt := by decide, hc1 := Block68608.hc1869021, hpExp := Block68608.hpExp869021, ht := by decide },
  { original := ⟨68832, by norm_num⟩, p := 869039, hp := Block68608.hp869039, r := 4254, t := 88873, hrt := by decide, hc1 := Block68608.hc1869039, hpExp := Block68608.hpExp869039, ht := by decide },
  { original := ⟨68833, by norm_num⟩, p := 869039, hp := Block68608.hp869039, r := 122639, t := 341825, hrt := by decide, hc1 := Block68608.hc1869039, hpExp := Block68608.hpExp869039, ht := by decide },
  { original := ⟨68834, by norm_num⟩, p := 869039, hp := Block68608.hp869039, r := 490549, t := 438341, hrt := by decide, hc1 := Block68608.hc1869039, hpExp := Block68608.hpExp869039, ht := by decide },
  { original := ⟨68835, by norm_num⟩, p := 869053, hp := Block68608.hp869053, r := 219937, t := 336886, hrt := by decide, hc1 := Block68608.hc1869053, hpExp := Block68608.hpExp869053, ht := by decide },
  { original := ⟨68836, by norm_num⟩, p := 869053, hp := Block68608.hp869053, r := 276342, t := 366061, hrt := by decide, hc1 := Block68608.hc1869053, hpExp := Block68608.hpExp869053, ht := by decide },
  { original := ⟨68837, by norm_num⟩, p := 869053, hp := Block68608.hp869053, r := 469131, t := 166106, hrt := by decide, hc1 := Block68608.hc1869053, hpExp := Block68608.hpExp869053, ht := by decide },
  { original := ⟨68838, by norm_num⟩, p := 869059, hp := Block68608.hp869059, r := 2894, t := 141978, hrt := by decide, hc1 := Block68608.hc1869059, hpExp := Block68608.hpExp869059, ht := by decide },
  { original := ⟨68839, by norm_num⟩, p := 869173, hp := Block68608.hp869173, r := 156236, t := 202685, hrt := by decide, hc1 := Block68608.hc1869173, hpExp := Block68608.hpExp869173, ht := by decide },
  { original := ⟨68840, by norm_num⟩, p := 869173, hp := Block68608.hp869173, r := 452541, t := 368950, hrt := by decide, hc1 := Block68608.hc1869173, hpExp := Block68608.hpExp869173, ht := by decide },
  { original := ⟨68841, by norm_num⟩, p := 869173, hp := Block68608.hp869173, r := 865526, t := 297538, hrt := by decide, hc1 := Block68608.hc1869173, hpExp := Block68608.hpExp869173, ht := by decide },
  { original := ⟨68842, by norm_num⟩, p := 869203, hp := Block68608.hp869203, r := 309461, t := 438129, hrt := by decide, hc1 := Block68608.hc1869203, hpExp := Block68608.hpExp869203, ht := by decide },
  { original := ⟨68843, by norm_num⟩, p := 869233, hp := Block68608.hp869233, r := 202143, t := 609623, hrt := by decide, hc1 := Block68608.hc1869233, hpExp := Block68608.hpExp869233, ht := by decide },
  { original := ⟨68844, by norm_num⟩, p := 869233, hp := Block68608.hp869233, r := 295696, t := 681659, hrt := by decide, hc1 := Block68608.hc1869233, hpExp := Block68608.hpExp869233, ht := by decide },
  { original := ⟨68845, by norm_num⟩, p := 869233, hp := Block68608.hp869233, r := 787667, t := 447184, hrt := by decide, hc1 := Block68608.hc1869233, hpExp := Block68608.hpExp869233, ht := by decide },
  { original := ⟨68846, by norm_num⟩, p := 869249, hp := Block68608.hp869249, r := 781404, t := 92790, hrt := by decide, hc1 := Block68608.hc1869249, hpExp := Block68608.hpExp869249, ht := by decide },
  { original := ⟨68847, by norm_num⟩, p := 869251, hp := Block68608.hp869251, r := 274698, t := 538839, hrt := by decide, hc1 := Block68608.hc1869251, hpExp := Block68608.hpExp869251, ht := by decide },
  { original := ⟨68848, by norm_num⟩, p := 869257, hp := Block68608.hp869257, r := 25963, t := 313065, hrt := by decide, hc1 := Block68608.hc1869257, hpExp := Block68608.hpExp869257, ht := by decide },
  { original := ⟨68849, by norm_num⟩, p := 869273, hp := Block68608.hp869273, r := 44375, t := 857196, hrt := by decide, hc1 := Block68608.hc1869273, hpExp := Block68608.hpExp869273, ht := by decide },
  { original := ⟨68850, by norm_num⟩, p := 869291, hp := Block68608.hp869291, r := 738258, t := 259015, hrt := by decide, hc1 := Block68608.hc1869291, hpExp := Block68608.hpExp869291, ht := by decide },
  { original := ⟨68851, by norm_num⟩, p := 869293, hp := Block68608.hp869293, r := 219483, t := 815131, hrt := by decide, hc1 := Block68608.hc1869293, hpExp := Block68608.hpExp869293, ht := by decide },
  { original := ⟨68852, by norm_num⟩, p := 869293, hp := Block68608.hp869293, r := 316821, t := 50388, hrt := by decide, hc1 := Block68608.hc1869293, hpExp := Block68608.hpExp869293, ht := by decide },
  { original := ⟨68853, by norm_num⟩, p := 869293, hp := Block68608.hp869293, r := 474420, t := 3774, hrt := by decide, hc1 := Block68608.hc1869293, hpExp := Block68608.hpExp869293, ht := by decide },
  { original := ⟨68854, by norm_num⟩, p := 869299, hp := Block68608.hp869299, r := 603304, t := 164576, hrt := by decide, hc1 := Block68608.hc1869299, hpExp := Block68608.hpExp869299, ht := by decide },
  { original := ⟨68855, by norm_num⟩, p := 869317, hp := Block68608.hp869317, r := 173409, t := 137284, hrt := by decide, hc1 := Block68608.hc1869317, hpExp := Block68608.hpExp869317, ht := by decide },
  { original := ⟨68856, by norm_num⟩, p := 869317, hp := Block68608.hp869317, r := 499470, t := 638375, hrt := by decide, hc1 := Block68608.hc1869317, hpExp := Block68608.hpExp869317, ht := by decide },
  { original := ⟨68857, by norm_num⟩, p := 869317, hp := Block68608.hp869317, r := 549491, t := 93658, hrt := by decide, hc1 := Block68608.hc1869317, hpExp := Block68608.hpExp869317, ht := by decide },
  { original := ⟨68858, by norm_num⟩, p := 869321, hp := Block68608.hp869321, r := 202312, t := 486339, hrt := by decide, hc1 := Block68608.hc1869321, hpExp := Block68608.hpExp869321, ht := by decide },
  { original := ⟨68859, by norm_num⟩, p := 869369, hp := Block68608.hp869369, r := 623366, t := 19423, hrt := by decide, hc1 := Block68608.hc1869369, hpExp := Block68608.hpExp869369, ht := by decide },
  { original := ⟨68860, by norm_num⟩, p := 869399, hp := Block68608.hp869399, r := 216598, t := 724264, hrt := by decide, hc1 := Block68608.hc1869399, hpExp := Block68608.hpExp869399, ht := by decide },
  { original := ⟨68861, by norm_num⟩, p := 869413, hp := Block68608.hp869413, r := 409232, t := 534154, hrt := by decide, hc1 := Block68608.hc1869413, hpExp := Block68608.hpExp869413, ht := by decide },
  { original := ⟨68862, by norm_num⟩, p := 869437, hp := Block68608.hp869437, r := 824570, t := 181748, hrt := by decide, hc1 := Block68608.hc1869437, hpExp := Block68608.hpExp869437, ht := by decide },
  { original := ⟨68863, by norm_num⟩, p := 869443, hp := Block68608.hp869443, r := 317290, t := 52341, hrt := by decide, hc1 := Block68608.hc1869443, hpExp := Block68608.hpExp869443, ht := by decide },
  { original := ⟨68864, by norm_num⟩, p := 869467, hp := Block68608.hp869467, r := 290906, t := 80566, hrt := by decide, hc1 := Block68608.hc1869467, hpExp := Block68608.hpExp869467, ht := by decide },
  { original := ⟨68865, by norm_num⟩, p := 869471, hp := Block68608.hp869471, r := 648337, t := 810323, hrt := by decide, hc1 := Block68608.hc1869471, hpExp := Block68608.hpExp869471, ht := by decide },
  { original := ⟨68866, by norm_num⟩, p := 869489, hp := Block68608.hp869489, r := 92634, t := 635472, hrt := by decide, hc1 := Block68608.hc1869489, hpExp := Block68608.hpExp869489, ht := by decide },
  { original := ⟨68867, by norm_num⟩, p := 869501, hp := Block68608.hp869501, r := 239117, t := 620979, hrt := by decide, hc1 := Block68608.hc1869501, hpExp := Block68608.hpExp869501, ht := by decide },
  { original := ⟨68868, by norm_num⟩, p := 869501, hp := Block68608.hp869501, r := 347165, t := 67251, hrt := by decide, hc1 := Block68608.hc1869501, hpExp := Block68608.hpExp869501, ht := by decide },
  { original := ⟨68869, by norm_num⟩, p := 869501, hp := Block68608.hp869501, r := 636960, t := 181271, hrt := by decide, hc1 := Block68608.hc1869501, hpExp := Block68608.hpExp869501, ht := by decide },
  { original := ⟨68870, by norm_num⟩, p := 869521, hp := Block68608.hp869521, r := 502256, t := 46633, hrt := by decide, hc1 := Block68608.hc1869521, hpExp := Block68608.hpExp869521, ht := by decide },
  { original := ⟨68871, by norm_num⟩, p := 869551, hp := Block68608.hp869551, r := 197303, t := 427853, hrt := by decide, hc1 := Block68608.hc1869551, hpExp := Block68608.hpExp869551, ht := by decide },
  { original := ⟨68872, by norm_num⟩, p := 869563, hp := Block68608.hp869563, r := 489840, t := 61448, hrt := by decide, hc1 := Block68608.hc1869563, hpExp := Block68608.hpExp869563, ht := by decide },
  { original := ⟨68873, by norm_num⟩, p := 869563, hp := Block68608.hp869563, r := 705494, t := 266837, hrt := by decide, hc1 := Block68608.hc1869563, hpExp := Block68608.hpExp869563, ht := by decide },
  { original := ⟨68874, by norm_num⟩, p := 869563, hp := Block68608.hp869563, r := 790817, t := 541278, hrt := by decide, hc1 := Block68608.hc1869563, hpExp := Block68608.hpExp869563, ht := by decide },
  { original := ⟨68875, by norm_num⟩, p := 869587, hp := Block68608.hp869587, r := 146507, t := 677726, hrt := by decide, hc1 := Block68608.hc1869587, hpExp := Block68608.hpExp869587, ht := by decide },
  { original := ⟨68876, by norm_num⟩, p := 869597, hp := Block68608.hp869597, r := 174699, t := 422862, hrt := by decide, hc1 := Block68608.hc1869597, hpExp := Block68608.hpExp869597, ht := by decide },
  { original := ⟨68877, by norm_num⟩, p := 869657, hp := Block68608.hp869657, r := 622972, t := 542807, hrt := by decide, hc1 := Block68608.hc1869657, hpExp := Block68608.hpExp869657, ht := by decide },
  { original := ⟨68878, by norm_num⟩, p := 869683, hp := Block68608.hp869683, r := 281107, t := 618219, hrt := by decide, hc1 := Block68608.hc1869683, hpExp := Block68608.hpExp869683, ht := by decide },
  { original := ⟨68879, by norm_num⟩, p := 869689, hp := Block68608.hp869689, r := 400796, t := 206476, hrt := by decide, hc1 := Block68608.hc1869689, hpExp := Block68608.hpExp869689, ht := by decide },
  { original := ⟨68880, by norm_num⟩, p := 869707, hp := Block68608.hp869707, r := 569546, t := 326999, hrt := by decide, hc1 := Block68608.hc1869707, hpExp := Block68608.hpExp869707, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime68608 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert68608 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert68608_original : CertSeq 68608 cert68608 := by intro i; fin_cases i <;> rfl

theorem cert68608_rawRoot (i : Fin 256) : rawEval (cert68608 i).p (cert68608 i).r = 0 := by
  exact cert_rawRoot (cert68608 i)

@[simp] theorem prime68608_absNorm (i : Fin 256) :
    (prime68608 i).asIdeal.absNorm = (cert68608 i).p := by
  simp [prime68608]

@[simp] theorem prime68608_inertiaDeg (i : Fin 256) :
    (prime68608 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime68608]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert68608_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert68608_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime68608_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime68608_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
