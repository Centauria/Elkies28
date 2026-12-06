import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block23552
theorem hp269063 : Nat.Prime 269063 := by norm_num
theorem hc1269063 : (K28Cubic.c1 : ZMod 269063) ≠ 0 := by decide
theorem hpExp269063 : ¬ 269063 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 269063 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp269069 : Nat.Prime 269069 := by norm_num
theorem hc1269069 : (K28Cubic.c1 : ZMod 269069) ≠ 0 := by decide
theorem hpExp269069 : ¬ 269069 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 269069 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp269089 : Nat.Prime 269089 := by norm_num
theorem hc1269089 : (K28Cubic.c1 : ZMod 269089) ≠ 0 := by decide
theorem hpExp269089 : ¬ 269089 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 269089 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp269117 : Nat.Prime 269117 := by norm_num
theorem hc1269117 : (K28Cubic.c1 : ZMod 269117) ≠ 0 := by decide
theorem hpExp269117 : ¬ 269117 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 269117 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp269141 : Nat.Prime 269141 := by norm_num
theorem hc1269141 : (K28Cubic.c1 : ZMod 269141) ≠ 0 := by decide
theorem hpExp269141 : ¬ 269141 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 269141 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp269177 : Nat.Prime 269177 := by norm_num
theorem hc1269177 : (K28Cubic.c1 : ZMod 269177) ≠ 0 := by decide
theorem hpExp269177 : ¬ 269177 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 269177 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp269179 : Nat.Prime 269179 := by norm_num
theorem hc1269179 : (K28Cubic.c1 : ZMod 269179) ≠ 0 := by decide
theorem hpExp269179 : ¬ 269179 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 269179 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp269183 : Nat.Prime 269183 := by norm_num
theorem hc1269183 : (K28Cubic.c1 : ZMod 269183) ≠ 0 := by decide
theorem hpExp269183 : ¬ 269183 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 269183 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp269189 : Nat.Prime 269189 := by norm_num
theorem hc1269189 : (K28Cubic.c1 : ZMod 269189) ≠ 0 := by decide
theorem hpExp269189 : ¬ 269189 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 269189 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp269201 : Nat.Prime 269201 := by norm_num
theorem hc1269201 : (K28Cubic.c1 : ZMod 269201) ≠ 0 := by decide
theorem hpExp269201 : ¬ 269201 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 269201 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp269209 : Nat.Prime 269209 := by norm_num
theorem hc1269209 : (K28Cubic.c1 : ZMod 269209) ≠ 0 := by decide
theorem hpExp269209 : ¬ 269209 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 269209 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp269219 : Nat.Prime 269219 := by norm_num
theorem hc1269219 : (K28Cubic.c1 : ZMod 269219) ≠ 0 := by decide
theorem hpExp269219 : ¬ 269219 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 269219 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp269221 : Nat.Prime 269221 := by norm_num
theorem hc1269221 : (K28Cubic.c1 : ZMod 269221) ≠ 0 := by decide
theorem hpExp269221 : ¬ 269221 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 269221 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp269231 : Nat.Prime 269231 := by norm_num
theorem hc1269231 : (K28Cubic.c1 : ZMod 269231) ≠ 0 := by decide
theorem hpExp269231 : ¬ 269231 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 269231 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp269237 : Nat.Prime 269237 := by norm_num
theorem hc1269237 : (K28Cubic.c1 : ZMod 269237) ≠ 0 := by decide
theorem hpExp269237 : ¬ 269237 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 269237 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp269251 : Nat.Prime 269251 := by norm_num
theorem hc1269251 : (K28Cubic.c1 : ZMod 269251) ≠ 0 := by decide
theorem hpExp269251 : ¬ 269251 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 269251 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp269257 : Nat.Prime 269257 := by norm_num
theorem hc1269257 : (K28Cubic.c1 : ZMod 269257) ≠ 0 := by decide
theorem hpExp269257 : ¬ 269257 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 269257 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp269281 : Nat.Prime 269281 := by norm_num
theorem hc1269281 : (K28Cubic.c1 : ZMod 269281) ≠ 0 := by decide
theorem hpExp269281 : ¬ 269281 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 269281 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp269317 : Nat.Prime 269317 := by norm_num
theorem hc1269317 : (K28Cubic.c1 : ZMod 269317) ≠ 0 := by decide
theorem hpExp269317 : ¬ 269317 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 269317 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp269327 : Nat.Prime 269327 := by norm_num
theorem hc1269327 : (K28Cubic.c1 : ZMod 269327) ≠ 0 := by decide
theorem hpExp269327 : ¬ 269327 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 269327 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp269377 : Nat.Prime 269377 := by norm_num
theorem hc1269377 : (K28Cubic.c1 : ZMod 269377) ≠ 0 := by decide
theorem hpExp269377 : ¬ 269377 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 269377 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp269383 : Nat.Prime 269383 := by norm_num
theorem hc1269383 : (K28Cubic.c1 : ZMod 269383) ≠ 0 := by decide
theorem hpExp269383 : ¬ 269383 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 269383 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp269387 : Nat.Prime 269387 := by norm_num
theorem hc1269387 : (K28Cubic.c1 : ZMod 269387) ≠ 0 := by decide
theorem hpExp269387 : ¬ 269387 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 269387 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp269389 : Nat.Prime 269389 := by norm_num
theorem hc1269389 : (K28Cubic.c1 : ZMod 269389) ≠ 0 := by decide
theorem hpExp269389 : ¬ 269389 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 269389 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp269393 : Nat.Prime 269393 := by norm_num
theorem hc1269393 : (K28Cubic.c1 : ZMod 269393) ≠ 0 := by decide
theorem hpExp269393 : ¬ 269393 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 269393 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp269441 : Nat.Prime 269441 := by norm_num
theorem hc1269441 : (K28Cubic.c1 : ZMod 269441) ≠ 0 := by decide
theorem hpExp269441 : ¬ 269441 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 269441 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp269461 : Nat.Prime 269461 := by norm_num
theorem hc1269461 : (K28Cubic.c1 : ZMod 269461) ≠ 0 := by decide
theorem hpExp269461 : ¬ 269461 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 269461 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp269473 : Nat.Prime 269473 := by norm_num
theorem hc1269473 : (K28Cubic.c1 : ZMod 269473) ≠ 0 := by decide
theorem hpExp269473 : ¬ 269473 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 269473 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp269513 : Nat.Prime 269513 := by norm_num
theorem hc1269513 : (K28Cubic.c1 : ZMod 269513) ≠ 0 := by decide
theorem hpExp269513 : ¬ 269513 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 269513 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp269519 : Nat.Prime 269519 := by norm_num
theorem hc1269519 : (K28Cubic.c1 : ZMod 269519) ≠ 0 := by decide
theorem hpExp269519 : ¬ 269519 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 269519 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp269527 : Nat.Prime 269527 := by norm_num
theorem hc1269527 : (K28Cubic.c1 : ZMod 269527) ≠ 0 := by decide
theorem hpExp269527 : ¬ 269527 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 269527 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp269543 : Nat.Prime 269543 := by norm_num
theorem hc1269543 : (K28Cubic.c1 : ZMod 269543) ≠ 0 := by decide
theorem hpExp269543 : ¬ 269543 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 269543 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp269561 : Nat.Prime 269561 := by norm_num
theorem hc1269561 : (K28Cubic.c1 : ZMod 269561) ≠ 0 := by decide
theorem hpExp269561 : ¬ 269561 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 269561 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp269579 : Nat.Prime 269579 := by norm_num
theorem hc1269579 : (K28Cubic.c1 : ZMod 269579) ≠ 0 := by decide
theorem hpExp269579 : ¬ 269579 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 269579 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp269597 : Nat.Prime 269597 := by norm_num
theorem hc1269597 : (K28Cubic.c1 : ZMod 269597) ≠ 0 := by decide
theorem hpExp269597 : ¬ 269597 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 269597 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp269617 : Nat.Prime 269617 := by norm_num
theorem hc1269617 : (K28Cubic.c1 : ZMod 269617) ≠ 0 := by decide
theorem hpExp269617 : ¬ 269617 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 269617 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp269683 : Nat.Prime 269683 := by norm_num
theorem hc1269683 : (K28Cubic.c1 : ZMod 269683) ≠ 0 := by decide
theorem hpExp269683 : ¬ 269683 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 269683 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp269701 : Nat.Prime 269701 := by norm_num
theorem hc1269701 : (K28Cubic.c1 : ZMod 269701) ≠ 0 := by decide
theorem hpExp269701 : ¬ 269701 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 269701 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp269713 : Nat.Prime 269713 := by norm_num
theorem hc1269713 : (K28Cubic.c1 : ZMod 269713) ≠ 0 := by decide
theorem hpExp269713 : ¬ 269713 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 269713 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp269719 : Nat.Prime 269719 := by norm_num
theorem hc1269719 : (K28Cubic.c1 : ZMod 269719) ≠ 0 := by decide
theorem hpExp269719 : ¬ 269719 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 269719 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp269741 : Nat.Prime 269741 := by norm_num
theorem hc1269741 : (K28Cubic.c1 : ZMod 269741) ≠ 0 := by decide
theorem hpExp269741 : ¬ 269741 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 269741 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp269749 : Nat.Prime 269749 := by norm_num
theorem hc1269749 : (K28Cubic.c1 : ZMod 269749) ≠ 0 := by decide
theorem hpExp269749 : ¬ 269749 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 269749 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp269761 : Nat.Prime 269761 := by norm_num
theorem hc1269761 : (K28Cubic.c1 : ZMod 269761) ≠ 0 := by decide
theorem hpExp269761 : ¬ 269761 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 269761 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp269783 : Nat.Prime 269783 := by norm_num
theorem hc1269783 : (K28Cubic.c1 : ZMod 269783) ≠ 0 := by decide
theorem hpExp269783 : ¬ 269783 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 269783 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp269851 : Nat.Prime 269851 := by norm_num
theorem hc1269851 : (K28Cubic.c1 : ZMod 269851) ≠ 0 := by decide
theorem hpExp269851 : ¬ 269851 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 269851 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp269879 : Nat.Prime 269879 := by norm_num
theorem hc1269879 : (K28Cubic.c1 : ZMod 269879) ≠ 0 := by decide
theorem hpExp269879 : ¬ 269879 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 269879 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp269891 : Nat.Prime 269891 := by norm_num
theorem hc1269891 : (K28Cubic.c1 : ZMod 269891) ≠ 0 := by decide
theorem hpExp269891 : ¬ 269891 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 269891 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp269897 : Nat.Prime 269897 := by norm_num
theorem hc1269897 : (K28Cubic.c1 : ZMod 269897) ≠ 0 := by decide
theorem hpExp269897 : ¬ 269897 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 269897 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp269923 : Nat.Prime 269923 := by norm_num
theorem hc1269923 : (K28Cubic.c1 : ZMod 269923) ≠ 0 := by decide
theorem hpExp269923 : ¬ 269923 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 269923 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp269947 : Nat.Prime 269947 := by norm_num
theorem hc1269947 : (K28Cubic.c1 : ZMod 269947) ≠ 0 := by decide
theorem hpExp269947 : ¬ 269947 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 269947 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp269953 : Nat.Prime 269953 := by norm_num
theorem hc1269953 : (K28Cubic.c1 : ZMod 269953) ≠ 0 := by decide
theorem hpExp269953 : ¬ 269953 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 269953 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp269981 : Nat.Prime 269981 := by norm_num
theorem hc1269981 : (K28Cubic.c1 : ZMod 269981) ≠ 0 := by decide
theorem hpExp269981 : ¬ 269981 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 269981 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp270001 : Nat.Prime 270001 := by norm_num
theorem hc1270001 : (K28Cubic.c1 : ZMod 270001) ≠ 0 := by decide
theorem hpExp270001 : ¬ 270001 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 270001 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp270029 : Nat.Prime 270029 := by norm_num
theorem hc1270029 : (K28Cubic.c1 : ZMod 270029) ≠ 0 := by decide
theorem hpExp270029 : ¬ 270029 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 270029 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp270031 : Nat.Prime 270031 := by norm_num
theorem hc1270031 : (K28Cubic.c1 : ZMod 270031) ≠ 0 := by decide
theorem hpExp270031 : ¬ 270031 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 270031 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp270037 : Nat.Prime 270037 := by norm_num
theorem hc1270037 : (K28Cubic.c1 : ZMod 270037) ≠ 0 := by decide
theorem hpExp270037 : ¬ 270037 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 270037 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp270059 : Nat.Prime 270059 := by norm_num
theorem hc1270059 : (K28Cubic.c1 : ZMod 270059) ≠ 0 := by decide
theorem hpExp270059 : ¬ 270059 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 270059 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp270071 : Nat.Prime 270071 := by norm_num
theorem hc1270071 : (K28Cubic.c1 : ZMod 270071) ≠ 0 := by decide
theorem hpExp270071 : ¬ 270071 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 270071 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp270097 : Nat.Prime 270097 := by norm_num
theorem hc1270097 : (K28Cubic.c1 : ZMod 270097) ≠ 0 := by decide
theorem hpExp270097 : ¬ 270097 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 270097 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp270131 : Nat.Prime 270131 := by norm_num
theorem hc1270131 : (K28Cubic.c1 : ZMod 270131) ≠ 0 := by decide
theorem hpExp270131 : ¬ 270131 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 270131 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp270143 : Nat.Prime 270143 := by norm_num
theorem hc1270143 : (K28Cubic.c1 : ZMod 270143) ≠ 0 := by decide
theorem hpExp270143 : ¬ 270143 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 270143 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp270157 : Nat.Prime 270157 := by norm_num
theorem hc1270157 : (K28Cubic.c1 : ZMod 270157) ≠ 0 := by decide
theorem hpExp270157 : ¬ 270157 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 270157 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp270163 : Nat.Prime 270163 := by norm_num
theorem hc1270163 : (K28Cubic.c1 : ZMod 270163) ≠ 0 := by decide
theorem hpExp270163 : ¬ 270163 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 270163 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp270167 : Nat.Prime 270167 := by norm_num
theorem hc1270167 : (K28Cubic.c1 : ZMod 270167) ≠ 0 := by decide
theorem hpExp270167 : ¬ 270167 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 270167 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp270191 : Nat.Prime 270191 := by norm_num
theorem hc1270191 : (K28Cubic.c1 : ZMod 270191) ≠ 0 := by decide
theorem hpExp270191 : ¬ 270191 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 270191 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp270209 : Nat.Prime 270209 := by norm_num
theorem hc1270209 : (K28Cubic.c1 : ZMod 270209) ≠ 0 := by decide
theorem hpExp270209 : ¬ 270209 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 270209 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp270217 : Nat.Prime 270217 := by norm_num
theorem hc1270217 : (K28Cubic.c1 : ZMod 270217) ≠ 0 := by decide
theorem hpExp270217 : ¬ 270217 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 270217 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp270229 : Nat.Prime 270229 := by norm_num
theorem hc1270229 : (K28Cubic.c1 : ZMod 270229) ≠ 0 := by decide
theorem hpExp270229 : ¬ 270229 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 270229 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp270241 : Nat.Prime 270241 := by norm_num
theorem hc1270241 : (K28Cubic.c1 : ZMod 270241) ≠ 0 := by decide
theorem hpExp270241 : ¬ 270241 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 270241 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp270269 : Nat.Prime 270269 := by norm_num
theorem hc1270269 : (K28Cubic.c1 : ZMod 270269) ≠ 0 := by decide
theorem hpExp270269 : ¬ 270269 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 270269 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp270271 : Nat.Prime 270271 := by norm_num
theorem hc1270271 : (K28Cubic.c1 : ZMod 270271) ≠ 0 := by decide
theorem hpExp270271 : ¬ 270271 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 270271 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp270299 : Nat.Prime 270299 := by norm_num
theorem hc1270299 : (K28Cubic.c1 : ZMod 270299) ≠ 0 := by decide
theorem hpExp270299 : ¬ 270299 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 270299 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp270307 : Nat.Prime 270307 := by norm_num
theorem hc1270307 : (K28Cubic.c1 : ZMod 270307) ≠ 0 := by decide
theorem hpExp270307 : ¬ 270307 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 270307 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp270311 : Nat.Prime 270311 := by norm_num
theorem hc1270311 : (K28Cubic.c1 : ZMod 270311) ≠ 0 := by decide
theorem hpExp270311 : ¬ 270311 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 270311 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp270371 : Nat.Prime 270371 := by norm_num
theorem hc1270371 : (K28Cubic.c1 : ZMod 270371) ≠ 0 := by decide
theorem hpExp270371 : ¬ 270371 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 270371 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp270379 : Nat.Prime 270379 := by norm_num
theorem hc1270379 : (K28Cubic.c1 : ZMod 270379) ≠ 0 := by decide
theorem hpExp270379 : ¬ 270379 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 270379 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp270421 : Nat.Prime 270421 := by norm_num
theorem hc1270421 : (K28Cubic.c1 : ZMod 270421) ≠ 0 := by decide
theorem hpExp270421 : ¬ 270421 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 270421 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp270437 : Nat.Prime 270437 := by norm_num
theorem hc1270437 : (K28Cubic.c1 : ZMod 270437) ≠ 0 := by decide
theorem hpExp270437 : ¬ 270437 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 270437 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp270443 : Nat.Prime 270443 := by norm_num
theorem hc1270443 : (K28Cubic.c1 : ZMod 270443) ≠ 0 := by decide
theorem hpExp270443 : ¬ 270443 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 270443 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp270451 : Nat.Prime 270451 := by norm_num
theorem hc1270451 : (K28Cubic.c1 : ZMod 270451) ≠ 0 := by decide
theorem hpExp270451 : ¬ 270451 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 270451 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp270509 : Nat.Prime 270509 := by norm_num
theorem hc1270509 : (K28Cubic.c1 : ZMod 270509) ≠ 0 := by decide
theorem hpExp270509 : ¬ 270509 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 270509 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp270527 : Nat.Prime 270527 := by norm_num
theorem hc1270527 : (K28Cubic.c1 : ZMod 270527) ≠ 0 := by decide
theorem hpExp270527 : ¬ 270527 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 270527 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp270539 : Nat.Prime 270539 := by norm_num
theorem hc1270539 : (K28Cubic.c1 : ZMod 270539) ≠ 0 := by decide
theorem hpExp270539 : ¬ 270539 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 270539 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp270553 : Nat.Prime 270553 := by norm_num
theorem hc1270553 : (K28Cubic.c1 : ZMod 270553) ≠ 0 := by decide
theorem hpExp270553 : ¬ 270553 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 270553 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp270563 : Nat.Prime 270563 := by norm_num
theorem hc1270563 : (K28Cubic.c1 : ZMod 270563) ≠ 0 := by decide
theorem hpExp270563 : ¬ 270563 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 270563 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp270577 : Nat.Prime 270577 := by norm_num
theorem hc1270577 : (K28Cubic.c1 : ZMod 270577) ≠ 0 := by decide
theorem hpExp270577 : ¬ 270577 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 270577 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp270583 : Nat.Prime 270583 := by norm_num
theorem hc1270583 : (K28Cubic.c1 : ZMod 270583) ≠ 0 := by decide
theorem hpExp270583 : ¬ 270583 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 270583 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp270587 : Nat.Prime 270587 := by norm_num
theorem hc1270587 : (K28Cubic.c1 : ZMod 270587) ≠ 0 := by decide
theorem hpExp270587 : ¬ 270587 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 270587 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp270601 : Nat.Prime 270601 := by norm_num
theorem hc1270601 : (K28Cubic.c1 : ZMod 270601) ≠ 0 := by decide
theorem hpExp270601 : ¬ 270601 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 270601 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp270619 : Nat.Prime 270619 := by norm_num
theorem hc1270619 : (K28Cubic.c1 : ZMod 270619) ≠ 0 := by decide
theorem hpExp270619 : ¬ 270619 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 270619 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp270631 : Nat.Prime 270631 := by norm_num
theorem hc1270631 : (K28Cubic.c1 : ZMod 270631) ≠ 0 := by decide
theorem hpExp270631 : ¬ 270631 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 270631 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp270653 : Nat.Prime 270653 := by norm_num
theorem hc1270653 : (K28Cubic.c1 : ZMod 270653) ≠ 0 := by decide
theorem hpExp270653 : ¬ 270653 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 270653 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp270659 : Nat.Prime 270659 := by norm_num
theorem hc1270659 : (K28Cubic.c1 : ZMod 270659) ≠ 0 := by decide
theorem hpExp270659 : ¬ 270659 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 270659 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp270667 : Nat.Prime 270667 := by norm_num
theorem hc1270667 : (K28Cubic.c1 : ZMod 270667) ≠ 0 := by decide
theorem hpExp270667 : ¬ 270667 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 270667 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp270679 : Nat.Prime 270679 := by norm_num
theorem hc1270679 : (K28Cubic.c1 : ZMod 270679) ≠ 0 := by decide
theorem hpExp270679 : ¬ 270679 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 270679 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp270689 : Nat.Prime 270689 := by norm_num
theorem hc1270689 : (K28Cubic.c1 : ZMod 270689) ≠ 0 := by decide
theorem hpExp270689 : ¬ 270689 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 270689 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp270709 : Nat.Prime 270709 := by norm_num
theorem hc1270709 : (K28Cubic.c1 : ZMod 270709) ≠ 0 := by decide
theorem hpExp270709 : ¬ 270709 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 270709 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp270719 : Nat.Prime 270719 := by norm_num
theorem hc1270719 : (K28Cubic.c1 : ZMod 270719) ≠ 0 := by decide
theorem hpExp270719 : ¬ 270719 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 270719 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp270737 : Nat.Prime 270737 := by norm_num
theorem hc1270737 : (K28Cubic.c1 : ZMod 270737) ≠ 0 := by decide
theorem hpExp270737 : ¬ 270737 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 270737 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp270749 : Nat.Prime 270749 := by norm_num
theorem hc1270749 : (K28Cubic.c1 : ZMod 270749) ≠ 0 := by decide
theorem hpExp270749 : ¬ 270749 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 270749 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp270761 : Nat.Prime 270761 := by norm_num
theorem hc1270761 : (K28Cubic.c1 : ZMod 270761) ≠ 0 := by decide
theorem hpExp270761 : ¬ 270761 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 270761 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp270763 : Nat.Prime 270763 := by norm_num
theorem hc1270763 : (K28Cubic.c1 : ZMod 270763) ≠ 0 := by decide
theorem hpExp270763 : ¬ 270763 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 270763 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp270791 : Nat.Prime 270791 := by norm_num
theorem hc1270791 : (K28Cubic.c1 : ZMod 270791) ≠ 0 := by decide
theorem hpExp270791 : ¬ 270791 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 270791 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp270799 : Nat.Prime 270799 := by norm_num
theorem hc1270799 : (K28Cubic.c1 : ZMod 270799) ≠ 0 := by decide
theorem hpExp270799 : ¬ 270799 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 270799 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp270833 : Nat.Prime 270833 := by norm_num
theorem hc1270833 : (K28Cubic.c1 : ZMod 270833) ≠ 0 := by decide
theorem hpExp270833 : ¬ 270833 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 270833 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp270841 : Nat.Prime 270841 := by norm_num
theorem hc1270841 : (K28Cubic.c1 : ZMod 270841) ≠ 0 := by decide
theorem hpExp270841 : ¬ 270841 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 270841 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp270899 : Nat.Prime 270899 := by norm_num
theorem hc1270899 : (K28Cubic.c1 : ZMod 270899) ≠ 0 := by decide
theorem hpExp270899 : ¬ 270899 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 270899 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp270913 : Nat.Prime 270913 := by norm_num
theorem hc1270913 : (K28Cubic.c1 : ZMod 270913) ≠ 0 := by decide
theorem hpExp270913 : ¬ 270913 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 270913 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp270931 : Nat.Prime 270931 := by norm_num
theorem hc1270931 : (K28Cubic.c1 : ZMod 270931) ≠ 0 := by decide
theorem hpExp270931 : ¬ 270931 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 270931 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp270937 : Nat.Prime 270937 := by norm_num
theorem hc1270937 : (K28Cubic.c1 : ZMod 270937) ≠ 0 := by decide
theorem hpExp270937 : ¬ 270937 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 270937 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp270953 : Nat.Prime 270953 := by norm_num
theorem hc1270953 : (K28Cubic.c1 : ZMod 270953) ≠ 0 := by decide
theorem hpExp270953 : ¬ 270953 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 270953 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp270973 : Nat.Prime 270973 := by norm_num
theorem hc1270973 : (K28Cubic.c1 : ZMod 270973) ≠ 0 := by decide
theorem hpExp270973 : ¬ 270973 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 270973 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp271013 : Nat.Prime 271013 := by norm_num
theorem hc1271013 : (K28Cubic.c1 : ZMod 271013) ≠ 0 := by decide
theorem hpExp271013 : ¬ 271013 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 271013 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp271021 : Nat.Prime 271021 := by norm_num
theorem hc1271021 : (K28Cubic.c1 : ZMod 271021) ≠ 0 := by decide
theorem hpExp271021 : ¬ 271021 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 271021 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp271027 : Nat.Prime 271027 := by norm_num
theorem hc1271027 : (K28Cubic.c1 : ZMod 271027) ≠ 0 := by decide
theorem hpExp271027 : ¬ 271027 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 271027 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp271043 : Nat.Prime 271043 := by norm_num
theorem hc1271043 : (K28Cubic.c1 : ZMod 271043) ≠ 0 := by decide
theorem hpExp271043 : ¬ 271043 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 271043 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp271057 : Nat.Prime 271057 := by norm_num
theorem hc1271057 : (K28Cubic.c1 : ZMod 271057) ≠ 0 := by decide
theorem hpExp271057 : ¬ 271057 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 271057 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp271067 : Nat.Prime 271067 := by norm_num
theorem hc1271067 : (K28Cubic.c1 : ZMod 271067) ≠ 0 := by decide
theorem hpExp271067 : ¬ 271067 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 271067 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp271079 : Nat.Prime 271079 := by norm_num
theorem hc1271079 : (K28Cubic.c1 : ZMod 271079) ≠ 0 := by decide
theorem hpExp271079 : ¬ 271079 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 271079 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp271097 : Nat.Prime 271097 := by norm_num
theorem hc1271097 : (K28Cubic.c1 : ZMod 271097) ≠ 0 := by decide
theorem hpExp271097 : ¬ 271097 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 271097 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp271127 : Nat.Prime 271127 := by norm_num
theorem hc1271127 : (K28Cubic.c1 : ZMod 271127) ≠ 0 := by decide
theorem hpExp271127 : ¬ 271127 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 271127 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp271163 : Nat.Prime 271163 := by norm_num
theorem hc1271163 : (K28Cubic.c1 : ZMod 271163) ≠ 0 := by decide
theorem hpExp271163 : ¬ 271163 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 271163 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp271169 : Nat.Prime 271169 := by norm_num
theorem hc1271169 : (K28Cubic.c1 : ZMod 271169) ≠ 0 := by decide
theorem hpExp271169 : ¬ 271169 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 271169 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp271177 : Nat.Prime 271177 := by norm_num
theorem hc1271177 : (K28Cubic.c1 : ZMod 271177) ≠ 0 := by decide
theorem hpExp271177 : ¬ 271177 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 271177 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp271181 : Nat.Prime 271181 := by norm_num
theorem hc1271181 : (K28Cubic.c1 : ZMod 271181) ≠ 0 := by decide
theorem hpExp271181 : ¬ 271181 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 271181 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp271211 : Nat.Prime 271211 := by norm_num
theorem hc1271211 : (K28Cubic.c1 : ZMod 271211) ≠ 0 := by decide
theorem hpExp271211 : ¬ 271211 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 271211 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp271217 : Nat.Prime 271217 := by norm_num
theorem hc1271217 : (K28Cubic.c1 : ZMod 271217) ≠ 0 := by decide
theorem hpExp271217 : ¬ 271217 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 271217 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp271241 : Nat.Prime 271241 := by norm_num
theorem hc1271241 : (K28Cubic.c1 : ZMod 271241) ≠ 0 := by decide
theorem hpExp271241 : ¬ 271241 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 271241 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp271253 : Nat.Prime 271253 := by norm_num
theorem hc1271253 : (K28Cubic.c1 : ZMod 271253) ≠ 0 := by decide
theorem hpExp271253 : ¬ 271253 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 271253 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp271273 : Nat.Prime 271273 := by norm_num
theorem hc1271273 : (K28Cubic.c1 : ZMod 271273) ≠ 0 := by decide
theorem hpExp271273 : ¬ 271273 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 271273 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp271277 : Nat.Prime 271277 := by norm_num
theorem hc1271277 : (K28Cubic.c1 : ZMod 271277) ≠ 0 := by decide
theorem hpExp271277 : ¬ 271277 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 271277 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp271279 : Nat.Prime 271279 := by norm_num
theorem hc1271279 : (K28Cubic.c1 : ZMod 271279) ≠ 0 := by decide
theorem hpExp271279 : ¬ 271279 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 271279 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp271333 : Nat.Prime 271333 := by norm_num
theorem hc1271333 : (K28Cubic.c1 : ZMod 271333) ≠ 0 := by decide
theorem hpExp271333 : ¬ 271333 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 271333 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp271357 : Nat.Prime 271357 := by norm_num
theorem hc1271357 : (K28Cubic.c1 : ZMod 271357) ≠ 0 := by decide
theorem hpExp271357 : ¬ 271357 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 271357 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp271363 : Nat.Prime 271363 := by norm_num
theorem hc1271363 : (K28Cubic.c1 : ZMod 271363) ≠ 0 := by decide
theorem hpExp271363 : ¬ 271363 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 271363 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp271367 : Nat.Prime 271367 := by norm_num
theorem hc1271367 : (K28Cubic.c1 : ZMod 271367) ≠ 0 := by decide
theorem hpExp271367 : ¬ 271367 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 271367 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp271393 : Nat.Prime 271393 := by norm_num
theorem hc1271393 : (K28Cubic.c1 : ZMod 271393) ≠ 0 := by decide
theorem hpExp271393 : ¬ 271393 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 271393 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp271429 : Nat.Prime 271429 := by norm_num
theorem hc1271429 : (K28Cubic.c1 : ZMod 271429) ≠ 0 := by decide
theorem hpExp271429 : ¬ 271429 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 271429 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp271451 : Nat.Prime 271451 := by norm_num
theorem hc1271451 : (K28Cubic.c1 : ZMod 271451) ≠ 0 := by decide
theorem hpExp271451 : ¬ 271451 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 271451 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp271471 : Nat.Prime 271471 := by norm_num
theorem hc1271471 : (K28Cubic.c1 : ZMod 271471) ≠ 0 := by decide
theorem hpExp271471 : ¬ 271471 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 271471 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp271483 : Nat.Prime 271483 := by norm_num
theorem hc1271483 : (K28Cubic.c1 : ZMod 271483) ≠ 0 := by decide
theorem hpExp271483 : ¬ 271483 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 271483 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp271489 : Nat.Prime 271489 := by norm_num
theorem hc1271489 : (K28Cubic.c1 : ZMod 271489) ≠ 0 := by decide
theorem hpExp271489 : ¬ 271489 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 271489 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp271517 : Nat.Prime 271517 := by norm_num
theorem hc1271517 : (K28Cubic.c1 : ZMod 271517) ≠ 0 := by decide
theorem hpExp271517 : ¬ 271517 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 271517 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp271549 : Nat.Prime 271549 := by norm_num
theorem hc1271549 : (K28Cubic.c1 : ZMod 271549) ≠ 0 := by decide
theorem hpExp271549 : ¬ 271549 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 271549 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp271553 : Nat.Prime 271553 := by norm_num
theorem hc1271553 : (K28Cubic.c1 : ZMod 271553) ≠ 0 := by decide
theorem hpExp271553 : ¬ 271553 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 271553 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp271597 : Nat.Prime 271597 := by norm_num
theorem hc1271597 : (K28Cubic.c1 : ZMod 271597) ≠ 0 := by decide
theorem hpExp271597 : ¬ 271597 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 271597 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp271619 : Nat.Prime 271619 := by norm_num
theorem hc1271619 : (K28Cubic.c1 : ZMod 271619) ≠ 0 := by decide
theorem hpExp271619 : ¬ 271619 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 271619 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp271693 : Nat.Prime 271693 := by norm_num
theorem hc1271693 : (K28Cubic.c1 : ZMod 271693) ≠ 0 := by decide
theorem hpExp271693 : ¬ 271693 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 271693 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp271703 : Nat.Prime 271703 := by norm_num
theorem hc1271703 : (K28Cubic.c1 : ZMod 271703) ≠ 0 := by decide
theorem hpExp271703 : ¬ 271703 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 271703 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp271723 : Nat.Prime 271723 := by norm_num
theorem hc1271723 : (K28Cubic.c1 : ZMod 271723) ≠ 0 := by decide
theorem hpExp271723 : ¬ 271723 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 271723 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp271753 : Nat.Prime 271753 := by norm_num
theorem hc1271753 : (K28Cubic.c1 : ZMod 271753) ≠ 0 := by decide
theorem hpExp271753 : ¬ 271753 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 271753 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp271769 : Nat.Prime 271769 := by norm_num
theorem hc1271769 : (K28Cubic.c1 : ZMod 271769) ≠ 0 := by decide
theorem hpExp271769 : ¬ 271769 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 271769 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp271807 : Nat.Prime 271807 := by norm_num
theorem hc1271807 : (K28Cubic.c1 : ZMod 271807) ≠ 0 := by decide
theorem hpExp271807 : ¬ 271807 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 271807 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp271811 : Nat.Prime 271811 := by norm_num
theorem hc1271811 : (K28Cubic.c1 : ZMod 271811) ≠ 0 := by decide
theorem hpExp271811 : ¬ 271811 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 271811 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp271829 : Nat.Prime 271829 := by norm_num
theorem hc1271829 : (K28Cubic.c1 : ZMod 271829) ≠ 0 := by decide
theorem hpExp271829 : ¬ 271829 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 271829 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp271841 : Nat.Prime 271841 := by norm_num
theorem hc1271841 : (K28Cubic.c1 : ZMod 271841) ≠ 0 := by decide
theorem hpExp271841 : ¬ 271841 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 271841 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp271849 : Nat.Prime 271849 := by norm_num
theorem hc1271849 : (K28Cubic.c1 : ZMod 271849) ≠ 0 := by decide
theorem hpExp271849 : ¬ 271849 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 271849 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp271853 : Nat.Prime 271853 := by norm_num
theorem hc1271853 : (K28Cubic.c1 : ZMod 271853) ≠ 0 := by decide
theorem hpExp271853 : ¬ 271853 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 271853 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp271861 : Nat.Prime 271861 := by norm_num
theorem hc1271861 : (K28Cubic.c1 : ZMod 271861) ≠ 0 := by decide
theorem hpExp271861 : ¬ 271861 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 271861 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp271867 : Nat.Prime 271867 := by norm_num
theorem hc1271867 : (K28Cubic.c1 : ZMod 271867) ≠ 0 := by decide
theorem hpExp271867 : ¬ 271867 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 271867 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp271879 : Nat.Prime 271879 := by norm_num
theorem hc1271879 : (K28Cubic.c1 : ZMod 271879) ≠ 0 := by decide
theorem hpExp271879 : ¬ 271879 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 271879 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp271903 : Nat.Prime 271903 := by norm_num
theorem hc1271903 : (K28Cubic.c1 : ZMod 271903) ≠ 0 := by decide
theorem hpExp271903 : ¬ 271903 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 271903 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp271927 : Nat.Prime 271927 := by norm_num
theorem hc1271927 : (K28Cubic.c1 : ZMod 271927) ≠ 0 := by decide
theorem hpExp271927 : ¬ 271927 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 271927 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp271969 : Nat.Prime 271969 := by norm_num
theorem hc1271969 : (K28Cubic.c1 : ZMod 271969) ≠ 0 := by decide
theorem hpExp271969 : ¬ 271969 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 271969 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block23552

/-- Raw-root certificates 23552 through 23807; original columns are stored explicitly. -/
def cert23552 : Fin 256 → RootCert := ![
  { original := ⟨23569, by norm_num⟩, p := 269063, hp := Block23552.hp269063, r := 259796, t := 243033, hrt := by decide, hc1 := Block23552.hc1269063, hpExp := Block23552.hpExp269063, ht := by decide },
  { original := ⟨23570, by norm_num⟩, p := 269069, hp := Block23552.hp269069, r := 313, t := 236520, hrt := by decide, hc1 := Block23552.hc1269069, hpExp := Block23552.hpExp269069, ht := by decide },
  { original := ⟨23571, by norm_num⟩, p := 269069, hp := Block23552.hp269069, r := 59812, t := 112822, hrt := by decide, hc1 := Block23552.hc1269069, hpExp := Block23552.hpExp269069, ht := by decide },
  { original := ⟨23572, by norm_num⟩, p := 269069, hp := Block23552.hp269069, r := 92018, t := 188796, hrt := by decide, hc1 := Block23552.hc1269069, hpExp := Block23552.hpExp269069, ht := by decide },
  { original := ⟨23573, by norm_num⟩, p := 269089, hp := Block23552.hp269089, r := 201785, t := 63226, hrt := by decide, hc1 := Block23552.hc1269089, hpExp := Block23552.hpExp269089, ht := by decide },
  { original := ⟨23574, by norm_num⟩, p := 269117, hp := Block23552.hp269117, r := 127175, t := 232401, hrt := by decide, hc1 := Block23552.hc1269117, hpExp := Block23552.hpExp269117, ht := by decide },
  { original := ⟨23575, by norm_num⟩, p := 269141, hp := Block23552.hp269141, r := 56616, t := 129103, hrt := by decide, hc1 := Block23552.hc1269141, hpExp := Block23552.hpExp269141, ht := by decide },
  { original := ⟨23576, by norm_num⟩, p := 269141, hp := Block23552.hp269141, r := 96674, t := 176372, hrt := by decide, hc1 := Block23552.hc1269141, hpExp := Block23552.hpExp269141, ht := by decide },
  { original := ⟨23577, by norm_num⟩, p := 269141, hp := Block23552.hp269141, r := 139808, t := 232807, hrt := by decide, hc1 := Block23552.hc1269141, hpExp := Block23552.hpExp269141, ht := by decide },
  { original := ⟨23578, by norm_num⟩, p := 269177, hp := Block23552.hp269177, r := 152156, t := 161103, hrt := by decide, hc1 := Block23552.hc1269177, hpExp := Block23552.hpExp269177, ht := by decide },
  { original := ⟨23579, by norm_num⟩, p := 269177, hp := Block23552.hp269177, r := 161904, t := 191551, hrt := by decide, hc1 := Block23552.hc1269177, hpExp := Block23552.hpExp269177, ht := by decide },
  { original := ⟨23580, by norm_num⟩, p := 269177, hp := Block23552.hp269177, r := 266082, t := 185700, hrt := by decide, hc1 := Block23552.hc1269177, hpExp := Block23552.hpExp269177, ht := by decide },
  { original := ⟨23581, by norm_num⟩, p := 269179, hp := Block23552.hp269179, r := 29515, t := 151785, hrt := by decide, hc1 := Block23552.hc1269179, hpExp := Block23552.hpExp269179, ht := by decide },
  { original := ⟨23582, by norm_num⟩, p := 269179, hp := Block23552.hp269179, r := 103437, t := 124539, hrt := by decide, hc1 := Block23552.hc1269179, hpExp := Block23552.hpExp269179, ht := by decide },
  { original := ⟨23583, by norm_num⟩, p := 269179, hp := Block23552.hp269179, r := 218288, t := 262034, hrt := by decide, hc1 := Block23552.hc1269179, hpExp := Block23552.hpExp269179, ht := by decide },
  { original := ⟨23584, by norm_num⟩, p := 269183, hp := Block23552.hp269183, r := 268391, t := 91045, hrt := by decide, hc1 := Block23552.hc1269183, hpExp := Block23552.hpExp269183, ht := by decide },
  { original := ⟨23585, by norm_num⟩, p := 269189, hp := Block23552.hp269189, r := 94703, t := 239294, hrt := by decide, hc1 := Block23552.hc1269189, hpExp := Block23552.hpExp269189, ht := by decide },
  { original := ⟨23586, by norm_num⟩, p := 269189, hp := Block23552.hp269189, r := 134299, t := 173447, hrt := by decide, hc1 := Block23552.hc1269189, hpExp := Block23552.hpExp269189, ht := by decide },
  { original := ⟨23587, by norm_num⟩, p := 269189, hp := Block23552.hp269189, r := 230114, t := 125637, hrt := by decide, hc1 := Block23552.hc1269189, hpExp := Block23552.hpExp269189, ht := by decide },
  { original := ⟨23588, by norm_num⟩, p := 269201, hp := Block23552.hp269201, r := 220784, t := 223756, hrt := by decide, hc1 := Block23552.hc1269201, hpExp := Block23552.hpExp269201, ht := by decide },
  { original := ⟨23589, by norm_num⟩, p := 269209, hp := Block23552.hp269209, r := 113850, t := 215712, hrt := by decide, hc1 := Block23552.hc1269209, hpExp := Block23552.hpExp269209, ht := by decide },
  { original := ⟨23590, by norm_num⟩, p := 269209, hp := Block23552.hp269209, r := 216711, t := 239122, hrt := by decide, hc1 := Block23552.hc1269209, hpExp := Block23552.hpExp269209, ht := by decide },
  { original := ⟨23591, by norm_num⟩, p := 269209, hp := Block23552.hp269209, r := 246876, t := 83584, hrt := by decide, hc1 := Block23552.hc1269209, hpExp := Block23552.hpExp269209, ht := by decide },
  { original := ⟨23592, by norm_num⟩, p := 269219, hp := Block23552.hp269219, r := 44276, t := 220060, hrt := by decide, hc1 := Block23552.hc1269219, hpExp := Block23552.hpExp269219, ht := by decide },
  { original := ⟨23593, by norm_num⟩, p := 269221, hp := Block23552.hp269221, r := 100521, t := 157004, hrt := by decide, hc1 := Block23552.hc1269221, hpExp := Block23552.hpExp269221, ht := by decide },
  { original := ⟨23594, by norm_num⟩, p := 269231, hp := Block23552.hp269231, r := 246780, t := 157832, hrt := by decide, hc1 := Block23552.hc1269231, hpExp := Block23552.hpExp269231, ht := by decide },
  { original := ⟨23595, by norm_num⟩, p := 269237, hp := Block23552.hp269237, r := 238757, t := 92671, hrt := by decide, hc1 := Block23552.hc1269237, hpExp := Block23552.hpExp269237, ht := by decide },
  { original := ⟨23596, by norm_num⟩, p := 269251, hp := Block23552.hp269251, r := 19182, t := 140034, hrt := by decide, hc1 := Block23552.hc1269251, hpExp := Block23552.hpExp269251, ht := by decide },
  { original := ⟨23597, by norm_num⟩, p := 269257, hp := Block23552.hp269257, r := 213653, t := 130782, hrt := by decide, hc1 := Block23552.hc1269257, hpExp := Block23552.hpExp269257, ht := by decide },
  { original := ⟨23598, by norm_num⟩, p := 269281, hp := Block23552.hp269281, r := 95040, t := 157695, hrt := by decide, hc1 := Block23552.hc1269281, hpExp := Block23552.hpExp269281, ht := by decide },
  { original := ⟨23599, by norm_num⟩, p := 269317, hp := Block23552.hp269317, r := 215202, t := 166635, hrt := by decide, hc1 := Block23552.hc1269317, hpExp := Block23552.hpExp269317, ht := by decide },
  { original := ⟨23600, by norm_num⟩, p := 269327, hp := Block23552.hp269327, r := 41968, t := 19894, hrt := by decide, hc1 := Block23552.hc1269327, hpExp := Block23552.hpExp269327, ht := by decide },
  { original := ⟨23601, by norm_num⟩, p := 269327, hp := Block23552.hp269327, r := 87501, t := 8666, hrt := by decide, hc1 := Block23552.hc1269327, hpExp := Block23552.hpExp269327, ht := by decide },
  { original := ⟨23602, by norm_num⟩, p := 269327, hp := Block23552.hp269327, r := 121263, t := 240767, hrt := by decide, hc1 := Block23552.hc1269327, hpExp := Block23552.hpExp269327, ht := by decide },
  { original := ⟨23603, by norm_num⟩, p := 269377, hp := Block23552.hp269377, r := 254436, t := 136962, hrt := by decide, hc1 := Block23552.hc1269377, hpExp := Block23552.hpExp269377, ht := by decide },
  { original := ⟨23604, by norm_num⟩, p := 269383, hp := Block23552.hp269383, r := 156754, t := 194432, hrt := by decide, hc1 := Block23552.hc1269383, hpExp := Block23552.hpExp269383, ht := by decide },
  { original := ⟨23605, by norm_num⟩, p := 269387, hp := Block23552.hp269387, r := 35113, t := 202721, hrt := by decide, hc1 := Block23552.hc1269387, hpExp := Block23552.hpExp269387, ht := by decide },
  { original := ⟨23606, by norm_num⟩, p := 269387, hp := Block23552.hp269387, r := 188073, t := 131882, hrt := by decide, hc1 := Block23552.hc1269387, hpExp := Block23552.hpExp269387, ht := by decide },
  { original := ⟨23607, by norm_num⟩, p := 269387, hp := Block23552.hp269387, r := 194225, t := 204171, hrt := by decide, hc1 := Block23552.hc1269387, hpExp := Block23552.hpExp269387, ht := by decide },
  { original := ⟨23608, by norm_num⟩, p := 269389, hp := Block23552.hp269389, r := 159659, t := 130917, hrt := by decide, hc1 := Block23552.hc1269389, hpExp := Block23552.hpExp269389, ht := by decide },
  { original := ⟨23609, by norm_num⟩, p := 269393, hp := Block23552.hp269393, r := 167927, t := 145881, hrt := by decide, hc1 := Block23552.hc1269393, hpExp := Block23552.hpExp269393, ht := by decide },
  { original := ⟨23610, by norm_num⟩, p := 269393, hp := Block23552.hp269393, r := 192011, t := 190566, hrt := by decide, hc1 := Block23552.hc1269393, hpExp := Block23552.hpExp269393, ht := by decide },
  { original := ⟨23611, by norm_num⟩, p := 269393, hp := Block23552.hp269393, r := 268838, t := 202339, hrt := by decide, hc1 := Block23552.hc1269393, hpExp := Block23552.hpExp269393, ht := by decide },
  { original := ⟨23612, by norm_num⟩, p := 269441, hp := Block23552.hp269441, r := 177234, t := 78742, hrt := by decide, hc1 := Block23552.hc1269441, hpExp := Block23552.hpExp269441, ht := by decide },
  { original := ⟨23613, by norm_num⟩, p := 269461, hp := Block23552.hp269461, r := 42840, t := 168613, hrt := by decide, hc1 := Block23552.hc1269461, hpExp := Block23552.hpExp269461, ht := by decide },
  { original := ⟨23614, by norm_num⟩, p := 269473, hp := Block23552.hp269473, r := 54255, t := 78228, hrt := by decide, hc1 := Block23552.hc1269473, hpExp := Block23552.hpExp269473, ht := by decide },
  { original := ⟨23615, by norm_num⟩, p := 269513, hp := Block23552.hp269513, r := 77507, t := 179556, hrt := by decide, hc1 := Block23552.hc1269513, hpExp := Block23552.hpExp269513, ht := by decide },
  { original := ⟨23616, by norm_num⟩, p := 269513, hp := Block23552.hp269513, r := 84832, t := 206174, hrt := by decide, hc1 := Block23552.hc1269513, hpExp := Block23552.hpExp269513, ht := by decide },
  { original := ⟨23617, by norm_num⟩, p := 269513, hp := Block23552.hp269513, r := 221774, t := 153296, hrt := by decide, hc1 := Block23552.hc1269513, hpExp := Block23552.hpExp269513, ht := by decide },
  { original := ⟨23618, by norm_num⟩, p := 269519, hp := Block23552.hp269519, r := 6670, t := 198226, hrt := by decide, hc1 := Block23552.hc1269519, hpExp := Block23552.hpExp269519, ht := by decide },
  { original := ⟨23619, by norm_num⟩, p := 269519, hp := Block23552.hp269519, r := 6842, t := 253097, hrt := by decide, hc1 := Block23552.hc1269519, hpExp := Block23552.hpExp269519, ht := by decide },
  { original := ⟨23620, by norm_num⟩, p := 269519, hp := Block23552.hp269519, r := 245836, t := 87715, hrt := by decide, hc1 := Block23552.hc1269519, hpExp := Block23552.hpExp269519, ht := by decide },
  { original := ⟨23621, by norm_num⟩, p := 269527, hp := Block23552.hp269527, r := 24948, t := 23034, hrt := by decide, hc1 := Block23552.hc1269527, hpExp := Block23552.hpExp269527, ht := by decide },
  { original := ⟨23622, by norm_num⟩, p := 269527, hp := Block23552.hp269527, r := 93755, t := 118282, hrt := by decide, hc1 := Block23552.hc1269527, hpExp := Block23552.hpExp269527, ht := by decide },
  { original := ⟨23623, by norm_num⟩, p := 269527, hp := Block23552.hp269527, r := 125487, t := 128211, hrt := by decide, hc1 := Block23552.hc1269527, hpExp := Block23552.hpExp269527, ht := by decide },
  { original := ⟨23624, by norm_num⟩, p := 269543, hp := Block23552.hp269543, r := 152262, t := 123436, hrt := by decide, hc1 := Block23552.hc1269543, hpExp := Block23552.hpExp269543, ht := by decide },
  { original := ⟨23625, by norm_num⟩, p := 269561, hp := Block23552.hp269561, r := 216285, t := 95247, hrt := by decide, hc1 := Block23552.hc1269561, hpExp := Block23552.hpExp269561, ht := by decide },
  { original := ⟨23626, by norm_num⟩, p := 269561, hp := Block23552.hp269561, r := 240147, t := 160259, hrt := by decide, hc1 := Block23552.hc1269561, hpExp := Block23552.hpExp269561, ht := by decide },
  { original := ⟨23627, by norm_num⟩, p := 269561, hp := Block23552.hp269561, r := 242128, t := 14055, hrt := by decide, hc1 := Block23552.hc1269561, hpExp := Block23552.hpExp269561, ht := by decide },
  { original := ⟨23628, by norm_num⟩, p := 269579, hp := Block23552.hp269579, r := 147152, t := 266616, hrt := by decide, hc1 := Block23552.hc1269579, hpExp := Block23552.hpExp269579, ht := by decide },
  { original := ⟨23629, by norm_num⟩, p := 269597, hp := Block23552.hp269597, r := 92349, t := 51147, hrt := by decide, hc1 := Block23552.hc1269597, hpExp := Block23552.hpExp269597, ht := by decide },
  { original := ⟨23630, by norm_num⟩, p := 269617, hp := Block23552.hp269617, r := 67844, t := 246498, hrt := by decide, hc1 := Block23552.hc1269617, hpExp := Block23552.hpExp269617, ht := by decide },
  { original := ⟨23631, by norm_num⟩, p := 269617, hp := Block23552.hp269617, r := 111807, t := 115359, hrt := by decide, hc1 := Block23552.hc1269617, hpExp := Block23552.hpExp269617, ht := by decide },
  { original := ⟨23632, by norm_num⟩, p := 269617, hp := Block23552.hp269617, r := 124370, t := 177377, hrt := by decide, hc1 := Block23552.hc1269617, hpExp := Block23552.hpExp269617, ht := by decide },
  { original := ⟨23633, by norm_num⟩, p := 269683, hp := Block23552.hp269683, r := 127941, t := 63990, hrt := by decide, hc1 := Block23552.hc1269683, hpExp := Block23552.hpExp269683, ht := by decide },
  { original := ⟨23634, by norm_num⟩, p := 269701, hp := Block23552.hp269701, r := 15099, t := 131514, hrt := by decide, hc1 := Block23552.hc1269701, hpExp := Block23552.hpExp269701, ht := by decide },
  { original := ⟨23635, by norm_num⟩, p := 269701, hp := Block23552.hp269701, r := 26025, t := 178666, hrt := by decide, hc1 := Block23552.hc1269701, hpExp := Block23552.hpExp269701, ht := by decide },
  { original := ⟨23636, by norm_num⟩, p := 269701, hp := Block23552.hp269701, r := 197849, t := 229222, hrt := by decide, hc1 := Block23552.hc1269701, hpExp := Block23552.hpExp269701, ht := by decide },
  { original := ⟨23637, by norm_num⟩, p := 269713, hp := Block23552.hp269713, r := 17444, t := 252962, hrt := by decide, hc1 := Block23552.hc1269713, hpExp := Block23552.hpExp269713, ht := by decide },
  { original := ⟨23638, by norm_num⟩, p := 269719, hp := Block23552.hp269719, r := 63814, t := 86238, hrt := by decide, hc1 := Block23552.hc1269719, hpExp := Block23552.hpExp269719, ht := by decide },
  { original := ⟨23639, by norm_num⟩, p := 269741, hp := Block23552.hp269741, r := 157849, t := 186809, hrt := by decide, hc1 := Block23552.hc1269741, hpExp := Block23552.hpExp269741, ht := by decide },
  { original := ⟨23640, by norm_num⟩, p := 269749, hp := Block23552.hp269749, r := 44980, t := 164237, hrt := by decide, hc1 := Block23552.hc1269749, hpExp := Block23552.hpExp269749, ht := by decide },
  { original := ⟨23641, by norm_num⟩, p := 269761, hp := Block23552.hp269761, r := 97347, t := 138926, hrt := by decide, hc1 := Block23552.hc1269761, hpExp := Block23552.hpExp269761, ht := by decide },
  { original := ⟨23642, by norm_num⟩, p := 269783, hp := Block23552.hp269783, r := 10680, t := 39479, hrt := by decide, hc1 := Block23552.hc1269783, hpExp := Block23552.hpExp269783, ht := by decide },
  { original := ⟨23643, by norm_num⟩, p := 269851, hp := Block23552.hp269851, r := 212849, t := 239689, hrt := by decide, hc1 := Block23552.hc1269851, hpExp := Block23552.hpExp269851, ht := by decide },
  { original := ⟨23644, by norm_num⟩, p := 269879, hp := Block23552.hp269879, r := 124176, t := 104274, hrt := by decide, hc1 := Block23552.hc1269879, hpExp := Block23552.hpExp269879, ht := by decide },
  { original := ⟨23645, by norm_num⟩, p := 269891, hp := Block23552.hp269891, r := 266842, t := 78218, hrt := by decide, hc1 := Block23552.hc1269891, hpExp := Block23552.hpExp269891, ht := by decide },
  { original := ⟨23646, by norm_num⟩, p := 269897, hp := Block23552.hp269897, r := 152765, t := 195379, hrt := by decide, hc1 := Block23552.hc1269897, hpExp := Block23552.hpExp269897, ht := by decide },
  { original := ⟨23647, by norm_num⟩, p := 269923, hp := Block23552.hp269923, r := 27965, t := 63679, hrt := by decide, hc1 := Block23552.hc1269923, hpExp := Block23552.hpExp269923, ht := by decide },
  { original := ⟨23648, by norm_num⟩, p := 269947, hp := Block23552.hp269947, r := 37548, t := 158176, hrt := by decide, hc1 := Block23552.hc1269947, hpExp := Block23552.hpExp269947, ht := by decide },
  { original := ⟨23649, by norm_num⟩, p := 269947, hp := Block23552.hp269947, r := 52016, t := 224740, hrt := by decide, hc1 := Block23552.hc1269947, hpExp := Block23552.hpExp269947, ht := by decide },
  { original := ⟨23650, by norm_num⟩, p := 269947, hp := Block23552.hp269947, r := 245024, t := 156978, hrt := by decide, hc1 := Block23552.hc1269947, hpExp := Block23552.hpExp269947, ht := by decide },
  { original := ⟨23651, by norm_num⟩, p := 269953, hp := Block23552.hp269953, r := 6265, t := 219264, hrt := by decide, hc1 := Block23552.hc1269953, hpExp := Block23552.hpExp269953, ht := by decide },
  { original := ⟨23652, by norm_num⟩, p := 269953, hp := Block23552.hp269953, r := 11738, t := 46690, hrt := by decide, hc1 := Block23552.hc1269953, hpExp := Block23552.hpExp269953, ht := by decide },
  { original := ⟨23653, by norm_num⟩, p := 269953, hp := Block23552.hp269953, r := 80035, t := 3999, hrt := by decide, hc1 := Block23552.hc1269953, hpExp := Block23552.hpExp269953, ht := by decide },
  { original := ⟨23654, by norm_num⟩, p := 269981, hp := Block23552.hp269981, r := 253966, t := 8568, hrt := by decide, hc1 := Block23552.hc1269981, hpExp := Block23552.hpExp269981, ht := by decide },
  { original := ⟨23655, by norm_num⟩, p := 270001, hp := Block23552.hp270001, r := 1766, t := 16529, hrt := by decide, hc1 := Block23552.hc1270001, hpExp := Block23552.hpExp270001, ht := by decide },
  { original := ⟨23656, by norm_num⟩, p := 270029, hp := Block23552.hp270029, r := 167775, t := 108725, hrt := by decide, hc1 := Block23552.hc1270029, hpExp := Block23552.hpExp270029, ht := by decide },
  { original := ⟨23657, by norm_num⟩, p := 270031, hp := Block23552.hp270031, r := 15247, t := 46985, hrt := by decide, hc1 := Block23552.hc1270031, hpExp := Block23552.hpExp270031, ht := by decide },
  { original := ⟨23658, by norm_num⟩, p := 270037, hp := Block23552.hp270037, r := 253336, t := 78826, hrt := by decide, hc1 := Block23552.hc1270037, hpExp := Block23552.hpExp270037, ht := by decide },
  { original := ⟨23659, by norm_num⟩, p := 270059, hp := Block23552.hp270059, r := 105533, t := 106185, hrt := by decide, hc1 := Block23552.hc1270059, hpExp := Block23552.hpExp270059, ht := by decide },
  { original := ⟨23660, by norm_num⟩, p := 270071, hp := Block23552.hp270071, r := 34687, t := 121229, hrt := by decide, hc1 := Block23552.hc1270071, hpExp := Block23552.hpExp270071, ht := by decide },
  { original := ⟨23661, by norm_num⟩, p := 270071, hp := Block23552.hp270071, r := 106931, t := 212132, hrt := by decide, hc1 := Block23552.hc1270071, hpExp := Block23552.hpExp270071, ht := by decide },
  { original := ⟨23662, by norm_num⟩, p := 270071, hp := Block23552.hp270071, r := 187586, t := 206781, hrt := by decide, hc1 := Block23552.hc1270071, hpExp := Block23552.hpExp270071, ht := by decide },
  { original := ⟨23663, by norm_num⟩, p := 270097, hp := Block23552.hp270097, r := 145321, t := 198892, hrt := by decide, hc1 := Block23552.hc1270097, hpExp := Block23552.hpExp270097, ht := by decide },
  { original := ⟨23664, by norm_num⟩, p := 270131, hp := Block23552.hp270131, r := 170969, t := 88238, hrt := by decide, hc1 := Block23552.hc1270131, hpExp := Block23552.hpExp270131, ht := by decide },
  { original := ⟨23665, by norm_num⟩, p := 270143, hp := Block23552.hp270143, r := 86797, t := 106698, hrt := by decide, hc1 := Block23552.hc1270143, hpExp := Block23552.hpExp270143, ht := by decide },
  { original := ⟨23666, by norm_num⟩, p := 270157, hp := Block23552.hp270157, r := 206254, t := 59805, hrt := by decide, hc1 := Block23552.hc1270157, hpExp := Block23552.hpExp270157, ht := by decide },
  { original := ⟨23667, by norm_num⟩, p := 270163, hp := Block23552.hp270163, r := 243215, t := 52721, hrt := by decide, hc1 := Block23552.hc1270163, hpExp := Block23552.hpExp270163, ht := by decide },
  { original := ⟨23668, by norm_num⟩, p := 270167, hp := Block23552.hp270167, r := 8927, t := 31270, hrt := by decide, hc1 := Block23552.hc1270167, hpExp := Block23552.hpExp270167, ht := by decide },
  { original := ⟨23669, by norm_num⟩, p := 270167, hp := Block23552.hp270167, r := 9392, t := 39730, hrt := by decide, hc1 := Block23552.hc1270167, hpExp := Block23552.hpExp270167, ht := by decide },
  { original := ⟨23670, by norm_num⟩, p := 270167, hp := Block23552.hp270167, r := 57914, t := 199167, hrt := by decide, hc1 := Block23552.hc1270167, hpExp := Block23552.hpExp270167, ht := by decide },
  { original := ⟨23671, by norm_num⟩, p := 270191, hp := Block23552.hp270191, r := 198164, t := 99932, hrt := by decide, hc1 := Block23552.hc1270191, hpExp := Block23552.hpExp270191, ht := by decide },
  { original := ⟨23672, by norm_num⟩, p := 270191, hp := Block23552.hp270191, r := 208608, t := 214120, hrt := by decide, hc1 := Block23552.hc1270191, hpExp := Block23552.hpExp270191, ht := by decide },
  { original := ⟨23673, by norm_num⟩, p := 270191, hp := Block23552.hp270191, r := 260986, t := 226330, hrt := by decide, hc1 := Block23552.hc1270191, hpExp := Block23552.hpExp270191, ht := by decide },
  { original := ⟨23674, by norm_num⟩, p := 270209, hp := Block23552.hp270209, r := 62408, t := 206922, hrt := by decide, hc1 := Block23552.hc1270209, hpExp := Block23552.hpExp270209, ht := by decide },
  { original := ⟨23675, by norm_num⟩, p := 270217, hp := Block23552.hp270217, r := 242184, t := 202701, hrt := by decide, hc1 := Block23552.hc1270217, hpExp := Block23552.hpExp270217, ht := by decide },
  { original := ⟨23676, by norm_num⟩, p := 270229, hp := Block23552.hp270229, r := 28374, t := 166101, hrt := by decide, hc1 := Block23552.hc1270229, hpExp := Block23552.hpExp270229, ht := by decide },
  { original := ⟨23677, by norm_num⟩, p := 270229, hp := Block23552.hp270229, r := 73049, t := 156078, hrt := by decide, hc1 := Block23552.hc1270229, hpExp := Block23552.hpExp270229, ht := by decide },
  { original := ⟨23678, by norm_num⟩, p := 270229, hp := Block23552.hp270229, r := 93398, t := 218279, hrt := by decide, hc1 := Block23552.hc1270229, hpExp := Block23552.hpExp270229, ht := by decide },
  { original := ⟨23679, by norm_num⟩, p := 270241, hp := Block23552.hp270241, r := 113082, t := 119983, hrt := by decide, hc1 := Block23552.hc1270241, hpExp := Block23552.hpExp270241, ht := by decide },
  { original := ⟨23680, by norm_num⟩, p := 270269, hp := Block23552.hp270269, r := 253832, t := 9733, hrt := by decide, hc1 := Block23552.hc1270269, hpExp := Block23552.hpExp270269, ht := by decide },
  { original := ⟨23681, by norm_num⟩, p := 270271, hp := Block23552.hp270271, r := 13481, t := 246061, hrt := by decide, hc1 := Block23552.hc1270271, hpExp := Block23552.hpExp270271, ht := by decide },
  { original := ⟨23682, by norm_num⟩, p := 270271, hp := Block23552.hp270271, r := 96040, t := 73159, hrt := by decide, hc1 := Block23552.hc1270271, hpExp := Block23552.hpExp270271, ht := by decide },
  { original := ⟨23683, by norm_num⟩, p := 270271, hp := Block23552.hp270271, r := 253033, t := 221322, hrt := by decide, hc1 := Block23552.hc1270271, hpExp := Block23552.hpExp270271, ht := by decide },
  { original := ⟨23684, by norm_num⟩, p := 270299, hp := Block23552.hp270299, r := 192065, t := 192968, hrt := by decide, hc1 := Block23552.hc1270299, hpExp := Block23552.hpExp270299, ht := by decide },
  { original := ⟨23685, by norm_num⟩, p := 270307, hp := Block23552.hp270307, r := 241437, t := 219107, hrt := by decide, hc1 := Block23552.hc1270307, hpExp := Block23552.hpExp270307, ht := by decide },
  { original := ⟨23686, by norm_num⟩, p := 270311, hp := Block23552.hp270311, r := 84968, t := 11378, hrt := by decide, hc1 := Block23552.hc1270311, hpExp := Block23552.hpExp270311, ht := by decide },
  { original := ⟨23687, by norm_num⟩, p := 270311, hp := Block23552.hp270311, r := 129480, t := 50852, hrt := by decide, hc1 := Block23552.hc1270311, hpExp := Block23552.hpExp270311, ht := by decide },
  { original := ⟨23688, by norm_num⟩, p := 270311, hp := Block23552.hp270311, r := 178927, t := 208081, hrt := by decide, hc1 := Block23552.hc1270311, hpExp := Block23552.hpExp270311, ht := by decide },
  { original := ⟨23689, by norm_num⟩, p := 270371, hp := Block23552.hp270371, r := 135094, t := 70613, hrt := by decide, hc1 := Block23552.hc1270371, hpExp := Block23552.hpExp270371, ht := by decide },
  { original := ⟨23690, by norm_num⟩, p := 270379, hp := Block23552.hp270379, r := 42076, t := 184258, hrt := by decide, hc1 := Block23552.hc1270379, hpExp := Block23552.hpExp270379, ht := by decide },
  { original := ⟨23691, by norm_num⟩, p := 270421, hp := Block23552.hp270421, r := 202301, t := 172632, hrt := by decide, hc1 := Block23552.hc1270421, hpExp := Block23552.hpExp270421, ht := by decide },
  { original := ⟨23692, by norm_num⟩, p := 270437, hp := Block23552.hp270437, r := 14702, t := 159250, hrt := by decide, hc1 := Block23552.hc1270437, hpExp := Block23552.hpExp270437, ht := by decide },
  { original := ⟨23693, by norm_num⟩, p := 270443, hp := Block23552.hp270443, r := 125287, t := 93559, hrt := by decide, hc1 := Block23552.hc1270443, hpExp := Block23552.hpExp270443, ht := by decide },
  { original := ⟨23694, by norm_num⟩, p := 270451, hp := Block23552.hp270451, r := 130720, t := 163652, hrt := by decide, hc1 := Block23552.hc1270451, hpExp := Block23552.hpExp270451, ht := by decide },
  { original := ⟨23695, by norm_num⟩, p := 270451, hp := Block23552.hp270451, r := 225425, t := 45429, hrt := by decide, hc1 := Block23552.hc1270451, hpExp := Block23552.hpExp270451, ht := by decide },
  { original := ⟨23696, by norm_num⟩, p := 270451, hp := Block23552.hp270451, r := 255562, t := 61370, hrt := by decide, hc1 := Block23552.hc1270451, hpExp := Block23552.hpExp270451, ht := by decide },
  { original := ⟨23697, by norm_num⟩, p := 270509, hp := Block23552.hp270509, r := 7618, t := 245236, hrt := by decide, hc1 := Block23552.hc1270509, hpExp := Block23552.hpExp270509, ht := by decide },
  { original := ⟨23698, by norm_num⟩, p := 270527, hp := Block23552.hp270527, r := 190584, t := 206369, hrt := by decide, hc1 := Block23552.hc1270527, hpExp := Block23552.hpExp270527, ht := by decide },
  { original := ⟨23699, by norm_num⟩, p := 270539, hp := Block23552.hp270539, r := 13621, t := 143332, hrt := by decide, hc1 := Block23552.hc1270539, hpExp := Block23552.hpExp270539, ht := by decide },
  { original := ⟨23700, by norm_num⟩, p := 270553, hp := Block23552.hp270553, r := 210085, t := 200997, hrt := by decide, hc1 := Block23552.hc1270553, hpExp := Block23552.hpExp270553, ht := by decide },
  { original := ⟨23701, by norm_num⟩, p := 270563, hp := Block23552.hp270563, r := 12266, t := 245756, hrt := by decide, hc1 := Block23552.hc1270563, hpExp := Block23552.hpExp270563, ht := by decide },
  { original := ⟨23702, by norm_num⟩, p := 270563, hp := Block23552.hp270563, r := 58961, t := 248153, hrt := by decide, hc1 := Block23552.hc1270563, hpExp := Block23552.hpExp270563, ht := by decide },
  { original := ⟨23703, by norm_num⟩, p := 270563, hp := Block23552.hp270563, r := 97739, t := 47217, hrt := by decide, hc1 := Block23552.hc1270563, hpExp := Block23552.hpExp270563, ht := by decide },
  { original := ⟨23704, by norm_num⟩, p := 270577, hp := Block23552.hp270577, r := 42589, t := 106192, hrt := by decide, hc1 := Block23552.hc1270577, hpExp := Block23552.hpExp270577, ht := by decide },
  { original := ⟨23705, by norm_num⟩, p := 270583, hp := Block23552.hp270583, r := 61470, t := 126449, hrt := by decide, hc1 := Block23552.hc1270583, hpExp := Block23552.hpExp270583, ht := by decide },
  { original := ⟨23706, by norm_num⟩, p := 270583, hp := Block23552.hp270583, r := 69811, t := 268763, hrt := by decide, hc1 := Block23552.hc1270583, hpExp := Block23552.hpExp270583, ht := by decide },
  { original := ⟨23707, by norm_num⟩, p := 270583, hp := Block23552.hp270583, r := 123168, t := 145954, hrt := by decide, hc1 := Block23552.hc1270583, hpExp := Block23552.hpExp270583, ht := by decide },
  { original := ⟨23708, by norm_num⟩, p := 270587, hp := Block23552.hp270587, r := 28397, t := 154892, hrt := by decide, hc1 := Block23552.hc1270587, hpExp := Block23552.hpExp270587, ht := by decide },
  { original := ⟨23709, by norm_num⟩, p := 270587, hp := Block23552.hp270587, r := 125472, t := 267050, hrt := by decide, hc1 := Block23552.hc1270587, hpExp := Block23552.hpExp270587, ht := by decide },
  { original := ⟨23710, by norm_num⟩, p := 270587, hp := Block23552.hp270587, r := 204047, t := 119232, hrt := by decide, hc1 := Block23552.hc1270587, hpExp := Block23552.hpExp270587, ht := by decide },
  { original := ⟨23711, by norm_num⟩, p := 270601, hp := Block23552.hp270601, r := 230105, t := 117537, hrt := by decide, hc1 := Block23552.hc1270601, hpExp := Block23552.hpExp270601, ht := by decide },
  { original := ⟨23712, by norm_num⟩, p := 270619, hp := Block23552.hp270619, r := 229568, t := 201524, hrt := by decide, hc1 := Block23552.hc1270619, hpExp := Block23552.hpExp270619, ht := by decide },
  { original := ⟨23713, by norm_num⟩, p := 270631, hp := Block23552.hp270631, r := 125819, t := 227517, hrt := by decide, hc1 := Block23552.hc1270631, hpExp := Block23552.hpExp270631, ht := by decide },
  { original := ⟨23714, by norm_num⟩, p := 270653, hp := Block23552.hp270653, r := 199768, t := 252445, hrt := by decide, hc1 := Block23552.hc1270653, hpExp := Block23552.hpExp270653, ht := by decide },
  { original := ⟨23715, by norm_num⟩, p := 270659, hp := Block23552.hp270659, r := 3383, t := 262107, hrt := by decide, hc1 := Block23552.hc1270659, hpExp := Block23552.hpExp270659, ht := by decide },
  { original := ⟨23716, by norm_num⟩, p := 270659, hp := Block23552.hp270659, r := 212162, t := 184873, hrt := by decide, hc1 := Block23552.hc1270659, hpExp := Block23552.hpExp270659, ht := by decide },
  { original := ⟨23717, by norm_num⟩, p := 270659, hp := Block23552.hp270659, r := 232590, t := 94338, hrt := by decide, hc1 := Block23552.hc1270659, hpExp := Block23552.hpExp270659, ht := by decide },
  { original := ⟨23718, by norm_num⟩, p := 270667, hp := Block23552.hp270667, r := 50116, t := 132322, hrt := by decide, hc1 := Block23552.hc1270667, hpExp := Block23552.hpExp270667, ht := by decide },
  { original := ⟨23719, by norm_num⟩, p := 270667, hp := Block23552.hp270667, r := 83562, t := 67787, hrt := by decide, hc1 := Block23552.hc1270667, hpExp := Block23552.hpExp270667, ht := by decide },
  { original := ⟨23720, by norm_num⟩, p := 270667, hp := Block23552.hp270667, r := 192884, t := 70558, hrt := by decide, hc1 := Block23552.hc1270667, hpExp := Block23552.hpExp270667, ht := by decide },
  { original := ⟨23721, by norm_num⟩, p := 270679, hp := Block23552.hp270679, r := 29481, t := 263902, hrt := by decide, hc1 := Block23552.hc1270679, hpExp := Block23552.hpExp270679, ht := by decide },
  { original := ⟨23722, by norm_num⟩, p := 270679, hp := Block23552.hp270679, r := 118929, t := 47565, hrt := by decide, hc1 := Block23552.hc1270679, hpExp := Block23552.hpExp270679, ht := by decide },
  { original := ⟨23723, by norm_num⟩, p := 270679, hp := Block23552.hp270679, r := 257626, t := 229891, hrt := by decide, hc1 := Block23552.hc1270679, hpExp := Block23552.hpExp270679, ht := by decide },
  { original := ⟨23724, by norm_num⟩, p := 270689, hp := Block23552.hp270689, r := 86305, t := 208219, hrt := by decide, hc1 := Block23552.hc1270689, hpExp := Block23552.hpExp270689, ht := by decide },
  { original := ⟨23725, by norm_num⟩, p := 270689, hp := Block23552.hp270689, r := 106115, t := 65136, hrt := by decide, hc1 := Block23552.hc1270689, hpExp := Block23552.hpExp270689, ht := by decide },
  { original := ⟨23726, by norm_num⟩, p := 270689, hp := Block23552.hp270689, r := 110120, t := 268023, hrt := by decide, hc1 := Block23552.hc1270689, hpExp := Block23552.hpExp270689, ht := by decide },
  { original := ⟨23727, by norm_num⟩, p := 270709, hp := Block23552.hp270709, r := 9715, t := 178310, hrt := by decide, hc1 := Block23552.hc1270709, hpExp := Block23552.hpExp270709, ht := by decide },
  { original := ⟨23728, by norm_num⟩, p := 270719, hp := Block23552.hp270719, r := 86151, t := 127161, hrt := by decide, hc1 := Block23552.hc1270719, hpExp := Block23552.hpExp270719, ht := by decide },
  { original := ⟨23729, by norm_num⟩, p := 270719, hp := Block23552.hp270719, r := 163674, t := 218055, hrt := by decide, hc1 := Block23552.hc1270719, hpExp := Block23552.hpExp270719, ht := by decide },
  { original := ⟨23730, by norm_num⟩, p := 270719, hp := Block23552.hp270719, r := 223352, t := 196222, hrt := by decide, hc1 := Block23552.hc1270719, hpExp := Block23552.hpExp270719, ht := by decide },
  { original := ⟨23731, by norm_num⟩, p := 270737, hp := Block23552.hp270737, r := 37245, t := 96396, hrt := by decide, hc1 := Block23552.hc1270737, hpExp := Block23552.hpExp270737, ht := by decide },
  { original := ⟨23732, by norm_num⟩, p := 270737, hp := Block23552.hp270737, r := 264437, t := 43815, hrt := by decide, hc1 := Block23552.hc1270737, hpExp := Block23552.hpExp270737, ht := by decide },
  { original := ⟨23733, by norm_num⟩, p := 270737, hp := Block23552.hp270737, r := 269918, t := 130526, hrt := by decide, hc1 := Block23552.hc1270737, hpExp := Block23552.hpExp270737, ht := by decide },
  { original := ⟨23734, by norm_num⟩, p := 270749, hp := Block23552.hp270749, r := 225430, t := 41906, hrt := by decide, hc1 := Block23552.hc1270749, hpExp := Block23552.hpExp270749, ht := by decide },
  { original := ⟨23735, by norm_num⟩, p := 270761, hp := Block23552.hp270761, r := 256240, t := 26422, hrt := by decide, hc1 := Block23552.hc1270761, hpExp := Block23552.hpExp270761, ht := by decide },
  { original := ⟨23736, by norm_num⟩, p := 270763, hp := Block23552.hp270763, r := 151381, t := 220186, hrt := by decide, hc1 := Block23552.hc1270763, hpExp := Block23552.hpExp270763, ht := by decide },
  { original := ⟨23737, by norm_num⟩, p := 270791, hp := Block23552.hp270791, r := 16888, t := 203667, hrt := by decide, hc1 := Block23552.hc1270791, hpExp := Block23552.hpExp270791, ht := by decide },
  { original := ⟨23738, by norm_num⟩, p := 270799, hp := Block23552.hp270799, r := 238068, t := 81786, hrt := by decide, hc1 := Block23552.hc1270799, hpExp := Block23552.hpExp270799, ht := by decide },
  { original := ⟨23739, by norm_num⟩, p := 270833, hp := Block23552.hp270833, r := 107923, t := 36913, hrt := by decide, hc1 := Block23552.hc1270833, hpExp := Block23552.hpExp270833, ht := by decide },
  { original := ⟨23740, by norm_num⟩, p := 270833, hp := Block23552.hp270833, r := 135146, t := 157443, hrt := by decide, hc1 := Block23552.hc1270833, hpExp := Block23552.hpExp270833, ht := by decide },
  { original := ⟨23741, by norm_num⟩, p := 270833, hp := Block23552.hp270833, r := 188395, t := 76477, hrt := by decide, hc1 := Block23552.hc1270833, hpExp := Block23552.hpExp270833, ht := by decide },
  { original := ⟨23742, by norm_num⟩, p := 270841, hp := Block23552.hp270841, r := 41529, t := 181306, hrt := by decide, hc1 := Block23552.hc1270841, hpExp := Block23552.hpExp270841, ht := by decide },
  { original := ⟨23743, by norm_num⟩, p := 270841, hp := Block23552.hp270841, r := 47432, t := 203837, hrt := by decide, hc1 := Block23552.hc1270841, hpExp := Block23552.hpExp270841, ht := by decide },
  { original := ⟨23744, by norm_num⟩, p := 270841, hp := Block23552.hp270841, r := 229549, t := 156539, hrt := by decide, hc1 := Block23552.hc1270841, hpExp := Block23552.hpExp270841, ht := by decide },
  { original := ⟨23745, by norm_num⟩, p := 270899, hp := Block23552.hp270899, r := 687, t := 268924, hrt := by decide, hc1 := Block23552.hc1270899, hpExp := Block23552.hpExp270899, ht := by decide },
  { original := ⟨23746, by norm_num⟩, p := 270899, hp := Block23552.hp270899, r := 63308, t := 152021, hrt := by decide, hc1 := Block23552.hc1270899, hpExp := Block23552.hpExp270899, ht := by decide },
  { original := ⟨23747, by norm_num⟩, p := 270899, hp := Block23552.hp270899, r := 95752, t := 120853, hrt := by decide, hc1 := Block23552.hc1270899, hpExp := Block23552.hpExp270899, ht := by decide },
  { original := ⟨23748, by norm_num⟩, p := 270913, hp := Block23552.hp270913, r := 43294, t := 86135, hrt := by decide, hc1 := Block23552.hc1270913, hpExp := Block23552.hpExp270913, ht := by decide },
  { original := ⟨23749, by norm_num⟩, p := 270931, hp := Block23552.hp270931, r := 101917, t := 54957, hrt := by decide, hc1 := Block23552.hc1270931, hpExp := Block23552.hpExp270931, ht := by decide },
  { original := ⟨23750, by norm_num⟩, p := 270937, hp := Block23552.hp270937, r := 177261, t := 13221, hrt := by decide, hc1 := Block23552.hc1270937, hpExp := Block23552.hpExp270937, ht := by decide },
  { original := ⟨23751, by norm_num⟩, p := 270953, hp := Block23552.hp270953, r := 57059, t := 119090, hrt := by decide, hc1 := Block23552.hc1270953, hpExp := Block23552.hpExp270953, ht := by decide },
  { original := ⟨23752, by norm_num⟩, p := 270953, hp := Block23552.hp270953, r := 107005, t := 69627, hrt := by decide, hc1 := Block23552.hc1270953, hpExp := Block23552.hpExp270953, ht := by decide },
  { original := ⟨23753, by norm_num⟩, p := 270953, hp := Block23552.hp270953, r := 224329, t := 82236, hrt := by decide, hc1 := Block23552.hc1270953, hpExp := Block23552.hpExp270953, ht := by decide },
  { original := ⟨23754, by norm_num⟩, p := 270973, hp := Block23552.hp270973, r := 177995, t := 12340, hrt := by decide, hc1 := Block23552.hc1270973, hpExp := Block23552.hpExp270973, ht := by decide },
  { original := ⟨23755, by norm_num⟩, p := 271013, hp := Block23552.hp271013, r := 215903, t := 227228, hrt := by decide, hc1 := Block23552.hc1271013, hpExp := Block23552.hpExp271013, ht := by decide },
  { original := ⟨23756, by norm_num⟩, p := 271021, hp := Block23552.hp271021, r := 20401, t := 113943, hrt := by decide, hc1 := Block23552.hc1271021, hpExp := Block23552.hpExp271021, ht := by decide },
  { original := ⟨23757, by norm_num⟩, p := 271021, hp := Block23552.hp271021, r := 133705, t := 82507, hrt := by decide, hc1 := Block23552.hc1271021, hpExp := Block23552.hpExp271021, ht := by decide },
  { original := ⟨23758, by norm_num⟩, p := 271021, hp := Block23552.hp271021, r := 244039, t := 74571, hrt := by decide, hc1 := Block23552.hc1271021, hpExp := Block23552.hpExp271021, ht := by decide },
  { original := ⟨23759, by norm_num⟩, p := 271027, hp := Block23552.hp271027, r := 198454, t := 182544, hrt := by decide, hc1 := Block23552.hc1271027, hpExp := Block23552.hpExp271027, ht := by decide },
  { original := ⟨23760, by norm_num⟩, p := 271043, hp := Block23552.hp271043, r := 130793, t := 263242, hrt := by decide, hc1 := Block23552.hc1271043, hpExp := Block23552.hpExp271043, ht := by decide },
  { original := ⟨23761, by norm_num⟩, p := 271057, hp := Block23552.hp271057, r := 65292, t := 153874, hrt := by decide, hc1 := Block23552.hc1271057, hpExp := Block23552.hpExp271057, ht := by decide },
  { original := ⟨23762, by norm_num⟩, p := 271057, hp := Block23552.hp271057, r := 101684, t := 188629, hrt := by decide, hc1 := Block23552.hc1271057, hpExp := Block23552.hpExp271057, ht := by decide },
  { original := ⟨23763, by norm_num⟩, p := 271057, hp := Block23552.hp271057, r := 127284, t := 199611, hrt := by decide, hc1 := Block23552.hc1271057, hpExp := Block23552.hpExp271057, ht := by decide },
  { original := ⟨23764, by norm_num⟩, p := 271067, hp := Block23552.hp271067, r := 138163, t := 81684, hrt := by decide, hc1 := Block23552.hc1271067, hpExp := Block23552.hpExp271067, ht := by decide },
  { original := ⟨23765, by norm_num⟩, p := 271079, hp := Block23552.hp271079, r := 91329, t := 141523, hrt := by decide, hc1 := Block23552.hc1271079, hpExp := Block23552.hpExp271079, ht := by decide },
  { original := ⟨23766, by norm_num⟩, p := 271079, hp := Block23552.hp271079, r := 132290, t := 227625, hrt := by decide, hc1 := Block23552.hc1271079, hpExp := Block23552.hpExp271079, ht := by decide },
  { original := ⟨23767, by norm_num⟩, p := 271079, hp := Block23552.hp271079, r := 254800, t := 173010, hrt := by decide, hc1 := Block23552.hc1271079, hpExp := Block23552.hpExp271079, ht := by decide },
  { original := ⟨23768, by norm_num⟩, p := 271097, hp := Block23552.hp271097, r := 212938, t := 168643, hrt := by decide, hc1 := Block23552.hc1271097, hpExp := Block23552.hpExp271097, ht := by decide },
  { original := ⟨23769, by norm_num⟩, p := 271127, hp := Block23552.hp271127, r := 58357, t := 247839, hrt := by decide, hc1 := Block23552.hc1271127, hpExp := Block23552.hpExp271127, ht := by decide },
  { original := ⟨23770, by norm_num⟩, p := 271163, hp := Block23552.hp271163, r := 87835, t := 95069, hrt := by decide, hc1 := Block23552.hc1271163, hpExp := Block23552.hpExp271163, ht := by decide },
  { original := ⟨23771, by norm_num⟩, p := 271169, hp := Block23552.hp271169, r := 14098, t := 115397, hrt := by decide, hc1 := Block23552.hc1271169, hpExp := Block23552.hpExp271169, ht := by decide },
  { original := ⟨23772, by norm_num⟩, p := 271177, hp := Block23552.hp271177, r := 147227, t := 150784, hrt := by decide, hc1 := Block23552.hc1271177, hpExp := Block23552.hpExp271177, ht := by decide },
  { original := ⟨23773, by norm_num⟩, p := 271181, hp := Block23552.hp271181, r := 45226, t := 44966, hrt := by decide, hc1 := Block23552.hc1271181, hpExp := Block23552.hpExp271181, ht := by decide },
  { original := ⟨23774, by norm_num⟩, p := 271211, hp := Block23552.hp271211, r := 186472, t := 61546, hrt := by decide, hc1 := Block23552.hc1271211, hpExp := Block23552.hpExp271211, ht := by decide },
  { original := ⟨23775, by norm_num⟩, p := 271217, hp := Block23552.hp271217, r := 83343, t := 191390, hrt := by decide, hc1 := Block23552.hc1271217, hpExp := Block23552.hpExp271217, ht := by decide },
  { original := ⟨23776, by norm_num⟩, p := 271241, hp := Block23552.hp271241, r := 135787, t := 34096, hrt := by decide, hc1 := Block23552.hc1271241, hpExp := Block23552.hpExp271241, ht := by decide },
  { original := ⟨23777, by norm_num⟩, p := 271253, hp := Block23552.hp271253, r := 107883, t := 9887, hrt := by decide, hc1 := Block23552.hc1271253, hpExp := Block23552.hpExp271253, ht := by decide },
  { original := ⟨23778, by norm_num⟩, p := 271273, hp := Block23552.hp271273, r := 137582, t := 150947, hrt := by decide, hc1 := Block23552.hc1271273, hpExp := Block23552.hpExp271273, ht := by decide },
  { original := ⟨23779, by norm_num⟩, p := 271277, hp := Block23552.hp271277, r := 50030, t := 31744, hrt := by decide, hc1 := Block23552.hc1271277, hpExp := Block23552.hpExp271277, ht := by decide },
  { original := ⟨23780, by norm_num⟩, p := 271277, hp := Block23552.hp271277, r := 50884, t := 224267, hrt := by decide, hc1 := Block23552.hc1271277, hpExp := Block23552.hpExp271277, ht := by decide },
  { original := ⟨23781, by norm_num⟩, p := 271277, hp := Block23552.hp271277, r := 261825, t := 15266, hrt := by decide, hc1 := Block23552.hc1271277, hpExp := Block23552.hpExp271277, ht := by decide },
  { original := ⟨23782, by norm_num⟩, p := 271279, hp := Block23552.hp271279, r := 201039, t := 168841, hrt := by decide, hc1 := Block23552.hc1271279, hpExp := Block23552.hpExp271279, ht := by decide },
  { original := ⟨23783, by norm_num⟩, p := 271333, hp := Block23552.hp271333, r := 100994, t := 268829, hrt := by decide, hc1 := Block23552.hc1271333, hpExp := Block23552.hpExp271333, ht := by decide },
  { original := ⟨23784, by norm_num⟩, p := 271357, hp := Block23552.hp271357, r := 75477, t := 35661, hrt := by decide, hc1 := Block23552.hc1271357, hpExp := Block23552.hpExp271357, ht := by decide },
  { original := ⟨23785, by norm_num⟩, p := 271357, hp := Block23552.hp271357, r := 148806, t := 260138, hrt := by decide, hc1 := Block23552.hc1271357, hpExp := Block23552.hpExp271357, ht := by decide },
  { original := ⟨23786, by norm_num⟩, p := 271357, hp := Block23552.hp271357, r := 231708, t := 246915, hrt := by decide, hc1 := Block23552.hc1271357, hpExp := Block23552.hpExp271357, ht := by decide },
  { original := ⟨23787, by norm_num⟩, p := 271363, hp := Block23552.hp271363, r := 226160, t := 152563, hrt := by decide, hc1 := Block23552.hc1271363, hpExp := Block23552.hpExp271363, ht := by decide },
  { original := ⟨23788, by norm_num⟩, p := 271367, hp := Block23552.hp271367, r := 100818, t := 65516, hrt := by decide, hc1 := Block23552.hc1271367, hpExp := Block23552.hpExp271367, ht := by decide },
  { original := ⟨23789, by norm_num⟩, p := 271393, hp := Block23552.hp271393, r := 81898, t := 170898, hrt := by decide, hc1 := Block23552.hc1271393, hpExp := Block23552.hpExp271393, ht := by decide },
  { original := ⟨23790, by norm_num⟩, p := 271429, hp := Block23552.hp271429, r := 73651, t := 104008, hrt := by decide, hc1 := Block23552.hc1271429, hpExp := Block23552.hpExp271429, ht := by decide },
  { original := ⟨23791, by norm_num⟩, p := 271451, hp := Block23552.hp271451, r := 68032, t := 138287, hrt := by decide, hc1 := Block23552.hc1271451, hpExp := Block23552.hpExp271451, ht := by decide },
  { original := ⟨23792, by norm_num⟩, p := 271471, hp := Block23552.hp271471, r := 192845, t := 70982, hrt := by decide, hc1 := Block23552.hc1271471, hpExp := Block23552.hpExp271471, ht := by decide },
  { original := ⟨23793, by norm_num⟩, p := 271483, hp := Block23552.hp271483, r := 58642, t := 126566, hrt := by decide, hc1 := Block23552.hc1271483, hpExp := Block23552.hpExp271483, ht := by decide },
  { original := ⟨23794, by norm_num⟩, p := 271489, hp := Block23552.hp271489, r := 20732, t := 120733, hrt := by decide, hc1 := Block23552.hc1271489, hpExp := Block23552.hpExp271489, ht := by decide },
  { original := ⟨23795, by norm_num⟩, p := 271489, hp := Block23552.hp271489, r := 81050, t := 236738, hrt := by decide, hc1 := Block23552.hc1271489, hpExp := Block23552.hpExp271489, ht := by decide },
  { original := ⟨23796, by norm_num⟩, p := 271489, hp := Block23552.hp271489, r := 261184, t := 185507, hrt := by decide, hc1 := Block23552.hc1271489, hpExp := Block23552.hpExp271489, ht := by decide },
  { original := ⟨23797, by norm_num⟩, p := 271517, hp := Block23552.hp271517, r := 166196, t := 7026, hrt := by decide, hc1 := Block23552.hc1271517, hpExp := Block23552.hpExp271517, ht := by decide },
  { original := ⟨23798, by norm_num⟩, p := 271517, hp := Block23552.hp271517, r := 172939, t := 195894, hrt := by decide, hc1 := Block23552.hc1271517, hpExp := Block23552.hpExp271517, ht := by decide },
  { original := ⟨23799, by norm_num⟩, p := 271517, hp := Block23552.hp271517, r := 241998, t := 68597, hrt := by decide, hc1 := Block23552.hc1271517, hpExp := Block23552.hpExp271517, ht := by decide },
  { original := ⟨23800, by norm_num⟩, p := 271549, hp := Block23552.hp271549, r := 169444, t := 151679, hrt := by decide, hc1 := Block23552.hc1271549, hpExp := Block23552.hpExp271549, ht := by decide },
  { original := ⟨23801, by norm_num⟩, p := 271553, hp := Block23552.hp271553, r := 189615, t := 212307, hrt := by decide, hc1 := Block23552.hc1271553, hpExp := Block23552.hpExp271553, ht := by decide },
  { original := ⟨23802, by norm_num⟩, p := 271597, hp := Block23552.hp271597, r := 51797, t := 146163, hrt := by decide, hc1 := Block23552.hc1271597, hpExp := Block23552.hpExp271597, ht := by decide },
  { original := ⟨23803, by norm_num⟩, p := 271619, hp := Block23552.hp271619, r := 157510, t := 3975, hrt := by decide, hc1 := Block23552.hc1271619, hpExp := Block23552.hpExp271619, ht := by decide },
  { original := ⟨23804, by norm_num⟩, p := 271693, hp := Block23552.hp271693, r := 44069, t := 10821, hrt := by decide, hc1 := Block23552.hc1271693, hpExp := Block23552.hpExp271693, ht := by decide },
  { original := ⟨23805, by norm_num⟩, p := 271693, hp := Block23552.hp271693, r := 228638, t := 135956, hrt := by decide, hc1 := Block23552.hc1271693, hpExp := Block23552.hpExp271693, ht := by decide },
  { original := ⟨23806, by norm_num⟩, p := 271693, hp := Block23552.hp271693, r := 261239, t := 124916, hrt := by decide, hc1 := Block23552.hc1271693, hpExp := Block23552.hpExp271693, ht := by decide },
  { original := ⟨23807, by norm_num⟩, p := 271703, hp := Block23552.hp271703, r := 167343, t := 212719, hrt := by decide, hc1 := Block23552.hc1271703, hpExp := Block23552.hpExp271703, ht := by decide },
  { original := ⟨23808, by norm_num⟩, p := 271723, hp := Block23552.hp271723, r := 35798, t := 211745, hrt := by decide, hc1 := Block23552.hc1271723, hpExp := Block23552.hpExp271723, ht := by decide },
  { original := ⟨23809, by norm_num⟩, p := 271753, hp := Block23552.hp271753, r := 168381, t := 55460, hrt := by decide, hc1 := Block23552.hc1271753, hpExp := Block23552.hpExp271753, ht := by decide },
  { original := ⟨23810, by norm_num⟩, p := 271769, hp := Block23552.hp271769, r := 152658, t := 198788, hrt := by decide, hc1 := Block23552.hc1271769, hpExp := Block23552.hpExp271769, ht := by decide },
  { original := ⟨23811, by norm_num⟩, p := 271807, hp := Block23552.hp271807, r := 181428, t := 206362, hrt := by decide, hc1 := Block23552.hc1271807, hpExp := Block23552.hpExp271807, ht := by decide },
  { original := ⟨23812, by norm_num⟩, p := 271811, hp := Block23552.hp271811, r := 28650, t := 69682, hrt := by decide, hc1 := Block23552.hc1271811, hpExp := Block23552.hpExp271811, ht := by decide },
  { original := ⟨23813, by norm_num⟩, p := 271829, hp := Block23552.hp271829, r := 88312, t := 86125, hrt := by decide, hc1 := Block23552.hc1271829, hpExp := Block23552.hpExp271829, ht := by decide },
  { original := ⟨23814, by norm_num⟩, p := 271841, hp := Block23552.hp271841, r := 42970, t := 80601, hrt := by decide, hc1 := Block23552.hc1271841, hpExp := Block23552.hpExp271841, ht := by decide },
  { original := ⟨23815, by norm_num⟩, p := 271849, hp := Block23552.hp271849, r := 256525, t := 78368, hrt := by decide, hc1 := Block23552.hc1271849, hpExp := Block23552.hpExp271849, ht := by decide },
  { original := ⟨23816, by norm_num⟩, p := 271853, hp := Block23552.hp271853, r := 220759, t := 75277, hrt := by decide, hc1 := Block23552.hc1271853, hpExp := Block23552.hpExp271853, ht := by decide },
  { original := ⟨23817, by norm_num⟩, p := 271861, hp := Block23552.hp271861, r := 239166, t := 116410, hrt := by decide, hc1 := Block23552.hc1271861, hpExp := Block23552.hpExp271861, ht := by decide },
  { original := ⟨23818, by norm_num⟩, p := 271867, hp := Block23552.hp271867, r := 1982, t := 176792, hrt := by decide, hc1 := Block23552.hc1271867, hpExp := Block23552.hpExp271867, ht := by decide },
  { original := ⟨23819, by norm_num⟩, p := 271867, hp := Block23552.hp271867, r := 73894, t := 233775, hrt := by decide, hc1 := Block23552.hc1271867, hpExp := Block23552.hpExp271867, ht := by decide },
  { original := ⟨23820, by norm_num⟩, p := 271867, hp := Block23552.hp271867, r := 96981, t := 133167, hrt := by decide, hc1 := Block23552.hc1271867, hpExp := Block23552.hpExp271867, ht := by decide },
  { original := ⟨23821, by norm_num⟩, p := 271879, hp := Block23552.hp271879, r := 115403, t := 43381, hrt := by decide, hc1 := Block23552.hc1271879, hpExp := Block23552.hpExp271879, ht := by decide },
  { original := ⟨23822, by norm_num⟩, p := 271903, hp := Block23552.hp271903, r := 65420, t := 30447, hrt := by decide, hc1 := Block23552.hc1271903, hpExp := Block23552.hpExp271903, ht := by decide },
  { original := ⟨23823, by norm_num⟩, p := 271927, hp := Block23552.hp271927, r := 161180, t := 201240, hrt := by decide, hc1 := Block23552.hc1271927, hpExp := Block23552.hpExp271927, ht := by decide },
  { original := ⟨23824, by norm_num⟩, p := 271969, hp := Block23552.hp271969, r := 53219, t := 134823, hrt := by decide, hc1 := Block23552.hc1271969, hpExp := Block23552.hpExp271969, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime23552 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert23552 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert23552_original : CertSeq 23552 cert23552 := by intro i; fin_cases i <;> rfl

theorem cert23552_rawRoot (i : Fin 256) : rawEval (cert23552 i).p (cert23552 i).r = 0 := by
  exact cert_rawRoot (cert23552 i)

@[simp] theorem prime23552_absNorm (i : Fin 256) :
    (prime23552 i).asIdeal.absNorm = (cert23552 i).p := by
  simp [prime23552]

@[simp] theorem prime23552_inertiaDeg (i : Fin 256) :
    (prime23552 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime23552]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert23552_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert23552_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime23552_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime23552_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
