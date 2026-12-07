import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block20992
theorem hp237313 : Nat.Prime 237313 := by norm_num
theorem hc1237313 : (K28Cubic.c1 : ZMod 237313) ≠ 0 := by decide
theorem hpExp237313 : ¬ 237313 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 237313 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp237319 : Nat.Prime 237319 := by norm_num
theorem hc1237319 : (K28Cubic.c1 : ZMod 237319) ≠ 0 := by decide
theorem hpExp237319 : ¬ 237319 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 237319 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp237361 : Nat.Prime 237361 := by norm_num
theorem hc1237361 : (K28Cubic.c1 : ZMod 237361) ≠ 0 := by decide
theorem hpExp237361 : ¬ 237361 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 237361 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp237373 : Nat.Prime 237373 := by norm_num
theorem hc1237373 : (K28Cubic.c1 : ZMod 237373) ≠ 0 := by decide
theorem hpExp237373 : ¬ 237373 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 237373 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp237379 : Nat.Prime 237379 := by norm_num
theorem hc1237379 : (K28Cubic.c1 : ZMod 237379) ≠ 0 := by decide
theorem hpExp237379 : ¬ 237379 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 237379 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp237409 : Nat.Prime 237409 := by norm_num
theorem hc1237409 : (K28Cubic.c1 : ZMod 237409) ≠ 0 := by decide
theorem hpExp237409 : ¬ 237409 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 237409 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp237467 : Nat.Prime 237467 := by norm_num
theorem hc1237467 : (K28Cubic.c1 : ZMod 237467) ≠ 0 := by decide
theorem hpExp237467 : ¬ 237467 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 237467 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp237563 : Nat.Prime 237563 := by norm_num
theorem hc1237563 : (K28Cubic.c1 : ZMod 237563) ≠ 0 := by decide
theorem hpExp237563 : ¬ 237563 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 237563 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp237571 : Nat.Prime 237571 := by norm_num
theorem hc1237571 : (K28Cubic.c1 : ZMod 237571) ≠ 0 := by decide
theorem hpExp237571 : ¬ 237571 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 237571 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp237581 : Nat.Prime 237581 := by norm_num
theorem hc1237581 : (K28Cubic.c1 : ZMod 237581) ≠ 0 := by decide
theorem hpExp237581 : ¬ 237581 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 237581 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp237607 : Nat.Prime 237607 := by norm_num
theorem hc1237607 : (K28Cubic.c1 : ZMod 237607) ≠ 0 := by decide
theorem hpExp237607 : ¬ 237607 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 237607 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp237619 : Nat.Prime 237619 := by norm_num
theorem hc1237619 : (K28Cubic.c1 : ZMod 237619) ≠ 0 := by decide
theorem hpExp237619 : ¬ 237619 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 237619 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp237673 : Nat.Prime 237673 := by norm_num
theorem hc1237673 : (K28Cubic.c1 : ZMod 237673) ≠ 0 := by decide
theorem hpExp237673 : ¬ 237673 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 237673 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp237689 : Nat.Prime 237689 := by norm_num
theorem hc1237689 : (K28Cubic.c1 : ZMod 237689) ≠ 0 := by decide
theorem hpExp237689 : ¬ 237689 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 237689 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp237691 : Nat.Prime 237691 := by norm_num
theorem hc1237691 : (K28Cubic.c1 : ZMod 237691) ≠ 0 := by decide
theorem hpExp237691 : ¬ 237691 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 237691 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp237707 : Nat.Prime 237707 := by norm_num
theorem hc1237707 : (K28Cubic.c1 : ZMod 237707) ≠ 0 := by decide
theorem hpExp237707 : ¬ 237707 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 237707 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp237737 : Nat.Prime 237737 := by norm_num
theorem hc1237737 : (K28Cubic.c1 : ZMod 237737) ≠ 0 := by decide
theorem hpExp237737 : ¬ 237737 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 237737 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp237749 : Nat.Prime 237749 := by norm_num
theorem hc1237749 : (K28Cubic.c1 : ZMod 237749) ≠ 0 := by decide
theorem hpExp237749 : ¬ 237749 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 237749 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp237763 : Nat.Prime 237763 := by norm_num
theorem hc1237763 : (K28Cubic.c1 : ZMod 237763) ≠ 0 := by decide
theorem hpExp237763 : ¬ 237763 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 237763 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp237767 : Nat.Prime 237767 := by norm_num
theorem hc1237767 : (K28Cubic.c1 : ZMod 237767) ≠ 0 := by decide
theorem hpExp237767 : ¬ 237767 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 237767 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp237781 : Nat.Prime 237781 := by norm_num
theorem hc1237781 : (K28Cubic.c1 : ZMod 237781) ≠ 0 := by decide
theorem hpExp237781 : ¬ 237781 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 237781 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp237791 : Nat.Prime 237791 := by norm_num
theorem hc1237791 : (K28Cubic.c1 : ZMod 237791) ≠ 0 := by decide
theorem hpExp237791 : ¬ 237791 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 237791 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp237851 : Nat.Prime 237851 := by norm_num
theorem hc1237851 : (K28Cubic.c1 : ZMod 237851) ≠ 0 := by decide
theorem hpExp237851 : ¬ 237851 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 237851 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp237877 : Nat.Prime 237877 := by norm_num
theorem hc1237877 : (K28Cubic.c1 : ZMod 237877) ≠ 0 := by decide
theorem hpExp237877 : ¬ 237877 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 237877 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp237883 : Nat.Prime 237883 := by norm_num
theorem hc1237883 : (K28Cubic.c1 : ZMod 237883) ≠ 0 := by decide
theorem hpExp237883 : ¬ 237883 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 237883 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp237911 : Nat.Prime 237911 := by norm_num
theorem hc1237911 : (K28Cubic.c1 : ZMod 237911) ≠ 0 := by decide
theorem hpExp237911 : ¬ 237911 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 237911 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp237929 : Nat.Prime 237929 := by norm_num
theorem hc1237929 : (K28Cubic.c1 : ZMod 237929) ≠ 0 := by decide
theorem hpExp237929 : ¬ 237929 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 237929 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp237959 : Nat.Prime 237959 := by norm_num
theorem hc1237959 : (K28Cubic.c1 : ZMod 237959) ≠ 0 := by decide
theorem hpExp237959 : ¬ 237959 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 237959 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp237967 : Nat.Prime 237967 := by norm_num
theorem hc1237967 : (K28Cubic.c1 : ZMod 237967) ≠ 0 := by decide
theorem hpExp237967 : ¬ 237967 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 237967 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp237971 : Nat.Prime 237971 := by norm_num
theorem hc1237971 : (K28Cubic.c1 : ZMod 237971) ≠ 0 := by decide
theorem hpExp237971 : ¬ 237971 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 237971 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp237973 : Nat.Prime 237973 := by norm_num
theorem hc1237973 : (K28Cubic.c1 : ZMod 237973) ≠ 0 := by decide
theorem hpExp237973 : ¬ 237973 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 237973 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp237997 : Nat.Prime 237997 := by norm_num
theorem hc1237997 : (K28Cubic.c1 : ZMod 237997) ≠ 0 := by decide
theorem hpExp237997 : ¬ 237997 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 237997 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp238009 : Nat.Prime 238009 := by norm_num
theorem hc1238009 : (K28Cubic.c1 : ZMod 238009) ≠ 0 := by decide
theorem hpExp238009 : ¬ 238009 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 238009 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp238031 : Nat.Prime 238031 := by norm_num
theorem hc1238031 : (K28Cubic.c1 : ZMod 238031) ≠ 0 := by decide
theorem hpExp238031 : ¬ 238031 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 238031 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp238039 : Nat.Prime 238039 := by norm_num
theorem hc1238039 : (K28Cubic.c1 : ZMod 238039) ≠ 0 := by decide
theorem hpExp238039 : ¬ 238039 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 238039 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp238079 : Nat.Prime 238079 := by norm_num
theorem hc1238079 : (K28Cubic.c1 : ZMod 238079) ≠ 0 := by decide
theorem hpExp238079 : ¬ 238079 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 238079 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp238081 : Nat.Prime 238081 := by norm_num
theorem hc1238081 : (K28Cubic.c1 : ZMod 238081) ≠ 0 := by decide
theorem hpExp238081 : ¬ 238081 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 238081 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp238093 : Nat.Prime 238093 := by norm_num
theorem hc1238093 : (K28Cubic.c1 : ZMod 238093) ≠ 0 := by decide
theorem hpExp238093 : ¬ 238093 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 238093 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp238109 : Nat.Prime 238109 := by norm_num
theorem hc1238109 : (K28Cubic.c1 : ZMod 238109) ≠ 0 := by decide
theorem hpExp238109 : ¬ 238109 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 238109 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp238141 : Nat.Prime 238141 := by norm_num
theorem hc1238141 : (K28Cubic.c1 : ZMod 238141) ≠ 0 := by decide
theorem hpExp238141 : ¬ 238141 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 238141 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp238159 : Nat.Prime 238159 := by norm_num
theorem hc1238159 : (K28Cubic.c1 : ZMod 238159) ≠ 0 := by decide
theorem hpExp238159 : ¬ 238159 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 238159 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp238163 : Nat.Prime 238163 := by norm_num
theorem hc1238163 : (K28Cubic.c1 : ZMod 238163) ≠ 0 := by decide
theorem hpExp238163 : ¬ 238163 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 238163 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp238171 : Nat.Prime 238171 := by norm_num
theorem hc1238171 : (K28Cubic.c1 : ZMod 238171) ≠ 0 := by decide
theorem hpExp238171 : ¬ 238171 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 238171 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp238201 : Nat.Prime 238201 := by norm_num
theorem hc1238201 : (K28Cubic.c1 : ZMod 238201) ≠ 0 := by decide
theorem hpExp238201 : ¬ 238201 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 238201 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp238207 : Nat.Prime 238207 := by norm_num
theorem hc1238207 : (K28Cubic.c1 : ZMod 238207) ≠ 0 := by decide
theorem hpExp238207 : ¬ 238207 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 238207 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp238213 : Nat.Prime 238213 := by norm_num
theorem hc1238213 : (K28Cubic.c1 : ZMod 238213) ≠ 0 := by decide
theorem hpExp238213 : ¬ 238213 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 238213 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp238223 : Nat.Prime 238223 := by norm_num
theorem hc1238223 : (K28Cubic.c1 : ZMod 238223) ≠ 0 := by decide
theorem hpExp238223 : ¬ 238223 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 238223 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp238229 : Nat.Prime 238229 := by norm_num
theorem hc1238229 : (K28Cubic.c1 : ZMod 238229) ≠ 0 := by decide
theorem hpExp238229 : ¬ 238229 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 238229 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp238247 : Nat.Prime 238247 := by norm_num
theorem hc1238247 : (K28Cubic.c1 : ZMod 238247) ≠ 0 := by decide
theorem hpExp238247 : ¬ 238247 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 238247 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp238261 : Nat.Prime 238261 := by norm_num
theorem hc1238261 : (K28Cubic.c1 : ZMod 238261) ≠ 0 := by decide
theorem hpExp238261 : ¬ 238261 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 238261 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp238267 : Nat.Prime 238267 := by norm_num
theorem hc1238267 : (K28Cubic.c1 : ZMod 238267) ≠ 0 := by decide
theorem hpExp238267 : ¬ 238267 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 238267 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp238291 : Nat.Prime 238291 := by norm_num
theorem hc1238291 : (K28Cubic.c1 : ZMod 238291) ≠ 0 := by decide
theorem hpExp238291 : ¬ 238291 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 238291 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp238307 : Nat.Prime 238307 := by norm_num
theorem hc1238307 : (K28Cubic.c1 : ZMod 238307) ≠ 0 := by decide
theorem hpExp238307 : ¬ 238307 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 238307 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp238313 : Nat.Prime 238313 := by norm_num
theorem hc1238313 : (K28Cubic.c1 : ZMod 238313) ≠ 0 := by decide
theorem hpExp238313 : ¬ 238313 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 238313 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp238339 : Nat.Prime 238339 := by norm_num
theorem hc1238339 : (K28Cubic.c1 : ZMod 238339) ≠ 0 := by decide
theorem hpExp238339 : ¬ 238339 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 238339 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp238361 : Nat.Prime 238361 := by norm_num
theorem hc1238361 : (K28Cubic.c1 : ZMod 238361) ≠ 0 := by decide
theorem hpExp238361 : ¬ 238361 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 238361 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp238369 : Nat.Prime 238369 := by norm_num
theorem hc1238369 : (K28Cubic.c1 : ZMod 238369) ≠ 0 := by decide
theorem hpExp238369 : ¬ 238369 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 238369 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp238373 : Nat.Prime 238373 := by norm_num
theorem hc1238373 : (K28Cubic.c1 : ZMod 238373) ≠ 0 := by decide
theorem hpExp238373 : ¬ 238373 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 238373 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp238397 : Nat.Prime 238397 := by norm_num
theorem hc1238397 : (K28Cubic.c1 : ZMod 238397) ≠ 0 := by decide
theorem hpExp238397 : ¬ 238397 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 238397 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp238423 : Nat.Prime 238423 := by norm_num
theorem hc1238423 : (K28Cubic.c1 : ZMod 238423) ≠ 0 := by decide
theorem hpExp238423 : ¬ 238423 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 238423 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp238439 : Nat.Prime 238439 := by norm_num
theorem hc1238439 : (K28Cubic.c1 : ZMod 238439) ≠ 0 := by decide
theorem hpExp238439 : ¬ 238439 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 238439 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp238451 : Nat.Prime 238451 := by norm_num
theorem hc1238451 : (K28Cubic.c1 : ZMod 238451) ≠ 0 := by decide
theorem hpExp238451 : ¬ 238451 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 238451 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp238463 : Nat.Prime 238463 := by norm_num
theorem hc1238463 : (K28Cubic.c1 : ZMod 238463) ≠ 0 := by decide
theorem hpExp238463 : ¬ 238463 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 238463 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp238471 : Nat.Prime 238471 := by norm_num
theorem hc1238471 : (K28Cubic.c1 : ZMod 238471) ≠ 0 := by decide
theorem hpExp238471 : ¬ 238471 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 238471 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp238477 : Nat.Prime 238477 := by norm_num
theorem hc1238477 : (K28Cubic.c1 : ZMod 238477) ≠ 0 := by decide
theorem hpExp238477 : ¬ 238477 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 238477 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp238481 : Nat.Prime 238481 := by norm_num
theorem hc1238481 : (K28Cubic.c1 : ZMod 238481) ≠ 0 := by decide
theorem hpExp238481 : ¬ 238481 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 238481 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp238499 : Nat.Prime 238499 := by norm_num
theorem hc1238499 : (K28Cubic.c1 : ZMod 238499) ≠ 0 := by decide
theorem hpExp238499 : ¬ 238499 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 238499 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp238519 : Nat.Prime 238519 := by norm_num
theorem hc1238519 : (K28Cubic.c1 : ZMod 238519) ≠ 0 := by decide
theorem hpExp238519 : ¬ 238519 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 238519 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp238547 : Nat.Prime 238547 := by norm_num
theorem hc1238547 : (K28Cubic.c1 : ZMod 238547) ≠ 0 := by decide
theorem hpExp238547 : ¬ 238547 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 238547 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp238573 : Nat.Prime 238573 := by norm_num
theorem hc1238573 : (K28Cubic.c1 : ZMod 238573) ≠ 0 := by decide
theorem hpExp238573 : ¬ 238573 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 238573 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp238591 : Nat.Prime 238591 := by norm_num
theorem hc1238591 : (K28Cubic.c1 : ZMod 238591) ≠ 0 := by decide
theorem hpExp238591 : ¬ 238591 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 238591 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp238649 : Nat.Prime 238649 := by norm_num
theorem hc1238649 : (K28Cubic.c1 : ZMod 238649) ≠ 0 := by decide
theorem hpExp238649 : ¬ 238649 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 238649 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp238673 : Nat.Prime 238673 := by norm_num
theorem hc1238673 : (K28Cubic.c1 : ZMod 238673) ≠ 0 := by decide
theorem hpExp238673 : ¬ 238673 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 238673 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp238681 : Nat.Prime 238681 := by norm_num
theorem hc1238681 : (K28Cubic.c1 : ZMod 238681) ≠ 0 := by decide
theorem hpExp238681 : ¬ 238681 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 238681 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp238703 : Nat.Prime 238703 := by norm_num
theorem hc1238703 : (K28Cubic.c1 : ZMod 238703) ≠ 0 := by decide
theorem hpExp238703 : ¬ 238703 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 238703 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp238723 : Nat.Prime 238723 := by norm_num
theorem hc1238723 : (K28Cubic.c1 : ZMod 238723) ≠ 0 := by decide
theorem hpExp238723 : ¬ 238723 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 238723 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp238727 : Nat.Prime 238727 := by norm_num
theorem hc1238727 : (K28Cubic.c1 : ZMod 238727) ≠ 0 := by decide
theorem hpExp238727 : ¬ 238727 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 238727 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp238747 : Nat.Prime 238747 := by norm_num
theorem hc1238747 : (K28Cubic.c1 : ZMod 238747) ≠ 0 := by decide
theorem hpExp238747 : ¬ 238747 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 238747 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp238781 : Nat.Prime 238781 := by norm_num
theorem hc1238781 : (K28Cubic.c1 : ZMod 238781) ≠ 0 := by decide
theorem hpExp238781 : ¬ 238781 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 238781 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp238801 : Nat.Prime 238801 := by norm_num
theorem hc1238801 : (K28Cubic.c1 : ZMod 238801) ≠ 0 := by decide
theorem hpExp238801 : ¬ 238801 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 238801 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp238829 : Nat.Prime 238829 := by norm_num
theorem hc1238829 : (K28Cubic.c1 : ZMod 238829) ≠ 0 := by decide
theorem hpExp238829 : ¬ 238829 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 238829 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp238837 : Nat.Prime 238837 := by norm_num
theorem hc1238837 : (K28Cubic.c1 : ZMod 238837) ≠ 0 := by decide
theorem hpExp238837 : ¬ 238837 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 238837 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp238841 : Nat.Prime 238841 := by norm_num
theorem hc1238841 : (K28Cubic.c1 : ZMod 238841) ≠ 0 := by decide
theorem hpExp238841 : ¬ 238841 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 238841 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp238877 : Nat.Prime 238877 := by norm_num
theorem hc1238877 : (K28Cubic.c1 : ZMod 238877) ≠ 0 := by decide
theorem hpExp238877 : ¬ 238877 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 238877 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp238879 : Nat.Prime 238879 := by norm_num
theorem hc1238879 : (K28Cubic.c1 : ZMod 238879) ≠ 0 := by decide
theorem hpExp238879 : ¬ 238879 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 238879 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp238897 : Nat.Prime 238897 := by norm_num
theorem hc1238897 : (K28Cubic.c1 : ZMod 238897) ≠ 0 := by decide
theorem hpExp238897 : ¬ 238897 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 238897 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp238919 : Nat.Prime 238919 := by norm_num
theorem hc1238919 : (K28Cubic.c1 : ZMod 238919) ≠ 0 := by decide
theorem hpExp238919 : ¬ 238919 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 238919 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp238921 : Nat.Prime 238921 := by norm_num
theorem hc1238921 : (K28Cubic.c1 : ZMod 238921) ≠ 0 := by decide
theorem hpExp238921 : ¬ 238921 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 238921 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp238939 : Nat.Prime 238939 := by norm_num
theorem hc1238939 : (K28Cubic.c1 : ZMod 238939) ≠ 0 := by decide
theorem hpExp238939 : ¬ 238939 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 238939 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp238943 : Nat.Prime 238943 := by norm_num
theorem hc1238943 : (K28Cubic.c1 : ZMod 238943) ≠ 0 := by decide
theorem hpExp238943 : ¬ 238943 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 238943 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp238991 : Nat.Prime 238991 := by norm_num
theorem hc1238991 : (K28Cubic.c1 : ZMod 238991) ≠ 0 := by decide
theorem hpExp238991 : ¬ 238991 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 238991 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp239023 : Nat.Prime 239023 := by norm_num
theorem hc1239023 : (K28Cubic.c1 : ZMod 239023) ≠ 0 := by decide
theorem hpExp239023 : ¬ 239023 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 239023 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp239027 : Nat.Prime 239027 := by norm_num
theorem hc1239027 : (K28Cubic.c1 : ZMod 239027) ≠ 0 := by decide
theorem hpExp239027 : ¬ 239027 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 239027 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp239069 : Nat.Prime 239069 := by norm_num
theorem hc1239069 : (K28Cubic.c1 : ZMod 239069) ≠ 0 := by decide
theorem hpExp239069 : ¬ 239069 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 239069 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp239081 : Nat.Prime 239081 := by norm_num
theorem hc1239081 : (K28Cubic.c1 : ZMod 239081) ≠ 0 := by decide
theorem hpExp239081 : ¬ 239081 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 239081 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp239119 : Nat.Prime 239119 := by norm_num
theorem hc1239119 : (K28Cubic.c1 : ZMod 239119) ≠ 0 := by decide
theorem hpExp239119 : ¬ 239119 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 239119 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp239147 : Nat.Prime 239147 := by norm_num
theorem hc1239147 : (K28Cubic.c1 : ZMod 239147) ≠ 0 := by decide
theorem hpExp239147 : ¬ 239147 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 239147 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp239167 : Nat.Prime 239167 := by norm_num
theorem hc1239167 : (K28Cubic.c1 : ZMod 239167) ≠ 0 := by decide
theorem hpExp239167 : ¬ 239167 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 239167 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp239171 : Nat.Prime 239171 := by norm_num
theorem hc1239171 : (K28Cubic.c1 : ZMod 239171) ≠ 0 := by decide
theorem hpExp239171 : ¬ 239171 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 239171 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp239201 : Nat.Prime 239201 := by norm_num
theorem hc1239201 : (K28Cubic.c1 : ZMod 239201) ≠ 0 := by decide
theorem hpExp239201 : ¬ 239201 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 239201 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp239231 : Nat.Prime 239231 := by norm_num
theorem hc1239231 : (K28Cubic.c1 : ZMod 239231) ≠ 0 := by decide
theorem hpExp239231 : ¬ 239231 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 239231 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp239233 : Nat.Prime 239233 := by norm_num
theorem hc1239233 : (K28Cubic.c1 : ZMod 239233) ≠ 0 := by decide
theorem hpExp239233 : ¬ 239233 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 239233 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp239237 : Nat.Prime 239237 := by norm_num
theorem hc1239237 : (K28Cubic.c1 : ZMod 239237) ≠ 0 := by decide
theorem hpExp239237 : ¬ 239237 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 239237 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp239263 : Nat.Prime 239263 := by norm_num
theorem hc1239263 : (K28Cubic.c1 : ZMod 239263) ≠ 0 := by decide
theorem hpExp239263 : ¬ 239263 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 239263 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp239297 : Nat.Prime 239297 := by norm_num
theorem hc1239297 : (K28Cubic.c1 : ZMod 239297) ≠ 0 := by decide
theorem hpExp239297 : ¬ 239297 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 239297 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp239329 : Nat.Prime 239329 := by norm_num
theorem hc1239329 : (K28Cubic.c1 : ZMod 239329) ≠ 0 := by decide
theorem hpExp239329 : ¬ 239329 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 239329 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp239333 : Nat.Prime 239333 := by norm_num
theorem hc1239333 : (K28Cubic.c1 : ZMod 239333) ≠ 0 := by decide
theorem hpExp239333 : ¬ 239333 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 239333 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp239347 : Nat.Prime 239347 := by norm_num
theorem hc1239347 : (K28Cubic.c1 : ZMod 239347) ≠ 0 := by decide
theorem hpExp239347 : ¬ 239347 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 239347 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp239357 : Nat.Prime 239357 := by norm_num
theorem hc1239357 : (K28Cubic.c1 : ZMod 239357) ≠ 0 := by decide
theorem hpExp239357 : ¬ 239357 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 239357 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp239383 : Nat.Prime 239383 := by norm_num
theorem hc1239383 : (K28Cubic.c1 : ZMod 239383) ≠ 0 := by decide
theorem hpExp239383 : ¬ 239383 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 239383 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp239387 : Nat.Prime 239387 := by norm_num
theorem hc1239387 : (K28Cubic.c1 : ZMod 239387) ≠ 0 := by decide
theorem hpExp239387 : ¬ 239387 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 239387 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp239389 : Nat.Prime 239389 := by norm_num
theorem hc1239389 : (K28Cubic.c1 : ZMod 239389) ≠ 0 := by decide
theorem hpExp239389 : ¬ 239389 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 239389 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp239417 : Nat.Prime 239417 := by norm_num
theorem hc1239417 : (K28Cubic.c1 : ZMod 239417) ≠ 0 := by decide
theorem hpExp239417 : ¬ 239417 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 239417 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp239423 : Nat.Prime 239423 := by norm_num
theorem hc1239423 : (K28Cubic.c1 : ZMod 239423) ≠ 0 := by decide
theorem hpExp239423 : ¬ 239423 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 239423 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp239429 : Nat.Prime 239429 := by norm_num
theorem hc1239429 : (K28Cubic.c1 : ZMod 239429) ≠ 0 := by decide
theorem hpExp239429 : ¬ 239429 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 239429 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp239431 : Nat.Prime 239431 := by norm_num
theorem hc1239431 : (K28Cubic.c1 : ZMod 239431) ≠ 0 := by decide
theorem hpExp239431 : ¬ 239431 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 239431 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp239461 : Nat.Prime 239461 := by norm_num
theorem hc1239461 : (K28Cubic.c1 : ZMod 239461) ≠ 0 := by decide
theorem hpExp239461 : ¬ 239461 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 239461 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp239489 : Nat.Prime 239489 := by norm_num
theorem hc1239489 : (K28Cubic.c1 : ZMod 239489) ≠ 0 := by decide
theorem hpExp239489 : ¬ 239489 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 239489 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp239509 : Nat.Prime 239509 := by norm_num
theorem hc1239509 : (K28Cubic.c1 : ZMod 239509) ≠ 0 := by decide
theorem hpExp239509 : ¬ 239509 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 239509 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp239527 : Nat.Prime 239527 := by norm_num
theorem hc1239527 : (K28Cubic.c1 : ZMod 239527) ≠ 0 := by decide
theorem hpExp239527 : ¬ 239527 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 239527 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp239531 : Nat.Prime 239531 := by norm_num
theorem hc1239531 : (K28Cubic.c1 : ZMod 239531) ≠ 0 := by decide
theorem hpExp239531 : ¬ 239531 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 239531 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp239579 : Nat.Prime 239579 := by norm_num
theorem hc1239579 : (K28Cubic.c1 : ZMod 239579) ≠ 0 := by decide
theorem hpExp239579 : ¬ 239579 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 239579 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp239597 : Nat.Prime 239597 := by norm_num
theorem hc1239597 : (K28Cubic.c1 : ZMod 239597) ≠ 0 := by decide
theorem hpExp239597 : ¬ 239597 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 239597 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp239623 : Nat.Prime 239623 := by norm_num
theorem hc1239623 : (K28Cubic.c1 : ZMod 239623) ≠ 0 := by decide
theorem hpExp239623 : ¬ 239623 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 239623 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp239633 : Nat.Prime 239633 := by norm_num
theorem hc1239633 : (K28Cubic.c1 : ZMod 239633) ≠ 0 := by decide
theorem hpExp239633 : ¬ 239633 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 239633 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp239641 : Nat.Prime 239641 := by norm_num
theorem hc1239641 : (K28Cubic.c1 : ZMod 239641) ≠ 0 := by decide
theorem hpExp239641 : ¬ 239641 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 239641 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp239671 : Nat.Prime 239671 := by norm_num
theorem hc1239671 : (K28Cubic.c1 : ZMod 239671) ≠ 0 := by decide
theorem hpExp239671 : ¬ 239671 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 239671 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp239689 : Nat.Prime 239689 := by norm_num
theorem hc1239689 : (K28Cubic.c1 : ZMod 239689) ≠ 0 := by decide
theorem hpExp239689 : ¬ 239689 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 239689 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp239699 : Nat.Prime 239699 := by norm_num
theorem hc1239699 : (K28Cubic.c1 : ZMod 239699) ≠ 0 := by decide
theorem hpExp239699 : ¬ 239699 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 239699 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp239713 : Nat.Prime 239713 := by norm_num
theorem hc1239713 : (K28Cubic.c1 : ZMod 239713) ≠ 0 := by decide
theorem hpExp239713 : ¬ 239713 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 239713 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp239753 : Nat.Prime 239753 := by norm_num
theorem hc1239753 : (K28Cubic.c1 : ZMod 239753) ≠ 0 := by decide
theorem hpExp239753 : ¬ 239753 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 239753 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp239779 : Nat.Prime 239779 := by norm_num
theorem hc1239779 : (K28Cubic.c1 : ZMod 239779) ≠ 0 := by decide
theorem hpExp239779 : ¬ 239779 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 239779 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp239803 : Nat.Prime 239803 := by norm_num
theorem hc1239803 : (K28Cubic.c1 : ZMod 239803) ≠ 0 := by decide
theorem hpExp239803 : ¬ 239803 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 239803 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp239843 : Nat.Prime 239843 := by norm_num
theorem hc1239843 : (K28Cubic.c1 : ZMod 239843) ≠ 0 := by decide
theorem hpExp239843 : ¬ 239843 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 239843 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp239849 : Nat.Prime 239849 := by norm_num
theorem hc1239849 : (K28Cubic.c1 : ZMod 239849) ≠ 0 := by decide
theorem hpExp239849 : ¬ 239849 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 239849 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp239857 : Nat.Prime 239857 := by norm_num
theorem hc1239857 : (K28Cubic.c1 : ZMod 239857) ≠ 0 := by decide
theorem hpExp239857 : ¬ 239857 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 239857 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp239873 : Nat.Prime 239873 := by norm_num
theorem hc1239873 : (K28Cubic.c1 : ZMod 239873) ≠ 0 := by decide
theorem hpExp239873 : ¬ 239873 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 239873 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp239879 : Nat.Prime 239879 := by norm_num
theorem hc1239879 : (K28Cubic.c1 : ZMod 239879) ≠ 0 := by decide
theorem hpExp239879 : ¬ 239879 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 239879 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp239893 : Nat.Prime 239893 := by norm_num
theorem hc1239893 : (K28Cubic.c1 : ZMod 239893) ≠ 0 := by decide
theorem hpExp239893 : ¬ 239893 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 239893 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp239929 : Nat.Prime 239929 := by norm_num
theorem hc1239929 : (K28Cubic.c1 : ZMod 239929) ≠ 0 := by decide
theorem hpExp239929 : ¬ 239929 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 239929 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp239947 : Nat.Prime 239947 := by norm_num
theorem hc1239947 : (K28Cubic.c1 : ZMod 239947) ≠ 0 := by decide
theorem hpExp239947 : ¬ 239947 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 239947 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp239963 : Nat.Prime 239963 := by norm_num
theorem hc1239963 : (K28Cubic.c1 : ZMod 239963) ≠ 0 := by decide
theorem hpExp239963 : ¬ 239963 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 239963 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp239977 : Nat.Prime 239977 := by norm_num
theorem hc1239977 : (K28Cubic.c1 : ZMod 239977) ≠ 0 := by decide
theorem hpExp239977 : ¬ 239977 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 239977 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp240011 : Nat.Prime 240011 := by norm_num
theorem hc1240011 : (K28Cubic.c1 : ZMod 240011) ≠ 0 := by decide
theorem hpExp240011 : ¬ 240011 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 240011 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp240017 : Nat.Prime 240017 := by norm_num
theorem hc1240017 : (K28Cubic.c1 : ZMod 240017) ≠ 0 := by decide
theorem hpExp240017 : ¬ 240017 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 240017 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp240041 : Nat.Prime 240041 := by norm_num
theorem hc1240041 : (K28Cubic.c1 : ZMod 240041) ≠ 0 := by decide
theorem hpExp240041 : ¬ 240041 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 240041 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp240043 : Nat.Prime 240043 := by norm_num
theorem hc1240043 : (K28Cubic.c1 : ZMod 240043) ≠ 0 := by decide
theorem hpExp240043 : ¬ 240043 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 240043 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp240047 : Nat.Prime 240047 := by norm_num
theorem hc1240047 : (K28Cubic.c1 : ZMod 240047) ≠ 0 := by decide
theorem hpExp240047 : ¬ 240047 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 240047 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp240049 : Nat.Prime 240049 := by norm_num
theorem hc1240049 : (K28Cubic.c1 : ZMod 240049) ≠ 0 := by decide
theorem hpExp240049 : ¬ 240049 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 240049 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp240059 : Nat.Prime 240059 := by norm_num
theorem hc1240059 : (K28Cubic.c1 : ZMod 240059) ≠ 0 := by decide
theorem hpExp240059 : ¬ 240059 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 240059 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp240073 : Nat.Prime 240073 := by norm_num
theorem hc1240073 : (K28Cubic.c1 : ZMod 240073) ≠ 0 := by decide
theorem hpExp240073 : ¬ 240073 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 240073 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp240089 : Nat.Prime 240089 := by norm_num
theorem hc1240089 : (K28Cubic.c1 : ZMod 240089) ≠ 0 := by decide
theorem hpExp240089 : ¬ 240089 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 240089 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp240101 : Nat.Prime 240101 := by norm_num
theorem hc1240101 : (K28Cubic.c1 : ZMod 240101) ≠ 0 := by decide
theorem hpExp240101 : ¬ 240101 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 240101 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp240109 : Nat.Prime 240109 := by norm_num
theorem hc1240109 : (K28Cubic.c1 : ZMod 240109) ≠ 0 := by decide
theorem hpExp240109 : ¬ 240109 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 240109 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp240113 : Nat.Prime 240113 := by norm_num
theorem hc1240113 : (K28Cubic.c1 : ZMod 240113) ≠ 0 := by decide
theorem hpExp240113 : ¬ 240113 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 240113 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp240131 : Nat.Prime 240131 := by norm_num
theorem hc1240131 : (K28Cubic.c1 : ZMod 240131) ≠ 0 := by decide
theorem hpExp240131 : ¬ 240131 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 240131 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp240151 : Nat.Prime 240151 := by norm_num
theorem hc1240151 : (K28Cubic.c1 : ZMod 240151) ≠ 0 := by decide
theorem hpExp240151 : ¬ 240151 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 240151 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp240169 : Nat.Prime 240169 := by norm_num
theorem hc1240169 : (K28Cubic.c1 : ZMod 240169) ≠ 0 := by decide
theorem hpExp240169 : ¬ 240169 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 240169 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp240173 : Nat.Prime 240173 := by norm_num
theorem hc1240173 : (K28Cubic.c1 : ZMod 240173) ≠ 0 := by decide
theorem hpExp240173 : ¬ 240173 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 240173 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp240197 : Nat.Prime 240197 := by norm_num
theorem hc1240197 : (K28Cubic.c1 : ZMod 240197) ≠ 0 := by decide
theorem hpExp240197 : ¬ 240197 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 240197 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp240203 : Nat.Prime 240203 := by norm_num
theorem hc1240203 : (K28Cubic.c1 : ZMod 240203) ≠ 0 := by decide
theorem hpExp240203 : ¬ 240203 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 240203 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp240209 : Nat.Prime 240209 := by norm_num
theorem hc1240209 : (K28Cubic.c1 : ZMod 240209) ≠ 0 := by decide
theorem hpExp240209 : ¬ 240209 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 240209 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp240257 : Nat.Prime 240257 := by norm_num
theorem hc1240257 : (K28Cubic.c1 : ZMod 240257) ≠ 0 := by decide
theorem hpExp240257 : ¬ 240257 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 240257 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp240263 : Nat.Prime 240263 := by norm_num
theorem hc1240263 : (K28Cubic.c1 : ZMod 240263) ≠ 0 := by decide
theorem hpExp240263 : ¬ 240263 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 240263 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp240271 : Nat.Prime 240271 := by norm_num
theorem hc1240271 : (K28Cubic.c1 : ZMod 240271) ≠ 0 := by decide
theorem hpExp240271 : ¬ 240271 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 240271 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp240283 : Nat.Prime 240283 := by norm_num
theorem hc1240283 : (K28Cubic.c1 : ZMod 240283) ≠ 0 := by decide
theorem hpExp240283 : ¬ 240283 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 240283 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block20992

/-- Raw-root certificates 20992 through 21247; original columns are stored explicitly. -/
def cert20992 : Fin 256 → RootCert := ![
  { original := ⟨21009, by norm_num⟩, p := 237313, hp := Block20992.hp237313, r := 152837, t := 30594, hrt := by decide, hc1 := Block20992.hc1237313, hpExp := Block20992.hpExp237313, ht := by decide },
  { original := ⟨21010, by norm_num⟩, p := 237313, hp := Block20992.hp237313, r := 182027, t := 64438, hrt := by decide, hc1 := Block20992.hc1237313, hpExp := Block20992.hpExp237313, ht := by decide },
  { original := ⟨21011, by norm_num⟩, p := 237313, hp := Block20992.hp237313, r := 232435, t := 142281, hrt := by decide, hc1 := Block20992.hc1237313, hpExp := Block20992.hpExp237313, ht := by decide },
  { original := ⟨21012, by norm_num⟩, p := 237319, hp := Block20992.hp237319, r := 173496, t := 115505, hrt := by decide, hc1 := Block20992.hc1237319, hpExp := Block20992.hpExp237319, ht := by decide },
  { original := ⟨21013, by norm_num⟩, p := 237361, hp := Block20992.hp237361, r := 120990, t := 221060, hrt := by decide, hc1 := Block20992.hc1237361, hpExp := Block20992.hpExp237361, ht := by decide },
  { original := ⟨21014, by norm_num⟩, p := 237373, hp := Block20992.hp237373, r := 11537, t := 28196, hrt := by decide, hc1 := Block20992.hc1237373, hpExp := Block20992.hpExp237373, ht := by decide },
  { original := ⟨21015, by norm_num⟩, p := 237373, hp := Block20992.hp237373, r := 46369, t := 234804, hrt := by decide, hc1 := Block20992.hc1237373, hpExp := Block20992.hpExp237373, ht := by decide },
  { original := ⟨21016, by norm_num⟩, p := 237373, hp := Block20992.hp237373, r := 49467, t := 211746, hrt := by decide, hc1 := Block20992.hc1237373, hpExp := Block20992.hpExp237373, ht := by decide },
  { original := ⟨21017, by norm_num⟩, p := 237379, hp := Block20992.hp237379, r := 176930, t := 21172, hrt := by decide, hc1 := Block20992.hc1237379, hpExp := Block20992.hpExp237379, ht := by decide },
  { original := ⟨21018, by norm_num⟩, p := 237409, hp := Block20992.hp237409, r := 139089, t := 189253, hrt := by decide, hc1 := Block20992.hc1237409, hpExp := Block20992.hpExp237409, ht := by decide },
  { original := ⟨21019, by norm_num⟩, p := 237467, hp := Block20992.hp237467, r := 8850, t := 77156, hrt := by decide, hc1 := Block20992.hc1237467, hpExp := Block20992.hpExp237467, ht := by decide },
  { original := ⟨21020, by norm_num⟩, p := 237563, hp := Block20992.hp237563, r := 102219, t := 4112, hrt := by decide, hc1 := Block20992.hc1237563, hpExp := Block20992.hpExp237563, ht := by decide },
  { original := ⟨21021, by norm_num⟩, p := 237571, hp := Block20992.hp237571, r := 14882, t := 35652, hrt := by decide, hc1 := Block20992.hc1237571, hpExp := Block20992.hpExp237571, ht := by decide },
  { original := ⟨21022, by norm_num⟩, p := 237581, hp := Block20992.hp237581, r := 193551, t := 208173, hrt := by decide, hc1 := Block20992.hc1237581, hpExp := Block20992.hpExp237581, ht := by decide },
  { original := ⟨21023, by norm_num⟩, p := 237607, hp := Block20992.hp237607, r := 49309, t := 117173, hrt := by decide, hc1 := Block20992.hc1237607, hpExp := Block20992.hpExp237607, ht := by decide },
  { original := ⟨21024, by norm_num⟩, p := 237619, hp := Block20992.hp237619, r := 68910, t := 34917, hrt := by decide, hc1 := Block20992.hc1237619, hpExp := Block20992.hpExp237619, ht := by decide },
  { original := ⟨21025, by norm_num⟩, p := 237673, hp := Block20992.hp237673, r := 134453, t := 60725, hrt := by decide, hc1 := Block20992.hc1237673, hpExp := Block20992.hpExp237673, ht := by decide },
  { original := ⟨21026, by norm_num⟩, p := 237689, hp := Block20992.hp237689, r := 170702, t := 181608, hrt := by decide, hc1 := Block20992.hc1237689, hpExp := Block20992.hpExp237689, ht := by decide },
  { original := ⟨21027, by norm_num⟩, p := 237691, hp := Block20992.hp237691, r := 7463, t := 181085, hrt := by decide, hc1 := Block20992.hc1237691, hpExp := Block20992.hpExp237691, ht := by decide },
  { original := ⟨21028, by norm_num⟩, p := 237691, hp := Block20992.hp237691, r := 100958, t := 18115, hrt := by decide, hc1 := Block20992.hc1237691, hpExp := Block20992.hpExp237691, ht := by decide },
  { original := ⟨21029, by norm_num⟩, p := 237691, hp := Block20992.hp237691, r := 229634, t := 38491, hrt := by decide, hc1 := Block20992.hc1237691, hpExp := Block20992.hpExp237691, ht := by decide },
  { original := ⟨21030, by norm_num⟩, p := 237707, hp := Block20992.hp237707, r := 154607, t := 8179, hrt := by decide, hc1 := Block20992.hc1237707, hpExp := Block20992.hpExp237707, ht := by decide },
  { original := ⟨21031, by norm_num⟩, p := 237737, hp := Block20992.hp237737, r := 36058, t := 170463, hrt := by decide, hc1 := Block20992.hc1237737, hpExp := Block20992.hpExp237737, ht := by decide },
  { original := ⟨21032, by norm_num⟩, p := 237749, hp := Block20992.hp237749, r := 82917, t := 210463, hrt := by decide, hc1 := Block20992.hc1237749, hpExp := Block20992.hpExp237749, ht := by decide },
  { original := ⟨21033, by norm_num⟩, p := 237763, hp := Block20992.hp237763, r := 102244, t := 53488, hrt := by decide, hc1 := Block20992.hc1237763, hpExp := Block20992.hpExp237763, ht := by decide },
  { original := ⟨21034, by norm_num⟩, p := 237767, hp := Block20992.hp237767, r := 34885, t := 17802, hrt := by decide, hc1 := Block20992.hc1237767, hpExp := Block20992.hpExp237767, ht := by decide },
  { original := ⟨21035, by norm_num⟩, p := 237767, hp := Block20992.hp237767, r := 87885, t := 49208, hrt := by decide, hc1 := Block20992.hc1237767, hpExp := Block20992.hpExp237767, ht := by decide },
  { original := ⟨21036, by norm_num⟩, p := 237767, hp := Block20992.hp237767, r := 177963, t := 170757, hrt := by decide, hc1 := Block20992.hc1237767, hpExp := Block20992.hpExp237767, ht := by decide },
  { original := ⟨21037, by norm_num⟩, p := 237781, hp := Block20992.hp237781, r := 130861, t := 148542, hrt := by decide, hc1 := Block20992.hc1237781, hpExp := Block20992.hpExp237781, ht := by decide },
  { original := ⟨21038, by norm_num⟩, p := 237791, hp := Block20992.hp237791, r := 39086, t := 100422, hrt := by decide, hc1 := Block20992.hc1237791, hpExp := Block20992.hpExp237791, ht := by decide },
  { original := ⟨21039, by norm_num⟩, p := 237791, hp := Block20992.hp237791, r := 112213, t := 114458, hrt := by decide, hc1 := Block20992.hc1237791, hpExp := Block20992.hpExp237791, ht := by decide },
  { original := ⟨21040, by norm_num⟩, p := 237791, hp := Block20992.hp237791, r := 140029, t := 22911, hrt := by decide, hc1 := Block20992.hc1237791, hpExp := Block20992.hpExp237791, ht := by decide },
  { original := ⟨21041, by norm_num⟩, p := 237851, hp := Block20992.hp237851, r := 187071, t := 129216, hrt := by decide, hc1 := Block20992.hc1237851, hpExp := Block20992.hpExp237851, ht := by decide },
  { original := ⟨21042, by norm_num⟩, p := 237877, hp := Block20992.hp237877, r := 111423, t := 51888, hrt := by decide, hc1 := Block20992.hc1237877, hpExp := Block20992.hpExp237877, ht := by decide },
  { original := ⟨21043, by norm_num⟩, p := 237883, hp := Block20992.hp237883, r := 40957, t := 112498, hrt := by decide, hc1 := Block20992.hc1237883, hpExp := Block20992.hpExp237883, ht := by decide },
  { original := ⟨21044, by norm_num⟩, p := 237883, hp := Block20992.hp237883, r := 61256, t := 106405, hrt := by decide, hc1 := Block20992.hc1237883, hpExp := Block20992.hpExp237883, ht := by decide },
  { original := ⟨21045, by norm_num⟩, p := 237883, hp := Block20992.hp237883, r := 170540, t := 18980, hrt := by decide, hc1 := Block20992.hc1237883, hpExp := Block20992.hpExp237883, ht := by decide },
  { original := ⟨21046, by norm_num⟩, p := 237911, hp := Block20992.hp237911, r := 113164, t := 94749, hrt := by decide, hc1 := Block20992.hc1237911, hpExp := Block20992.hpExp237911, ht := by decide },
  { original := ⟨21047, by norm_num⟩, p := 237929, hp := Block20992.hp237929, r := 138704, t := 192685, hrt := by decide, hc1 := Block20992.hc1237929, hpExp := Block20992.hpExp237929, ht := by decide },
  { original := ⟨21048, by norm_num⟩, p := 237959, hp := Block20992.hp237959, r := 138951, t := 84234, hrt := by decide, hc1 := Block20992.hc1237959, hpExp := Block20992.hpExp237959, ht := by decide },
  { original := ⟨21049, by norm_num⟩, p := 237967, hp := Block20992.hp237967, r := 193756, t := 176863, hrt := by decide, hc1 := Block20992.hc1237967, hpExp := Block20992.hpExp237967, ht := by decide },
  { original := ⟨21050, by norm_num⟩, p := 237971, hp := Block20992.hp237971, r := 232407, t := 4279, hrt := by decide, hc1 := Block20992.hc1237971, hpExp := Block20992.hpExp237971, ht := by decide },
  { original := ⟨21051, by norm_num⟩, p := 237973, hp := Block20992.hp237973, r := 49058, t := 59821, hrt := by decide, hc1 := Block20992.hc1237973, hpExp := Block20992.hpExp237973, ht := by decide },
  { original := ⟨21052, by norm_num⟩, p := 237973, hp := Block20992.hp237973, r := 153494, t := 100195, hrt := by decide, hc1 := Block20992.hc1237973, hpExp := Block20992.hpExp237973, ht := by decide },
  { original := ⟨21053, by norm_num⟩, p := 237973, hp := Block20992.hp237973, r := 230288, t := 77957, hrt := by decide, hc1 := Block20992.hc1237973, hpExp := Block20992.hpExp237973, ht := by decide },
  { original := ⟨21054, by norm_num⟩, p := 237997, hp := Block20992.hp237997, r := 128293, t := 12061, hrt := by decide, hc1 := Block20992.hc1237997, hpExp := Block20992.hpExp237997, ht := by decide },
  { original := ⟨21055, by norm_num⟩, p := 238009, hp := Block20992.hp238009, r := 97083, t := 65952, hrt := by decide, hc1 := Block20992.hc1238009, hpExp := Block20992.hpExp238009, ht := by decide },
  { original := ⟨21056, by norm_num⟩, p := 238031, hp := Block20992.hp238031, r := 224933, t := 60508, hrt := by decide, hc1 := Block20992.hc1238031, hpExp := Block20992.hpExp238031, ht := by decide },
  { original := ⟨21057, by norm_num⟩, p := 238039, hp := Block20992.hp238039, r := 222489, t := 215517, hrt := by decide, hc1 := Block20992.hc1238039, hpExp := Block20992.hpExp238039, ht := by decide },
  { original := ⟨21058, by norm_num⟩, p := 238079, hp := Block20992.hp238079, r := 202230, t := 141919, hrt := by decide, hc1 := Block20992.hc1238079, hpExp := Block20992.hpExp238079, ht := by decide },
  { original := ⟨21059, by norm_num⟩, p := 238081, hp := Block20992.hp238081, r := 216623, t := 61400, hrt := by decide, hc1 := Block20992.hc1238081, hpExp := Block20992.hpExp238081, ht := by decide },
  { original := ⟨21060, by norm_num⟩, p := 238093, hp := Block20992.hp238093, r := 14250, t := 114816, hrt := by decide, hc1 := Block20992.hc1238093, hpExp := Block20992.hpExp238093, ht := by decide },
  { original := ⟨21061, by norm_num⟩, p := 238109, hp := Block20992.hp238109, r := 237063, t := 65451, hrt := by decide, hc1 := Block20992.hc1238109, hpExp := Block20992.hpExp238109, ht := by decide },
  { original := ⟨21062, by norm_num⟩, p := 238141, hp := Block20992.hp238141, r := 22865, t := 71882, hrt := by decide, hc1 := Block20992.hc1238141, hpExp := Block20992.hpExp238141, ht := by decide },
  { original := ⟨21063, by norm_num⟩, p := 238159, hp := Block20992.hp238159, r := 100606, t := 28183, hrt := by decide, hc1 := Block20992.hc1238159, hpExp := Block20992.hpExp238159, ht := by decide },
  { original := ⟨21064, by norm_num⟩, p := 238159, hp := Block20992.hp238159, r := 119863, t := 178265, hrt := by decide, hc1 := Block20992.hc1238159, hpExp := Block20992.hpExp238159, ht := by decide },
  { original := ⟨21065, by norm_num⟩, p := 238159, hp := Block20992.hp238159, r := 157462, t := 31711, hrt := by decide, hc1 := Block20992.hc1238159, hpExp := Block20992.hpExp238159, ht := by decide },
  { original := ⟨21066, by norm_num⟩, p := 238163, hp := Block20992.hp238163, r := 10110, t := 72715, hrt := by decide, hc1 := Block20992.hc1238163, hpExp := Block20992.hpExp238163, ht := by decide },
  { original := ⟨21067, by norm_num⟩, p := 238171, hp := Block20992.hp238171, r := 213671, t := 197533, hrt := by decide, hc1 := Block20992.hc1238171, hpExp := Block20992.hpExp238171, ht := by decide },
  { original := ⟨21068, by norm_num⟩, p := 238201, hp := Block20992.hp238201, r := 194786, t := 141441, hrt := by decide, hc1 := Block20992.hc1238201, hpExp := Block20992.hpExp238201, ht := by decide },
  { original := ⟨21069, by norm_num⟩, p := 238207, hp := Block20992.hp238207, r := 53886, t := 66268, hrt := by decide, hc1 := Block20992.hc1238207, hpExp := Block20992.hpExp238207, ht := by decide },
  { original := ⟨21070, by norm_num⟩, p := 238207, hp := Block20992.hp238207, r := 212604, t := 52441, hrt := by decide, hc1 := Block20992.hc1238207, hpExp := Block20992.hpExp238207, ht := by decide },
  { original := ⟨21071, by norm_num⟩, p := 238207, hp := Block20992.hp238207, r := 236408, t := 119498, hrt := by decide, hc1 := Block20992.hc1238207, hpExp := Block20992.hpExp238207, ht := by decide },
  { original := ⟨21072, by norm_num⟩, p := 238213, hp := Block20992.hp238213, r := 164215, t := 205493, hrt := by decide, hc1 := Block20992.hc1238213, hpExp := Block20992.hpExp238213, ht := by decide },
  { original := ⟨21073, by norm_num⟩, p := 238223, hp := Block20992.hp238223, r := 136306, t := 157843, hrt := by decide, hc1 := Block20992.hc1238223, hpExp := Block20992.hpExp238223, ht := by decide },
  { original := ⟨21074, by norm_num⟩, p := 238229, hp := Block20992.hp238229, r := 81430, t := 19741, hrt := by decide, hc1 := Block20992.hc1238229, hpExp := Block20992.hpExp238229, ht := by decide },
  { original := ⟨21075, by norm_num⟩, p := 238247, hp := Block20992.hp238247, r := 48617, t := 52043, hrt := by decide, hc1 := Block20992.hc1238247, hpExp := Block20992.hpExp238247, ht := by decide },
  { original := ⟨21076, by norm_num⟩, p := 238261, hp := Block20992.hp238261, r := 105148, t := 95037, hrt := by decide, hc1 := Block20992.hc1238261, hpExp := Block20992.hpExp238261, ht := by decide },
  { original := ⟨21077, by norm_num⟩, p := 238267, hp := Block20992.hp238267, r := 187844, t := 75418, hrt := by decide, hc1 := Block20992.hc1238267, hpExp := Block20992.hpExp238267, ht := by decide },
  { original := ⟨21078, by norm_num⟩, p := 238291, hp := Block20992.hp238291, r := 66381, t := 32556, hrt := by decide, hc1 := Block20992.hc1238291, hpExp := Block20992.hpExp238291, ht := by decide },
  { original := ⟨21079, by norm_num⟩, p := 238291, hp := Block20992.hp238291, r := 202727, t := 228892, hrt := by decide, hc1 := Block20992.hc1238291, hpExp := Block20992.hpExp238291, ht := by decide },
  { original := ⟨21080, by norm_num⟩, p := 238291, hp := Block20992.hp238291, r := 206868, t := 215134, hrt := by decide, hc1 := Block20992.hc1238291, hpExp := Block20992.hpExp238291, ht := by decide },
  { original := ⟨21081, by norm_num⟩, p := 238307, hp := Block20992.hp238307, r := 23117, t := 96219, hrt := by decide, hc1 := Block20992.hc1238307, hpExp := Block20992.hpExp238307, ht := by decide },
  { original := ⟨21082, by norm_num⟩, p := 238313, hp := Block20992.hp238313, r := 92877, t := 136125, hrt := by decide, hc1 := Block20992.hc1238313, hpExp := Block20992.hpExp238313, ht := by decide },
  { original := ⟨21083, by norm_num⟩, p := 238339, hp := Block20992.hp238339, r := 26567, t := 149268, hrt := by decide, hc1 := Block20992.hc1238339, hpExp := Block20992.hpExp238339, ht := by decide },
  { original := ⟨21084, by norm_num⟩, p := 238339, hp := Block20992.hp238339, r := 84082, t := 81974, hrt := by decide, hc1 := Block20992.hc1238339, hpExp := Block20992.hpExp238339, ht := by decide },
  { original := ⟨21085, by norm_num⟩, p := 238339, hp := Block20992.hp238339, r := 150745, t := 7097, hrt := by decide, hc1 := Block20992.hc1238339, hpExp := Block20992.hpExp238339, ht := by decide },
  { original := ⟨21086, by norm_num⟩, p := 238361, hp := Block20992.hp238361, r := 2615, t := 73833, hrt := by decide, hc1 := Block20992.hc1238361, hpExp := Block20992.hpExp238361, ht := by decide },
  { original := ⟨21087, by norm_num⟩, p := 238361, hp := Block20992.hp238361, r := 44682, t := 127784, hrt := by decide, hc1 := Block20992.hc1238361, hpExp := Block20992.hpExp238361, ht := by decide },
  { original := ⟨21088, by norm_num⟩, p := 238361, hp := Block20992.hp238361, r := 137678, t := 36744, hrt := by decide, hc1 := Block20992.hc1238361, hpExp := Block20992.hpExp238361, ht := by decide },
  { original := ⟨21089, by norm_num⟩, p := 238369, hp := Block20992.hp238369, r := 99261, t := 12089, hrt := by decide, hc1 := Block20992.hc1238369, hpExp := Block20992.hpExp238369, ht := by decide },
  { original := ⟨21090, by norm_num⟩, p := 238369, hp := Block20992.hp238369, r := 142459, t := 74480, hrt := by decide, hc1 := Block20992.hc1238369, hpExp := Block20992.hpExp238369, ht := by decide },
  { original := ⟨21091, by norm_num⟩, p := 238369, hp := Block20992.hp238369, r := 144561, t := 151800, hrt := by decide, hc1 := Block20992.hc1238369, hpExp := Block20992.hpExp238369, ht := by decide },
  { original := ⟨21092, by norm_num⟩, p := 238373, hp := Block20992.hp238373, r := 147161, t := 62464, hrt := by decide, hc1 := Block20992.hc1238373, hpExp := Block20992.hpExp238373, ht := by decide },
  { original := ⟨21093, by norm_num⟩, p := 238397, hp := Block20992.hp238397, r := 152707, t := 224501, hrt := by decide, hc1 := Block20992.hc1238397, hpExp := Block20992.hpExp238397, ht := by decide },
  { original := ⟨21094, by norm_num⟩, p := 238423, hp := Block20992.hp238423, r := 159529, t := 9736, hrt := by decide, hc1 := Block20992.hc1238423, hpExp := Block20992.hpExp238423, ht := by decide },
  { original := ⟨21095, by norm_num⟩, p := 238439, hp := Block20992.hp238439, r := 219751, t := 87933, hrt := by decide, hc1 := Block20992.hc1238439, hpExp := Block20992.hpExp238439, ht := by decide },
  { original := ⟨21096, by norm_num⟩, p := 238451, hp := Block20992.hp238451, r := 33393, t := 47200, hrt := by decide, hc1 := Block20992.hc1238451, hpExp := Block20992.hpExp238451, ht := by decide },
  { original := ⟨21097, by norm_num⟩, p := 238451, hp := Block20992.hp238451, r := 42067, t := 75676, hrt := by decide, hc1 := Block20992.hc1238451, hpExp := Block20992.hpExp238451, ht := by decide },
  { original := ⟨21098, by norm_num⟩, p := 238451, hp := Block20992.hp238451, r := 210592, t := 115575, hrt := by decide, hc1 := Block20992.hc1238451, hpExp := Block20992.hpExp238451, ht := by decide },
  { original := ⟨21099, by norm_num⟩, p := 238463, hp := Block20992.hp238463, r := 24774, t := 84384, hrt := by decide, hc1 := Block20992.hc1238463, hpExp := Block20992.hpExp238463, ht := by decide },
  { original := ⟨21100, by norm_num⟩, p := 238471, hp := Block20992.hp238471, r := 107090, t := 133619, hrt := by decide, hc1 := Block20992.hc1238471, hpExp := Block20992.hpExp238471, ht := by decide },
  { original := ⟨21101, by norm_num⟩, p := 238477, hp := Block20992.hp238477, r := 88682, t := 183680, hrt := by decide, hc1 := Block20992.hc1238477, hpExp := Block20992.hpExp238477, ht := by decide },
  { original := ⟨21102, by norm_num⟩, p := 238481, hp := Block20992.hp238481, r := 73788, t := 130787, hrt := by decide, hc1 := Block20992.hc1238481, hpExp := Block20992.hpExp238481, ht := by decide },
  { original := ⟨21103, by norm_num⟩, p := 238499, hp := Block20992.hp238499, r := 65966, t := 165938, hrt := by decide, hc1 := Block20992.hc1238499, hpExp := Block20992.hpExp238499, ht := by decide },
  { original := ⟨21104, by norm_num⟩, p := 238499, hp := Block20992.hp238499, r := 135536, t := 118887, hrt := by decide, hc1 := Block20992.hc1238499, hpExp := Block20992.hpExp238499, ht := by decide },
  { original := ⟨21105, by norm_num⟩, p := 238499, hp := Block20992.hp238499, r := 234596, t := 192173, hrt := by decide, hc1 := Block20992.hc1238499, hpExp := Block20992.hpExp238499, ht := by decide },
  { original := ⟨21106, by norm_num⟩, p := 238519, hp := Block20992.hp238519, r := 23123, t := 922, hrt := by decide, hc1 := Block20992.hc1238519, hpExp := Block20992.hpExp238519, ht := by decide },
  { original := ⟨21107, by norm_num⟩, p := 238547, hp := Block20992.hp238547, r := 8324, t := 175943, hrt := by decide, hc1 := Block20992.hc1238547, hpExp := Block20992.hpExp238547, ht := by decide },
  { original := ⟨21108, by norm_num⟩, p := 238547, hp := Block20992.hp238547, r := 100632, t := 132937, hrt := by decide, hc1 := Block20992.hc1238547, hpExp := Block20992.hpExp238547, ht := by decide },
  { original := ⟨21109, by norm_num⟩, p := 238547, hp := Block20992.hp238547, r := 104566, t := 168214, hrt := by decide, hc1 := Block20992.hc1238547, hpExp := Block20992.hpExp238547, ht := by decide },
  { original := ⟨21110, by norm_num⟩, p := 238573, hp := Block20992.hp238573, r := 114610, t := 125353, hrt := by decide, hc1 := Block20992.hc1238573, hpExp := Block20992.hpExp238573, ht := by decide },
  { original := ⟨21111, by norm_num⟩, p := 238573, hp := Block20992.hp238573, r := 154858, t := 57083, hrt := by decide, hc1 := Block20992.hc1238573, hpExp := Block20992.hpExp238573, ht := by decide },
  { original := ⟨21112, by norm_num⟩, p := 238573, hp := Block20992.hp238573, r := 182163, t := 56137, hrt := by decide, hc1 := Block20992.hc1238573, hpExp := Block20992.hpExp238573, ht := by decide },
  { original := ⟨21113, by norm_num⟩, p := 238591, hp := Block20992.hp238591, r := 163868, t := 141119, hrt := by decide, hc1 := Block20992.hc1238591, hpExp := Block20992.hpExp238591, ht := by decide },
  { original := ⟨21114, by norm_num⟩, p := 238649, hp := Block20992.hp238649, r := 71499, t := 104009, hrt := by decide, hc1 := Block20992.hc1238649, hpExp := Block20992.hpExp238649, ht := by decide },
  { original := ⟨21115, by norm_num⟩, p := 238673, hp := Block20992.hp238673, r := 123607, t := 134396, hrt := by decide, hc1 := Block20992.hc1238673, hpExp := Block20992.hpExp238673, ht := by decide },
  { original := ⟨21116, by norm_num⟩, p := 238681, hp := Block20992.hp238681, r := 57587, t := 213263, hrt := by decide, hc1 := Block20992.hc1238681, hpExp := Block20992.hpExp238681, ht := by decide },
  { original := ⟨21117, by norm_num⟩, p := 238681, hp := Block20992.hp238681, r := 144611, t := 113206, hrt := by decide, hc1 := Block20992.hc1238681, hpExp := Block20992.hpExp238681, ht := by decide },
  { original := ⟨21118, by norm_num⟩, p := 238681, hp := Block20992.hp238681, r := 168683, t := 150893, hrt := by decide, hc1 := Block20992.hc1238681, hpExp := Block20992.hpExp238681, ht := by decide },
  { original := ⟨21119, by norm_num⟩, p := 238703, hp := Block20992.hp238703, r := 9368, t := 75376, hrt := by decide, hc1 := Block20992.hc1238703, hpExp := Block20992.hpExp238703, ht := by decide },
  { original := ⟨21120, by norm_num⟩, p := 238703, hp := Block20992.hp238703, r := 14555, t := 231079, hrt := by decide, hc1 := Block20992.hc1238703, hpExp := Block20992.hpExp238703, ht := by decide },
  { original := ⟨21121, by norm_num⟩, p := 238703, hp := Block20992.hp238703, r := 215280, t := 170951, hrt := by decide, hc1 := Block20992.hc1238703, hpExp := Block20992.hpExp238703, ht := by decide },
  { original := ⟨21122, by norm_num⟩, p := 238723, hp := Block20992.hp238723, r := 21921, t := 39276, hrt := by decide, hc1 := Block20992.hc1238723, hpExp := Block20992.hpExp238723, ht := by decide },
  { original := ⟨21123, by norm_num⟩, p := 238727, hp := Block20992.hp238727, r := 30943, t := 96901, hrt := by decide, hc1 := Block20992.hc1238727, hpExp := Block20992.hpExp238727, ht := by decide },
  { original := ⟨21124, by norm_num⟩, p := 238747, hp := Block20992.hp238747, r := 35699, t := 238445, hrt := by decide, hc1 := Block20992.hc1238747, hpExp := Block20992.hpExp238747, ht := by decide },
  { original := ⟨21125, by norm_num⟩, p := 238781, hp := Block20992.hp238781, r := 184555, t := 172140, hrt := by decide, hc1 := Block20992.hc1238781, hpExp := Block20992.hpExp238781, ht := by decide },
  { original := ⟨21126, by norm_num⟩, p := 238801, hp := Block20992.hp238801, r := 236346, t := 141902, hrt := by decide, hc1 := Block20992.hc1238801, hpExp := Block20992.hpExp238801, ht := by decide },
  { original := ⟨21127, by norm_num⟩, p := 238829, hp := Block20992.hp238829, r := 82183, t := 36011, hrt := by decide, hc1 := Block20992.hc1238829, hpExp := Block20992.hpExp238829, ht := by decide },
  { original := ⟨21128, by norm_num⟩, p := 238829, hp := Block20992.hp238829, r := 222094, t := 36544, hrt := by decide, hc1 := Block20992.hc1238829, hpExp := Block20992.hpExp238829, ht := by decide },
  { original := ⟨21129, by norm_num⟩, p := 238829, hp := Block20992.hp238829, r := 229951, t := 166274, hrt := by decide, hc1 := Block20992.hc1238829, hpExp := Block20992.hpExp238829, ht := by decide },
  { original := ⟨21130, by norm_num⟩, p := 238837, hp := Block20992.hp238837, r := 70511, t := 142715, hrt := by decide, hc1 := Block20992.hc1238837, hpExp := Block20992.hpExp238837, ht := by decide },
  { original := ⟨21131, by norm_num⟩, p := 238841, hp := Block20992.hp238841, r := 7543, t := 213895, hrt := by decide, hc1 := Block20992.hc1238841, hpExp := Block20992.hpExp238841, ht := by decide },
  { original := ⟨21132, by norm_num⟩, p := 238841, hp := Block20992.hp238841, r := 50477, t := 198349, hrt := by decide, hc1 := Block20992.hc1238841, hpExp := Block20992.hpExp238841, ht := by decide },
  { original := ⟨21133, by norm_num⟩, p := 238841, hp := Block20992.hp238841, r := 209152, t := 65438, hrt := by decide, hc1 := Block20992.hc1238841, hpExp := Block20992.hpExp238841, ht := by decide },
  { original := ⟨21134, by norm_num⟩, p := 238877, hp := Block20992.hp238877, r := 31017, t := 46287, hrt := by decide, hc1 := Block20992.hc1238877, hpExp := Block20992.hpExp238877, ht := by decide },
  { original := ⟨21135, by norm_num⟩, p := 238877, hp := Block20992.hp238877, r := 88712, t := 181082, hrt := by decide, hc1 := Block20992.hc1238877, hpExp := Block20992.hpExp238877, ht := by decide },
  { original := ⟨21136, by norm_num⟩, p := 238877, hp := Block20992.hp238877, r := 193213, t := 11508, hrt := by decide, hc1 := Block20992.hc1238877, hpExp := Block20992.hpExp238877, ht := by decide },
  { original := ⟨21137, by norm_num⟩, p := 238879, hp := Block20992.hp238879, r := 142705, t := 176234, hrt := by decide, hc1 := Block20992.hc1238879, hpExp := Block20992.hpExp238879, ht := by decide },
  { original := ⟨21138, by norm_num⟩, p := 238897, hp := Block20992.hp238897, r := 10001, t := 118557, hrt := by decide, hc1 := Block20992.hc1238897, hpExp := Block20992.hpExp238897, ht := by decide },
  { original := ⟨21139, by norm_num⟩, p := 238897, hp := Block20992.hp238897, r := 26137, t := 218082, hrt := by decide, hc1 := Block20992.hc1238897, hpExp := Block20992.hpExp238897, ht := by decide },
  { original := ⟨21140, by norm_num⟩, p := 238897, hp := Block20992.hp238897, r := 102661, t := 141155, hrt := by decide, hc1 := Block20992.hc1238897, hpExp := Block20992.hpExp238897, ht := by decide },
  { original := ⟨21141, by norm_num⟩, p := 238919, hp := Block20992.hp238919, r := 43016, t := 63677, hrt := by decide, hc1 := Block20992.hc1238919, hpExp := Block20992.hpExp238919, ht := by decide },
  { original := ⟨21142, by norm_num⟩, p := 238919, hp := Block20992.hp238919, r := 137413, t := 68092, hrt := by decide, hc1 := Block20992.hc1238919, hpExp := Block20992.hpExp238919, ht := by decide },
  { original := ⟨21143, by norm_num⟩, p := 238919, hp := Block20992.hp238919, r := 214410, t := 107150, hrt := by decide, hc1 := Block20992.hc1238919, hpExp := Block20992.hpExp238919, ht := by decide },
  { original := ⟨21144, by norm_num⟩, p := 238921, hp := Block20992.hp238921, r := 45899, t := 96265, hrt := by decide, hc1 := Block20992.hc1238921, hpExp := Block20992.hpExp238921, ht := by decide },
  { original := ⟨21145, by norm_num⟩, p := 238921, hp := Block20992.hp238921, r := 183030, t := 117102, hrt := by decide, hc1 := Block20992.hc1238921, hpExp := Block20992.hpExp238921, ht := by decide },
  { original := ⟨21146, by norm_num⟩, p := 238921, hp := Block20992.hp238921, r := 185130, t := 25554, hrt := by decide, hc1 := Block20992.hc1238921, hpExp := Block20992.hpExp238921, ht := by decide },
  { original := ⟨21147, by norm_num⟩, p := 238939, hp := Block20992.hp238939, r := 28474, t := 15001, hrt := by decide, hc1 := Block20992.hc1238939, hpExp := Block20992.hpExp238939, ht := by decide },
  { original := ⟨21148, by norm_num⟩, p := 238939, hp := Block20992.hp238939, r := 59608, t := 44126, hrt := by decide, hc1 := Block20992.hc1238939, hpExp := Block20992.hpExp238939, ht := by decide },
  { original := ⟨21149, by norm_num⟩, p := 238939, hp := Block20992.hp238939, r := 229339, t := 179812, hrt := by decide, hc1 := Block20992.hc1238939, hpExp := Block20992.hpExp238939, ht := by decide },
  { original := ⟨21150, by norm_num⟩, p := 238943, hp := Block20992.hp238943, r := 177509, t := 142666, hrt := by decide, hc1 := Block20992.hc1238943, hpExp := Block20992.hpExp238943, ht := by decide },
  { original := ⟨21151, by norm_num⟩, p := 238943, hp := Block20992.hp238943, r := 197582, t := 22747, hrt := by decide, hc1 := Block20992.hc1238943, hpExp := Block20992.hpExp238943, ht := by decide },
  { original := ⟨21152, by norm_num⟩, p := 238943, hp := Block20992.hp238943, r := 206578, t := 73530, hrt := by decide, hc1 := Block20992.hc1238943, hpExp := Block20992.hpExp238943, ht := by decide },
  { original := ⟨21153, by norm_num⟩, p := 238991, hp := Block20992.hp238991, r := 237381, t := 87959, hrt := by decide, hc1 := Block20992.hc1238991, hpExp := Block20992.hpExp238991, ht := by decide },
  { original := ⟨21154, by norm_num⟩, p := 239023, hp := Block20992.hp239023, r := 52416, t := 3465, hrt := by decide, hc1 := Block20992.hc1239023, hpExp := Block20992.hpExp239023, ht := by decide },
  { original := ⟨21155, by norm_num⟩, p := 239023, hp := Block20992.hp239023, r := 109274, t := 103366, hrt := by decide, hc1 := Block20992.hc1239023, hpExp := Block20992.hpExp239023, ht := by decide },
  { original := ⟨21156, by norm_num⟩, p := 239023, hp := Block20992.hp239023, r := 133157, t := 132192, hrt := by decide, hc1 := Block20992.hc1239023, hpExp := Block20992.hpExp239023, ht := by decide },
  { original := ⟨21157, by norm_num⟩, p := 239027, hp := Block20992.hp239027, r := 67565, t := 121318, hrt := by decide, hc1 := Block20992.hc1239027, hpExp := Block20992.hpExp239027, ht := by decide },
  { original := ⟨21158, by norm_num⟩, p := 239027, hp := Block20992.hp239027, r := 150735, t := 86615, hrt := by decide, hc1 := Block20992.hc1239027, hpExp := Block20992.hpExp239027, ht := by decide },
  { original := ⟨21159, by norm_num⟩, p := 239027, hp := Block20992.hp239027, r := 205773, t := 31094, hrt := by decide, hc1 := Block20992.hc1239027, hpExp := Block20992.hpExp239027, ht := by decide },
  { original := ⟨21160, by norm_num⟩, p := 239069, hp := Block20992.hp239069, r := 67573, t := 168616, hrt := by decide, hc1 := Block20992.hc1239069, hpExp := Block20992.hpExp239069, ht := by decide },
  { original := ⟨21161, by norm_num⟩, p := 239069, hp := Block20992.hp239069, r := 117676, t := 96743, hrt := by decide, hc1 := Block20992.hc1239069, hpExp := Block20992.hpExp239069, ht := by decide },
  { original := ⟨21162, by norm_num⟩, p := 239069, hp := Block20992.hp239069, r := 133059, t := 212779, hrt := by decide, hc1 := Block20992.hc1239069, hpExp := Block20992.hpExp239069, ht := by decide },
  { original := ⟨21163, by norm_num⟩, p := 239081, hp := Block20992.hp239081, r := 162573, t := 189811, hrt := by decide, hc1 := Block20992.hc1239081, hpExp := Block20992.hpExp239081, ht := by decide },
  { original := ⟨21164, by norm_num⟩, p := 239119, hp := Block20992.hp239119, r := 42857, t := 58350, hrt := by decide, hc1 := Block20992.hc1239119, hpExp := Block20992.hpExp239119, ht := by decide },
  { original := ⟨21165, by norm_num⟩, p := 239119, hp := Block20992.hp239119, r := 66208, t := 76969, hrt := by decide, hc1 := Block20992.hc1239119, hpExp := Block20992.hpExp239119, ht := by decide },
  { original := ⟨21166, by norm_num⟩, p := 239119, hp := Block20992.hp239119, r := 237635, t := 103800, hrt := by decide, hc1 := Block20992.hc1239119, hpExp := Block20992.hpExp239119, ht := by decide },
  { original := ⟨21167, by norm_num⟩, p := 239147, hp := Block20992.hp239147, r := 35087, t := 11104, hrt := by decide, hc1 := Block20992.hc1239147, hpExp := Block20992.hpExp239147, ht := by decide },
  { original := ⟨21168, by norm_num⟩, p := 239147, hp := Block20992.hp239147, r := 55565, t := 139727, hrt := by decide, hc1 := Block20992.hc1239147, hpExp := Block20992.hpExp239147, ht := by decide },
  { original := ⟨21169, by norm_num⟩, p := 239147, hp := Block20992.hp239147, r := 70158, t := 88316, hrt := by decide, hc1 := Block20992.hc1239147, hpExp := Block20992.hpExp239147, ht := by decide },
  { original := ⟨21170, by norm_num⟩, p := 239167, hp := Block20992.hp239167, r := 132273, t := 151689, hrt := by decide, hc1 := Block20992.hc1239167, hpExp := Block20992.hpExp239167, ht := by decide },
  { original := ⟨21171, by norm_num⟩, p := 239171, hp := Block20992.hp239171, r := 187595, t := 141803, hrt := by decide, hc1 := Block20992.hc1239171, hpExp := Block20992.hpExp239171, ht := by decide },
  { original := ⟨21172, by norm_num⟩, p := 239201, hp := Block20992.hp239201, r := 133212, t := 207948, hrt := by decide, hc1 := Block20992.hc1239201, hpExp := Block20992.hpExp239201, ht := by decide },
  { original := ⟨21173, by norm_num⟩, p := 239231, hp := Block20992.hp239231, r := 8316, t := 151487, hrt := by decide, hc1 := Block20992.hc1239231, hpExp := Block20992.hpExp239231, ht := by decide },
  { original := ⟨21174, by norm_num⟩, p := 239233, hp := Block20992.hp239233, r := 94015, t := 200523, hrt := by decide, hc1 := Block20992.hc1239233, hpExp := Block20992.hpExp239233, ht := by decide },
  { original := ⟨21175, by norm_num⟩, p := 239237, hp := Block20992.hp239237, r := 237620, t := 47328, hrt := by decide, hc1 := Block20992.hc1239237, hpExp := Block20992.hpExp239237, ht := by decide },
  { original := ⟨21176, by norm_num⟩, p := 239263, hp := Block20992.hp239263, r := 84389, t := 118611, hrt := by decide, hc1 := Block20992.hc1239263, hpExp := Block20992.hpExp239263, ht := by decide },
  { original := ⟨21177, by norm_num⟩, p := 239297, hp := Block20992.hp239297, r := 8135, t := 72182, hrt := by decide, hc1 := Block20992.hc1239297, hpExp := Block20992.hpExp239297, ht := by decide },
  { original := ⟨21178, by norm_num⟩, p := 239297, hp := Block20992.hp239297, r := 203026, t := 59100, hrt := by decide, hc1 := Block20992.hc1239297, hpExp := Block20992.hpExp239297, ht := by decide },
  { original := ⟨21179, by norm_num⟩, p := 239297, hp := Block20992.hp239297, r := 238313, t := 108015, hrt := by decide, hc1 := Block20992.hc1239297, hpExp := Block20992.hpExp239297, ht := by decide },
  { original := ⟨21180, by norm_num⟩, p := 239329, hp := Block20992.hp239329, r := 123485, t := 166302, hrt := by decide, hc1 := Block20992.hc1239329, hpExp := Block20992.hpExp239329, ht := by decide },
  { original := ⟨21181, by norm_num⟩, p := 239333, hp := Block20992.hp239333, r := 125615, t := 97546, hrt := by decide, hc1 := Block20992.hc1239333, hpExp := Block20992.hpExp239333, ht := by decide },
  { original := ⟨21182, by norm_num⟩, p := 239347, hp := Block20992.hp239347, r := 15468, t := 100409, hrt := by decide, hc1 := Block20992.hc1239347, hpExp := Block20992.hpExp239347, ht := by decide },
  { original := ⟨21183, by norm_num⟩, p := 239357, hp := Block20992.hp239357, r := 17405, t := 109502, hrt := by decide, hc1 := Block20992.hc1239357, hpExp := Block20992.hpExp239357, ht := by decide },
  { original := ⟨21184, by norm_num⟩, p := 239357, hp := Block20992.hp239357, r := 38736, t := 38559, hrt := by decide, hc1 := Block20992.hc1239357, hpExp := Block20992.hpExp239357, ht := by decide },
  { original := ⟨21185, by norm_num⟩, p := 239357, hp := Block20992.hp239357, r := 61315, t := 91296, hrt := by decide, hc1 := Block20992.hc1239357, hpExp := Block20992.hpExp239357, ht := by decide },
  { original := ⟨21186, by norm_num⟩, p := 239383, hp := Block20992.hp239383, r := 119734, t := 19850, hrt := by decide, hc1 := Block20992.hc1239383, hpExp := Block20992.hpExp239383, ht := by decide },
  { original := ⟨21187, by norm_num⟩, p := 239383, hp := Block20992.hp239383, r := 160892, t := 39364, hrt := by decide, hc1 := Block20992.hc1239383, hpExp := Block20992.hpExp239383, ht := by decide },
  { original := ⟨21188, by norm_num⟩, p := 239383, hp := Block20992.hp239383, r := 231148, t := 180169, hrt := by decide, hc1 := Block20992.hc1239383, hpExp := Block20992.hpExp239383, ht := by decide },
  { original := ⟨21189, by norm_num⟩, p := 239387, hp := Block20992.hp239387, r := 61880, t := 166710, hrt := by decide, hc1 := Block20992.hc1239387, hpExp := Block20992.hpExp239387, ht := by decide },
  { original := ⟨21190, by norm_num⟩, p := 239389, hp := Block20992.hp239389, r := 92102, t := 43880, hrt := by decide, hc1 := Block20992.hc1239389, hpExp := Block20992.hpExp239389, ht := by decide },
  { original := ⟨21191, by norm_num⟩, p := 239417, hp := Block20992.hp239417, r := 183970, t := 110578, hrt := by decide, hc1 := Block20992.hc1239417, hpExp := Block20992.hpExp239417, ht := by decide },
  { original := ⟨21192, by norm_num⟩, p := 239423, hp := Block20992.hp239423, r := 88811, t := 199416, hrt := by decide, hc1 := Block20992.hc1239423, hpExp := Block20992.hpExp239423, ht := by decide },
  { original := ⟨21193, by norm_num⟩, p := 239429, hp := Block20992.hp239429, r := 150151, t := 212699, hrt := by decide, hc1 := Block20992.hc1239429, hpExp := Block20992.hpExp239429, ht := by decide },
  { original := ⟨21194, by norm_num⟩, p := 239431, hp := Block20992.hp239431, r := 81866, t := 99154, hrt := by decide, hc1 := Block20992.hc1239431, hpExp := Block20992.hpExp239431, ht := by decide },
  { original := ⟨21195, by norm_num⟩, p := 239461, hp := Block20992.hp239461, r := 162329, t := 164696, hrt := by decide, hc1 := Block20992.hc1239461, hpExp := Block20992.hpExp239461, ht := by decide },
  { original := ⟨21196, by norm_num⟩, p := 239489, hp := Block20992.hp239489, r := 86672, t := 211424, hrt := by decide, hc1 := Block20992.hc1239489, hpExp := Block20992.hpExp239489, ht := by decide },
  { original := ⟨21197, by norm_num⟩, p := 239489, hp := Block20992.hp239489, r := 120817, t := 187530, hrt := by decide, hc1 := Block20992.hc1239489, hpExp := Block20992.hpExp239489, ht := by decide },
  { original := ⟨21198, by norm_num⟩, p := 239489, hp := Block20992.hp239489, r := 216773, t := 80024, hrt := by decide, hc1 := Block20992.hc1239489, hpExp := Block20992.hpExp239489, ht := by decide },
  { original := ⟨21199, by norm_num⟩, p := 239509, hp := Block20992.hp239509, r := 19273, t := 110264, hrt := by decide, hc1 := Block20992.hc1239509, hpExp := Block20992.hpExp239509, ht := by decide },
  { original := ⟨21200, by norm_num⟩, p := 239527, hp := Block20992.hp239527, r := 146144, t := 28599, hrt := by decide, hc1 := Block20992.hc1239527, hpExp := Block20992.hpExp239527, ht := by decide },
  { original := ⟨21201, by norm_num⟩, p := 239527, hp := Block20992.hp239527, r := 182534, t := 110903, hrt := by decide, hc1 := Block20992.hc1239527, hpExp := Block20992.hpExp239527, ht := by decide },
  { original := ⟨21202, by norm_num⟩, p := 239527, hp := Block20992.hp239527, r := 192008, t := 100025, hrt := by decide, hc1 := Block20992.hc1239527, hpExp := Block20992.hpExp239527, ht := by decide },
  { original := ⟨21203, by norm_num⟩, p := 239531, hp := Block20992.hp239531, r := 96417, t := 98915, hrt := by decide, hc1 := Block20992.hc1239531, hpExp := Block20992.hpExp239531, ht := by decide },
  { original := ⟨21204, by norm_num⟩, p := 239579, hp := Block20992.hp239579, r := 180242, t := 73259, hrt := by decide, hc1 := Block20992.hc1239579, hpExp := Block20992.hpExp239579, ht := by decide },
  { original := ⟨21205, by norm_num⟩, p := 239597, hp := Block20992.hp239597, r := 57100, t := 187924, hrt := by decide, hc1 := Block20992.hc1239597, hpExp := Block20992.hpExp239597, ht := by decide },
  { original := ⟨21206, by norm_num⟩, p := 239623, hp := Block20992.hp239623, r := 236489, t := 233783, hrt := by decide, hc1 := Block20992.hc1239623, hpExp := Block20992.hpExp239623, ht := by decide },
  { original := ⟨21207, by norm_num⟩, p := 239633, hp := Block20992.hp239633, r := 65279, t := 223861, hrt := by decide, hc1 := Block20992.hc1239633, hpExp := Block20992.hpExp239633, ht := by decide },
  { original := ⟨21208, by norm_num⟩, p := 239633, hp := Block20992.hp239633, r := 177364, t := 12983, hrt := by decide, hc1 := Block20992.hc1239633, hpExp := Block20992.hpExp239633, ht := by decide },
  { original := ⟨21209, by norm_num⟩, p := 239633, hp := Block20992.hp239633, r := 182755, t := 2789, hrt := by decide, hc1 := Block20992.hc1239633, hpExp := Block20992.hpExp239633, ht := by decide },
  { original := ⟨21210, by norm_num⟩, p := 239641, hp := Block20992.hp239641, r := 73646, t := 150048, hrt := by decide, hc1 := Block20992.hc1239641, hpExp := Block20992.hpExp239641, ht := by decide },
  { original := ⟨21211, by norm_num⟩, p := 239671, hp := Block20992.hp239671, r := 182173, t := 198413, hrt := by decide, hc1 := Block20992.hc1239671, hpExp := Block20992.hpExp239671, ht := by decide },
  { original := ⟨21212, by norm_num⟩, p := 239689, hp := Block20992.hp239689, r := 71233, t := 125931, hrt := by decide, hc1 := Block20992.hc1239689, hpExp := Block20992.hpExp239689, ht := by decide },
  { original := ⟨21213, by norm_num⟩, p := 239699, hp := Block20992.hp239699, r := 236951, t := 208617, hrt := by decide, hc1 := Block20992.hc1239699, hpExp := Block20992.hpExp239699, ht := by decide },
  { original := ⟨21214, by norm_num⟩, p := 239713, hp := Block20992.hp239713, r := 230054, t := 50465, hrt := by decide, hc1 := Block20992.hc1239713, hpExp := Block20992.hpExp239713, ht := by decide },
  { original := ⟨21215, by norm_num⟩, p := 239753, hp := Block20992.hp239753, r := 7428, t := 124627, hrt := by decide, hc1 := Block20992.hc1239753, hpExp := Block20992.hpExp239753, ht := by decide },
  { original := ⟨21216, by norm_num⟩, p := 239753, hp := Block20992.hp239753, r := 38795, t := 53616, hrt := by decide, hc1 := Block20992.hc1239753, hpExp := Block20992.hpExp239753, ht := by decide },
  { original := ⟨21217, by norm_num⟩, p := 239753, hp := Block20992.hp239753, r := 85277, t := 61510, hrt := by decide, hc1 := Block20992.hc1239753, hpExp := Block20992.hpExp239753, ht := by decide },
  { original := ⟨21218, by norm_num⟩, p := 239779, hp := Block20992.hp239779, r := 38974, t := 186486, hrt := by decide, hc1 := Block20992.hc1239779, hpExp := Block20992.hpExp239779, ht := by decide },
  { original := ⟨21219, by norm_num⟩, p := 239803, hp := Block20992.hp239803, r := 53848, t := 35729, hrt := by decide, hc1 := Block20992.hc1239803, hpExp := Block20992.hpExp239803, ht := by decide },
  { original := ⟨21220, by norm_num⟩, p := 239843, hp := Block20992.hp239843, r := 65595, t := 103645, hrt := by decide, hc1 := Block20992.hc1239843, hpExp := Block20992.hpExp239843, ht := by decide },
  { original := ⟨21221, by norm_num⟩, p := 239843, hp := Block20992.hp239843, r := 103218, t := 170275, hrt := by decide, hc1 := Block20992.hc1239843, hpExp := Block20992.hpExp239843, ht := by decide },
  { original := ⟨21222, by norm_num⟩, p := 239843, hp := Block20992.hp239843, r := 138517, t := 205766, hrt := by decide, hc1 := Block20992.hc1239843, hpExp := Block20992.hpExp239843, ht := by decide },
  { original := ⟨21223, by norm_num⟩, p := 239849, hp := Block20992.hp239849, r := 97025, t := 96454, hrt := by decide, hc1 := Block20992.hc1239849, hpExp := Block20992.hpExp239849, ht := by decide },
  { original := ⟨21224, by norm_num⟩, p := 239857, hp := Block20992.hp239857, r := 24454, t := 200475, hrt := by decide, hc1 := Block20992.hc1239857, hpExp := Block20992.hpExp239857, ht := by decide },
  { original := ⟨21225, by norm_num⟩, p := 239873, hp := Block20992.hp239873, r := 224858, t := 184512, hrt := by decide, hc1 := Block20992.hc1239873, hpExp := Block20992.hpExp239873, ht := by decide },
  { original := ⟨21226, by norm_num⟩, p := 239879, hp := Block20992.hp239879, r := 196474, t := 194121, hrt := by decide, hc1 := Block20992.hc1239879, hpExp := Block20992.hpExp239879, ht := by decide },
  { original := ⟨21227, by norm_num⟩, p := 239893, hp := Block20992.hp239893, r := 6128, t := 13998, hrt := by decide, hc1 := Block20992.hc1239893, hpExp := Block20992.hpExp239893, ht := by decide },
  { original := ⟨21228, by norm_num⟩, p := 239893, hp := Block20992.hp239893, r := 56298, t := 53106, hrt := by decide, hc1 := Block20992.hc1239893, hpExp := Block20992.hpExp239893, ht := by decide },
  { original := ⟨21229, by norm_num⟩, p := 239893, hp := Block20992.hp239893, r := 218238, t := 172789, hrt := by decide, hc1 := Block20992.hc1239893, hpExp := Block20992.hpExp239893, ht := by decide },
  { original := ⟨21230, by norm_num⟩, p := 239929, hp := Block20992.hp239929, r := 22963, t := 116253, hrt := by decide, hc1 := Block20992.hc1239929, hpExp := Block20992.hpExp239929, ht := by decide },
  { original := ⟨21231, by norm_num⟩, p := 239929, hp := Block20992.hp239929, r := 60108, t := 179700, hrt := by decide, hc1 := Block20992.hc1239929, hpExp := Block20992.hpExp239929, ht := by decide },
  { original := ⟨21232, by norm_num⟩, p := 239929, hp := Block20992.hp239929, r := 155377, t := 183905, hrt := by decide, hc1 := Block20992.hc1239929, hpExp := Block20992.hpExp239929, ht := by decide },
  { original := ⟨21233, by norm_num⟩, p := 239947, hp := Block20992.hp239947, r := 140003, t := 16477, hrt := by decide, hc1 := Block20992.hc1239947, hpExp := Block20992.hpExp239947, ht := by decide },
  { original := ⟨21234, by norm_num⟩, p := 239947, hp := Block20992.hp239947, r := 147593, t := 3875, hrt := by decide, hc1 := Block20992.hc1239947, hpExp := Block20992.hpExp239947, ht := by decide },
  { original := ⟨21235, by norm_num⟩, p := 239947, hp := Block20992.hp239947, r := 206701, t := 219595, hrt := by decide, hc1 := Block20992.hc1239947, hpExp := Block20992.hpExp239947, ht := by decide },
  { original := ⟨21236, by norm_num⟩, p := 239963, hp := Block20992.hp239963, r := 152580, t := 104116, hrt := by decide, hc1 := Block20992.hc1239963, hpExp := Block20992.hpExp239963, ht := by decide },
  { original := ⟨21237, by norm_num⟩, p := 239977, hp := Block20992.hp239977, r := 214857, t := 28934, hrt := by decide, hc1 := Block20992.hc1239977, hpExp := Block20992.hpExp239977, ht := by decide },
  { original := ⟨21238, by norm_num⟩, p := 240011, hp := Block20992.hp240011, r := 51566, t := 87710, hrt := by decide, hc1 := Block20992.hc1240011, hpExp := Block20992.hpExp240011, ht := by decide },
  { original := ⟨21239, by norm_num⟩, p := 240017, hp := Block20992.hp240017, r := 174968, t := 136599, hrt := by decide, hc1 := Block20992.hc1240017, hpExp := Block20992.hpExp240017, ht := by decide },
  { original := ⟨21240, by norm_num⟩, p := 240041, hp := Block20992.hp240041, r := 51328, t := 209634, hrt := by decide, hc1 := Block20992.hc1240041, hpExp := Block20992.hpExp240041, ht := by decide },
  { original := ⟨21241, by norm_num⟩, p := 240043, hp := Block20992.hp240043, r := 13728, t := 36135, hrt := by decide, hc1 := Block20992.hc1240043, hpExp := Block20992.hpExp240043, ht := by decide },
  { original := ⟨21242, by norm_num⟩, p := 240047, hp := Block20992.hp240047, r := 60514, t := 209996, hrt := by decide, hc1 := Block20992.hc1240047, hpExp := Block20992.hpExp240047, ht := by decide },
  { original := ⟨21243, by norm_num⟩, p := 240049, hp := Block20992.hp240049, r := 209937, t := 143321, hrt := by decide, hc1 := Block20992.hc1240049, hpExp := Block20992.hpExp240049, ht := by decide },
  { original := ⟨21244, by norm_num⟩, p := 240059, hp := Block20992.hp240059, r := 243, t := 103779, hrt := by decide, hc1 := Block20992.hc1240059, hpExp := Block20992.hpExp240059, ht := by decide },
  { original := ⟨21245, by norm_num⟩, p := 240059, hp := Block20992.hp240059, r := 41726, t := 192147, hrt := by decide, hc1 := Block20992.hc1240059, hpExp := Block20992.hpExp240059, ht := by decide },
  { original := ⟨21246, by norm_num⟩, p := 240059, hp := Block20992.hp240059, r := 223901, t := 184192, hrt := by decide, hc1 := Block20992.hc1240059, hpExp := Block20992.hpExp240059, ht := by decide },
  { original := ⟨21247, by norm_num⟩, p := 240073, hp := Block20992.hp240073, r := 205302, t := 48152, hrt := by decide, hc1 := Block20992.hc1240073, hpExp := Block20992.hpExp240073, ht := by decide },
  { original := ⟨21248, by norm_num⟩, p := 240089, hp := Block20992.hp240089, r := 189393, t := 79388, hrt := by decide, hc1 := Block20992.hc1240089, hpExp := Block20992.hpExp240089, ht := by decide },
  { original := ⟨21249, by norm_num⟩, p := 240101, hp := Block20992.hp240101, r := 155808, t := 165421, hrt := by decide, hc1 := Block20992.hc1240101, hpExp := Block20992.hpExp240101, ht := by decide },
  { original := ⟨21250, by norm_num⟩, p := 240109, hp := Block20992.hp240109, r := 79893, t := 82201, hrt := by decide, hc1 := Block20992.hc1240109, hpExp := Block20992.hpExp240109, ht := by decide },
  { original := ⟨21251, by norm_num⟩, p := 240113, hp := Block20992.hp240113, r := 125922, t := 162734, hrt := by decide, hc1 := Block20992.hc1240113, hpExp := Block20992.hpExp240113, ht := by decide },
  { original := ⟨21252, by norm_num⟩, p := 240131, hp := Block20992.hp240131, r := 233562, t := 83483, hrt := by decide, hc1 := Block20992.hc1240131, hpExp := Block20992.hpExp240131, ht := by decide },
  { original := ⟨21253, by norm_num⟩, p := 240151, hp := Block20992.hp240151, r := 133922, t := 9300, hrt := by decide, hc1 := Block20992.hc1240151, hpExp := Block20992.hpExp240151, ht := by decide },
  { original := ⟨21254, by norm_num⟩, p := 240169, hp := Block20992.hp240169, r := 97829, t := 116337, hrt := by decide, hc1 := Block20992.hc1240169, hpExp := Block20992.hpExp240169, ht := by decide },
  { original := ⟨21255, by norm_num⟩, p := 240169, hp := Block20992.hp240169, r := 138092, t := 184382, hrt := by decide, hc1 := Block20992.hc1240169, hpExp := Block20992.hpExp240169, ht := by decide },
  { original := ⟨21256, by norm_num⟩, p := 240169, hp := Block20992.hp240169, r := 190056, t := 179619, hrt := by decide, hc1 := Block20992.hc1240169, hpExp := Block20992.hpExp240169, ht := by decide },
  { original := ⟨21257, by norm_num⟩, p := 240173, hp := Block20992.hp240173, r := 93121, t := 162169, hrt := by decide, hc1 := Block20992.hc1240173, hpExp := Block20992.hpExp240173, ht := by decide },
  { original := ⟨21258, by norm_num⟩, p := 240197, hp := Block20992.hp240197, r := 62855, t := 229135, hrt := by decide, hc1 := Block20992.hc1240197, hpExp := Block20992.hpExp240197, ht := by decide },
  { original := ⟨21259, by norm_num⟩, p := 240203, hp := Block20992.hp240203, r := 202672, t := 224931, hrt := by decide, hc1 := Block20992.hc1240203, hpExp := Block20992.hpExp240203, ht := by decide },
  { original := ⟨21260, by norm_num⟩, p := 240209, hp := Block20992.hp240209, r := 47813, t := 76959, hrt := by decide, hc1 := Block20992.hc1240209, hpExp := Block20992.hpExp240209, ht := by decide },
  { original := ⟨21261, by norm_num⟩, p := 240257, hp := Block20992.hp240257, r := 74685, t := 99692, hrt := by decide, hc1 := Block20992.hc1240257, hpExp := Block20992.hpExp240257, ht := by decide },
  { original := ⟨21262, by norm_num⟩, p := 240263, hp := Block20992.hp240263, r := 122291, t := 78525, hrt := by decide, hc1 := Block20992.hc1240263, hpExp := Block20992.hpExp240263, ht := by decide },
  { original := ⟨21263, by norm_num⟩, p := 240271, hp := Block20992.hp240271, r := 201111, t := 24134, hrt := by decide, hc1 := Block20992.hc1240271, hpExp := Block20992.hpExp240271, ht := by decide },
  { original := ⟨21264, by norm_num⟩, p := 240283, hp := Block20992.hp240283, r := 23779, t := 204009, hrt := by decide, hc1 := Block20992.hc1240283, hpExp := Block20992.hpExp240283, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime20992 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert20992 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert20992_original : CertSeq 20992 cert20992 := by intro i; fin_cases i <;> rfl

theorem cert20992_rawRoot (i : Fin 256) : rawEval (cert20992 i).p (cert20992 i).r = 0 := by
  exact cert_rawRoot (cert20992 i)

@[simp] theorem prime20992_absNorm (i : Fin 256) :
    (prime20992 i).asIdeal.absNorm = (cert20992 i).p := by
  simp [prime20992]

@[simp] theorem prime20992_inertiaDeg (i : Fin 256) :
    (prime20992 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime20992]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert20992_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert20992_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime20992_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime20992_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
