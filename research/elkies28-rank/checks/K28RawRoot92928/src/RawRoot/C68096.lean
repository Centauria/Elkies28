import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block68096
theorem hp859057 : Nat.Prime 859057 := by norm_num
theorem hc1859057 : (K28Cubic.c1 : ZMod 859057) ≠ 0 := by decide
theorem hpExp859057 : ¬ 859057 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 859057 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp859081 : Nat.Prime 859081 := by norm_num
theorem hc1859081 : (K28Cubic.c1 : ZMod 859081) ≠ 0 := by decide
theorem hpExp859081 : ¬ 859081 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 859081 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp859093 : Nat.Prime 859093 := by norm_num
theorem hc1859093 : (K28Cubic.c1 : ZMod 859093) ≠ 0 := by decide
theorem hpExp859093 : ¬ 859093 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 859093 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp859109 : Nat.Prime 859109 := by norm_num
theorem hc1859109 : (K28Cubic.c1 : ZMod 859109) ≠ 0 := by decide
theorem hpExp859109 : ¬ 859109 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 859109 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp859121 : Nat.Prime 859121 := by norm_num
theorem hc1859121 : (K28Cubic.c1 : ZMod 859121) ≠ 0 := by decide
theorem hpExp859121 : ¬ 859121 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 859121 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp859181 : Nat.Prime 859181 := by norm_num
theorem hc1859181 : (K28Cubic.c1 : ZMod 859181) ≠ 0 := by decide
theorem hpExp859181 : ¬ 859181 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 859181 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp859213 : Nat.Prime 859213 := by norm_num
theorem hc1859213 : (K28Cubic.c1 : ZMod 859213) ≠ 0 := by decide
theorem hpExp859213 : ¬ 859213 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 859213 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp859223 : Nat.Prime 859223 := by norm_num
theorem hc1859223 : (K28Cubic.c1 : ZMod 859223) ≠ 0 := by decide
theorem hpExp859223 : ¬ 859223 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 859223 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp859249 : Nat.Prime 859249 := by norm_num
theorem hc1859249 : (K28Cubic.c1 : ZMod 859249) ≠ 0 := by decide
theorem hpExp859249 : ¬ 859249 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 859249 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp859259 : Nat.Prime 859259 := by norm_num
theorem hc1859259 : (K28Cubic.c1 : ZMod 859259) ≠ 0 := by decide
theorem hpExp859259 : ¬ 859259 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 859259 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp859267 : Nat.Prime 859267 := by norm_num
theorem hc1859267 : (K28Cubic.c1 : ZMod 859267) ≠ 0 := by decide
theorem hpExp859267 : ¬ 859267 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 859267 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp859273 : Nat.Prime 859273 := by norm_num
theorem hc1859273 : (K28Cubic.c1 : ZMod 859273) ≠ 0 := by decide
theorem hpExp859273 : ¬ 859273 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 859273 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp859277 : Nat.Prime 859277 := by norm_num
theorem hc1859277 : (K28Cubic.c1 : ZMod 859277) ≠ 0 := by decide
theorem hpExp859277 : ¬ 859277 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 859277 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp859279 : Nat.Prime 859279 := by norm_num
theorem hc1859279 : (K28Cubic.c1 : ZMod 859279) ≠ 0 := by decide
theorem hpExp859279 : ¬ 859279 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 859279 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp859297 : Nat.Prime 859297 := by norm_num
theorem hc1859297 : (K28Cubic.c1 : ZMod 859297) ≠ 0 := by decide
theorem hpExp859297 : ¬ 859297 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 859297 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp859361 : Nat.Prime 859361 := by norm_num
theorem hc1859361 : (K28Cubic.c1 : ZMod 859361) ≠ 0 := by decide
theorem hpExp859361 : ¬ 859361 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 859361 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp859373 : Nat.Prime 859373 := by norm_num
theorem hc1859373 : (K28Cubic.c1 : ZMod 859373) ≠ 0 := by decide
theorem hpExp859373 : ¬ 859373 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 859373 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp859381 : Nat.Prime 859381 := by norm_num
theorem hc1859381 : (K28Cubic.c1 : ZMod 859381) ≠ 0 := by decide
theorem hpExp859381 : ¬ 859381 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 859381 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp859393 : Nat.Prime 859393 := by norm_num
theorem hc1859393 : (K28Cubic.c1 : ZMod 859393) ≠ 0 := by decide
theorem hpExp859393 : ¬ 859393 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 859393 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp859423 : Nat.Prime 859423 := by norm_num
theorem hc1859423 : (K28Cubic.c1 : ZMod 859423) ≠ 0 := by decide
theorem hpExp859423 : ¬ 859423 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 859423 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp859447 : Nat.Prime 859447 := by norm_num
theorem hc1859447 : (K28Cubic.c1 : ZMod 859447) ≠ 0 := by decide
theorem hpExp859447 : ¬ 859447 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 859447 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp859459 : Nat.Prime 859459 := by norm_num
theorem hc1859459 : (K28Cubic.c1 : ZMod 859459) ≠ 0 := by decide
theorem hpExp859459 : ¬ 859459 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 859459 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp859493 : Nat.Prime 859493 := by norm_num
theorem hc1859493 : (K28Cubic.c1 : ZMod 859493) ≠ 0 := by decide
theorem hpExp859493 : ¬ 859493 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 859493 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp859513 : Nat.Prime 859513 := by norm_num
theorem hc1859513 : (K28Cubic.c1 : ZMod 859513) ≠ 0 := by decide
theorem hpExp859513 : ¬ 859513 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 859513 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp859553 : Nat.Prime 859553 := by norm_num
theorem hc1859553 : (K28Cubic.c1 : ZMod 859553) ≠ 0 := by decide
theorem hpExp859553 : ¬ 859553 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 859553 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp859559 : Nat.Prime 859559 := by norm_num
theorem hc1859559 : (K28Cubic.c1 : ZMod 859559) ≠ 0 := by decide
theorem hpExp859559 : ¬ 859559 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 859559 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp859561 : Nat.Prime 859561 := by norm_num
theorem hc1859561 : (K28Cubic.c1 : ZMod 859561) ≠ 0 := by decide
theorem hpExp859561 : ¬ 859561 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 859561 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp859567 : Nat.Prime 859567 := by norm_num
theorem hc1859567 : (K28Cubic.c1 : ZMod 859567) ≠ 0 := by decide
theorem hpExp859567 : ¬ 859567 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 859567 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp859601 : Nat.Prime 859601 := by norm_num
theorem hc1859601 : (K28Cubic.c1 : ZMod 859601) ≠ 0 := by decide
theorem hpExp859601 : ¬ 859601 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 859601 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp859619 : Nat.Prime 859619 := by norm_num
theorem hc1859619 : (K28Cubic.c1 : ZMod 859619) ≠ 0 := by decide
theorem hpExp859619 : ¬ 859619 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 859619 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp859667 : Nat.Prime 859667 := by norm_num
theorem hc1859667 : (K28Cubic.c1 : ZMod 859667) ≠ 0 := by decide
theorem hpExp859667 : ¬ 859667 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 859667 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp859669 : Nat.Prime 859669 := by norm_num
theorem hc1859669 : (K28Cubic.c1 : ZMod 859669) ≠ 0 := by decide
theorem hpExp859669 : ¬ 859669 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 859669 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp859681 : Nat.Prime 859681 := by norm_num
theorem hc1859681 : (K28Cubic.c1 : ZMod 859681) ≠ 0 := by decide
theorem hpExp859681 : ¬ 859681 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 859681 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp859799 : Nat.Prime 859799 := by norm_num
theorem hc1859799 : (K28Cubic.c1 : ZMod 859799) ≠ 0 := by decide
theorem hpExp859799 : ¬ 859799 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 859799 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp859801 : Nat.Prime 859801 := by norm_num
theorem hc1859801 : (K28Cubic.c1 : ZMod 859801) ≠ 0 := by decide
theorem hpExp859801 : ¬ 859801 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 859801 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp859849 : Nat.Prime 859849 := by norm_num
theorem hc1859849 : (K28Cubic.c1 : ZMod 859849) ≠ 0 := by decide
theorem hpExp859849 : ¬ 859849 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 859849 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp859861 : Nat.Prime 859861 := by norm_num
theorem hc1859861 : (K28Cubic.c1 : ZMod 859861) ≠ 0 := by decide
theorem hpExp859861 : ¬ 859861 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 859861 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp859891 : Nat.Prime 859891 := by norm_num
theorem hc1859891 : (K28Cubic.c1 : ZMod 859891) ≠ 0 := by decide
theorem hpExp859891 : ¬ 859891 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 859891 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp859913 : Nat.Prime 859913 := by norm_num
theorem hc1859913 : (K28Cubic.c1 : ZMod 859913) ≠ 0 := by decide
theorem hpExp859913 : ¬ 859913 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 859913 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp859919 : Nat.Prime 859919 := by norm_num
theorem hc1859919 : (K28Cubic.c1 : ZMod 859919) ≠ 0 := by decide
theorem hpExp859919 : ¬ 859919 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 859919 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp859927 : Nat.Prime 859927 := by norm_num
theorem hc1859927 : (K28Cubic.c1 : ZMod 859927) ≠ 0 := by decide
theorem hpExp859927 : ¬ 859927 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 859927 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp859933 : Nat.Prime 859933 := by norm_num
theorem hc1859933 : (K28Cubic.c1 : ZMod 859933) ≠ 0 := by decide
theorem hpExp859933 : ¬ 859933 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 859933 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp859973 : Nat.Prime 859973 := by norm_num
theorem hc1859973 : (K28Cubic.c1 : ZMod 859973) ≠ 0 := by decide
theorem hpExp859973 : ¬ 859973 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 859973 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp859981 : Nat.Prime 859981 := by norm_num
theorem hc1859981 : (K28Cubic.c1 : ZMod 859981) ≠ 0 := by decide
theorem hpExp859981 : ¬ 859981 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 859981 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp860009 : Nat.Prime 860009 := by norm_num
theorem hc1860009 : (K28Cubic.c1 : ZMod 860009) ≠ 0 := by decide
theorem hpExp860009 : ¬ 860009 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 860009 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp860011 : Nat.Prime 860011 := by norm_num
theorem hc1860011 : (K28Cubic.c1 : ZMod 860011) ≠ 0 := by decide
theorem hpExp860011 : ¬ 860011 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 860011 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp860071 : Nat.Prime 860071 := by norm_num
theorem hc1860071 : (K28Cubic.c1 : ZMod 860071) ≠ 0 := by decide
theorem hpExp860071 : ¬ 860071 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 860071 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp860077 : Nat.Prime 860077 := by norm_num
theorem hc1860077 : (K28Cubic.c1 : ZMod 860077) ≠ 0 := by decide
theorem hpExp860077 : ¬ 860077 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 860077 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp860089 : Nat.Prime 860089 := by norm_num
theorem hc1860089 : (K28Cubic.c1 : ZMod 860089) ≠ 0 := by decide
theorem hpExp860089 : ¬ 860089 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 860089 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp860113 : Nat.Prime 860113 := by norm_num
theorem hc1860113 : (K28Cubic.c1 : ZMod 860113) ≠ 0 := by decide
theorem hpExp860113 : ¬ 860113 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 860113 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp860257 : Nat.Prime 860257 := by norm_num
theorem hc1860257 : (K28Cubic.c1 : ZMod 860257) ≠ 0 := by decide
theorem hpExp860257 : ¬ 860257 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 860257 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp860291 : Nat.Prime 860291 := by norm_num
theorem hc1860291 : (K28Cubic.c1 : ZMod 860291) ≠ 0 := by decide
theorem hpExp860291 : ¬ 860291 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 860291 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp860311 : Nat.Prime 860311 := by norm_num
theorem hc1860311 : (K28Cubic.c1 : ZMod 860311) ≠ 0 := by decide
theorem hpExp860311 : ¬ 860311 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 860311 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp860323 : Nat.Prime 860323 := by norm_num
theorem hc1860323 : (K28Cubic.c1 : ZMod 860323) ≠ 0 := by decide
theorem hpExp860323 : ¬ 860323 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 860323 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp860351 : Nat.Prime 860351 := by norm_num
theorem hc1860351 : (K28Cubic.c1 : ZMod 860351) ≠ 0 := by decide
theorem hpExp860351 : ¬ 860351 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 860351 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp860357 : Nat.Prime 860357 := by norm_num
theorem hc1860357 : (K28Cubic.c1 : ZMod 860357) ≠ 0 := by decide
theorem hpExp860357 : ¬ 860357 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 860357 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp860369 : Nat.Prime 860369 := by norm_num
theorem hc1860369 : (K28Cubic.c1 : ZMod 860369) ≠ 0 := by decide
theorem hpExp860369 : ¬ 860369 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 860369 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp860381 : Nat.Prime 860381 := by norm_num
theorem hc1860381 : (K28Cubic.c1 : ZMod 860381) ≠ 0 := by decide
theorem hpExp860381 : ¬ 860381 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 860381 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp860383 : Nat.Prime 860383 := by norm_num
theorem hc1860383 : (K28Cubic.c1 : ZMod 860383) ≠ 0 := by decide
theorem hpExp860383 : ¬ 860383 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 860383 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp860399 : Nat.Prime 860399 := by norm_num
theorem hc1860399 : (K28Cubic.c1 : ZMod 860399) ≠ 0 := by decide
theorem hpExp860399 : ¬ 860399 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 860399 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp860417 : Nat.Prime 860417 := by norm_num
theorem hc1860417 : (K28Cubic.c1 : ZMod 860417) ≠ 0 := by decide
theorem hpExp860417 : ¬ 860417 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 860417 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp860423 : Nat.Prime 860423 := by norm_num
theorem hc1860423 : (K28Cubic.c1 : ZMod 860423) ≠ 0 := by decide
theorem hpExp860423 : ¬ 860423 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 860423 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp860441 : Nat.Prime 860441 := by norm_num
theorem hc1860441 : (K28Cubic.c1 : ZMod 860441) ≠ 0 := by decide
theorem hpExp860441 : ¬ 860441 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 860441 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp860479 : Nat.Prime 860479 := by norm_num
theorem hc1860479 : (K28Cubic.c1 : ZMod 860479) ≠ 0 := by decide
theorem hpExp860479 : ¬ 860479 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 860479 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp860501 : Nat.Prime 860501 := by norm_num
theorem hc1860501 : (K28Cubic.c1 : ZMod 860501) ≠ 0 := by decide
theorem hpExp860501 : ¬ 860501 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 860501 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp860507 : Nat.Prime 860507 := by norm_num
theorem hc1860507 : (K28Cubic.c1 : ZMod 860507) ≠ 0 := by decide
theorem hpExp860507 : ¬ 860507 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 860507 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp860533 : Nat.Prime 860533 := by norm_num
theorem hc1860533 : (K28Cubic.c1 : ZMod 860533) ≠ 0 := by decide
theorem hpExp860533 : ¬ 860533 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 860533 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp860543 : Nat.Prime 860543 := by norm_num
theorem hc1860543 : (K28Cubic.c1 : ZMod 860543) ≠ 0 := by decide
theorem hpExp860543 : ¬ 860543 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 860543 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp860569 : Nat.Prime 860569 := by norm_num
theorem hc1860569 : (K28Cubic.c1 : ZMod 860569) ≠ 0 := by decide
theorem hpExp860569 : ¬ 860569 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 860569 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp860579 : Nat.Prime 860579 := by norm_num
theorem hc1860579 : (K28Cubic.c1 : ZMod 860579) ≠ 0 := by decide
theorem hpExp860579 : ¬ 860579 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 860579 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp860581 : Nat.Prime 860581 := by norm_num
theorem hc1860581 : (K28Cubic.c1 : ZMod 860581) ≠ 0 := by decide
theorem hpExp860581 : ¬ 860581 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 860581 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp860593 : Nat.Prime 860593 := by norm_num
theorem hc1860593 : (K28Cubic.c1 : ZMod 860593) ≠ 0 := by decide
theorem hpExp860593 : ¬ 860593 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 860593 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp860599 : Nat.Prime 860599 := by norm_num
theorem hc1860599 : (K28Cubic.c1 : ZMod 860599) ≠ 0 := by decide
theorem hpExp860599 : ¬ 860599 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 860599 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp860609 : Nat.Prime 860609 := by norm_num
theorem hc1860609 : (K28Cubic.c1 : ZMod 860609) ≠ 0 := by decide
theorem hpExp860609 : ¬ 860609 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 860609 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp860647 : Nat.Prime 860647 := by norm_num
theorem hc1860647 : (K28Cubic.c1 : ZMod 860647) ≠ 0 := by decide
theorem hpExp860647 : ¬ 860647 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 860647 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp860663 : Nat.Prime 860663 := by norm_num
theorem hc1860663 : (K28Cubic.c1 : ZMod 860663) ≠ 0 := by decide
theorem hpExp860663 : ¬ 860663 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 860663 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp860689 : Nat.Prime 860689 := by norm_num
theorem hc1860689 : (K28Cubic.c1 : ZMod 860689) ≠ 0 := by decide
theorem hpExp860689 : ¬ 860689 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 860689 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp860701 : Nat.Prime 860701 := by norm_num
theorem hc1860701 : (K28Cubic.c1 : ZMod 860701) ≠ 0 := by decide
theorem hpExp860701 : ¬ 860701 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 860701 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp860747 : Nat.Prime 860747 := by norm_num
theorem hc1860747 : (K28Cubic.c1 : ZMod 860747) ≠ 0 := by decide
theorem hpExp860747 : ¬ 860747 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 860747 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp860753 : Nat.Prime 860753 := by norm_num
theorem hc1860753 : (K28Cubic.c1 : ZMod 860753) ≠ 0 := by decide
theorem hpExp860753 : ¬ 860753 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 860753 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp860759 : Nat.Prime 860759 := by norm_num
theorem hc1860759 : (K28Cubic.c1 : ZMod 860759) ≠ 0 := by decide
theorem hpExp860759 : ¬ 860759 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 860759 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp860779 : Nat.Prime 860779 := by norm_num
theorem hc1860779 : (K28Cubic.c1 : ZMod 860779) ≠ 0 := by decide
theorem hpExp860779 : ¬ 860779 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 860779 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp860813 : Nat.Prime 860813 := by norm_num
theorem hc1860813 : (K28Cubic.c1 : ZMod 860813) ≠ 0 := by decide
theorem hpExp860813 : ¬ 860813 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 860813 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp860843 : Nat.Prime 860843 := by norm_num
theorem hc1860843 : (K28Cubic.c1 : ZMod 860843) ≠ 0 := by decide
theorem hpExp860843 : ¬ 860843 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 860843 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp860861 : Nat.Prime 860861 := by norm_num
theorem hc1860861 : (K28Cubic.c1 : ZMod 860861) ≠ 0 := by decide
theorem hpExp860861 : ¬ 860861 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 860861 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp860887 : Nat.Prime 860887 := by norm_num
theorem hc1860887 : (K28Cubic.c1 : ZMod 860887) ≠ 0 := by decide
theorem hpExp860887 : ¬ 860887 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 860887 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp860891 : Nat.Prime 860891 := by norm_num
theorem hc1860891 : (K28Cubic.c1 : ZMod 860891) ≠ 0 := by decide
theorem hpExp860891 : ¬ 860891 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 860891 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp860911 : Nat.Prime 860911 := by norm_num
theorem hc1860911 : (K28Cubic.c1 : ZMod 860911) ≠ 0 := by decide
theorem hpExp860911 : ¬ 860911 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 860911 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp860929 : Nat.Prime 860929 := by norm_num
theorem hc1860929 : (K28Cubic.c1 : ZMod 860929) ≠ 0 := by decide
theorem hpExp860929 : ¬ 860929 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 860929 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp860941 : Nat.Prime 860941 := by norm_num
theorem hc1860941 : (K28Cubic.c1 : ZMod 860941) ≠ 0 := by decide
theorem hpExp860941 : ¬ 860941 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 860941 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp860957 : Nat.Prime 860957 := by norm_num
theorem hc1860957 : (K28Cubic.c1 : ZMod 860957) ≠ 0 := by decide
theorem hpExp860957 : ¬ 860957 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 860957 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp860969 : Nat.Prime 860969 := by norm_num
theorem hc1860969 : (K28Cubic.c1 : ZMod 860969) ≠ 0 := by decide
theorem hpExp860969 : ¬ 860969 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 860969 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp860971 : Nat.Prime 860971 := by norm_num
theorem hc1860971 : (K28Cubic.c1 : ZMod 860971) ≠ 0 := by decide
theorem hpExp860971 : ¬ 860971 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 860971 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp861001 : Nat.Prime 861001 := by norm_num
theorem hc1861001 : (K28Cubic.c1 : ZMod 861001) ≠ 0 := by decide
theorem hpExp861001 : ¬ 861001 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 861001 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp861013 : Nat.Prime 861013 := by norm_num
theorem hc1861013 : (K28Cubic.c1 : ZMod 861013) ≠ 0 := by decide
theorem hpExp861013 : ¬ 861013 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 861013 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp861031 : Nat.Prime 861031 := by norm_num
theorem hc1861031 : (K28Cubic.c1 : ZMod 861031) ≠ 0 := by decide
theorem hpExp861031 : ¬ 861031 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 861031 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp861043 : Nat.Prime 861043 := by norm_num
theorem hc1861043 : (K28Cubic.c1 : ZMod 861043) ≠ 0 := by decide
theorem hpExp861043 : ¬ 861043 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 861043 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp861053 : Nat.Prime 861053 := by norm_num
theorem hc1861053 : (K28Cubic.c1 : ZMod 861053) ≠ 0 := by decide
theorem hpExp861053 : ¬ 861053 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 861053 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp861059 : Nat.Prime 861059 := by norm_num
theorem hc1861059 : (K28Cubic.c1 : ZMod 861059) ≠ 0 := by decide
theorem hpExp861059 : ¬ 861059 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 861059 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp861079 : Nat.Prime 861079 := by norm_num
theorem hc1861079 : (K28Cubic.c1 : ZMod 861079) ≠ 0 := by decide
theorem hpExp861079 : ¬ 861079 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 861079 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp861083 : Nat.Prime 861083 := by norm_num
theorem hc1861083 : (K28Cubic.c1 : ZMod 861083) ≠ 0 := by decide
theorem hpExp861083 : ¬ 861083 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 861083 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp861109 : Nat.Prime 861109 := by norm_num
theorem hc1861109 : (K28Cubic.c1 : ZMod 861109) ≠ 0 := by decide
theorem hpExp861109 : ¬ 861109 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 861109 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp861121 : Nat.Prime 861121 := by norm_num
theorem hc1861121 : (K28Cubic.c1 : ZMod 861121) ≠ 0 := by decide
theorem hpExp861121 : ¬ 861121 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 861121 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp861163 : Nat.Prime 861163 := by norm_num
theorem hc1861163 : (K28Cubic.c1 : ZMod 861163) ≠ 0 := by decide
theorem hpExp861163 : ¬ 861163 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 861163 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp861167 : Nat.Prime 861167 := by norm_num
theorem hc1861167 : (K28Cubic.c1 : ZMod 861167) ≠ 0 := by decide
theorem hpExp861167 : ¬ 861167 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 861167 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp861191 : Nat.Prime 861191 := by norm_num
theorem hc1861191 : (K28Cubic.c1 : ZMod 861191) ≠ 0 := by decide
theorem hpExp861191 : ¬ 861191 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 861191 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp861199 : Nat.Prime 861199 := by norm_num
theorem hc1861199 : (K28Cubic.c1 : ZMod 861199) ≠ 0 := by decide
theorem hpExp861199 : ¬ 861199 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 861199 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp861221 : Nat.Prime 861221 := by norm_num
theorem hc1861221 : (K28Cubic.c1 : ZMod 861221) ≠ 0 := by decide
theorem hpExp861221 : ¬ 861221 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 861221 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp861239 : Nat.Prime 861239 := by norm_num
theorem hc1861239 : (K28Cubic.c1 : ZMod 861239) ≠ 0 := by decide
theorem hpExp861239 : ¬ 861239 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 861239 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp861293 : Nat.Prime 861293 := by norm_num
theorem hc1861293 : (K28Cubic.c1 : ZMod 861293) ≠ 0 := by decide
theorem hpExp861293 : ¬ 861293 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 861293 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp861299 : Nat.Prime 861299 := by norm_num
theorem hc1861299 : (K28Cubic.c1 : ZMod 861299) ≠ 0 := by decide
theorem hpExp861299 : ¬ 861299 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 861299 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp861317 : Nat.Prime 861317 := by norm_num
theorem hc1861317 : (K28Cubic.c1 : ZMod 861317) ≠ 0 := by decide
theorem hpExp861317 : ¬ 861317 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 861317 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp861353 : Nat.Prime 861353 := by norm_num
theorem hc1861353 : (K28Cubic.c1 : ZMod 861353) ≠ 0 := by decide
theorem hpExp861353 : ¬ 861353 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 861353 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp861361 : Nat.Prime 861361 := by norm_num
theorem hc1861361 : (K28Cubic.c1 : ZMod 861361) ≠ 0 := by decide
theorem hpExp861361 : ¬ 861361 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 861361 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp861391 : Nat.Prime 861391 := by norm_num
theorem hc1861391 : (K28Cubic.c1 : ZMod 861391) ≠ 0 := by decide
theorem hpExp861391 : ¬ 861391 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 861391 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp861433 : Nat.Prime 861433 := by norm_num
theorem hc1861433 : (K28Cubic.c1 : ZMod 861433) ≠ 0 := by decide
theorem hpExp861433 : ¬ 861433 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 861433 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp861437 : Nat.Prime 861437 := by norm_num
theorem hc1861437 : (K28Cubic.c1 : ZMod 861437) ≠ 0 := by decide
theorem hpExp861437 : ¬ 861437 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 861437 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp861439 : Nat.Prime 861439 := by norm_num
theorem hc1861439 : (K28Cubic.c1 : ZMod 861439) ≠ 0 := by decide
theorem hpExp861439 : ¬ 861439 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 861439 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp861499 : Nat.Prime 861499 := by norm_num
theorem hc1861499 : (K28Cubic.c1 : ZMod 861499) ≠ 0 := by decide
theorem hpExp861499 : ¬ 861499 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 861499 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp861541 : Nat.Prime 861541 := by norm_num
theorem hc1861541 : (K28Cubic.c1 : ZMod 861541) ≠ 0 := by decide
theorem hpExp861541 : ¬ 861541 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 861541 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp861547 : Nat.Prime 861547 := by norm_num
theorem hc1861547 : (K28Cubic.c1 : ZMod 861547) ≠ 0 := by decide
theorem hpExp861547 : ¬ 861547 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 861547 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp861551 : Nat.Prime 861551 := by norm_num
theorem hc1861551 : (K28Cubic.c1 : ZMod 861551) ≠ 0 := by decide
theorem hpExp861551 : ¬ 861551 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 861551 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp861559 : Nat.Prime 861559 := by norm_num
theorem hc1861559 : (K28Cubic.c1 : ZMod 861559) ≠ 0 := by decide
theorem hpExp861559 : ¬ 861559 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 861559 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp861563 : Nat.Prime 861563 := by norm_num
theorem hc1861563 : (K28Cubic.c1 : ZMod 861563) ≠ 0 := by decide
theorem hpExp861563 : ¬ 861563 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 861563 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp861571 : Nat.Prime 861571 := by norm_num
theorem hc1861571 : (K28Cubic.c1 : ZMod 861571) ≠ 0 := by decide
theorem hpExp861571 : ¬ 861571 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 861571 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp861599 : Nat.Prime 861599 := by norm_num
theorem hc1861599 : (K28Cubic.c1 : ZMod 861599) ≠ 0 := by decide
theorem hpExp861599 : ¬ 861599 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 861599 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp861613 : Nat.Prime 861613 := by norm_num
theorem hc1861613 : (K28Cubic.c1 : ZMod 861613) ≠ 0 := by decide
theorem hpExp861613 : ¬ 861613 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 861613 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp861701 : Nat.Prime 861701 := by norm_num
theorem hc1861701 : (K28Cubic.c1 : ZMod 861701) ≠ 0 := by decide
theorem hpExp861701 : ¬ 861701 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 861701 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp861703 : Nat.Prime 861703 := by norm_num
theorem hc1861703 : (K28Cubic.c1 : ZMod 861703) ≠ 0 := by decide
theorem hpExp861703 : ¬ 861703 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 861703 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp861719 : Nat.Prime 861719 := by norm_num
theorem hc1861719 : (K28Cubic.c1 : ZMod 861719) ≠ 0 := by decide
theorem hpExp861719 : ¬ 861719 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 861719 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp861739 : Nat.Prime 861739 := by norm_num
theorem hc1861739 : (K28Cubic.c1 : ZMod 861739) ≠ 0 := by decide
theorem hpExp861739 : ¬ 861739 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 861739 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp861743 : Nat.Prime 861743 := by norm_num
theorem hc1861743 : (K28Cubic.c1 : ZMod 861743) ≠ 0 := by decide
theorem hpExp861743 : ¬ 861743 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 861743 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp861761 : Nat.Prime 861761 := by norm_num
theorem hc1861761 : (K28Cubic.c1 : ZMod 861761) ≠ 0 := by decide
theorem hpExp861761 : ¬ 861761 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 861761 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp861797 : Nat.Prime 861797 := by norm_num
theorem hc1861797 : (K28Cubic.c1 : ZMod 861797) ≠ 0 := by decide
theorem hpExp861797 : ¬ 861797 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 861797 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp861799 : Nat.Prime 861799 := by norm_num
theorem hc1861799 : (K28Cubic.c1 : ZMod 861799) ≠ 0 := by decide
theorem hpExp861799 : ¬ 861799 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 861799 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp861803 : Nat.Prime 861803 := by norm_num
theorem hc1861803 : (K28Cubic.c1 : ZMod 861803) ≠ 0 := by decide
theorem hpExp861803 : ¬ 861803 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 861803 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp861823 : Nat.Prime 861823 := by norm_num
theorem hc1861823 : (K28Cubic.c1 : ZMod 861823) ≠ 0 := by decide
theorem hpExp861823 : ¬ 861823 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 861823 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp861829 : Nat.Prime 861829 := by norm_num
theorem hc1861829 : (K28Cubic.c1 : ZMod 861829) ≠ 0 := by decide
theorem hpExp861829 : ¬ 861829 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 861829 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp861853 : Nat.Prime 861853 := by norm_num
theorem hc1861853 : (K28Cubic.c1 : ZMod 861853) ≠ 0 := by decide
theorem hpExp861853 : ¬ 861853 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 861853 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp861857 : Nat.Prime 861857 := by norm_num
theorem hc1861857 : (K28Cubic.c1 : ZMod 861857) ≠ 0 := by decide
theorem hpExp861857 : ¬ 861857 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 861857 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp861901 : Nat.Prime 861901 := by norm_num
theorem hc1861901 : (K28Cubic.c1 : ZMod 861901) ≠ 0 := by decide
theorem hpExp861901 : ¬ 861901 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 861901 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp861907 : Nat.Prime 861907 := by norm_num
theorem hc1861907 : (K28Cubic.c1 : ZMod 861907) ≠ 0 := by decide
theorem hpExp861907 : ¬ 861907 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 861907 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp861929 : Nat.Prime 861929 := by norm_num
theorem hc1861929 : (K28Cubic.c1 : ZMod 861929) ≠ 0 := by decide
theorem hpExp861929 : ¬ 861929 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 861929 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp861937 : Nat.Prime 861937 := by norm_num
theorem hc1861937 : (K28Cubic.c1 : ZMod 861937) ≠ 0 := by decide
theorem hpExp861937 : ¬ 861937 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 861937 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp861941 : Nat.Prime 861941 := by norm_num
theorem hc1861941 : (K28Cubic.c1 : ZMod 861941) ≠ 0 := by decide
theorem hpExp861941 : ¬ 861941 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 861941 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp861947 : Nat.Prime 861947 := by norm_num
theorem hc1861947 : (K28Cubic.c1 : ZMod 861947) ≠ 0 := by decide
theorem hpExp861947 : ¬ 861947 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 861947 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp861977 : Nat.Prime 861977 := by norm_num
theorem hc1861977 : (K28Cubic.c1 : ZMod 861977) ≠ 0 := by decide
theorem hpExp861977 : ¬ 861977 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 861977 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp861979 : Nat.Prime 861979 := by norm_num
theorem hc1861979 : (K28Cubic.c1 : ZMod 861979) ≠ 0 := by decide
theorem hpExp861979 : ¬ 861979 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 861979 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp861997 : Nat.Prime 861997 := by norm_num
theorem hc1861997 : (K28Cubic.c1 : ZMod 861997) ≠ 0 := by decide
theorem hpExp861997 : ¬ 861997 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 861997 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp862009 : Nat.Prime 862009 := by norm_num
theorem hc1862009 : (K28Cubic.c1 : ZMod 862009) ≠ 0 := by decide
theorem hpExp862009 : ¬ 862009 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 862009 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp862013 : Nat.Prime 862013 := by norm_num
theorem hc1862013 : (K28Cubic.c1 : ZMod 862013) ≠ 0 := by decide
theorem hpExp862013 : ¬ 862013 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 862013 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp862033 : Nat.Prime 862033 := by norm_num
theorem hc1862033 : (K28Cubic.c1 : ZMod 862033) ≠ 0 := by decide
theorem hpExp862033 : ¬ 862033 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 862033 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp862097 : Nat.Prime 862097 := by norm_num
theorem hc1862097 : (K28Cubic.c1 : ZMod 862097) ≠ 0 := by decide
theorem hpExp862097 : ¬ 862097 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 862097 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp862117 : Nat.Prime 862117 := by norm_num
theorem hc1862117 : (K28Cubic.c1 : ZMod 862117) ≠ 0 := by decide
theorem hpExp862117 : ¬ 862117 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 862117 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp862123 : Nat.Prime 862123 := by norm_num
theorem hc1862123 : (K28Cubic.c1 : ZMod 862123) ≠ 0 := by decide
theorem hpExp862123 : ¬ 862123 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 862123 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp862129 : Nat.Prime 862129 := by norm_num
theorem hc1862129 : (K28Cubic.c1 : ZMod 862129) ≠ 0 := by decide
theorem hpExp862129 : ¬ 862129 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 862129 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp862139 : Nat.Prime 862139 := by norm_num
theorem hc1862139 : (K28Cubic.c1 : ZMod 862139) ≠ 0 := by decide
theorem hpExp862139 : ¬ 862139 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 862139 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp862159 : Nat.Prime 862159 := by norm_num
theorem hc1862159 : (K28Cubic.c1 : ZMod 862159) ≠ 0 := by decide
theorem hpExp862159 : ¬ 862159 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 862159 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp862181 : Nat.Prime 862181 := by norm_num
theorem hc1862181 : (K28Cubic.c1 : ZMod 862181) ≠ 0 := by decide
theorem hpExp862181 : ¬ 862181 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 862181 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp862207 : Nat.Prime 862207 := by norm_num
theorem hc1862207 : (K28Cubic.c1 : ZMod 862207) ≠ 0 := by decide
theorem hpExp862207 : ¬ 862207 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 862207 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp862259 : Nat.Prime 862259 := by norm_num
theorem hc1862259 : (K28Cubic.c1 : ZMod 862259) ≠ 0 := by decide
theorem hpExp862259 : ¬ 862259 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 862259 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp862261 : Nat.Prime 862261 := by norm_num
theorem hc1862261 : (K28Cubic.c1 : ZMod 862261) ≠ 0 := by decide
theorem hpExp862261 : ¬ 862261 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 862261 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp862273 : Nat.Prime 862273 := by norm_num
theorem hc1862273 : (K28Cubic.c1 : ZMod 862273) ≠ 0 := by decide
theorem hpExp862273 : ¬ 862273 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 862273 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp862289 : Nat.Prime 862289 := by norm_num
theorem hc1862289 : (K28Cubic.c1 : ZMod 862289) ≠ 0 := by decide
theorem hpExp862289 : ¬ 862289 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 862289 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp862297 : Nat.Prime 862297 := by norm_num
theorem hc1862297 : (K28Cubic.c1 : ZMod 862297) ≠ 0 := by decide
theorem hpExp862297 : ¬ 862297 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 862297 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp862307 : Nat.Prime 862307 := by norm_num
theorem hc1862307 : (K28Cubic.c1 : ZMod 862307) ≠ 0 := by decide
theorem hpExp862307 : ¬ 862307 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 862307 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp862319 : Nat.Prime 862319 := by norm_num
theorem hc1862319 : (K28Cubic.c1 : ZMod 862319) ≠ 0 := by decide
theorem hpExp862319 : ¬ 862319 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 862319 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp862331 : Nat.Prime 862331 := by norm_num
theorem hc1862331 : (K28Cubic.c1 : ZMod 862331) ≠ 0 := by decide
theorem hpExp862331 : ¬ 862331 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 862331 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp862343 : Nat.Prime 862343 := by norm_num
theorem hc1862343 : (K28Cubic.c1 : ZMod 862343) ≠ 0 := by decide
theorem hpExp862343 : ¬ 862343 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 862343 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp862387 : Nat.Prime 862387 := by norm_num
theorem hc1862387 : (K28Cubic.c1 : ZMod 862387) ≠ 0 := by decide
theorem hpExp862387 : ¬ 862387 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 862387 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp862409 : Nat.Prime 862409 := by norm_num
theorem hc1862409 : (K28Cubic.c1 : ZMod 862409) ≠ 0 := by decide
theorem hpExp862409 : ¬ 862409 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 862409 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp862417 : Nat.Prime 862417 := by norm_num
theorem hc1862417 : (K28Cubic.c1 : ZMod 862417) ≠ 0 := by decide
theorem hpExp862417 : ¬ 862417 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 862417 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp862423 : Nat.Prime 862423 := by norm_num
theorem hc1862423 : (K28Cubic.c1 : ZMod 862423) ≠ 0 := by decide
theorem hpExp862423 : ¬ 862423 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 862423 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp862447 : Nat.Prime 862447 := by norm_num
theorem hc1862447 : (K28Cubic.c1 : ZMod 862447) ≠ 0 := by decide
theorem hpExp862447 : ¬ 862447 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 862447 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp862483 : Nat.Prime 862483 := by norm_num
theorem hc1862483 : (K28Cubic.c1 : ZMod 862483) ≠ 0 := by decide
theorem hpExp862483 : ¬ 862483 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 862483 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp862493 : Nat.Prime 862493 := by norm_num
theorem hc1862493 : (K28Cubic.c1 : ZMod 862493) ≠ 0 := by decide
theorem hpExp862493 : ¬ 862493 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 862493 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp862553 : Nat.Prime 862553 := by norm_num
theorem hc1862553 : (K28Cubic.c1 : ZMod 862553) ≠ 0 := by decide
theorem hpExp862553 : ¬ 862553 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 862553 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp862559 : Nat.Prime 862559 := by norm_num
theorem hc1862559 : (K28Cubic.c1 : ZMod 862559) ≠ 0 := by decide
theorem hpExp862559 : ¬ 862559 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 862559 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp862567 : Nat.Prime 862567 := by norm_num
theorem hc1862567 : (K28Cubic.c1 : ZMod 862567) ≠ 0 := by decide
theorem hpExp862567 : ¬ 862567 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 862567 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block68096

/-- Raw-root certificates 68096 through 68351; original columns are stored explicitly. -/
def cert68096 : Fin 256 → RootCert := ![
  { original := ⟨68113, by norm_num⟩, p := 859057, hp := Block68096.hp859057, r := 155939, t := 388199, hrt := by decide, hc1 := Block68096.hc1859057, hpExp := Block68096.hpExp859057, ht := by decide },
  { original := ⟨68114, by norm_num⟩, p := 859057, hp := Block68096.hp859057, r := 415441, t := 131595, hrt := by decide, hc1 := Block68096.hc1859057, hpExp := Block68096.hpExp859057, ht := by decide },
  { original := ⟨68115, by norm_num⟩, p := 859081, hp := Block68096.hp859081, r := 7212, t := 369018, hrt := by decide, hc1 := Block68096.hc1859081, hpExp := Block68096.hpExp859081, ht := by decide },
  { original := ⟨68116, by norm_num⟩, p := 859093, hp := Block68096.hp859093, r := 631389, t := 188431, hrt := by decide, hc1 := Block68096.hc1859093, hpExp := Block68096.hpExp859093, ht := by decide },
  { original := ⟨68117, by norm_num⟩, p := 859109, hp := Block68096.hp859109, r := 12445, t := 279871, hrt := by decide, hc1 := Block68096.hc1859109, hpExp := Block68096.hpExp859109, ht := by decide },
  { original := ⟨68118, by norm_num⟩, p := 859109, hp := Block68096.hp859109, r := 566591, t := 809166, hrt := by decide, hc1 := Block68096.hc1859109, hpExp := Block68096.hpExp859109, ht := by decide },
  { original := ⟨68119, by norm_num⟩, p := 859109, hp := Block68096.hp859109, r := 759970, t := 629181, hrt := by decide, hc1 := Block68096.hc1859109, hpExp := Block68096.hpExp859109, ht := by decide },
  { original := ⟨68120, by norm_num⟩, p := 859121, hp := Block68096.hp859121, r := 181182, t := 470105, hrt := by decide, hc1 := Block68096.hc1859121, hpExp := Block68096.hpExp859121, ht := by decide },
  { original := ⟨68121, by norm_num⟩, p := 859181, hp := Block68096.hp859181, r := 371596, t := 80383, hrt := by decide, hc1 := Block68096.hc1859181, hpExp := Block68096.hpExp859181, ht := by decide },
  { original := ⟨68122, by norm_num⟩, p := 859213, hp := Block68096.hp859213, r := 72279, t := 492846, hrt := by decide, hc1 := Block68096.hc1859213, hpExp := Block68096.hpExp859213, ht := by decide },
  { original := ⟨68123, by norm_num⟩, p := 859213, hp := Block68096.hp859213, r := 417966, t := 754119, hrt := by decide, hc1 := Block68096.hc1859213, hpExp := Block68096.hpExp859213, ht := by decide },
  { original := ⟨68124, by norm_num⟩, p := 859213, hp := Block68096.hp859213, r := 530393, t := 471461, hrt := by decide, hc1 := Block68096.hc1859213, hpExp := Block68096.hpExp859213, ht := by decide },
  { original := ⟨68125, by norm_num⟩, p := 859223, hp := Block68096.hp859223, r := 152010, t := 422273, hrt := by decide, hc1 := Block68096.hc1859223, hpExp := Block68096.hpExp859223, ht := by decide },
  { original := ⟨68126, by norm_num⟩, p := 859223, hp := Block68096.hp859223, r := 238327, t := 81709, hrt := by decide, hc1 := Block68096.hc1859223, hpExp := Block68096.hpExp859223, ht := by decide },
  { original := ⟨68127, by norm_num⟩, p := 859223, hp := Block68096.hp859223, r := 305975, t := 355241, hrt := by decide, hc1 := Block68096.hc1859223, hpExp := Block68096.hpExp859223, ht := by decide },
  { original := ⟨68128, by norm_num⟩, p := 859249, hp := Block68096.hp859249, r := 798515, t := 601065, hrt := by decide, hc1 := Block68096.hc1859249, hpExp := Block68096.hpExp859249, ht := by decide },
  { original := ⟨68129, by norm_num⟩, p := 859259, hp := Block68096.hp859259, r := 780138, t := 115812, hrt := by decide, hc1 := Block68096.hc1859259, hpExp := Block68096.hpExp859259, ht := by decide },
  { original := ⟨68130, by norm_num⟩, p := 859267, hp := Block68096.hp859267, r := 603410, t := 29986, hrt := by decide, hc1 := Block68096.hc1859267, hpExp := Block68096.hpExp859267, ht := by decide },
  { original := ⟨68131, by norm_num⟩, p := 859273, hp := Block68096.hp859273, r := 42911, t := 294542, hrt := by decide, hc1 := Block68096.hc1859273, hpExp := Block68096.hpExp859273, ht := by decide },
  { original := ⟨68132, by norm_num⟩, p := 859277, hp := Block68096.hp859277, r := 767212, t := 820706, hrt := by decide, hc1 := Block68096.hc1859277, hpExp := Block68096.hpExp859277, ht := by decide },
  { original := ⟨68133, by norm_num⟩, p := 859279, hp := Block68096.hp859279, r := 668973, t := 605677, hrt := by decide, hc1 := Block68096.hc1859279, hpExp := Block68096.hpExp859279, ht := by decide },
  { original := ⟨68134, by norm_num⟩, p := 859297, hp := Block68096.hp859297, r := 44285, t := 387958, hrt := by decide, hc1 := Block68096.hc1859297, hpExp := Block68096.hpExp859297, ht := by decide },
  { original := ⟨68135, by norm_num⟩, p := 859361, hp := Block68096.hp859361, r := 573279, t := 294808, hrt := by decide, hc1 := Block68096.hc1859361, hpExp := Block68096.hpExp859361, ht := by decide },
  { original := ⟨68136, by norm_num⟩, p := 859373, hp := Block68096.hp859373, r := 646602, t := 524574, hrt := by decide, hc1 := Block68096.hc1859373, hpExp := Block68096.hpExp859373, ht := by decide },
  { original := ⟨68137, by norm_num⟩, p := 859381, hp := Block68096.hp859381, r := 52009, t := 752786, hrt := by decide, hc1 := Block68096.hc1859381, hpExp := Block68096.hpExp859381, ht := by decide },
  { original := ⟨68138, by norm_num⟩, p := 859393, hp := Block68096.hp859393, r := 117081, t := 786179, hrt := by decide, hc1 := Block68096.hc1859393, hpExp := Block68096.hpExp859393, ht := by decide },
  { original := ⟨68139, by norm_num⟩, p := 859423, hp := Block68096.hp859423, r := 259757, t := 490568, hrt := by decide, hc1 := Block68096.hc1859423, hpExp := Block68096.hpExp859423, ht := by decide },
  { original := ⟨68140, by norm_num⟩, p := 859447, hp := Block68096.hp859447, r := 223002, t := 264249, hrt := by decide, hc1 := Block68096.hc1859447, hpExp := Block68096.hpExp859447, ht := by decide },
  { original := ⟨68141, by norm_num⟩, p := 859459, hp := Block68096.hp859459, r := 70086, t := 832463, hrt := by decide, hc1 := Block68096.hc1859459, hpExp := Block68096.hpExp859459, ht := by decide },
  { original := ⟨68142, by norm_num⟩, p := 859493, hp := Block68096.hp859493, r := 387912, t := 817626, hrt := by decide, hc1 := Block68096.hc1859493, hpExp := Block68096.hpExp859493, ht := by decide },
  { original := ⟨68143, by norm_num⟩, p := 859493, hp := Block68096.hp859493, r := 487042, t := 408298, hrt := by decide, hc1 := Block68096.hc1859493, hpExp := Block68096.hpExp859493, ht := by decide },
  { original := ⟨68144, by norm_num⟩, p := 859493, hp := Block68096.hp859493, r := 782974, t := 493062, hrt := by decide, hc1 := Block68096.hc1859493, hpExp := Block68096.hpExp859493, ht := by decide },
  { original := ⟨68145, by norm_num⟩, p := 859513, hp := Block68096.hp859513, r := 174770, t := 605684, hrt := by decide, hc1 := Block68096.hc1859513, hpExp := Block68096.hpExp859513, ht := by decide },
  { original := ⟨68146, by norm_num⟩, p := 859553, hp := Block68096.hp859553, r := 21533, t := 164508, hrt := by decide, hc1 := Block68096.hc1859553, hpExp := Block68096.hpExp859553, ht := by decide },
  { original := ⟨68147, by norm_num⟩, p := 859553, hp := Block68096.hp859553, r := 167949, t := 205201, hrt := by decide, hc1 := Block68096.hc1859553, hpExp := Block68096.hpExp859553, ht := by decide },
  { original := ⟨68148, by norm_num⟩, p := 859553, hp := Block68096.hp859553, r := 272803, t := 489844, hrt := by decide, hc1 := Block68096.hc1859553, hpExp := Block68096.hpExp859553, ht := by decide },
  { original := ⟨68149, by norm_num⟩, p := 859559, hp := Block68096.hp859559, r := 320458, t := 478306, hrt := by decide, hc1 := Block68096.hc1859559, hpExp := Block68096.hpExp859559, ht := by decide },
  { original := ⟨68150, by norm_num⟩, p := 859561, hp := Block68096.hp859561, r := 121694, t := 701187, hrt := by decide, hc1 := Block68096.hc1859561, hpExp := Block68096.hpExp859561, ht := by decide },
  { original := ⟨68151, by norm_num⟩, p := 859561, hp := Block68096.hp859561, r := 342562, t := 285660, hrt := by decide, hc1 := Block68096.hc1859561, hpExp := Block68096.hpExp859561, ht := by decide },
  { original := ⟨68152, by norm_num⟩, p := 859561, hp := Block68096.hp859561, r := 649769, t := 732275, hrt := by decide, hc1 := Block68096.hc1859561, hpExp := Block68096.hpExp859561, ht := by decide },
  { original := ⟨68153, by norm_num⟩, p := 859567, hp := Block68096.hp859567, r := 275606, t := 822777, hrt := by decide, hc1 := Block68096.hc1859567, hpExp := Block68096.hpExp859567, ht := by decide },
  { original := ⟨68154, by norm_num⟩, p := 859601, hp := Block68096.hp859601, r := 535137, t := 715060, hrt := by decide, hc1 := Block68096.hc1859601, hpExp := Block68096.hpExp859601, ht := by decide },
  { original := ⟨68155, by norm_num⟩, p := 859619, hp := Block68096.hp859619, r := 538939, t := 767616, hrt := by decide, hc1 := Block68096.hc1859619, hpExp := Block68096.hpExp859619, ht := by decide },
  { original := ⟨68156, by norm_num⟩, p := 859667, hp := Block68096.hp859667, r := 716012, t := 52238, hrt := by decide, hc1 := Block68096.hc1859667, hpExp := Block68096.hpExp859667, ht := by decide },
  { original := ⟨68157, by norm_num⟩, p := 859669, hp := Block68096.hp859669, r := 98939, t := 324582, hrt := by decide, hc1 := Block68096.hc1859669, hpExp := Block68096.hpExp859669, ht := by decide },
  { original := ⟨68158, by norm_num⟩, p := 859669, hp := Block68096.hp859669, r := 726510, t := 10254, hrt := by decide, hc1 := Block68096.hc1859669, hpExp := Block68096.hpExp859669, ht := by decide },
  { original := ⟨68159, by norm_num⟩, p := 859669, hp := Block68096.hp859669, r := 729165, t := 524833, hrt := by decide, hc1 := Block68096.hc1859669, hpExp := Block68096.hpExp859669, ht := by decide },
  { original := ⟨68160, by norm_num⟩, p := 859681, hp := Block68096.hp859681, r := 508600, t := 715964, hrt := by decide, hc1 := Block68096.hc1859681, hpExp := Block68096.hpExp859681, ht := by decide },
  { original := ⟨68161, by norm_num⟩, p := 859799, hp := Block68096.hp859799, r := 519869, t := 427314, hrt := by decide, hc1 := Block68096.hc1859799, hpExp := Block68096.hpExp859799, ht := by decide },
  { original := ⟨68162, by norm_num⟩, p := 859801, hp := Block68096.hp859801, r := 523562, t := 553665, hrt := by decide, hc1 := Block68096.hc1859801, hpExp := Block68096.hpExp859801, ht := by decide },
  { original := ⟨68163, by norm_num⟩, p := 859849, hp := Block68096.hp859849, r := 374044, t := 423518, hrt := by decide, hc1 := Block68096.hc1859849, hpExp := Block68096.hpExp859849, ht := by decide },
  { original := ⟨68164, by norm_num⟩, p := 859861, hp := Block68096.hp859861, r := 192121, t := 671229, hrt := by decide, hc1 := Block68096.hc1859861, hpExp := Block68096.hpExp859861, ht := by decide },
  { original := ⟨68165, by norm_num⟩, p := 859891, hp := Block68096.hp859891, r := 365299, t := 120263, hrt := by decide, hc1 := Block68096.hc1859891, hpExp := Block68096.hpExp859891, ht := by decide },
  { original := ⟨68166, by norm_num⟩, p := 859913, hp := Block68096.hp859913, r := 245563, t := 306578, hrt := by decide, hc1 := Block68096.hc1859913, hpExp := Block68096.hpExp859913, ht := by decide },
  { original := ⟨68167, by norm_num⟩, p := 859919, hp := Block68096.hp859919, r := 545196, t := 40784, hrt := by decide, hc1 := Block68096.hc1859919, hpExp := Block68096.hpExp859919, ht := by decide },
  { original := ⟨68168, by norm_num⟩, p := 859927, hp := Block68096.hp859927, r := 796712, t := 826957, hrt := by decide, hc1 := Block68096.hc1859927, hpExp := Block68096.hpExp859927, ht := by decide },
  { original := ⟨68169, by norm_num⟩, p := 859933, hp := Block68096.hp859933, r := 110171, t := 750103, hrt := by decide, hc1 := Block68096.hc1859933, hpExp := Block68096.hpExp859933, ht := by decide },
  { original := ⟨68170, by norm_num⟩, p := 859973, hp := Block68096.hp859973, r := 478207, t := 15795, hrt := by decide, hc1 := Block68096.hc1859973, hpExp := Block68096.hpExp859973, ht := by decide },
  { original := ⟨68171, by norm_num⟩, p := 859981, hp := Block68096.hp859981, r := 840990, t := 525933, hrt := by decide, hc1 := Block68096.hc1859981, hpExp := Block68096.hpExp859981, ht := by decide },
  { original := ⟨68172, by norm_num⟩, p := 860009, hp := Block68096.hp860009, r := 45820, t := 708413, hrt := by decide, hc1 := Block68096.hc1860009, hpExp := Block68096.hpExp860009, ht := by decide },
  { original := ⟨68173, by norm_num⟩, p := 860011, hp := Block68096.hp860011, r := 240270, t := 821145, hrt := by decide, hc1 := Block68096.hc1860011, hpExp := Block68096.hpExp860011, ht := by decide },
  { original := ⟨68174, by norm_num⟩, p := 860071, hp := Block68096.hp860071, r := 288581, t := 793484, hrt := by decide, hc1 := Block68096.hc1860071, hpExp := Block68096.hpExp860071, ht := by decide },
  { original := ⟨68175, by norm_num⟩, p := 860077, hp := Block68096.hp860077, r := 54967, t := 439191, hrt := by decide, hc1 := Block68096.hc1860077, hpExp := Block68096.hpExp860077, ht := by decide },
  { original := ⟨68176, by norm_num⟩, p := 860077, hp := Block68096.hp860077, r := 180553, t := 251407, hrt := by decide, hc1 := Block68096.hc1860077, hpExp := Block68096.hpExp860077, ht := by decide },
  { original := ⟨68177, by norm_num⟩, p := 860077, hp := Block68096.hp860077, r := 821566, t := 169479, hrt := by decide, hc1 := Block68096.hc1860077, hpExp := Block68096.hpExp860077, ht := by decide },
  { original := ⟨68178, by norm_num⟩, p := 860089, hp := Block68096.hp860089, r := 537275, t := 312095, hrt := by decide, hc1 := Block68096.hc1860089, hpExp := Block68096.hpExp860089, ht := by decide },
  { original := ⟨68179, by norm_num⟩, p := 860113, hp := Block68096.hp860113, r := 464561, t := 582672, hrt := by decide, hc1 := Block68096.hc1860113, hpExp := Block68096.hpExp860113, ht := by decide },
  { original := ⟨68180, by norm_num⟩, p := 860257, hp := Block68096.hp860257, r := 707879, t := 558071, hrt := by decide, hc1 := Block68096.hc1860257, hpExp := Block68096.hpExp860257, ht := by decide },
  { original := ⟨68181, by norm_num⟩, p := 860291, hp := Block68096.hp860291, r := 691751, t := 379371, hrt := by decide, hc1 := Block68096.hc1860291, hpExp := Block68096.hpExp860291, ht := by decide },
  { original := ⟨68182, by norm_num⟩, p := 860311, hp := Block68096.hp860311, r := 672854, t := 845225, hrt := by decide, hc1 := Block68096.hc1860311, hpExp := Block68096.hpExp860311, ht := by decide },
  { original := ⟨68183, by norm_num⟩, p := 860323, hp := Block68096.hp860323, r := 458117, t := 47956, hrt := by decide, hc1 := Block68096.hc1860323, hpExp := Block68096.hpExp860323, ht := by decide },
  { original := ⟨68184, by norm_num⟩, p := 860351, hp := Block68096.hp860351, r := 406056, t := 354187, hrt := by decide, hc1 := Block68096.hc1860351, hpExp := Block68096.hpExp860351, ht := by decide },
  { original := ⟨68185, by norm_num⟩, p := 860357, hp := Block68096.hp860357, r := 220309, t := 472696, hrt := by decide, hc1 := Block68096.hc1860357, hpExp := Block68096.hpExp860357, ht := by decide },
  { original := ⟨68186, by norm_num⟩, p := 860357, hp := Block68096.hp860357, r := 569456, t := 204052, hrt := by decide, hc1 := Block68096.hc1860357, hpExp := Block68096.hpExp860357, ht := by decide },
  { original := ⟨68187, by norm_num⟩, p := 860357, hp := Block68096.hp860357, r := 571759, t := 183609, hrt := by decide, hc1 := Block68096.hc1860357, hpExp := Block68096.hpExp860357, ht := by decide },
  { original := ⟨68188, by norm_num⟩, p := 860369, hp := Block68096.hp860369, r := 586408, t := 833716, hrt := by decide, hc1 := Block68096.hc1860369, hpExp := Block68096.hpExp860369, ht := by decide },
  { original := ⟨68189, by norm_num⟩, p := 860381, hp := Block68096.hp860381, r := 83057, t := 320685, hrt := by decide, hc1 := Block68096.hc1860381, hpExp := Block68096.hpExp860381, ht := by decide },
  { original := ⟨68190, by norm_num⟩, p := 860383, hp := Block68096.hp860383, r := 254442, t := 850603, hrt := by decide, hc1 := Block68096.hc1860383, hpExp := Block68096.hpExp860383, ht := by decide },
  { original := ⟨68191, by norm_num⟩, p := 860399, hp := Block68096.hp860399, r := 336130, t := 469989, hrt := by decide, hc1 := Block68096.hc1860399, hpExp := Block68096.hpExp860399, ht := by decide },
  { original := ⟨68192, by norm_num⟩, p := 860417, hp := Block68096.hp860417, r := 371359, t := 440946, hrt := by decide, hc1 := Block68096.hc1860417, hpExp := Block68096.hpExp860417, ht := by decide },
  { original := ⟨68193, by norm_num⟩, p := 860423, hp := Block68096.hp860423, r := 773474, t := 198398, hrt := by decide, hc1 := Block68096.hc1860423, hpExp := Block68096.hpExp860423, ht := by decide },
  { original := ⟨68194, by norm_num⟩, p := 860441, hp := Block68096.hp860441, r := 277980, t := 48722, hrt := by decide, hc1 := Block68096.hc1860441, hpExp := Block68096.hpExp860441, ht := by decide },
  { original := ⟨68195, by norm_num⟩, p := 860441, hp := Block68096.hp860441, r := 310911, t := 742311, hrt := by decide, hc1 := Block68096.hc1860441, hpExp := Block68096.hpExp860441, ht := by decide },
  { original := ⟨68196, by norm_num⟩, p := 860441, hp := Block68096.hp860441, r := 524616, t := 69408, hrt := by decide, hc1 := Block68096.hc1860441, hpExp := Block68096.hpExp860441, ht := by decide },
  { original := ⟨68197, by norm_num⟩, p := 860479, hp := Block68096.hp860479, r := 2831, t := 685412, hrt := by decide, hc1 := Block68096.hc1860479, hpExp := Block68096.hpExp860479, ht := by decide },
  { original := ⟨68198, by norm_num⟩, p := 860479, hp := Block68096.hp860479, r := 210562, t := 324150, hrt := by decide, hc1 := Block68096.hc1860479, hpExp := Block68096.hpExp860479, ht := by decide },
  { original := ⟨68199, by norm_num⟩, p := 860479, hp := Block68096.hp860479, r := 836731, t := 711396, hrt := by decide, hc1 := Block68096.hc1860479, hpExp := Block68096.hpExp860479, ht := by decide },
  { original := ⟨68200, by norm_num⟩, p := 860501, hp := Block68096.hp860501, r := 177608, t := 236963, hrt := by decide, hc1 := Block68096.hc1860501, hpExp := Block68096.hpExp860501, ht := by decide },
  { original := ⟨68201, by norm_num⟩, p := 860507, hp := Block68096.hp860507, r := 730919, t := 704538, hrt := by decide, hc1 := Block68096.hc1860507, hpExp := Block68096.hpExp860507, ht := by decide },
  { original := ⟨68202, by norm_num⟩, p := 860533, hp := Block68096.hp860533, r := 614822, t := 89632, hrt := by decide, hc1 := Block68096.hc1860533, hpExp := Block68096.hpExp860533, ht := by decide },
  { original := ⟨68203, by norm_num⟩, p := 860543, hp := Block68096.hp860543, r := 39026, t := 454908, hrt := by decide, hc1 := Block68096.hc1860543, hpExp := Block68096.hpExp860543, ht := by decide },
  { original := ⟨68204, by norm_num⟩, p := 860543, hp := Block68096.hp860543, r := 266338, t := 528592, hrt := by decide, hc1 := Block68096.hc1860543, hpExp := Block68096.hpExp860543, ht := by decide },
  { original := ⟨68205, by norm_num⟩, p := 860543, hp := Block68096.hp860543, r := 814188, t := 737586, hrt := by decide, hc1 := Block68096.hc1860543, hpExp := Block68096.hpExp860543, ht := by decide },
  { original := ⟨68206, by norm_num⟩, p := 860569, hp := Block68096.hp860569, r := 150076, t := 54591, hrt := by decide, hc1 := Block68096.hc1860569, hpExp := Block68096.hpExp860569, ht := by decide },
  { original := ⟨68207, by norm_num⟩, p := 860569, hp := Block68096.hp860569, r := 212357, t := 352866, hrt := by decide, hc1 := Block68096.hc1860569, hpExp := Block68096.hpExp860569, ht := by decide },
  { original := ⟨68208, by norm_num⟩, p := 860569, hp := Block68096.hp860569, r := 835048, t := 453112, hrt := by decide, hc1 := Block68096.hc1860569, hpExp := Block68096.hpExp860569, ht := by decide },
  { original := ⟨68209, by norm_num⟩, p := 860579, hp := Block68096.hp860579, r := 191335, t := 787408, hrt := by decide, hc1 := Block68096.hc1860579, hpExp := Block68096.hpExp860579, ht := by decide },
  { original := ⟨68210, by norm_num⟩, p := 860579, hp := Block68096.hp860579, r := 802963, t := 170534, hrt := by decide, hc1 := Block68096.hc1860579, hpExp := Block68096.hpExp860579, ht := by decide },
  { original := ⟨68211, by norm_num⟩, p := 860579, hp := Block68096.hp860579, r := 833173, t := 763216, hrt := by decide, hc1 := Block68096.hc1860579, hpExp := Block68096.hpExp860579, ht := by decide },
  { original := ⟨68212, by norm_num⟩, p := 860581, hp := Block68096.hp860581, r := 545871, t := 551613, hrt := by decide, hc1 := Block68096.hc1860581, hpExp := Block68096.hpExp860581, ht := by decide },
  { original := ⟨68213, by norm_num⟩, p := 860593, hp := Block68096.hp860593, r := 132287, t := 31763, hrt := by decide, hc1 := Block68096.hc1860593, hpExp := Block68096.hpExp860593, ht := by decide },
  { original := ⟨68214, by norm_num⟩, p := 860593, hp := Block68096.hp860593, r := 653070, t := 503019, hrt := by decide, hc1 := Block68096.hc1860593, hpExp := Block68096.hpExp860593, ht := by decide },
  { original := ⟨68215, by norm_num⟩, p := 860593, hp := Block68096.hp860593, r := 821610, t := 325811, hrt := by decide, hc1 := Block68096.hc1860593, hpExp := Block68096.hpExp860593, ht := by decide },
  { original := ⟨68216, by norm_num⟩, p := 860599, hp := Block68096.hp860599, r := 96105, t := 781259, hrt := by decide, hc1 := Block68096.hc1860599, hpExp := Block68096.hpExp860599, ht := by decide },
  { original := ⟨68217, by norm_num⟩, p := 860599, hp := Block68096.hp860599, r := 508815, t := 336736, hrt := by decide, hc1 := Block68096.hc1860599, hpExp := Block68096.hpExp860599, ht := by decide },
  { original := ⟨68218, by norm_num⟩, p := 860599, hp := Block68096.hp860599, r := 751123, t := 603203, hrt := by decide, hc1 := Block68096.hc1860599, hpExp := Block68096.hpExp860599, ht := by decide },
  { original := ⟨68219, by norm_num⟩, p := 860609, hp := Block68096.hp860609, r := 239982, t := 335333, hrt := by decide, hc1 := Block68096.hc1860609, hpExp := Block68096.hpExp860609, ht := by decide },
  { original := ⟨68220, by norm_num⟩, p := 860647, hp := Block68096.hp860647, r := 319349, t := 513640, hrt := by decide, hc1 := Block68096.hc1860647, hpExp := Block68096.hpExp860647, ht := by decide },
  { original := ⟨68221, by norm_num⟩, p := 860663, hp := Block68096.hp860663, r := 74199, t := 43767, hrt := by decide, hc1 := Block68096.hc1860663, hpExp := Block68096.hpExp860663, ht := by decide },
  { original := ⟨68222, by norm_num⟩, p := 860689, hp := Block68096.hp860689, r := 123709, t := 598608, hrt := by decide, hc1 := Block68096.hc1860689, hpExp := Block68096.hpExp860689, ht := by decide },
  { original := ⟨68223, by norm_num⟩, p := 860689, hp := Block68096.hp860689, r := 234305, t := 711169, hrt := by decide, hc1 := Block68096.hc1860689, hpExp := Block68096.hpExp860689, ht := by decide },
  { original := ⟨68224, by norm_num⟩, p := 860689, hp := Block68096.hp860689, r := 616438, t := 411601, hrt := by decide, hc1 := Block68096.hc1860689, hpExp := Block68096.hpExp860689, ht := by decide },
  { original := ⟨68225, by norm_num⟩, p := 860701, hp := Block68096.hp860701, r := 251377, t := 595533, hrt := by decide, hc1 := Block68096.hc1860701, hpExp := Block68096.hpExp860701, ht := by decide },
  { original := ⟨68226, by norm_num⟩, p := 860747, hp := Block68096.hp860747, r := 339584, t := 76552, hrt := by decide, hc1 := Block68096.hc1860747, hpExp := Block68096.hpExp860747, ht := by decide },
  { original := ⟨68227, by norm_num⟩, p := 860753, hp := Block68096.hp860753, r := 559793, t := 650813, hrt := by decide, hc1 := Block68096.hc1860753, hpExp := Block68096.hpExp860753, ht := by decide },
  { original := ⟨68228, by norm_num⟩, p := 860759, hp := Block68096.hp860759, r := 376471, t := 750662, hrt := by decide, hc1 := Block68096.hc1860759, hpExp := Block68096.hpExp860759, ht := by decide },
  { original := ⟨68229, by norm_num⟩, p := 860779, hp := Block68096.hp860779, r := 356391, t := 74572, hrt := by decide, hc1 := Block68096.hc1860779, hpExp := Block68096.hpExp860779, ht := by decide },
  { original := ⟨68230, by norm_num⟩, p := 860813, hp := Block68096.hp860813, r := 371105, t := 72761, hrt := by decide, hc1 := Block68096.hc1860813, hpExp := Block68096.hpExp860813, ht := by decide },
  { original := ⟨68231, by norm_num⟩, p := 860843, hp := Block68096.hp860843, r := 14015, t := 525532, hrt := by decide, hc1 := Block68096.hc1860843, hpExp := Block68096.hpExp860843, ht := by decide },
  { original := ⟨68232, by norm_num⟩, p := 860861, hp := Block68096.hp860861, r := 754270, t := 602304, hrt := by decide, hc1 := Block68096.hc1860861, hpExp := Block68096.hpExp860861, ht := by decide },
  { original := ⟨68233, by norm_num⟩, p := 860887, hp := Block68096.hp860887, r := 58474, t := 717407, hrt := by decide, hc1 := Block68096.hc1860887, hpExp := Block68096.hpExp860887, ht := by decide },
  { original := ⟨68234, by norm_num⟩, p := 860887, hp := Block68096.hp860887, r := 214935, t := 484661, hrt := by decide, hc1 := Block68096.hc1860887, hpExp := Block68096.hpExp860887, ht := by decide },
  { original := ⟨68235, by norm_num⟩, p := 860887, hp := Block68096.hp860887, r := 717220, t := 519706, hrt := by decide, hc1 := Block68096.hc1860887, hpExp := Block68096.hpExp860887, ht := by decide },
  { original := ⟨68236, by norm_num⟩, p := 860891, hp := Block68096.hp860891, r := 448359, t := 472080, hrt := by decide, hc1 := Block68096.hc1860891, hpExp := Block68096.hpExp860891, ht := by decide },
  { original := ⟨68237, by norm_num⟩, p := 860911, hp := Block68096.hp860911, r := 245910, t := 130523, hrt := by decide, hc1 := Block68096.hc1860911, hpExp := Block68096.hpExp860911, ht := by decide },
  { original := ⟨68238, by norm_num⟩, p := 860911, hp := Block68096.hp860911, r := 718875, t := 188388, hrt := by decide, hc1 := Block68096.hc1860911, hpExp := Block68096.hpExp860911, ht := by decide },
  { original := ⟨68239, by norm_num⟩, p := 860911, hp := Block68096.hp860911, r := 725740, t := 542000, hrt := by decide, hc1 := Block68096.hc1860911, hpExp := Block68096.hpExp860911, ht := by decide },
  { original := ⟨68240, by norm_num⟩, p := 860929, hp := Block68096.hp860929, r := 252487, t := 373337, hrt := by decide, hc1 := Block68096.hc1860929, hpExp := Block68096.hpExp860929, ht := by decide },
  { original := ⟨68241, by norm_num⟩, p := 860929, hp := Block68096.hp860929, r := 584475, t := 735328, hrt := by decide, hc1 := Block68096.hc1860929, hpExp := Block68096.hpExp860929, ht := by decide },
  { original := ⟨68242, by norm_num⟩, p := 860929, hp := Block68096.hp860929, r := 713843, t := 613193, hrt := by decide, hc1 := Block68096.hc1860929, hpExp := Block68096.hpExp860929, ht := by decide },
  { original := ⟨68243, by norm_num⟩, p := 860941, hp := Block68096.hp860941, r := 54068, t := 663346, hrt := by decide, hc1 := Block68096.hc1860941, hpExp := Block68096.hpExp860941, ht := by decide },
  { original := ⟨68244, by norm_num⟩, p := 860957, hp := Block68096.hp860957, r := 11420, t := 664640, hrt := by decide, hc1 := Block68096.hc1860957, hpExp := Block68096.hpExp860957, ht := by decide },
  { original := ⟨68245, by norm_num⟩, p := 860969, hp := Block68096.hp860969, r := 579245, t := 11901, hrt := by decide, hc1 := Block68096.hc1860969, hpExp := Block68096.hpExp860969, ht := by decide },
  { original := ⟨68246, by norm_num⟩, p := 860971, hp := Block68096.hp860971, r := 338471, t := 773737, hrt := by decide, hc1 := Block68096.hc1860971, hpExp := Block68096.hpExp860971, ht := by decide },
  { original := ⟨68247, by norm_num⟩, p := 861001, hp := Block68096.hp861001, r := 161199, t := 597768, hrt := by decide, hc1 := Block68096.hc1861001, hpExp := Block68096.hpExp861001, ht := by decide },
  { original := ⟨68248, by norm_num⟩, p := 861013, hp := Block68096.hp861013, r := 276111, t := 5138, hrt := by decide, hc1 := Block68096.hc1861013, hpExp := Block68096.hpExp861013, ht := by decide },
  { original := ⟨68249, by norm_num⟩, p := 861031, hp := Block68096.hp861031, r := 319485, t := 79065, hrt := by decide, hc1 := Block68096.hc1861031, hpExp := Block68096.hpExp861031, ht := by decide },
  { original := ⟨68250, by norm_num⟩, p := 861031, hp := Block68096.hp861031, r := 778998, t := 840082, hrt := by decide, hc1 := Block68096.hc1861031, hpExp := Block68096.hpExp861031, ht := by decide },
  { original := ⟨68251, by norm_num⟩, p := 861031, hp := Block68096.hp861031, r := 820134, t := 802915, hrt := by decide, hc1 := Block68096.hc1861031, hpExp := Block68096.hpExp861031, ht := by decide },
  { original := ⟨68252, by norm_num⟩, p := 861043, hp := Block68096.hp861043, r := 164755, t := 329227, hrt := by decide, hc1 := Block68096.hc1861043, hpExp := Block68096.hpExp861043, ht := by decide },
  { original := ⟨68253, by norm_num⟩, p := 861043, hp := Block68096.hp861043, r := 396513, t := 429982, hrt := by decide, hc1 := Block68096.hc1861043, hpExp := Block68096.hpExp861043, ht := by decide },
  { original := ⟨68254, by norm_num⟩, p := 861043, hp := Block68096.hp861043, r := 625405, t := 101834, hrt := by decide, hc1 := Block68096.hc1861043, hpExp := Block68096.hpExp861043, ht := by decide },
  { original := ⟨68255, by norm_num⟩, p := 861053, hp := Block68096.hp861053, r := 161768, t := 629842, hrt := by decide, hc1 := Block68096.hc1861053, hpExp := Block68096.hpExp861053, ht := by decide },
  { original := ⟨68256, by norm_num⟩, p := 861059, hp := Block68096.hp861059, r := 815006, t := 742355, hrt := by decide, hc1 := Block68096.hc1861059, hpExp := Block68096.hpExp861059, ht := by decide },
  { original := ⟨68257, by norm_num⟩, p := 861079, hp := Block68096.hp861079, r := 592117, t := 856519, hrt := by decide, hc1 := Block68096.hc1861079, hpExp := Block68096.hpExp861079, ht := by decide },
  { original := ⟨68258, by norm_num⟩, p := 861079, hp := Block68096.hp861079, r := 602434, t := 821438, hrt := by decide, hc1 := Block68096.hc1861079, hpExp := Block68096.hpExp861079, ht := by decide },
  { original := ⟨68259, by norm_num⟩, p := 861079, hp := Block68096.hp861079, r := 761745, t := 44201, hrt := by decide, hc1 := Block68096.hc1861079, hpExp := Block68096.hpExp861079, ht := by decide },
  { original := ⟨68260, by norm_num⟩, p := 861083, hp := Block68096.hp861083, r := 18578, t := 695349, hrt := by decide, hc1 := Block68096.hc1861083, hpExp := Block68096.hpExp861083, ht := by decide },
  { original := ⟨68261, by norm_num⟩, p := 861083, hp := Block68096.hp861083, r := 131499, t := 457880, hrt := by decide, hc1 := Block68096.hc1861083, hpExp := Block68096.hpExp861083, ht := by decide },
  { original := ⟨68262, by norm_num⟩, p := 861083, hp := Block68096.hp861083, r := 173700, t := 568937, hrt := by decide, hc1 := Block68096.hc1861083, hpExp := Block68096.hpExp861083, ht := by decide },
  { original := ⟨68263, by norm_num⟩, p := 861109, hp := Block68096.hp861109, r := 82716, t := 133832, hrt := by decide, hc1 := Block68096.hc1861109, hpExp := Block68096.hpExp861109, ht := by decide },
  { original := ⟨68264, by norm_num⟩, p := 861121, hp := Block68096.hp861121, r := 182990, t := 247107, hrt := by decide, hc1 := Block68096.hc1861121, hpExp := Block68096.hpExp861121, ht := by decide },
  { original := ⟨68265, by norm_num⟩, p := 861121, hp := Block68096.hp861121, r := 285248, t := 568133, hrt := by decide, hc1 := Block68096.hc1861121, hpExp := Block68096.hpExp861121, ht := by decide },
  { original := ⟨68266, by norm_num⟩, p := 861121, hp := Block68096.hp861121, r := 427063, t := 45881, hrt := by decide, hc1 := Block68096.hc1861121, hpExp := Block68096.hpExp861121, ht := by decide },
  { original := ⟨68267, by norm_num⟩, p := 861163, hp := Block68096.hp861163, r := 272004, t := 82836, hrt := by decide, hc1 := Block68096.hc1861163, hpExp := Block68096.hpExp861163, ht := by decide },
  { original := ⟨68268, by norm_num⟩, p := 861167, hp := Block68096.hp861167, r := 482397, t := 172051, hrt := by decide, hc1 := Block68096.hc1861167, hpExp := Block68096.hpExp861167, ht := by decide },
  { original := ⟨68269, by norm_num⟩, p := 861191, hp := Block68096.hp861191, r := 720713, t := 606106, hrt := by decide, hc1 := Block68096.hc1861191, hpExp := Block68096.hpExp861191, ht := by decide },
  { original := ⟨68270, by norm_num⟩, p := 861199, hp := Block68096.hp861199, r := 521594, t := 816474, hrt := by decide, hc1 := Block68096.hc1861199, hpExp := Block68096.hpExp861199, ht := by decide },
  { original := ⟨68271, by norm_num⟩, p := 861221, hp := Block68096.hp861221, r := 78434, t := 423450, hrt := by decide, hc1 := Block68096.hc1861221, hpExp := Block68096.hpExp861221, ht := by decide },
  { original := ⟨68272, by norm_num⟩, p := 861239, hp := Block68096.hp861239, r := 166291, t := 498649, hrt := by decide, hc1 := Block68096.hc1861239, hpExp := Block68096.hpExp861239, ht := by decide },
  { original := ⟨68273, by norm_num⟩, p := 861293, hp := Block68096.hp861293, r := 249027, t := 399220, hrt := by decide, hc1 := Block68096.hc1861293, hpExp := Block68096.hpExp861293, ht := by decide },
  { original := ⟨68274, by norm_num⟩, p := 861293, hp := Block68096.hp861293, r := 563455, t := 214468, hrt := by decide, hc1 := Block68096.hc1861293, hpExp := Block68096.hpExp861293, ht := by decide },
  { original := ⟨68275, by norm_num⟩, p := 861293, hp := Block68096.hp861293, r := 594908, t := 247605, hrt := by decide, hc1 := Block68096.hc1861293, hpExp := Block68096.hpExp861293, ht := by decide },
  { original := ⟨68276, by norm_num⟩, p := 861299, hp := Block68096.hp861299, r := 748979, t := 59823, hrt := by decide, hc1 := Block68096.hc1861299, hpExp := Block68096.hpExp861299, ht := by decide },
  { original := ⟨68277, by norm_num⟩, p := 861317, hp := Block68096.hp861317, r := 220, t := 82885, hrt := by decide, hc1 := Block68096.hc1861317, hpExp := Block68096.hpExp861317, ht := by decide },
  { original := ⟨68278, by norm_num⟩, p := 861317, hp := Block68096.hp861317, r := 447668, t := 544647, hrt := by decide, hc1 := Block68096.hc1861317, hpExp := Block68096.hpExp861317, ht := by decide },
  { original := ⟨68279, by norm_num⟩, p := 861317, hp := Block68096.hp861317, r := 837541, t := 233785, hrt := by decide, hc1 := Block68096.hc1861317, hpExp := Block68096.hpExp861317, ht := by decide },
  { original := ⟨68280, by norm_num⟩, p := 861353, hp := Block68096.hp861353, r := 615877, t := 852907, hrt := by decide, hc1 := Block68096.hc1861353, hpExp := Block68096.hpExp861353, ht := by decide },
  { original := ⟨68281, by norm_num⟩, p := 861361, hp := Block68096.hp861361, r := 242512, t := 497925, hrt := by decide, hc1 := Block68096.hc1861361, hpExp := Block68096.hpExp861361, ht := by decide },
  { original := ⟨68282, by norm_num⟩, p := 861391, hp := Block68096.hp861391, r := 174831, t := 112600, hrt := by decide, hc1 := Block68096.hc1861391, hpExp := Block68096.hpExp861391, ht := by decide },
  { original := ⟨68283, by norm_num⟩, p := 861433, hp := Block68096.hp861433, r := 467006, t := 535385, hrt := by decide, hc1 := Block68096.hc1861433, hpExp := Block68096.hpExp861433, ht := by decide },
  { original := ⟨68284, by norm_num⟩, p := 861437, hp := Block68096.hp861437, r := 153727, t := 167108, hrt := by decide, hc1 := Block68096.hc1861437, hpExp := Block68096.hpExp861437, ht := by decide },
  { original := ⟨68285, by norm_num⟩, p := 861439, hp := Block68096.hp861439, r := 162301, t := 322491, hrt := by decide, hc1 := Block68096.hc1861439, hpExp := Block68096.hpExp861439, ht := by decide },
  { original := ⟨68286, by norm_num⟩, p := 861499, hp := Block68096.hp861499, r := 817181, t := 654056, hrt := by decide, hc1 := Block68096.hc1861499, hpExp := Block68096.hpExp861499, ht := by decide },
  { original := ⟨68287, by norm_num⟩, p := 861541, hp := Block68096.hp861541, r := 458037, t := 514203, hrt := by decide, hc1 := Block68096.hc1861541, hpExp := Block68096.hpExp861541, ht := by decide },
  { original := ⟨68288, by norm_num⟩, p := 861547, hp := Block68096.hp861547, r := 223716, t := 392833, hrt := by decide, hc1 := Block68096.hc1861547, hpExp := Block68096.hpExp861547, ht := by decide },
  { original := ⟨68289, by norm_num⟩, p := 861547, hp := Block68096.hp861547, r := 621922, t := 278890, hrt := by decide, hc1 := Block68096.hc1861547, hpExp := Block68096.hpExp861547, ht := by decide },
  { original := ⟨68290, by norm_num⟩, p := 861547, hp := Block68096.hp861547, r := 669975, t := 189824, hrt := by decide, hc1 := Block68096.hc1861547, hpExp := Block68096.hpExp861547, ht := by decide },
  { original := ⟨68291, by norm_num⟩, p := 861551, hp := Block68096.hp861551, r := 476203, t := 631347, hrt := by decide, hc1 := Block68096.hc1861551, hpExp := Block68096.hpExp861551, ht := by decide },
  { original := ⟨68292, by norm_num⟩, p := 861559, hp := Block68096.hp861559, r := 681318, t := 671787, hrt := by decide, hc1 := Block68096.hc1861559, hpExp := Block68096.hpExp861559, ht := by decide },
  { original := ⟨68293, by norm_num⟩, p := 861563, hp := Block68096.hp861563, r := 579770, t := 782101, hrt := by decide, hc1 := Block68096.hc1861563, hpExp := Block68096.hpExp861563, ht := by decide },
  { original := ⟨68294, by norm_num⟩, p := 861571, hp := Block68096.hp861571, r := 445810, t := 483116, hrt := by decide, hc1 := Block68096.hc1861571, hpExp := Block68096.hpExp861571, ht := by decide },
  { original := ⟨68295, by norm_num⟩, p := 861599, hp := Block68096.hp861599, r := 72092, t := 448274, hrt := by decide, hc1 := Block68096.hc1861599, hpExp := Block68096.hpExp861599, ht := by decide },
  { original := ⟨68296, by norm_num⟩, p := 861613, hp := Block68096.hp861613, r := 277973, t := 248036, hrt := by decide, hc1 := Block68096.hc1861613, hpExp := Block68096.hpExp861613, ht := by decide },
  { original := ⟨68297, by norm_num⟩, p := 861701, hp := Block68096.hp861701, r := 367399, t := 171286, hrt := by decide, hc1 := Block68096.hc1861701, hpExp := Block68096.hpExp861701, ht := by decide },
  { original := ⟨68298, by norm_num⟩, p := 861703, hp := Block68096.hp861703, r := 854347, t := 336288, hrt := by decide, hc1 := Block68096.hc1861703, hpExp := Block68096.hpExp861703, ht := by decide },
  { original := ⟨68299, by norm_num⟩, p := 861719, hp := Block68096.hp861719, r := 433896, t := 57050, hrt := by decide, hc1 := Block68096.hc1861719, hpExp := Block68096.hpExp861719, ht := by decide },
  { original := ⟨68300, by norm_num⟩, p := 861739, hp := Block68096.hp861739, r := 286355, t := 849695, hrt := by decide, hc1 := Block68096.hc1861739, hpExp := Block68096.hpExp861739, ht := by decide },
  { original := ⟨68301, by norm_num⟩, p := 861739, hp := Block68096.hp861739, r := 312255, t := 14362, hrt := by decide, hc1 := Block68096.hc1861739, hpExp := Block68096.hpExp861739, ht := by decide },
  { original := ⟨68302, by norm_num⟩, p := 861739, hp := Block68096.hp861739, r := 517742, t := 859421, hrt := by decide, hc1 := Block68096.hc1861739, hpExp := Block68096.hpExp861739, ht := by decide },
  { original := ⟨68303, by norm_num⟩, p := 861743, hp := Block68096.hp861743, r := 713380, t := 120767, hrt := by decide, hc1 := Block68096.hc1861743, hpExp := Block68096.hpExp861743, ht := by decide },
  { original := ⟨68304, by norm_num⟩, p := 861761, hp := Block68096.hp861761, r := 81192, t := 442333, hrt := by decide, hc1 := Block68096.hc1861761, hpExp := Block68096.hpExp861761, ht := by decide },
  { original := ⟨68305, by norm_num⟩, p := 861797, hp := Block68096.hp861797, r := 698838, t := 946, hrt := by decide, hc1 := Block68096.hc1861797, hpExp := Block68096.hpExp861797, ht := by decide },
  { original := ⟨68306, by norm_num⟩, p := 861799, hp := Block68096.hp861799, r := 202561, t := 608176, hrt := by decide, hc1 := Block68096.hc1861799, hpExp := Block68096.hpExp861799, ht := by decide },
  { original := ⟨68307, by norm_num⟩, p := 861803, hp := Block68096.hp861803, r := 361719, t := 716222, hrt := by decide, hc1 := Block68096.hc1861803, hpExp := Block68096.hpExp861803, ht := by decide },
  { original := ⟨68308, by norm_num⟩, p := 861823, hp := Block68096.hp861823, r := 57426, t := 596102, hrt := by decide, hc1 := Block68096.hc1861823, hpExp := Block68096.hpExp861823, ht := by decide },
  { original := ⟨68309, by norm_num⟩, p := 861829, hp := Block68096.hp861829, r := 10396, t := 35875, hrt := by decide, hc1 := Block68096.hc1861829, hpExp := Block68096.hpExp861829, ht := by decide },
  { original := ⟨68310, by norm_num⟩, p := 861853, hp := Block68096.hp861853, r := 226728, t := 497433, hrt := by decide, hc1 := Block68096.hc1861853, hpExp := Block68096.hpExp861853, ht := by decide },
  { original := ⟨68311, by norm_num⟩, p := 861857, hp := Block68096.hp861857, r := 250051, t := 417955, hrt := by decide, hc1 := Block68096.hc1861857, hpExp := Block68096.hpExp861857, ht := by decide },
  { original := ⟨68312, by norm_num⟩, p := 861901, hp := Block68096.hp861901, r := 436618, t := 558629, hrt := by decide, hc1 := Block68096.hc1861901, hpExp := Block68096.hpExp861901, ht := by decide },
  { original := ⟨68313, by norm_num⟩, p := 861901, hp := Block68096.hp861901, r := 471949, t := 261910, hrt := by decide, hc1 := Block68096.hc1861901, hpExp := Block68096.hpExp861901, ht := by decide },
  { original := ⟨68314, by norm_num⟩, p := 861901, hp := Block68096.hp861901, r := 691514, t := 41362, hrt := by decide, hc1 := Block68096.hc1861901, hpExp := Block68096.hpExp861901, ht := by decide },
  { original := ⟨68315, by norm_num⟩, p := 861907, hp := Block68096.hp861907, r := 608719, t := 538023, hrt := by decide, hc1 := Block68096.hc1861907, hpExp := Block68096.hpExp861907, ht := by decide },
  { original := ⟨68316, by norm_num⟩, p := 861929, hp := Block68096.hp861929, r := 557667, t := 16435, hrt := by decide, hc1 := Block68096.hc1861929, hpExp := Block68096.hpExp861929, ht := by decide },
  { original := ⟨68317, by norm_num⟩, p := 861937, hp := Block68096.hp861937, r := 843032, t := 428258, hrt := by decide, hc1 := Block68096.hc1861937, hpExp := Block68096.hpExp861937, ht := by decide },
  { original := ⟨68318, by norm_num⟩, p := 861941, hp := Block68096.hp861941, r := 320641, t := 139979, hrt := by decide, hc1 := Block68096.hc1861941, hpExp := Block68096.hpExp861941, ht := by decide },
  { original := ⟨68319, by norm_num⟩, p := 861941, hp := Block68096.hp861941, r := 357417, t := 797095, hrt := by decide, hc1 := Block68096.hc1861941, hpExp := Block68096.hpExp861941, ht := by decide },
  { original := ⟨68320, by norm_num⟩, p := 861941, hp := Block68096.hp861941, r := 788890, t := 786808, hrt := by decide, hc1 := Block68096.hc1861941, hpExp := Block68096.hpExp861941, ht := by decide },
  { original := ⟨68321, by norm_num⟩, p := 861947, hp := Block68096.hp861947, r := 81560, t := 480018, hrt := by decide, hc1 := Block68096.hc1861947, hpExp := Block68096.hpExp861947, ht := by decide },
  { original := ⟨68322, by norm_num⟩, p := 861977, hp := Block68096.hp861977, r := 293738, t := 581978, hrt := by decide, hc1 := Block68096.hc1861977, hpExp := Block68096.hpExp861977, ht := by decide },
  { original := ⟨68323, by norm_num⟩, p := 861979, hp := Block68096.hp861979, r := 423611, t := 264423, hrt := by decide, hc1 := Block68096.hc1861979, hpExp := Block68096.hpExp861979, ht := by decide },
  { original := ⟨68324, by norm_num⟩, p := 861997, hp := Block68096.hp861997, r := 794401, t := 577566, hrt := by decide, hc1 := Block68096.hc1861997, hpExp := Block68096.hpExp861997, ht := by decide },
  { original := ⟨68325, by norm_num⟩, p := 862009, hp := Block68096.hp862009, r := 73717, t := 616584, hrt := by decide, hc1 := Block68096.hc1862009, hpExp := Block68096.hpExp862009, ht := by decide },
  { original := ⟨68326, by norm_num⟩, p := 862013, hp := Block68096.hp862013, r := 388151, t := 713817, hrt := by decide, hc1 := Block68096.hc1862013, hpExp := Block68096.hpExp862013, ht := by decide },
  { original := ⟨68327, by norm_num⟩, p := 862013, hp := Block68096.hp862013, r := 398281, t := 346956, hrt := by decide, hc1 := Block68096.hc1862013, hpExp := Block68096.hpExp862013, ht := by decide },
  { original := ⟨68328, by norm_num⟩, p := 862013, hp := Block68096.hp862013, r := 754002, t := 663253, hrt := by decide, hc1 := Block68096.hc1862013, hpExp := Block68096.hpExp862013, ht := by decide },
  { original := ⟨68329, by norm_num⟩, p := 862033, hp := Block68096.hp862033, r := 830612, t := 22298, hrt := by decide, hc1 := Block68096.hc1862033, hpExp := Block68096.hpExp862033, ht := by decide },
  { original := ⟨68330, by norm_num⟩, p := 862097, hp := Block68096.hp862097, r := 278530, t := 503108, hrt := by decide, hc1 := Block68096.hc1862097, hpExp := Block68096.hpExp862097, ht := by decide },
  { original := ⟨68331, by norm_num⟩, p := 862117, hp := Block68096.hp862117, r := 248579, t := 730186, hrt := by decide, hc1 := Block68096.hc1862117, hpExp := Block68096.hpExp862117, ht := by decide },
  { original := ⟨68332, by norm_num⟩, p := 862123, hp := Block68096.hp862123, r := 430154, t := 525575, hrt := by decide, hc1 := Block68096.hc1862123, hpExp := Block68096.hpExp862123, ht := by decide },
  { original := ⟨68333, by norm_num⟩, p := 862123, hp := Block68096.hp862123, r := 569880, t := 506919, hrt := by decide, hc1 := Block68096.hc1862123, hpExp := Block68096.hpExp862123, ht := by decide },
  { original := ⟨68334, by norm_num⟩, p := 862123, hp := Block68096.hp862123, r := 843718, t := 691752, hrt := by decide, hc1 := Block68096.hc1862123, hpExp := Block68096.hpExp862123, ht := by decide },
  { original := ⟨68335, by norm_num⟩, p := 862129, hp := Block68096.hp862129, r := 657281, t := 409712, hrt := by decide, hc1 := Block68096.hc1862129, hpExp := Block68096.hpExp862129, ht := by decide },
  { original := ⟨68336, by norm_num⟩, p := 862129, hp := Block68096.hp862129, r := 703312, t := 129123, hrt := by decide, hc1 := Block68096.hc1862129, hpExp := Block68096.hpExp862129, ht := by decide },
  { original := ⟨68337, by norm_num⟩, p := 862129, hp := Block68096.hp862129, r := 749830, t := 323294, hrt := by decide, hc1 := Block68096.hc1862129, hpExp := Block68096.hpExp862129, ht := by decide },
  { original := ⟨68338, by norm_num⟩, p := 862139, hp := Block68096.hp862139, r := 402778, t := 46703, hrt := by decide, hc1 := Block68096.hc1862139, hpExp := Block68096.hpExp862139, ht := by decide },
  { original := ⟨68339, by norm_num⟩, p := 862159, hp := Block68096.hp862159, r := 776321, t := 68592, hrt := by decide, hc1 := Block68096.hc1862159, hpExp := Block68096.hpExp862159, ht := by decide },
  { original := ⟨68340, by norm_num⟩, p := 862181, hp := Block68096.hp862181, r := 156487, t := 353794, hrt := by decide, hc1 := Block68096.hc1862181, hpExp := Block68096.hpExp862181, ht := by decide },
  { original := ⟨68341, by norm_num⟩, p := 862181, hp := Block68096.hp862181, r := 243163, t := 198926, hrt := by decide, hc1 := Block68096.hc1862181, hpExp := Block68096.hpExp862181, ht := by decide },
  { original := ⟨68342, by norm_num⟩, p := 862181, hp := Block68096.hp862181, r := 745056, t := 309461, hrt := by decide, hc1 := Block68096.hc1862181, hpExp := Block68096.hpExp862181, ht := by decide },
  { original := ⟨68343, by norm_num⟩, p := 862207, hp := Block68096.hp862207, r := 96893, t := 303283, hrt := by decide, hc1 := Block68096.hc1862207, hpExp := Block68096.hpExp862207, ht := by decide },
  { original := ⟨68344, by norm_num⟩, p := 862259, hp := Block68096.hp862259, r := 91281, t := 151560, hrt := by decide, hc1 := Block68096.hc1862259, hpExp := Block68096.hpExp862259, ht := by decide },
  { original := ⟨68345, by norm_num⟩, p := 862261, hp := Block68096.hp862261, r := 29877, t := 290591, hrt := by decide, hc1 := Block68096.hc1862261, hpExp := Block68096.hpExp862261, ht := by decide },
  { original := ⟨68346, by norm_num⟩, p := 862273, hp := Block68096.hp862273, r := 756476, t := 26980, hrt := by decide, hc1 := Block68096.hc1862273, hpExp := Block68096.hpExp862273, ht := by decide },
  { original := ⟨68347, by norm_num⟩, p := 862289, hp := Block68096.hp862289, r := 310125, t := 717821, hrt := by decide, hc1 := Block68096.hc1862289, hpExp := Block68096.hpExp862289, ht := by decide },
  { original := ⟨68348, by norm_num⟩, p := 862297, hp := Block68096.hp862297, r := 648185, t := 738541, hrt := by decide, hc1 := Block68096.hc1862297, hpExp := Block68096.hpExp862297, ht := by decide },
  { original := ⟨68349, by norm_num⟩, p := 862307, hp := Block68096.hp862307, r := 722071, t := 114643, hrt := by decide, hc1 := Block68096.hc1862307, hpExp := Block68096.hpExp862307, ht := by decide },
  { original := ⟨68350, by norm_num⟩, p := 862319, hp := Block68096.hp862319, r := 786535, t := 529489, hrt := by decide, hc1 := Block68096.hc1862319, hpExp := Block68096.hpExp862319, ht := by decide },
  { original := ⟨68351, by norm_num⟩, p := 862319, hp := Block68096.hp862319, r := 845326, t := 445743, hrt := by decide, hc1 := Block68096.hc1862319, hpExp := Block68096.hpExp862319, ht := by decide },
  { original := ⟨68352, by norm_num⟩, p := 862319, hp := Block68096.hp862319, r := 850762, t := 749406, hrt := by decide, hc1 := Block68096.hc1862319, hpExp := Block68096.hpExp862319, ht := by decide },
  { original := ⟨68353, by norm_num⟩, p := 862331, hp := Block68096.hp862331, r := 156830, t := 698843, hrt := by decide, hc1 := Block68096.hc1862331, hpExp := Block68096.hpExp862331, ht := by decide },
  { original := ⟨68354, by norm_num⟩, p := 862331, hp := Block68096.hp862331, r := 343893, t := 217101, hrt := by decide, hc1 := Block68096.hc1862331, hpExp := Block68096.hpExp862331, ht := by decide },
  { original := ⟨68355, by norm_num⟩, p := 862331, hp := Block68096.hp862331, r := 597209, t := 808718, hrt := by decide, hc1 := Block68096.hc1862331, hpExp := Block68096.hpExp862331, ht := by decide },
  { original := ⟨68356, by norm_num⟩, p := 862343, hp := Block68096.hp862343, r := 333758, t := 3659, hrt := by decide, hc1 := Block68096.hc1862343, hpExp := Block68096.hpExp862343, ht := by decide },
  { original := ⟨68357, by norm_num⟩, p := 862387, hp := Block68096.hp862387, r := 124213, t := 296482, hrt := by decide, hc1 := Block68096.hc1862387, hpExp := Block68096.hpExp862387, ht := by decide },
  { original := ⟨68358, by norm_num⟩, p := 862409, hp := Block68096.hp862409, r := 358040, t := 642488, hrt := by decide, hc1 := Block68096.hc1862409, hpExp := Block68096.hpExp862409, ht := by decide },
  { original := ⟨68359, by norm_num⟩, p := 862417, hp := Block68096.hp862417, r := 168096, t := 91179, hrt := by decide, hc1 := Block68096.hc1862417, hpExp := Block68096.hpExp862417, ht := by decide },
  { original := ⟨68360, by norm_num⟩, p := 862423, hp := Block68096.hp862423, r := 111021, t := 795813, hrt := by decide, hc1 := Block68096.hc1862423, hpExp := Block68096.hpExp862423, ht := by decide },
  { original := ⟨68361, by norm_num⟩, p := 862423, hp := Block68096.hp862423, r := 113932, t := 665649, hrt := by decide, hc1 := Block68096.hc1862423, hpExp := Block68096.hpExp862423, ht := by decide },
  { original := ⟨68362, by norm_num⟩, p := 862423, hp := Block68096.hp862423, r := 819173, t := 263384, hrt := by decide, hc1 := Block68096.hc1862423, hpExp := Block68096.hpExp862423, ht := by decide },
  { original := ⟨68363, by norm_num⟩, p := 862447, hp := Block68096.hp862447, r := 466, t := 108714, hrt := by decide, hc1 := Block68096.hc1862447, hpExp := Block68096.hpExp862447, ht := by decide },
  { original := ⟨68364, by norm_num⟩, p := 862483, hp := Block68096.hp862483, r := 529198, t := 180584, hrt := by decide, hc1 := Block68096.hc1862483, hpExp := Block68096.hpExp862483, ht := by decide },
  { original := ⟨68365, by norm_num⟩, p := 862493, hp := Block68096.hp862493, r := 551347, t := 688535, hrt := by decide, hc1 := Block68096.hc1862493, hpExp := Block68096.hpExp862493, ht := by decide },
  { original := ⟨68366, by norm_num⟩, p := 862553, hp := Block68096.hp862553, r := 801915, t := 354408, hrt := by decide, hc1 := Block68096.hc1862553, hpExp := Block68096.hpExp862553, ht := by decide },
  { original := ⟨68367, by norm_num⟩, p := 862559, hp := Block68096.hp862559, r := 31764, t := 579499, hrt := by decide, hc1 := Block68096.hc1862559, hpExp := Block68096.hpExp862559, ht := by decide },
  { original := ⟨68368, by norm_num⟩, p := 862567, hp := Block68096.hp862567, r := 375521, t := 84621, hrt := by decide, hc1 := Block68096.hc1862567, hpExp := Block68096.hpExp862567, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime68096 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert68096 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert68096_original : CertSeq 68096 cert68096 := by intro i; fin_cases i <;> rfl

theorem cert68096_rawRoot (i : Fin 256) : rawEval (cert68096 i).p (cert68096 i).r = 0 := by
  exact cert_rawRoot (cert68096 i)

@[simp] theorem prime68096_absNorm (i : Fin 256) :
    (prime68096 i).asIdeal.absNorm = (cert68096 i).p := by
  simp [prime68096]

@[simp] theorem prime68096_inertiaDeg (i : Fin 256) :
    (prime68096 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime68096]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert68096_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert68096_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime68096_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime68096_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
