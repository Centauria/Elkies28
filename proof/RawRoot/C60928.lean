import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block60928
theorem hp763001 : Nat.Prime 763001 := by norm_num
theorem hc1763001 : (K28Cubic.c1 : ZMod 763001) ≠ 0 := by decide
theorem hpExp763001 : ¬ 763001 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 763001 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp763013 : Nat.Prime 763013 := by norm_num
theorem hc1763013 : (K28Cubic.c1 : ZMod 763013) ≠ 0 := by decide
theorem hpExp763013 : ¬ 763013 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 763013 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp763027 : Nat.Prime 763027 := by norm_num
theorem hc1763027 : (K28Cubic.c1 : ZMod 763027) ≠ 0 := by decide
theorem hpExp763027 : ¬ 763027 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 763027 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp763031 : Nat.Prime 763031 := by norm_num
theorem hc1763031 : (K28Cubic.c1 : ZMod 763031) ≠ 0 := by decide
theorem hpExp763031 : ¬ 763031 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 763031 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp763039 : Nat.Prime 763039 := by norm_num
theorem hc1763039 : (K28Cubic.c1 : ZMod 763039) ≠ 0 := by decide
theorem hpExp763039 : ¬ 763039 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 763039 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp763067 : Nat.Prime 763067 := by norm_num
theorem hc1763067 : (K28Cubic.c1 : ZMod 763067) ≠ 0 := by decide
theorem hpExp763067 : ¬ 763067 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 763067 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp763073 : Nat.Prime 763073 := by norm_num
theorem hc1763073 : (K28Cubic.c1 : ZMod 763073) ≠ 0 := by decide
theorem hpExp763073 : ¬ 763073 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 763073 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp763111 : Nat.Prime 763111 := by norm_num
theorem hc1763111 : (K28Cubic.c1 : ZMod 763111) ≠ 0 := by decide
theorem hpExp763111 : ¬ 763111 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 763111 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp763123 : Nat.Prime 763123 := by norm_num
theorem hc1763123 : (K28Cubic.c1 : ZMod 763123) ≠ 0 := by decide
theorem hpExp763123 : ¬ 763123 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 763123 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp763141 : Nat.Prime 763141 := by norm_num
theorem hc1763141 : (K28Cubic.c1 : ZMod 763141) ≠ 0 := by decide
theorem hpExp763141 : ¬ 763141 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 763141 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp763157 : Nat.Prime 763157 := by norm_num
theorem hc1763157 : (K28Cubic.c1 : ZMod 763157) ≠ 0 := by decide
theorem hpExp763157 : ¬ 763157 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 763157 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp763159 : Nat.Prime 763159 := by norm_num
theorem hc1763159 : (K28Cubic.c1 : ZMod 763159) ≠ 0 := by decide
theorem hpExp763159 : ¬ 763159 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 763159 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp763183 : Nat.Prime 763183 := by norm_num
theorem hc1763183 : (K28Cubic.c1 : ZMod 763183) ≠ 0 := by decide
theorem hpExp763183 : ¬ 763183 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 763183 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp763223 : Nat.Prime 763223 := by norm_num
theorem hc1763223 : (K28Cubic.c1 : ZMod 763223) ≠ 0 := by decide
theorem hpExp763223 : ¬ 763223 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 763223 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp763261 : Nat.Prime 763261 := by norm_num
theorem hc1763261 : (K28Cubic.c1 : ZMod 763261) ≠ 0 := by decide
theorem hpExp763261 : ¬ 763261 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 763261 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp763271 : Nat.Prime 763271 := by norm_num
theorem hc1763271 : (K28Cubic.c1 : ZMod 763271) ≠ 0 := by decide
theorem hpExp763271 : ¬ 763271 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 763271 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp763303 : Nat.Prime 763303 := by norm_num
theorem hc1763303 : (K28Cubic.c1 : ZMod 763303) ≠ 0 := by decide
theorem hpExp763303 : ¬ 763303 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 763303 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp763307 : Nat.Prime 763307 := by norm_num
theorem hc1763307 : (K28Cubic.c1 : ZMod 763307) ≠ 0 := by decide
theorem hpExp763307 : ¬ 763307 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 763307 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp763339 : Nat.Prime 763339 := by norm_num
theorem hc1763339 : (K28Cubic.c1 : ZMod 763339) ≠ 0 := by decide
theorem hpExp763339 : ¬ 763339 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 763339 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp763349 : Nat.Prime 763349 := by norm_num
theorem hc1763349 : (K28Cubic.c1 : ZMod 763349) ≠ 0 := by decide
theorem hpExp763349 : ¬ 763349 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 763349 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp763369 : Nat.Prime 763369 := by norm_num
theorem hc1763369 : (K28Cubic.c1 : ZMod 763369) ≠ 0 := by decide
theorem hpExp763369 : ¬ 763369 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 763369 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp763381 : Nat.Prime 763381 := by norm_num
theorem hc1763381 : (K28Cubic.c1 : ZMod 763381) ≠ 0 := by decide
theorem hpExp763381 : ¬ 763381 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 763381 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp763423 : Nat.Prime 763423 := by norm_num
theorem hc1763423 : (K28Cubic.c1 : ZMod 763423) ≠ 0 := by decide
theorem hpExp763423 : ¬ 763423 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 763423 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp763429 : Nat.Prime 763429 := by norm_num
theorem hc1763429 : (K28Cubic.c1 : ZMod 763429) ≠ 0 := by decide
theorem hpExp763429 : ¬ 763429 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 763429 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp763457 : Nat.Prime 763457 := by norm_num
theorem hc1763457 : (K28Cubic.c1 : ZMod 763457) ≠ 0 := by decide
theorem hpExp763457 : ¬ 763457 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 763457 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp763471 : Nat.Prime 763471 := by norm_num
theorem hc1763471 : (K28Cubic.c1 : ZMod 763471) ≠ 0 := by decide
theorem hpExp763471 : ¬ 763471 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 763471 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp763493 : Nat.Prime 763493 := by norm_num
theorem hc1763493 : (K28Cubic.c1 : ZMod 763493) ≠ 0 := by decide
theorem hpExp763493 : ¬ 763493 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 763493 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp763513 : Nat.Prime 763513 := by norm_num
theorem hc1763513 : (K28Cubic.c1 : ZMod 763513) ≠ 0 := by decide
theorem hpExp763513 : ¬ 763513 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 763513 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp763523 : Nat.Prime 763523 := by norm_num
theorem hc1763523 : (K28Cubic.c1 : ZMod 763523) ≠ 0 := by decide
theorem hpExp763523 : ¬ 763523 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 763523 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp763579 : Nat.Prime 763579 := by norm_num
theorem hc1763579 : (K28Cubic.c1 : ZMod 763579) ≠ 0 := by decide
theorem hpExp763579 : ¬ 763579 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 763579 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp763649 : Nat.Prime 763649 := by norm_num
theorem hc1763649 : (K28Cubic.c1 : ZMod 763649) ≠ 0 := by decide
theorem hpExp763649 : ¬ 763649 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 763649 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp763673 : Nat.Prime 763673 := by norm_num
theorem hc1763673 : (K28Cubic.c1 : ZMod 763673) ≠ 0 := by decide
theorem hpExp763673 : ¬ 763673 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 763673 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp763699 : Nat.Prime 763699 := by norm_num
theorem hc1763699 : (K28Cubic.c1 : ZMod 763699) ≠ 0 := by decide
theorem hpExp763699 : ¬ 763699 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 763699 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp763753 : Nat.Prime 763753 := by norm_num
theorem hc1763753 : (K28Cubic.c1 : ZMod 763753) ≠ 0 := by decide
theorem hpExp763753 : ¬ 763753 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 763753 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp763787 : Nat.Prime 763787 := by norm_num
theorem hc1763787 : (K28Cubic.c1 : ZMod 763787) ≠ 0 := by decide
theorem hpExp763787 : ¬ 763787 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 763787 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp763811 : Nat.Prime 763811 := by norm_num
theorem hc1763811 : (K28Cubic.c1 : ZMod 763811) ≠ 0 := by decide
theorem hpExp763811 : ¬ 763811 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 763811 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp763823 : Nat.Prime 763823 := by norm_num
theorem hc1763823 : (K28Cubic.c1 : ZMod 763823) ≠ 0 := by decide
theorem hpExp763823 : ¬ 763823 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 763823 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp763843 : Nat.Prime 763843 := by norm_num
theorem hc1763843 : (K28Cubic.c1 : ZMod 763843) ≠ 0 := by decide
theorem hpExp763843 : ¬ 763843 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 763843 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp763859 : Nat.Prime 763859 := by norm_num
theorem hc1763859 : (K28Cubic.c1 : ZMod 763859) ≠ 0 := by decide
theorem hpExp763859 : ¬ 763859 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 763859 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp763879 : Nat.Prime 763879 := by norm_num
theorem hc1763879 : (K28Cubic.c1 : ZMod 763879) ≠ 0 := by decide
theorem hpExp763879 : ¬ 763879 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 763879 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp763883 : Nat.Prime 763883 := by norm_num
theorem hc1763883 : (K28Cubic.c1 : ZMod 763883) ≠ 0 := by decide
theorem hpExp763883 : ¬ 763883 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 763883 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp763901 : Nat.Prime 763901 := by norm_num
theorem hc1763901 : (K28Cubic.c1 : ZMod 763901) ≠ 0 := by decide
theorem hpExp763901 : ¬ 763901 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 763901 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp763921 : Nat.Prime 763921 := by norm_num
theorem hc1763921 : (K28Cubic.c1 : ZMod 763921) ≠ 0 := by decide
theorem hpExp763921 : ¬ 763921 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 763921 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp763927 : Nat.Prime 763927 := by norm_num
theorem hc1763927 : (K28Cubic.c1 : ZMod 763927) ≠ 0 := by decide
theorem hpExp763927 : ¬ 763927 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 763927 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp763937 : Nat.Prime 763937 := by norm_num
theorem hc1763937 : (K28Cubic.c1 : ZMod 763937) ≠ 0 := by decide
theorem hpExp763937 : ¬ 763937 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 763937 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp763943 : Nat.Prime 763943 := by norm_num
theorem hc1763943 : (K28Cubic.c1 : ZMod 763943) ≠ 0 := by decide
theorem hpExp763943 : ¬ 763943 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 763943 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp763957 : Nat.Prime 763957 := by norm_num
theorem hc1763957 : (K28Cubic.c1 : ZMod 763957) ≠ 0 := by decide
theorem hpExp763957 : ¬ 763957 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 763957 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp763967 : Nat.Prime 763967 := by norm_num
theorem hc1763967 : (K28Cubic.c1 : ZMod 763967) ≠ 0 := by decide
theorem hpExp763967 : ¬ 763967 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 763967 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp763999 : Nat.Prime 763999 := by norm_num
theorem hc1763999 : (K28Cubic.c1 : ZMod 763999) ≠ 0 := by decide
theorem hpExp763999 : ¬ 763999 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 763999 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp764003 : Nat.Prime 764003 := by norm_num
theorem hc1764003 : (K28Cubic.c1 : ZMod 764003) ≠ 0 := by decide
theorem hpExp764003 : ¬ 764003 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 764003 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp764011 : Nat.Prime 764011 := by norm_num
theorem hc1764011 : (K28Cubic.c1 : ZMod 764011) ≠ 0 := by decide
theorem hpExp764011 : ¬ 764011 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 764011 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp764017 : Nat.Prime 764017 := by norm_num
theorem hc1764017 : (K28Cubic.c1 : ZMod 764017) ≠ 0 := by decide
theorem hpExp764017 : ¬ 764017 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 764017 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp764041 : Nat.Prime 764041 := by norm_num
theorem hc1764041 : (K28Cubic.c1 : ZMod 764041) ≠ 0 := by decide
theorem hpExp764041 : ¬ 764041 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 764041 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp764051 : Nat.Prime 764051 := by norm_num
theorem hc1764051 : (K28Cubic.c1 : ZMod 764051) ≠ 0 := by decide
theorem hpExp764051 : ¬ 764051 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 764051 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp764059 : Nat.Prime 764059 := by norm_num
theorem hc1764059 : (K28Cubic.c1 : ZMod 764059) ≠ 0 := by decide
theorem hpExp764059 : ¬ 764059 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 764059 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp764081 : Nat.Prime 764081 := by norm_num
theorem hc1764081 : (K28Cubic.c1 : ZMod 764081) ≠ 0 := by decide
theorem hpExp764081 : ¬ 764081 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 764081 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp764089 : Nat.Prime 764089 := by norm_num
theorem hc1764089 : (K28Cubic.c1 : ZMod 764089) ≠ 0 := by decide
theorem hpExp764089 : ¬ 764089 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 764089 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp764143 : Nat.Prime 764143 := by norm_num
theorem hc1764143 : (K28Cubic.c1 : ZMod 764143) ≠ 0 := by decide
theorem hpExp764143 : ¬ 764143 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 764143 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp764171 : Nat.Prime 764171 := by norm_num
theorem hc1764171 : (K28Cubic.c1 : ZMod 764171) ≠ 0 := by decide
theorem hpExp764171 : ¬ 764171 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 764171 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp764209 : Nat.Prime 764209 := by norm_num
theorem hc1764209 : (K28Cubic.c1 : ZMod 764209) ≠ 0 := by decide
theorem hpExp764209 : ¬ 764209 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 764209 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp764249 : Nat.Prime 764249 := by norm_num
theorem hc1764249 : (K28Cubic.c1 : ZMod 764249) ≠ 0 := by decide
theorem hpExp764249 : ¬ 764249 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 764249 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp764293 : Nat.Prime 764293 := by norm_num
theorem hc1764293 : (K28Cubic.c1 : ZMod 764293) ≠ 0 := by decide
theorem hpExp764293 : ¬ 764293 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 764293 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp764317 : Nat.Prime 764317 := by norm_num
theorem hc1764317 : (K28Cubic.c1 : ZMod 764317) ≠ 0 := by decide
theorem hpExp764317 : ¬ 764317 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 764317 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp764321 : Nat.Prime 764321 := by norm_num
theorem hc1764321 : (K28Cubic.c1 : ZMod 764321) ≠ 0 := by decide
theorem hpExp764321 : ¬ 764321 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 764321 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp764327 : Nat.Prime 764327 := by norm_num
theorem hc1764327 : (K28Cubic.c1 : ZMod 764327) ≠ 0 := by decide
theorem hpExp764327 : ¬ 764327 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 764327 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp764339 : Nat.Prime 764339 := by norm_num
theorem hc1764339 : (K28Cubic.c1 : ZMod 764339) ≠ 0 := by decide
theorem hpExp764339 : ¬ 764339 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 764339 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp764341 : Nat.Prime 764341 := by norm_num
theorem hc1764341 : (K28Cubic.c1 : ZMod 764341) ≠ 0 := by decide
theorem hpExp764341 : ¬ 764341 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 764341 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp764399 : Nat.Prime 764399 := by norm_num
theorem hc1764399 : (K28Cubic.c1 : ZMod 764399) ≠ 0 := by decide
theorem hpExp764399 : ¬ 764399 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 764399 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp764431 : Nat.Prime 764431 := by norm_num
theorem hc1764431 : (K28Cubic.c1 : ZMod 764431) ≠ 0 := by decide
theorem hpExp764431 : ¬ 764431 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 764431 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp764471 : Nat.Prime 764471 := by norm_num
theorem hc1764471 : (K28Cubic.c1 : ZMod 764471) ≠ 0 := by decide
theorem hpExp764471 : ¬ 764471 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 764471 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp764501 : Nat.Prime 764501 := by norm_num
theorem hc1764501 : (K28Cubic.c1 : ZMod 764501) ≠ 0 := by decide
theorem hpExp764501 : ¬ 764501 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 764501 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp764521 : Nat.Prime 764521 := by norm_num
theorem hc1764521 : (K28Cubic.c1 : ZMod 764521) ≠ 0 := by decide
theorem hpExp764521 : ¬ 764521 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 764521 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp764551 : Nat.Prime 764551 := by norm_num
theorem hc1764551 : (K28Cubic.c1 : ZMod 764551) ≠ 0 := by decide
theorem hpExp764551 : ¬ 764551 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 764551 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp764563 : Nat.Prime 764563 := by norm_num
theorem hc1764563 : (K28Cubic.c1 : ZMod 764563) ≠ 0 := by decide
theorem hpExp764563 : ¬ 764563 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 764563 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp764587 : Nat.Prime 764587 := by norm_num
theorem hc1764587 : (K28Cubic.c1 : ZMod 764587) ≠ 0 := by decide
theorem hpExp764587 : ¬ 764587 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 764587 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp764593 : Nat.Prime 764593 := by norm_num
theorem hc1764593 : (K28Cubic.c1 : ZMod 764593) ≠ 0 := by decide
theorem hpExp764593 : ¬ 764593 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 764593 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp764627 : Nat.Prime 764627 := by norm_num
theorem hc1764627 : (K28Cubic.c1 : ZMod 764627) ≠ 0 := by decide
theorem hpExp764627 : ¬ 764627 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 764627 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp764629 : Nat.Prime 764629 := by norm_num
theorem hc1764629 : (K28Cubic.c1 : ZMod 764629) ≠ 0 := by decide
theorem hpExp764629 : ¬ 764629 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 764629 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp764683 : Nat.Prime 764683 := by norm_num
theorem hc1764683 : (K28Cubic.c1 : ZMod 764683) ≠ 0 := by decide
theorem hpExp764683 : ¬ 764683 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 764683 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp764689 : Nat.Prime 764689 := by norm_num
theorem hc1764689 : (K28Cubic.c1 : ZMod 764689) ≠ 0 := by decide
theorem hpExp764689 : ¬ 764689 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 764689 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp764717 : Nat.Prime 764717 := by norm_num
theorem hc1764717 : (K28Cubic.c1 : ZMod 764717) ≠ 0 := by decide
theorem hpExp764717 : ¬ 764717 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 764717 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp764719 : Nat.Prime 764719 := by norm_num
theorem hc1764719 : (K28Cubic.c1 : ZMod 764719) ≠ 0 := by decide
theorem hpExp764719 : ¬ 764719 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 764719 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp764783 : Nat.Prime 764783 := by norm_num
theorem hc1764783 : (K28Cubic.c1 : ZMod 764783) ≠ 0 := by decide
theorem hpExp764783 : ¬ 764783 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 764783 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp764789 : Nat.Prime 764789 := by norm_num
theorem hc1764789 : (K28Cubic.c1 : ZMod 764789) ≠ 0 := by decide
theorem hpExp764789 : ¬ 764789 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 764789 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp764837 : Nat.Prime 764837 := by norm_num
theorem hc1764837 : (K28Cubic.c1 : ZMod 764837) ≠ 0 := by decide
theorem hpExp764837 : ¬ 764837 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 764837 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp764839 : Nat.Prime 764839 := by norm_num
theorem hc1764839 : (K28Cubic.c1 : ZMod 764839) ≠ 0 := by decide
theorem hpExp764839 : ¬ 764839 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 764839 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp764849 : Nat.Prime 764849 := by norm_num
theorem hc1764849 : (K28Cubic.c1 : ZMod 764849) ≠ 0 := by decide
theorem hpExp764849 : ¬ 764849 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 764849 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp764887 : Nat.Prime 764887 := by norm_num
theorem hc1764887 : (K28Cubic.c1 : ZMod 764887) ≠ 0 := by decide
theorem hpExp764887 : ¬ 764887 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 764887 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp764899 : Nat.Prime 764899 := by norm_num
theorem hc1764899 : (K28Cubic.c1 : ZMod 764899) ≠ 0 := by decide
theorem hpExp764899 : ¬ 764899 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 764899 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp764903 : Nat.Prime 764903 := by norm_num
theorem hc1764903 : (K28Cubic.c1 : ZMod 764903) ≠ 0 := by decide
theorem hpExp764903 : ¬ 764903 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 764903 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp764989 : Nat.Prime 764989 := by norm_num
theorem hc1764989 : (K28Cubic.c1 : ZMod 764989) ≠ 0 := by decide
theorem hpExp764989 : ¬ 764989 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 764989 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp764993 : Nat.Prime 764993 := by norm_num
theorem hc1764993 : (K28Cubic.c1 : ZMod 764993) ≠ 0 := by decide
theorem hpExp764993 : ¬ 764993 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 764993 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp764999 : Nat.Prime 764999 := by norm_num
theorem hc1764999 : (K28Cubic.c1 : ZMod 764999) ≠ 0 := by decide
theorem hpExp764999 : ¬ 764999 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 764999 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp765007 : Nat.Prime 765007 := by norm_num
theorem hc1765007 : (K28Cubic.c1 : ZMod 765007) ≠ 0 := by decide
theorem hpExp765007 : ¬ 765007 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 765007 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp765031 : Nat.Prime 765031 := by norm_num
theorem hc1765031 : (K28Cubic.c1 : ZMod 765031) ≠ 0 := by decide
theorem hpExp765031 : ¬ 765031 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 765031 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp765041 : Nat.Prime 765041 := by norm_num
theorem hc1765041 : (K28Cubic.c1 : ZMod 765041) ≠ 0 := by decide
theorem hpExp765041 : ¬ 765041 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 765041 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp765043 : Nat.Prime 765043 := by norm_num
theorem hc1765043 : (K28Cubic.c1 : ZMod 765043) ≠ 0 := by decide
theorem hpExp765043 : ¬ 765043 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 765043 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp765047 : Nat.Prime 765047 := by norm_num
theorem hc1765047 : (K28Cubic.c1 : ZMod 765047) ≠ 0 := by decide
theorem hpExp765047 : ¬ 765047 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 765047 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp765059 : Nat.Prime 765059 := by norm_num
theorem hc1765059 : (K28Cubic.c1 : ZMod 765059) ≠ 0 := by decide
theorem hpExp765059 : ¬ 765059 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 765059 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp765097 : Nat.Prime 765097 := by norm_num
theorem hc1765097 : (K28Cubic.c1 : ZMod 765097) ≠ 0 := by decide
theorem hpExp765097 : ¬ 765097 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 765097 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp765103 : Nat.Prime 765103 := by norm_num
theorem hc1765103 : (K28Cubic.c1 : ZMod 765103) ≠ 0 := by decide
theorem hpExp765103 : ¬ 765103 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 765103 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp765109 : Nat.Prime 765109 := by norm_num
theorem hc1765109 : (K28Cubic.c1 : ZMod 765109) ≠ 0 := by decide
theorem hpExp765109 : ¬ 765109 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 765109 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp765131 : Nat.Prime 765131 := by norm_num
theorem hc1765131 : (K28Cubic.c1 : ZMod 765131) ≠ 0 := by decide
theorem hpExp765131 : ¬ 765131 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 765131 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp765137 : Nat.Prime 765137 := by norm_num
theorem hc1765137 : (K28Cubic.c1 : ZMod 765137) ≠ 0 := by decide
theorem hpExp765137 : ¬ 765137 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 765137 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp765139 : Nat.Prime 765139 := by norm_num
theorem hc1765139 : (K28Cubic.c1 : ZMod 765139) ≠ 0 := by decide
theorem hpExp765139 : ¬ 765139 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 765139 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp765143 : Nat.Prime 765143 := by norm_num
theorem hc1765143 : (K28Cubic.c1 : ZMod 765143) ≠ 0 := by decide
theorem hpExp765143 : ¬ 765143 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 765143 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp765169 : Nat.Prime 765169 := by norm_num
theorem hc1765169 : (K28Cubic.c1 : ZMod 765169) ≠ 0 := by decide
theorem hpExp765169 : ¬ 765169 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 765169 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp765199 : Nat.Prime 765199 := by norm_num
theorem hc1765199 : (K28Cubic.c1 : ZMod 765199) ≠ 0 := by decide
theorem hpExp765199 : ¬ 765199 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 765199 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp765203 : Nat.Prime 765203 := by norm_num
theorem hc1765203 : (K28Cubic.c1 : ZMod 765203) ≠ 0 := by decide
theorem hpExp765203 : ¬ 765203 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 765203 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp765209 : Nat.Prime 765209 := by norm_num
theorem hc1765209 : (K28Cubic.c1 : ZMod 765209) ≠ 0 := by decide
theorem hpExp765209 : ¬ 765209 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 765209 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp765211 : Nat.Prime 765211 := by norm_num
theorem hc1765211 : (K28Cubic.c1 : ZMod 765211) ≠ 0 := by decide
theorem hpExp765211 : ¬ 765211 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 765211 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp765227 : Nat.Prime 765227 := by norm_num
theorem hc1765227 : (K28Cubic.c1 : ZMod 765227) ≠ 0 := by decide
theorem hpExp765227 : ¬ 765227 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 765227 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp765229 : Nat.Prime 765229 := by norm_num
theorem hc1765229 : (K28Cubic.c1 : ZMod 765229) ≠ 0 := by decide
theorem hpExp765229 : ¬ 765229 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 765229 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp765241 : Nat.Prime 765241 := by norm_num
theorem hc1765241 : (K28Cubic.c1 : ZMod 765241) ≠ 0 := by decide
theorem hpExp765241 : ¬ 765241 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 765241 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp765251 : Nat.Prime 765251 := by norm_num
theorem hc1765251 : (K28Cubic.c1 : ZMod 765251) ≠ 0 := by decide
theorem hpExp765251 : ¬ 765251 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 765251 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp765287 : Nat.Prime 765287 := by norm_num
theorem hc1765287 : (K28Cubic.c1 : ZMod 765287) ≠ 0 := by decide
theorem hpExp765287 : ¬ 765287 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 765287 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp765293 : Nat.Prime 765293 := by norm_num
theorem hc1765293 : (K28Cubic.c1 : ZMod 765293) ≠ 0 := by decide
theorem hpExp765293 : ¬ 765293 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 765293 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp765307 : Nat.Prime 765307 := by norm_num
theorem hc1765307 : (K28Cubic.c1 : ZMod 765307) ≠ 0 := by decide
theorem hpExp765307 : ¬ 765307 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 765307 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp765313 : Nat.Prime 765313 := by norm_num
theorem hc1765313 : (K28Cubic.c1 : ZMod 765313) ≠ 0 := by decide
theorem hpExp765313 : ¬ 765313 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 765313 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp765329 : Nat.Prime 765329 := by norm_num
theorem hc1765329 : (K28Cubic.c1 : ZMod 765329) ≠ 0 := by decide
theorem hpExp765329 : ¬ 765329 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 765329 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp765379 : Nat.Prime 765379 := by norm_num
theorem hc1765379 : (K28Cubic.c1 : ZMod 765379) ≠ 0 := by decide
theorem hpExp765379 : ¬ 765379 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 765379 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp765383 : Nat.Prime 765383 := by norm_num
theorem hc1765383 : (K28Cubic.c1 : ZMod 765383) ≠ 0 := by decide
theorem hpExp765383 : ¬ 765383 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 765383 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp765389 : Nat.Prime 765389 := by norm_num
theorem hc1765389 : (K28Cubic.c1 : ZMod 765389) ≠ 0 := by decide
theorem hpExp765389 : ¬ 765389 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 765389 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp765409 : Nat.Prime 765409 := by norm_num
theorem hc1765409 : (K28Cubic.c1 : ZMod 765409) ≠ 0 := by decide
theorem hpExp765409 : ¬ 765409 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 765409 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp765437 : Nat.Prime 765437 := by norm_num
theorem hc1765437 : (K28Cubic.c1 : ZMod 765437) ≠ 0 := by decide
theorem hpExp765437 : ¬ 765437 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 765437 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp765439 : Nat.Prime 765439 := by norm_num
theorem hc1765439 : (K28Cubic.c1 : ZMod 765439) ≠ 0 := by decide
theorem hpExp765439 : ¬ 765439 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 765439 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp765487 : Nat.Prime 765487 := by norm_num
theorem hc1765487 : (K28Cubic.c1 : ZMod 765487) ≠ 0 := by decide
theorem hpExp765487 : ¬ 765487 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 765487 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp765497 : Nat.Prime 765497 := by norm_num
theorem hc1765497 : (K28Cubic.c1 : ZMod 765497) ≠ 0 := by decide
theorem hpExp765497 : ¬ 765497 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 765497 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp765503 : Nat.Prime 765503 := by norm_num
theorem hc1765503 : (K28Cubic.c1 : ZMod 765503) ≠ 0 := by decide
theorem hpExp765503 : ¬ 765503 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 765503 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp765533 : Nat.Prime 765533 := by norm_num
theorem hc1765533 : (K28Cubic.c1 : ZMod 765533) ≠ 0 := by decide
theorem hpExp765533 : ¬ 765533 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 765533 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp765539 : Nat.Prime 765539 := by norm_num
theorem hc1765539 : (K28Cubic.c1 : ZMod 765539) ≠ 0 := by decide
theorem hpExp765539 : ¬ 765539 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 765539 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp765581 : Nat.Prime 765581 := by norm_num
theorem hc1765581 : (K28Cubic.c1 : ZMod 765581) ≠ 0 := by decide
theorem hpExp765581 : ¬ 765581 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 765581 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp765587 : Nat.Prime 765587 := by norm_num
theorem hc1765587 : (K28Cubic.c1 : ZMod 765587) ≠ 0 := by decide
theorem hpExp765587 : ¬ 765587 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 765587 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp765613 : Nat.Prime 765613 := by norm_num
theorem hc1765613 : (K28Cubic.c1 : ZMod 765613) ≠ 0 := by decide
theorem hpExp765613 : ¬ 765613 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 765613 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp765623 : Nat.Prime 765623 := by norm_num
theorem hc1765623 : (K28Cubic.c1 : ZMod 765623) ≠ 0 := by decide
theorem hpExp765623 : ¬ 765623 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 765623 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp765649 : Nat.Prime 765649 := by norm_num
theorem hc1765649 : (K28Cubic.c1 : ZMod 765649) ≠ 0 := by decide
theorem hpExp765649 : ¬ 765649 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 765649 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp765659 : Nat.Prime 765659 := by norm_num
theorem hc1765659 : (K28Cubic.c1 : ZMod 765659) ≠ 0 := by decide
theorem hpExp765659 : ¬ 765659 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 765659 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp765707 : Nat.Prime 765707 := by norm_num
theorem hc1765707 : (K28Cubic.c1 : ZMod 765707) ≠ 0 := by decide
theorem hpExp765707 : ¬ 765707 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 765707 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp765749 : Nat.Prime 765749 := by norm_num
theorem hc1765749 : (K28Cubic.c1 : ZMod 765749) ≠ 0 := by decide
theorem hpExp765749 : ¬ 765749 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 765749 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp765763 : Nat.Prime 765763 := by norm_num
theorem hc1765763 : (K28Cubic.c1 : ZMod 765763) ≠ 0 := by decide
theorem hpExp765763 : ¬ 765763 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 765763 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp765767 : Nat.Prime 765767 := by norm_num
theorem hc1765767 : (K28Cubic.c1 : ZMod 765767) ≠ 0 := by decide
theorem hpExp765767 : ¬ 765767 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 765767 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp765847 : Nat.Prime 765847 := by norm_num
theorem hc1765847 : (K28Cubic.c1 : ZMod 765847) ≠ 0 := by decide
theorem hpExp765847 : ¬ 765847 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 765847 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp765851 : Nat.Prime 765851 := by norm_num
theorem hc1765851 : (K28Cubic.c1 : ZMod 765851) ≠ 0 := by decide
theorem hpExp765851 : ¬ 765851 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 765851 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp765857 : Nat.Prime 765857 := by norm_num
theorem hc1765857 : (K28Cubic.c1 : ZMod 765857) ≠ 0 := by decide
theorem hpExp765857 : ¬ 765857 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 765857 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp765859 : Nat.Prime 765859 := by norm_num
theorem hc1765859 : (K28Cubic.c1 : ZMod 765859) ≠ 0 := by decide
theorem hpExp765859 : ¬ 765859 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 765859 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp765881 : Nat.Prime 765881 := by norm_num
theorem hc1765881 : (K28Cubic.c1 : ZMod 765881) ≠ 0 := by decide
theorem hpExp765881 : ¬ 765881 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 765881 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp765889 : Nat.Prime 765889 := by norm_num
theorem hc1765889 : (K28Cubic.c1 : ZMod 765889) ≠ 0 := by decide
theorem hpExp765889 : ¬ 765889 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 765889 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp765893 : Nat.Prime 765893 := by norm_num
theorem hc1765893 : (K28Cubic.c1 : ZMod 765893) ≠ 0 := by decide
theorem hpExp765893 : ¬ 765893 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 765893 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp765899 : Nat.Prime 765899 := by norm_num
theorem hc1765899 : (K28Cubic.c1 : ZMod 765899) ≠ 0 := by decide
theorem hpExp765899 : ¬ 765899 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 765899 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp765907 : Nat.Prime 765907 := by norm_num
theorem hc1765907 : (K28Cubic.c1 : ZMod 765907) ≠ 0 := by decide
theorem hpExp765907 : ¬ 765907 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 765907 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp765949 : Nat.Prime 765949 := by norm_num
theorem hc1765949 : (K28Cubic.c1 : ZMod 765949) ≠ 0 := by decide
theorem hpExp765949 : ¬ 765949 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 765949 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp765953 : Nat.Prime 765953 := by norm_num
theorem hc1765953 : (K28Cubic.c1 : ZMod 765953) ≠ 0 := by decide
theorem hpExp765953 : ¬ 765953 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 765953 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp765983 : Nat.Prime 765983 := by norm_num
theorem hc1765983 : (K28Cubic.c1 : ZMod 765983) ≠ 0 := by decide
theorem hpExp765983 : ¬ 765983 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 765983 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp766021 : Nat.Prime 766021 := by norm_num
theorem hc1766021 : (K28Cubic.c1 : ZMod 766021) ≠ 0 := by decide
theorem hpExp766021 : ¬ 766021 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 766021 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp766039 : Nat.Prime 766039 := by norm_num
theorem hc1766039 : (K28Cubic.c1 : ZMod 766039) ≠ 0 := by decide
theorem hpExp766039 : ¬ 766039 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 766039 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp766049 : Nat.Prime 766049 := by norm_num
theorem hc1766049 : (K28Cubic.c1 : ZMod 766049) ≠ 0 := by decide
theorem hpExp766049 : ¬ 766049 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 766049 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp766067 : Nat.Prime 766067 := by norm_num
theorem hc1766067 : (K28Cubic.c1 : ZMod 766067) ≠ 0 := by decide
theorem hpExp766067 : ¬ 766067 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 766067 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp766079 : Nat.Prime 766079 := by norm_num
theorem hc1766079 : (K28Cubic.c1 : ZMod 766079) ≠ 0 := by decide
theorem hpExp766079 : ¬ 766079 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 766079 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp766109 : Nat.Prime 766109 := by norm_num
theorem hc1766109 : (K28Cubic.c1 : ZMod 766109) ≠ 0 := by decide
theorem hpExp766109 : ¬ 766109 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 766109 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp766111 : Nat.Prime 766111 := by norm_num
theorem hc1766111 : (K28Cubic.c1 : ZMod 766111) ≠ 0 := by decide
theorem hpExp766111 : ¬ 766111 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 766111 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp766127 : Nat.Prime 766127 := by norm_num
theorem hc1766127 : (K28Cubic.c1 : ZMod 766127) ≠ 0 := by decide
theorem hpExp766127 : ¬ 766127 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 766127 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp766187 : Nat.Prime 766187 := by norm_num
theorem hc1766187 : (K28Cubic.c1 : ZMod 766187) ≠ 0 := by decide
theorem hpExp766187 : ¬ 766187 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 766187 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp766211 : Nat.Prime 766211 := by norm_num
theorem hc1766211 : (K28Cubic.c1 : ZMod 766211) ≠ 0 := by decide
theorem hpExp766211 : ¬ 766211 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 766211 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp766223 : Nat.Prime 766223 := by norm_num
theorem hc1766223 : (K28Cubic.c1 : ZMod 766223) ≠ 0 := by decide
theorem hpExp766223 : ¬ 766223 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 766223 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp766229 : Nat.Prime 766229 := by norm_num
theorem hc1766229 : (K28Cubic.c1 : ZMod 766229) ≠ 0 := by decide
theorem hpExp766229 : ¬ 766229 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 766229 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp766237 : Nat.Prime 766237 := by norm_num
theorem hc1766237 : (K28Cubic.c1 : ZMod 766237) ≠ 0 := by decide
theorem hpExp766237 : ¬ 766237 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 766237 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp766261 : Nat.Prime 766261 := by norm_num
theorem hc1766261 : (K28Cubic.c1 : ZMod 766261) ≠ 0 := by decide
theorem hpExp766261 : ¬ 766261 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 766261 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp766301 : Nat.Prime 766301 := by norm_num
theorem hc1766301 : (K28Cubic.c1 : ZMod 766301) ≠ 0 := by decide
theorem hpExp766301 : ¬ 766301 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 766301 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp766321 : Nat.Prime 766321 := by norm_num
theorem hc1766321 : (K28Cubic.c1 : ZMod 766321) ≠ 0 := by decide
theorem hpExp766321 : ¬ 766321 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 766321 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp766361 : Nat.Prime 766361 := by norm_num
theorem hc1766361 : (K28Cubic.c1 : ZMod 766361) ≠ 0 := by decide
theorem hpExp766361 : ¬ 766361 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 766361 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp766369 : Nat.Prime 766369 := by norm_num
theorem hc1766369 : (K28Cubic.c1 : ZMod 766369) ≠ 0 := by decide
theorem hpExp766369 : ¬ 766369 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 766369 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp766373 : Nat.Prime 766373 := by norm_num
theorem hc1766373 : (K28Cubic.c1 : ZMod 766373) ≠ 0 := by decide
theorem hpExp766373 : ¬ 766373 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 766373 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp766387 : Nat.Prime 766387 := by norm_num
theorem hc1766387 : (K28Cubic.c1 : ZMod 766387) ≠ 0 := by decide
theorem hpExp766387 : ¬ 766387 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 766387 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp766393 : Nat.Prime 766393 := by norm_num
theorem hc1766393 : (K28Cubic.c1 : ZMod 766393) ≠ 0 := by decide
theorem hpExp766393 : ¬ 766393 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 766393 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp766399 : Nat.Prime 766399 := by norm_num
theorem hc1766399 : (K28Cubic.c1 : ZMod 766399) ≠ 0 := by decide
theorem hpExp766399 : ¬ 766399 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 766399 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp766421 : Nat.Prime 766421 := by norm_num
theorem hc1766421 : (K28Cubic.c1 : ZMod 766421) ≠ 0 := by decide
theorem hpExp766421 : ¬ 766421 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 766421 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp766453 : Nat.Prime 766453 := by norm_num
theorem hc1766453 : (K28Cubic.c1 : ZMod 766453) ≠ 0 := by decide
theorem hpExp766453 : ¬ 766453 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 766453 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp766457 : Nat.Prime 766457 := by norm_num
theorem hc1766457 : (K28Cubic.c1 : ZMod 766457) ≠ 0 := by decide
theorem hpExp766457 : ¬ 766457 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 766457 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block60928

/-- Raw-root certificates 60928 through 61183; original columns are stored explicitly. -/
def cert60928 : Fin 256 → RootCert := ![
  { original := ⟨60945, by norm_num⟩, p := 763001, hp := Block60928.hp763001, r := 191923, t := 479328, hrt := by decide, hc1 := Block60928.hc1763001, hpExp := Block60928.hpExp763001, ht := by decide },
  { original := ⟨60946, by norm_num⟩, p := 763001, hp := Block60928.hp763001, r := 478923, t := 639387, hrt := by decide, hc1 := Block60928.hc1763001, hpExp := Block60928.hpExp763001, ht := by decide },
  { original := ⟨60947, by norm_num⟩, p := 763001, hp := Block60928.hp763001, r := 704714, t := 407287, hrt := by decide, hc1 := Block60928.hc1763001, hpExp := Block60928.hpExp763001, ht := by decide },
  { original := ⟨60948, by norm_num⟩, p := 763013, hp := Block60928.hp763013, r := 375587, t := 407215, hrt := by decide, hc1 := Block60928.hc1763013, hpExp := Block60928.hpExp763013, ht := by decide },
  { original := ⟨60949, by norm_num⟩, p := 763027, hp := Block60928.hp763027, r := 144894, t := 283538, hrt := by decide, hc1 := Block60928.hc1763027, hpExp := Block60928.hpExp763027, ht := by decide },
  { original := ⟨60950, by norm_num⟩, p := 763027, hp := Block60928.hp763027, r := 254257, t := 153935, hrt := by decide, hc1 := Block60928.hc1763027, hpExp := Block60928.hpExp763027, ht := by decide },
  { original := ⟨60951, by norm_num⟩, p := 763027, hp := Block60928.hp763027, r := 679689, t := 325554, hrt := by decide, hc1 := Block60928.hc1763027, hpExp := Block60928.hpExp763027, ht := by decide },
  { original := ⟨60952, by norm_num⟩, p := 763031, hp := Block60928.hp763031, r := 23987, t := 171287, hrt := by decide, hc1 := Block60928.hc1763031, hpExp := Block60928.hpExp763031, ht := by decide },
  { original := ⟨60953, by norm_num⟩, p := 763039, hp := Block60928.hp763039, r := 81389, t := 623276, hrt := by decide, hc1 := Block60928.hc1763039, hpExp := Block60928.hpExp763039, ht := by decide },
  { original := ⟨60954, by norm_num⟩, p := 763039, hp := Block60928.hp763039, r := 170719, t := 363408, hrt := by decide, hc1 := Block60928.hc1763039, hpExp := Block60928.hpExp763039, ht := by decide },
  { original := ⟨60955, by norm_num⟩, p := 763039, hp := Block60928.hp763039, r := 264976, t := 539394, hrt := by decide, hc1 := Block60928.hc1763039, hpExp := Block60928.hpExp763039, ht := by decide },
  { original := ⟨60956, by norm_num⟩, p := 763067, hp := Block60928.hp763067, r := 157080, t := 493277, hrt := by decide, hc1 := Block60928.hc1763067, hpExp := Block60928.hpExp763067, ht := by decide },
  { original := ⟨60957, by norm_num⟩, p := 763067, hp := Block60928.hp763067, r := 187991, t := 589182, hrt := by decide, hc1 := Block60928.hc1763067, hpExp := Block60928.hpExp763067, ht := by decide },
  { original := ⟨60958, by norm_num⟩, p := 763067, hp := Block60928.hp763067, r := 466919, t := 443675, hrt := by decide, hc1 := Block60928.hc1763067, hpExp := Block60928.hpExp763067, ht := by decide },
  { original := ⟨60959, by norm_num⟩, p := 763073, hp := Block60928.hp763073, r := 577569, t := 49601, hrt := by decide, hc1 := Block60928.hc1763073, hpExp := Block60928.hpExp763073, ht := by decide },
  { original := ⟨60960, by norm_num⟩, p := 763111, hp := Block60928.hp763111, r := 131754, t := 128710, hrt := by decide, hc1 := Block60928.hc1763111, hpExp := Block60928.hpExp763111, ht := by decide },
  { original := ⟨60961, by norm_num⟩, p := 763123, hp := Block60928.hp763123, r := 215599, t := 623350, hrt := by decide, hc1 := Block60928.hc1763123, hpExp := Block60928.hpExp763123, ht := by decide },
  { original := ⟨60962, by norm_num⟩, p := 763141, hp := Block60928.hp763141, r := 470973, t := 590300, hrt := by decide, hc1 := Block60928.hc1763141, hpExp := Block60928.hpExp763141, ht := by decide },
  { original := ⟨60963, by norm_num⟩, p := 763141, hp := Block60928.hp763141, r := 566435, t := 568960, hrt := by decide, hc1 := Block60928.hc1763141, hpExp := Block60928.hpExp763141, ht := by decide },
  { original := ⟨60964, by norm_num⟩, p := 763141, hp := Block60928.hp763141, r := 716081, t := 367022, hrt := by decide, hc1 := Block60928.hc1763141, hpExp := Block60928.hpExp763141, ht := by decide },
  { original := ⟨60965, by norm_num⟩, p := 763157, hp := Block60928.hp763157, r := 109841, t := 289070, hrt := by decide, hc1 := Block60928.hc1763157, hpExp := Block60928.hpExp763157, ht := by decide },
  { original := ⟨60966, by norm_num⟩, p := 763159, hp := Block60928.hp763159, r := 81286, t := 39205, hrt := by decide, hc1 := Block60928.hc1763159, hpExp := Block60928.hpExp763159, ht := by decide },
  { original := ⟨60967, by norm_num⟩, p := 763159, hp := Block60928.hp763159, r := 230241, t := 726993, hrt := by decide, hc1 := Block60928.hc1763159, hpExp := Block60928.hpExp763159, ht := by decide },
  { original := ⟨60968, by norm_num⟩, p := 763159, hp := Block60928.hp763159, r := 612425, t := 760120, hrt := by decide, hc1 := Block60928.hc1763159, hpExp := Block60928.hpExp763159, ht := by decide },
  { original := ⟨60969, by norm_num⟩, p := 763183, hp := Block60928.hp763183, r := 170298, t := 37709, hrt := by decide, hc1 := Block60928.hc1763183, hpExp := Block60928.hpExp763183, ht := by decide },
  { original := ⟨60970, by norm_num⟩, p := 763183, hp := Block60928.hp763183, r := 247473, t := 383330, hrt := by decide, hc1 := Block60928.hc1763183, hpExp := Block60928.hpExp763183, ht := by decide },
  { original := ⟨60971, by norm_num⟩, p := 763183, hp := Block60928.hp763183, r := 553481, t := 342144, hrt := by decide, hc1 := Block60928.hc1763183, hpExp := Block60928.hpExp763183, ht := by decide },
  { original := ⟨60972, by norm_num⟩, p := 763223, hp := Block60928.hp763223, r := 279716, t := 386279, hrt := by decide, hc1 := Block60928.hc1763223, hpExp := Block60928.hpExp763223, ht := by decide },
  { original := ⟨60973, by norm_num⟩, p := 763223, hp := Block60928.hp763223, r := 280091, t := 289089, hrt := by decide, hc1 := Block60928.hc1763223, hpExp := Block60928.hpExp763223, ht := by decide },
  { original := ⟨60974, by norm_num⟩, p := 763223, hp := Block60928.hp763223, r := 451825, t := 87855, hrt := by decide, hc1 := Block60928.hc1763223, hpExp := Block60928.hpExp763223, ht := by decide },
  { original := ⟨60975, by norm_num⟩, p := 763261, hp := Block60928.hp763261, r := 587363, t := 237868, hrt := by decide, hc1 := Block60928.hc1763261, hpExp := Block60928.hpExp763261, ht := by decide },
  { original := ⟨60976, by norm_num⟩, p := 763271, hp := Block60928.hp763271, r := 129868, t := 221801, hrt := by decide, hc1 := Block60928.hc1763271, hpExp := Block60928.hpExp763271, ht := by decide },
  { original := ⟨60977, by norm_num⟩, p := 763303, hp := Block60928.hp763303, r := 558586, t := 309708, hrt := by decide, hc1 := Block60928.hc1763303, hpExp := Block60928.hpExp763303, ht := by decide },
  { original := ⟨60978, by norm_num⟩, p := 763307, hp := Block60928.hp763307, r := 525466, t := 756834, hrt := by decide, hc1 := Block60928.hc1763307, hpExp := Block60928.hpExp763307, ht := by decide },
  { original := ⟨60979, by norm_num⟩, p := 763339, hp := Block60928.hp763339, r := 33801, t := 322953, hrt := by decide, hc1 := Block60928.hc1763339, hpExp := Block60928.hpExp763339, ht := by decide },
  { original := ⟨60980, by norm_num⟩, p := 763339, hp := Block60928.hp763339, r := 206283, t := 45313, hrt := by decide, hc1 := Block60928.hc1763339, hpExp := Block60928.hpExp763339, ht := by decide },
  { original := ⟨60981, by norm_num⟩, p := 763339, hp := Block60928.hp763339, r := 743098, t := 395073, hrt := by decide, hc1 := Block60928.hc1763339, hpExp := Block60928.hpExp763339, ht := by decide },
  { original := ⟨60982, by norm_num⟩, p := 763349, hp := Block60928.hp763349, r := 629573, t := 10133, hrt := by decide, hc1 := Block60928.hc1763349, hpExp := Block60928.hpExp763349, ht := by decide },
  { original := ⟨60983, by norm_num⟩, p := 763349, hp := Block60928.hp763349, r := 678536, t := 448874, hrt := by decide, hc1 := Block60928.hc1763349, hpExp := Block60928.hpExp763349, ht := by decide },
  { original := ⟨60984, by norm_num⟩, p := 763349, hp := Block60928.hp763349, r := 694439, t := 304342, hrt := by decide, hc1 := Block60928.hc1763349, hpExp := Block60928.hpExp763349, ht := by decide },
  { original := ⟨60985, by norm_num⟩, p := 763369, hp := Block60928.hp763369, r := 16156, t := 314201, hrt := by decide, hc1 := Block60928.hc1763369, hpExp := Block60928.hpExp763369, ht := by decide },
  { original := ⟨60986, by norm_num⟩, p := 763369, hp := Block60928.hp763369, r := 289480, t := 5197, hrt := by decide, hc1 := Block60928.hc1763369, hpExp := Block60928.hpExp763369, ht := by decide },
  { original := ⟨60987, by norm_num⟩, p := 763369, hp := Block60928.hp763369, r := 351095, t := 443971, hrt := by decide, hc1 := Block60928.hc1763369, hpExp := Block60928.hpExp763369, ht := by decide },
  { original := ⟨60988, by norm_num⟩, p := 763381, hp := Block60928.hp763381, r := 217360, t := 659922, hrt := by decide, hc1 := Block60928.hc1763381, hpExp := Block60928.hpExp763381, ht := by decide },
  { original := ⟨60989, by norm_num⟩, p := 763381, hp := Block60928.hp763381, r := 218402, t := 597737, hrt := by decide, hc1 := Block60928.hc1763381, hpExp := Block60928.hpExp763381, ht := by decide },
  { original := ⟨60990, by norm_num⟩, p := 763381, hp := Block60928.hp763381, r := 702696, t := 269103, hrt := by decide, hc1 := Block60928.hc1763381, hpExp := Block60928.hpExp763381, ht := by decide },
  { original := ⟨60991, by norm_num⟩, p := 763423, hp := Block60928.hp763423, r := 542790, t := 748949, hrt := by decide, hc1 := Block60928.hc1763423, hpExp := Block60928.hpExp763423, ht := by decide },
  { original := ⟨60992, by norm_num⟩, p := 763429, hp := Block60928.hp763429, r := 214816, t := 476692, hrt := by decide, hc1 := Block60928.hc1763429, hpExp := Block60928.hpExp763429, ht := by decide },
  { original := ⟨60993, by norm_num⟩, p := 763457, hp := Block60928.hp763457, r := 21286, t := 395381, hrt := by decide, hc1 := Block60928.hc1763457, hpExp := Block60928.hpExp763457, ht := by decide },
  { original := ⟨60994, by norm_num⟩, p := 763471, hp := Block60928.hp763471, r := 129324, t := 757291, hrt := by decide, hc1 := Block60928.hc1763471, hpExp := Block60928.hpExp763471, ht := by decide },
  { original := ⟨60995, by norm_num⟩, p := 763493, hp := Block60928.hp763493, r := 19452, t := 207354, hrt := by decide, hc1 := Block60928.hc1763493, hpExp := Block60928.hpExp763493, ht := by decide },
  { original := ⟨60996, by norm_num⟩, p := 763493, hp := Block60928.hp763493, r := 531878, t := 564311, hrt := by decide, hc1 := Block60928.hc1763493, hpExp := Block60928.hpExp763493, ht := by decide },
  { original := ⟨60997, by norm_num⟩, p := 763493, hp := Block60928.hp763493, r := 627023, t := 755321, hrt := by decide, hc1 := Block60928.hc1763493, hpExp := Block60928.hpExp763493, ht := by decide },
  { original := ⟨60998, by norm_num⟩, p := 763513, hp := Block60928.hp763513, r := 68953, t := 652442, hrt := by decide, hc1 := Block60928.hc1763513, hpExp := Block60928.hpExp763513, ht := by decide },
  { original := ⟨60999, by norm_num⟩, p := 763523, hp := Block60928.hp763523, r := 474691, t := 21470, hrt := by decide, hc1 := Block60928.hc1763523, hpExp := Block60928.hpExp763523, ht := by decide },
  { original := ⟨61000, by norm_num⟩, p := 763579, hp := Block60928.hp763579, r := 659191, t := 30969, hrt := by decide, hc1 := Block60928.hc1763579, hpExp := Block60928.hpExp763579, ht := by decide },
  { original := ⟨61001, by norm_num⟩, p := 763649, hp := Block60928.hp763649, r := 136897, t := 6835, hrt := by decide, hc1 := Block60928.hc1763649, hpExp := Block60928.hpExp763649, ht := by decide },
  { original := ⟨61002, by norm_num⟩, p := 763649, hp := Block60928.hp763649, r := 277783, t := 715733, hrt := by decide, hc1 := Block60928.hc1763649, hpExp := Block60928.hpExp763649, ht := by decide },
  { original := ⟨61003, by norm_num⟩, p := 763649, hp := Block60928.hp763649, r := 374955, t := 41081, hrt := by decide, hc1 := Block60928.hc1763649, hpExp := Block60928.hpExp763649, ht := by decide },
  { original := ⟨61004, by norm_num⟩, p := 763673, hp := Block60928.hp763673, r := 221774, t := 399154, hrt := by decide, hc1 := Block60928.hc1763673, hpExp := Block60928.hpExp763673, ht := by decide },
  { original := ⟨61005, by norm_num⟩, p := 763673, hp := Block60928.hp763673, r := 384330, t := 278566, hrt := by decide, hc1 := Block60928.hc1763673, hpExp := Block60928.hpExp763673, ht := by decide },
  { original := ⟨61006, by norm_num⟩, p := 763673, hp := Block60928.hp763673, r := 465035, t := 85953, hrt := by decide, hc1 := Block60928.hc1763673, hpExp := Block60928.hpExp763673, ht := by decide },
  { original := ⟨61007, by norm_num⟩, p := 763699, hp := Block60928.hp763699, r := 693124, t := 625751, hrt := by decide, hc1 := Block60928.hc1763699, hpExp := Block60928.hpExp763699, ht := by decide },
  { original := ⟨61008, by norm_num⟩, p := 763753, hp := Block60928.hp763753, r := 151284, t := 624196, hrt := by decide, hc1 := Block60928.hc1763753, hpExp := Block60928.hpExp763753, ht := by decide },
  { original := ⟨61009, by norm_num⟩, p := 763787, hp := Block60928.hp763787, r := 224001, t := 73539, hrt := by decide, hc1 := Block60928.hc1763787, hpExp := Block60928.hpExp763787, ht := by decide },
  { original := ⟨61010, by norm_num⟩, p := 763811, hp := Block60928.hp763811, r := 338648, t := 725025, hrt := by decide, hc1 := Block60928.hc1763811, hpExp := Block60928.hpExp763811, ht := by decide },
  { original := ⟨61011, by norm_num⟩, p := 763811, hp := Block60928.hp763811, r := 439018, t := 372614, hrt := by decide, hc1 := Block60928.hc1763811, hpExp := Block60928.hpExp763811, ht := by decide },
  { original := ⟨61012, by norm_num⟩, p := 763811, hp := Block60928.hp763811, r := 490091, t := 429983, hrt := by decide, hc1 := Block60928.hc1763811, hpExp := Block60928.hpExp763811, ht := by decide },
  { original := ⟨61013, by norm_num⟩, p := 763823, hp := Block60928.hp763823, r := 595547, t := 402682, hrt := by decide, hc1 := Block60928.hc1763823, hpExp := Block60928.hpExp763823, ht := by decide },
  { original := ⟨61014, by norm_num⟩, p := 763843, hp := Block60928.hp763843, r := 24896, t := 518746, hrt := by decide, hc1 := Block60928.hc1763843, hpExp := Block60928.hpExp763843, ht := by decide },
  { original := ⟨61015, by norm_num⟩, p := 763859, hp := Block60928.hp763859, r := 529477, t := 487996, hrt := by decide, hc1 := Block60928.hc1763859, hpExp := Block60928.hpExp763859, ht := by decide },
  { original := ⟨61016, by norm_num⟩, p := 763879, hp := Block60928.hp763879, r := 360304, t := 446941, hrt := by decide, hc1 := Block60928.hc1763879, hpExp := Block60928.hpExp763879, ht := by decide },
  { original := ⟨61017, by norm_num⟩, p := 763883, hp := Block60928.hp763883, r := 35123, t := 346870, hrt := by decide, hc1 := Block60928.hc1763883, hpExp := Block60928.hpExp763883, ht := by decide },
  { original := ⟨61018, by norm_num⟩, p := 763901, hp := Block60928.hp763901, r := 137866, t := 4425, hrt := by decide, hc1 := Block60928.hc1763901, hpExp := Block60928.hpExp763901, ht := by decide },
  { original := ⟨61019, by norm_num⟩, p := 763921, hp := Block60928.hp763921, r := 65499, t := 155357, hrt := by decide, hc1 := Block60928.hc1763921, hpExp := Block60928.hpExp763921, ht := by decide },
  { original := ⟨61020, by norm_num⟩, p := 763921, hp := Block60928.hp763921, r := 219482, t := 395320, hrt := by decide, hc1 := Block60928.hc1763921, hpExp := Block60928.hpExp763921, ht := by decide },
  { original := ⟨61021, by norm_num⟩, p := 763921, hp := Block60928.hp763921, r := 479491, t := 213244, hrt := by decide, hc1 := Block60928.hc1763921, hpExp := Block60928.hpExp763921, ht := by decide },
  { original := ⟨61022, by norm_num⟩, p := 763927, hp := Block60928.hp763927, r := 14965, t := 362413, hrt := by decide, hc1 := Block60928.hc1763927, hpExp := Block60928.hpExp763927, ht := by decide },
  { original := ⟨61023, by norm_num⟩, p := 763937, hp := Block60928.hp763937, r := 630582, t := 546355, hrt := by decide, hc1 := Block60928.hc1763937, hpExp := Block60928.hpExp763937, ht := by decide },
  { original := ⟨61024, by norm_num⟩, p := 763943, hp := Block60928.hp763943, r := 324750, t := 100667, hrt := by decide, hc1 := Block60928.hc1763943, hpExp := Block60928.hpExp763943, ht := by decide },
  { original := ⟨61025, by norm_num⟩, p := 763957, hp := Block60928.hp763957, r := 47060, t := 37991, hrt := by decide, hc1 := Block60928.hc1763957, hpExp := Block60928.hpExp763957, ht := by decide },
  { original := ⟨61026, by norm_num⟩, p := 763957, hp := Block60928.hp763957, r := 245653, t := 305928, hrt := by decide, hc1 := Block60928.hc1763957, hpExp := Block60928.hpExp763957, ht := by decide },
  { original := ⟨61027, by norm_num⟩, p := 763957, hp := Block60928.hp763957, r := 660463, t := 420038, hrt := by decide, hc1 := Block60928.hc1763957, hpExp := Block60928.hpExp763957, ht := by decide },
  { original := ⟨61028, by norm_num⟩, p := 763967, hp := Block60928.hp763967, r := 327263, t := 514884, hrt := by decide, hc1 := Block60928.hc1763967, hpExp := Block60928.hpExp763967, ht := by decide },
  { original := ⟨61029, by norm_num⟩, p := 763999, hp := Block60928.hp763999, r := 40654, t := 702733, hrt := by decide, hc1 := Block60928.hc1763999, hpExp := Block60928.hpExp763999, ht := by decide },
  { original := ⟨61030, by norm_num⟩, p := 764003, hp := Block60928.hp764003, r := 464565, t := 594784, hrt := by decide, hc1 := Block60928.hc1764003, hpExp := Block60928.hpExp764003, ht := by decide },
  { original := ⟨61031, by norm_num⟩, p := 764011, hp := Block60928.hp764011, r := 438338, t := 726102, hrt := by decide, hc1 := Block60928.hc1764011, hpExp := Block60928.hpExp764011, ht := by decide },
  { original := ⟨61032, by norm_num⟩, p := 764017, hp := Block60928.hp764017, r := 736069, t := 243313, hrt := by decide, hc1 := Block60928.hc1764017, hpExp := Block60928.hpExp764017, ht := by decide },
  { original := ⟨61033, by norm_num⟩, p := 764041, hp := Block60928.hp764041, r := 551404, t := 28190, hrt := by decide, hc1 := Block60928.hc1764041, hpExp := Block60928.hpExp764041, ht := by decide },
  { original := ⟨61034, by norm_num⟩, p := 764051, hp := Block60928.hp764051, r := 323760, t := 140560, hrt := by decide, hc1 := Block60928.hc1764051, hpExp := Block60928.hpExp764051, ht := by decide },
  { original := ⟨61035, by norm_num⟩, p := 764051, hp := Block60928.hp764051, r := 405004, t := 313251, hrt := by decide, hc1 := Block60928.hc1764051, hpExp := Block60928.hpExp764051, ht := by decide },
  { original := ⟨61036, by norm_num⟩, p := 764051, hp := Block60928.hp764051, r := 725886, t := 310240, hrt := by decide, hc1 := Block60928.hc1764051, hpExp := Block60928.hpExp764051, ht := by decide },
  { original := ⟨61037, by norm_num⟩, p := 764059, hp := Block60928.hp764059, r := 129463, t := 278143, hrt := by decide, hc1 := Block60928.hc1764059, hpExp := Block60928.hpExp764059, ht := by decide },
  { original := ⟨61038, by norm_num⟩, p := 764059, hp := Block60928.hp764059, r := 576064, t := 22476, hrt := by decide, hc1 := Block60928.hc1764059, hpExp := Block60928.hpExp764059, ht := by decide },
  { original := ⟨61039, by norm_num⟩, p := 764059, hp := Block60928.hp764059, r := 640701, t := 463440, hrt := by decide, hc1 := Block60928.hc1764059, hpExp := Block60928.hpExp764059, ht := by decide },
  { original := ⟨61040, by norm_num⟩, p := 764081, hp := Block60928.hp764081, r := 551725, t := 35620, hrt := by decide, hc1 := Block60928.hc1764081, hpExp := Block60928.hpExp764081, ht := by decide },
  { original := ⟨61041, by norm_num⟩, p := 764089, hp := Block60928.hp764089, r := 2224, t := 383994, hrt := by decide, hc1 := Block60928.hc1764089, hpExp := Block60928.hpExp764089, ht := by decide },
  { original := ⟨61042, by norm_num⟩, p := 764143, hp := Block60928.hp764143, r := 489859, t := 397831, hrt := by decide, hc1 := Block60928.hc1764143, hpExp := Block60928.hpExp764143, ht := by decide },
  { original := ⟨61043, by norm_num⟩, p := 764171, hp := Block60928.hp764171, r := 467190, t := 645678, hrt := by decide, hc1 := Block60928.hc1764171, hpExp := Block60928.hpExp764171, ht := by decide },
  { original := ⟨61044, by norm_num⟩, p := 764209, hp := Block60928.hp764209, r := 184265, t := 457438, hrt := by decide, hc1 := Block60928.hc1764209, hpExp := Block60928.hpExp764209, ht := by decide },
  { original := ⟨61045, by norm_num⟩, p := 764249, hp := Block60928.hp764249, r := 422813, t := 470297, hrt := by decide, hc1 := Block60928.hc1764249, hpExp := Block60928.hpExp764249, ht := by decide },
  { original := ⟨61046, by norm_num⟩, p := 764293, hp := Block60928.hp764293, r := 320232, t := 126979, hrt := by decide, hc1 := Block60928.hc1764293, hpExp := Block60928.hpExp764293, ht := by decide },
  { original := ⟨61047, by norm_num⟩, p := 764317, hp := Block60928.hp764317, r := 496362, t := 589454, hrt := by decide, hc1 := Block60928.hc1764317, hpExp := Block60928.hpExp764317, ht := by decide },
  { original := ⟨61048, by norm_num⟩, p := 764321, hp := Block60928.hp764321, r := 208043, t := 613660, hrt := by decide, hc1 := Block60928.hc1764321, hpExp := Block60928.hpExp764321, ht := by decide },
  { original := ⟨61049, by norm_num⟩, p := 764327, hp := Block60928.hp764327, r := 625207, t := 130900, hrt := by decide, hc1 := Block60928.hc1764327, hpExp := Block60928.hpExp764327, ht := by decide },
  { original := ⟨61050, by norm_num⟩, p := 764339, hp := Block60928.hp764339, r := 598112, t := 678571, hrt := by decide, hc1 := Block60928.hc1764339, hpExp := Block60928.hpExp764339, ht := by decide },
  { original := ⟨61051, by norm_num⟩, p := 764341, hp := Block60928.hp764341, r := 583261, t := 693749, hrt := by decide, hc1 := Block60928.hc1764341, hpExp := Block60928.hpExp764341, ht := by decide },
  { original := ⟨61052, by norm_num⟩, p := 764399, hp := Block60928.hp764399, r := 600017, t := 563896, hrt := by decide, hc1 := Block60928.hc1764399, hpExp := Block60928.hpExp764399, ht := by decide },
  { original := ⟨61053, by norm_num⟩, p := 764431, hp := Block60928.hp764431, r := 37472, t := 560910, hrt := by decide, hc1 := Block60928.hc1764431, hpExp := Block60928.hpExp764431, ht := by decide },
  { original := ⟨61054, by norm_num⟩, p := 764471, hp := Block60928.hp764471, r := 488176, t := 681590, hrt := by decide, hc1 := Block60928.hc1764471, hpExp := Block60928.hpExp764471, ht := by decide },
  { original := ⟨61055, by norm_num⟩, p := 764501, hp := Block60928.hp764501, r := 457950, t := 753263, hrt := by decide, hc1 := Block60928.hc1764501, hpExp := Block60928.hpExp764501, ht := by decide },
  { original := ⟨61056, by norm_num⟩, p := 764521, hp := Block60928.hp764521, r := 437881, t := 13861, hrt := by decide, hc1 := Block60928.hc1764521, hpExp := Block60928.hpExp764521, ht := by decide },
  { original := ⟨61057, by norm_num⟩, p := 764551, hp := Block60928.hp764551, r := 145048, t := 73036, hrt := by decide, hc1 := Block60928.hc1764551, hpExp := Block60928.hpExp764551, ht := by decide },
  { original := ⟨61058, by norm_num⟩, p := 764563, hp := Block60928.hp764563, r := 139578, t := 65963, hrt := by decide, hc1 := Block60928.hc1764563, hpExp := Block60928.hpExp764563, ht := by decide },
  { original := ⟨61059, by norm_num⟩, p := 764587, hp := Block60928.hp764587, r := 50511, t := 636728, hrt := by decide, hc1 := Block60928.hc1764587, hpExp := Block60928.hpExp764587, ht := by decide },
  { original := ⟨61060, by norm_num⟩, p := 764587, hp := Block60928.hp764587, r := 50624, t := 123304, hrt := by decide, hc1 := Block60928.hc1764587, hpExp := Block60928.hpExp764587, ht := by decide },
  { original := ⟨61061, by norm_num⟩, p := 764587, hp := Block60928.hp764587, r := 213879, t := 4555, hrt := by decide, hc1 := Block60928.hc1764587, hpExp := Block60928.hpExp764587, ht := by decide },
  { original := ⟨61062, by norm_num⟩, p := 764593, hp := Block60928.hp764593, r := 754066, t := 737921, hrt := by decide, hc1 := Block60928.hc1764593, hpExp := Block60928.hpExp764593, ht := by decide },
  { original := ⟨61063, by norm_num⟩, p := 764627, hp := Block60928.hp764627, r := 536333, t := 142675, hrt := by decide, hc1 := Block60928.hc1764627, hpExp := Block60928.hpExp764627, ht := by decide },
  { original := ⟨61064, by norm_num⟩, p := 764629, hp := Block60928.hp764629, r := 166869, t := 191159, hrt := by decide, hc1 := Block60928.hc1764629, hpExp := Block60928.hpExp764629, ht := by decide },
  { original := ⟨61065, by norm_num⟩, p := 764683, hp := Block60928.hp764683, r := 708777, t := 404661, hrt := by decide, hc1 := Block60928.hc1764683, hpExp := Block60928.hpExp764683, ht := by decide },
  { original := ⟨61066, by norm_num⟩, p := 764689, hp := Block60928.hp764689, r := 193687, t := 270253, hrt := by decide, hc1 := Block60928.hc1764689, hpExp := Block60928.hpExp764689, ht := by decide },
  { original := ⟨61067, by norm_num⟩, p := 764717, hp := Block60928.hp764717, r := 43969, t := 95548, hrt := by decide, hc1 := Block60928.hc1764717, hpExp := Block60928.hpExp764717, ht := by decide },
  { original := ⟨61068, by norm_num⟩, p := 764719, hp := Block60928.hp764719, r := 87785, t := 742336, hrt := by decide, hc1 := Block60928.hc1764719, hpExp := Block60928.hpExp764719, ht := by decide },
  { original := ⟨61069, by norm_num⟩, p := 764783, hp := Block60928.hp764783, r := 450514, t := 603009, hrt := by decide, hc1 := Block60928.hc1764783, hpExp := Block60928.hpExp764783, ht := by decide },
  { original := ⟨61070, by norm_num⟩, p := 764789, hp := Block60928.hp764789, r := 30125, t := 84756, hrt := by decide, hc1 := Block60928.hc1764789, hpExp := Block60928.hpExp764789, ht := by decide },
  { original := ⟨61071, by norm_num⟩, p := 764789, hp := Block60928.hp764789, r := 298682, t := 544746, hrt := by decide, hc1 := Block60928.hc1764789, hpExp := Block60928.hpExp764789, ht := by decide },
  { original := ⟨61072, by norm_num⟩, p := 764789, hp := Block60928.hp764789, r := 466731, t := 135287, hrt := by decide, hc1 := Block60928.hc1764789, hpExp := Block60928.hpExp764789, ht := by decide },
  { original := ⟨61073, by norm_num⟩, p := 764837, hp := Block60928.hp764837, r := 458708, t := 134179, hrt := by decide, hc1 := Block60928.hc1764837, hpExp := Block60928.hpExp764837, ht := by decide },
  { original := ⟨61074, by norm_num⟩, p := 764839, hp := Block60928.hp764839, r := 686876, t := 746201, hrt := by decide, hc1 := Block60928.hc1764839, hpExp := Block60928.hpExp764839, ht := by decide },
  { original := ⟨61075, by norm_num⟩, p := 764849, hp := Block60928.hp764849, r := 406047, t := 460477, hrt := by decide, hc1 := Block60928.hc1764849, hpExp := Block60928.hpExp764849, ht := by decide },
  { original := ⟨61076, by norm_num⟩, p := 764887, hp := Block60928.hp764887, r := 619962, t := 343217, hrt := by decide, hc1 := Block60928.hc1764887, hpExp := Block60928.hpExp764887, ht := by decide },
  { original := ⟨61077, by norm_num⟩, p := 764899, hp := Block60928.hp764899, r := 524140, t := 384903, hrt := by decide, hc1 := Block60928.hc1764899, hpExp := Block60928.hpExp764899, ht := by decide },
  { original := ⟨61078, by norm_num⟩, p := 764903, hp := Block60928.hp764903, r := 512397, t := 444817, hrt := by decide, hc1 := Block60928.hc1764903, hpExp := Block60928.hpExp764903, ht := by decide },
  { original := ⟨61079, by norm_num⟩, p := 764989, hp := Block60928.hp764989, r := 244362, t := 585272, hrt := by decide, hc1 := Block60928.hc1764989, hpExp := Block60928.hpExp764989, ht := by decide },
  { original := ⟨61080, by norm_num⟩, p := 764993, hp := Block60928.hp764993, r := 633801, t := 247298, hrt := by decide, hc1 := Block60928.hc1764993, hpExp := Block60928.hpExp764993, ht := by decide },
  { original := ⟨61081, by norm_num⟩, p := 764999, hp := Block60928.hp764999, r := 4509, t := 278506, hrt := by decide, hc1 := Block60928.hc1764999, hpExp := Block60928.hpExp764999, ht := by decide },
  { original := ⟨61082, by norm_num⟩, p := 765007, hp := Block60928.hp765007, r := 77175, t := 453303, hrt := by decide, hc1 := Block60928.hc1765007, hpExp := Block60928.hpExp765007, ht := by decide },
  { original := ⟨61083, by norm_num⟩, p := 765007, hp := Block60928.hp765007, r := 281634, t := 466140, hrt := by decide, hc1 := Block60928.hc1765007, hpExp := Block60928.hpExp765007, ht := by decide },
  { original := ⟨61084, by norm_num⟩, p := 765007, hp := Block60928.hp765007, r := 714300, t := 610571, hrt := by decide, hc1 := Block60928.hc1765007, hpExp := Block60928.hpExp765007, ht := by decide },
  { original := ⟨61085, by norm_num⟩, p := 765031, hp := Block60928.hp765031, r := 398271, t := 109701, hrt := by decide, hc1 := Block60928.hc1765031, hpExp := Block60928.hpExp765031, ht := by decide },
  { original := ⟨61086, by norm_num⟩, p := 765031, hp := Block60928.hp765031, r := 402209, t := 195522, hrt := by decide, hc1 := Block60928.hc1765031, hpExp := Block60928.hpExp765031, ht := by decide },
  { original := ⟨61087, by norm_num⟩, p := 765031, hp := Block60928.hp765031, r := 732397, t := 459808, hrt := by decide, hc1 := Block60928.hc1765031, hpExp := Block60928.hpExp765031, ht := by decide },
  { original := ⟨61088, by norm_num⟩, p := 765041, hp := Block60928.hp765041, r := 299062, t := 705949, hrt := by decide, hc1 := Block60928.hc1765041, hpExp := Block60928.hpExp765041, ht := by decide },
  { original := ⟨61089, by norm_num⟩, p := 765043, hp := Block60928.hp765043, r := 350956, t := 619474, hrt := by decide, hc1 := Block60928.hc1765043, hpExp := Block60928.hpExp765043, ht := by decide },
  { original := ⟨61090, by norm_num⟩, p := 765043, hp := Block60928.hp765043, r := 356027, t := 625046, hrt := by decide, hc1 := Block60928.hc1765043, hpExp := Block60928.hpExp765043, ht := by decide },
  { original := ⟨61091, by norm_num⟩, p := 765043, hp := Block60928.hp765043, r := 485886, t := 285566, hrt := by decide, hc1 := Block60928.hc1765043, hpExp := Block60928.hpExp765043, ht := by decide },
  { original := ⟨61092, by norm_num⟩, p := 765047, hp := Block60928.hp765047, r := 55661, t := 752601, hrt := by decide, hc1 := Block60928.hc1765047, hpExp := Block60928.hpExp765047, ht := by decide },
  { original := ⟨61093, by norm_num⟩, p := 765059, hp := Block60928.hp765059, r := 395114, t := 63557, hrt := by decide, hc1 := Block60928.hc1765059, hpExp := Block60928.hpExp765059, ht := by decide },
  { original := ⟨61094, by norm_num⟩, p := 765059, hp := Block60928.hp765059, r := 564417, t := 338583, hrt := by decide, hc1 := Block60928.hc1765059, hpExp := Block60928.hpExp765059, ht := by decide },
  { original := ⟨61095, by norm_num⟩, p := 765059, hp := Block60928.hp765059, r := 748129, t := 362919, hrt := by decide, hc1 := Block60928.hc1765059, hpExp := Block60928.hpExp765059, ht := by decide },
  { original := ⟨61096, by norm_num⟩, p := 765097, hp := Block60928.hp765097, r := 399626, t := 668604, hrt := by decide, hc1 := Block60928.hc1765097, hpExp := Block60928.hpExp765097, ht := by decide },
  { original := ⟨61097, by norm_num⟩, p := 765103, hp := Block60928.hp765103, r := 494037, t := 659326, hrt := by decide, hc1 := Block60928.hc1765103, hpExp := Block60928.hpExp765103, ht := by decide },
  { original := ⟨61098, by norm_num⟩, p := 765109, hp := Block60928.hp765109, r := 151117, t := 213416, hrt := by decide, hc1 := Block60928.hc1765109, hpExp := Block60928.hpExp765109, ht := by decide },
  { original := ⟨61099, by norm_num⟩, p := 765109, hp := Block60928.hp765109, r := 521226, t := 152453, hrt := by decide, hc1 := Block60928.hc1765109, hpExp := Block60928.hpExp765109, ht := by decide },
  { original := ⟨61100, by norm_num⟩, p := 765109, hp := Block60928.hp765109, r := 574864, t := 399240, hrt := by decide, hc1 := Block60928.hc1765109, hpExp := Block60928.hpExp765109, ht := by decide },
  { original := ⟨61101, by norm_num⟩, p := 765131, hp := Block60928.hp765131, r := 52833, t := 684487, hrt := by decide, hc1 := Block60928.hc1765131, hpExp := Block60928.hpExp765131, ht := by decide },
  { original := ⟨61102, by norm_num⟩, p := 765131, hp := Block60928.hp765131, r := 377878, t := 367585, hrt := by decide, hc1 := Block60928.hc1765131, hpExp := Block60928.hpExp765131, ht := by decide },
  { original := ⟨61103, by norm_num⟩, p := 765131, hp := Block60928.hp765131, r := 561198, t := 478190, hrt := by decide, hc1 := Block60928.hc1765131, hpExp := Block60928.hpExp765131, ht := by decide },
  { original := ⟨61104, by norm_num⟩, p := 765137, hp := Block60928.hp765137, r := 26849, t := 510951, hrt := by decide, hc1 := Block60928.hc1765137, hpExp := Block60928.hpExp765137, ht := by decide },
  { original := ⟨61105, by norm_num⟩, p := 765139, hp := Block60928.hp765139, r := 488525, t := 446215, hrt := by decide, hc1 := Block60928.hc1765139, hpExp := Block60928.hpExp765139, ht := by decide },
  { original := ⟨61106, by norm_num⟩, p := 765143, hp := Block60928.hp765143, r := 13707, t := 551579, hrt := by decide, hc1 := Block60928.hc1765143, hpExp := Block60928.hpExp765143, ht := by decide },
  { original := ⟨61107, by norm_num⟩, p := 765143, hp := Block60928.hp765143, r := 585530, t := 319935, hrt := by decide, hc1 := Block60928.hc1765143, hpExp := Block60928.hpExp765143, ht := by decide },
  { original := ⟨61108, by norm_num⟩, p := 765143, hp := Block60928.hp765143, r := 758289, t := 658772, hrt := by decide, hc1 := Block60928.hc1765143, hpExp := Block60928.hpExp765143, ht := by decide },
  { original := ⟨61109, by norm_num⟩, p := 765169, hp := Block60928.hp765169, r := 416045, t := 319920, hrt := by decide, hc1 := Block60928.hc1765169, hpExp := Block60928.hpExp765169, ht := by decide },
  { original := ⟨61110, by norm_num⟩, p := 765199, hp := Block60928.hp765199, r := 620826, t := 441018, hrt := by decide, hc1 := Block60928.hc1765199, hpExp := Block60928.hpExp765199, ht := by decide },
  { original := ⟨61111, by norm_num⟩, p := 765203, hp := Block60928.hp765203, r := 466965, t := 459267, hrt := by decide, hc1 := Block60928.hc1765203, hpExp := Block60928.hpExp765203, ht := by decide },
  { original := ⟨61112, by norm_num⟩, p := 765209, hp := Block60928.hp765209, r := 234985, t := 308646, hrt := by decide, hc1 := Block60928.hc1765209, hpExp := Block60928.hpExp765209, ht := by decide },
  { original := ⟨61113, by norm_num⟩, p := 765211, hp := Block60928.hp765211, r := 564872, t := 264289, hrt := by decide, hc1 := Block60928.hc1765211, hpExp := Block60928.hpExp765211, ht := by decide },
  { original := ⟨61114, by norm_num⟩, p := 765227, hp := Block60928.hp765227, r := 295007, t := 569350, hrt := by decide, hc1 := Block60928.hc1765227, hpExp := Block60928.hpExp765227, ht := by decide },
  { original := ⟨61115, by norm_num⟩, p := 765229, hp := Block60928.hp765229, r := 759351, t := 585549, hrt := by decide, hc1 := Block60928.hc1765229, hpExp := Block60928.hpExp765229, ht := by decide },
  { original := ⟨61116, by norm_num⟩, p := 765241, hp := Block60928.hp765241, r := 369866, t := 633036, hrt := by decide, hc1 := Block60928.hc1765241, hpExp := Block60928.hpExp765241, ht := by decide },
  { original := ⟨61117, by norm_num⟩, p := 765251, hp := Block60928.hp765251, r := 736220, t := 380702, hrt := by decide, hc1 := Block60928.hc1765251, hpExp := Block60928.hpExp765251, ht := by decide },
  { original := ⟨61118, by norm_num⟩, p := 765287, hp := Block60928.hp765287, r := 723026, t := 418540, hrt := by decide, hc1 := Block60928.hc1765287, hpExp := Block60928.hpExp765287, ht := by decide },
  { original := ⟨61119, by norm_num⟩, p := 765293, hp := Block60928.hp765293, r := 96829, t := 549990, hrt := by decide, hc1 := Block60928.hc1765293, hpExp := Block60928.hpExp765293, ht := by decide },
  { original := ⟨61120, by norm_num⟩, p := 765307, hp := Block60928.hp765307, r := 501029, t := 610575, hrt := by decide, hc1 := Block60928.hc1765307, hpExp := Block60928.hpExp765307, ht := by decide },
  { original := ⟨61121, by norm_num⟩, p := 765307, hp := Block60928.hp765307, r := 538121, t := 451179, hrt := by decide, hc1 := Block60928.hc1765307, hpExp := Block60928.hpExp765307, ht := by decide },
  { original := ⟨61122, by norm_num⟩, p := 765307, hp := Block60928.hp765307, r := 616512, t := 468860, hrt := by decide, hc1 := Block60928.hc1765307, hpExp := Block60928.hpExp765307, ht := by decide },
  { original := ⟨61123, by norm_num⟩, p := 765313, hp := Block60928.hp765313, r := 57625, t := 625478, hrt := by decide, hc1 := Block60928.hc1765313, hpExp := Block60928.hpExp765313, ht := by decide },
  { original := ⟨61124, by norm_num⟩, p := 765313, hp := Block60928.hp765313, r := 648216, t := 651222, hrt := by decide, hc1 := Block60928.hc1765313, hpExp := Block60928.hpExp765313, ht := by decide },
  { original := ⟨61125, by norm_num⟩, p := 765313, hp := Block60928.hp765313, r := 701465, t := 253926, hrt := by decide, hc1 := Block60928.hc1765313, hpExp := Block60928.hpExp765313, ht := by decide },
  { original := ⟨61126, by norm_num⟩, p := 765329, hp := Block60928.hp765329, r := 217641, t := 373798, hrt := by decide, hc1 := Block60928.hc1765329, hpExp := Block60928.hpExp765329, ht := by decide },
  { original := ⟨61127, by norm_num⟩, p := 765379, hp := Block60928.hp765379, r := 209043, t := 289545, hrt := by decide, hc1 := Block60928.hc1765379, hpExp := Block60928.hpExp765379, ht := by decide },
  { original := ⟨61128, by norm_num⟩, p := 765383, hp := Block60928.hp765383, r := 648096, t := 736167, hrt := by decide, hc1 := Block60928.hc1765383, hpExp := Block60928.hpExp765383, ht := by decide },
  { original := ⟨61129, by norm_num⟩, p := 765389, hp := Block60928.hp765389, r := 84772, t := 499501, hrt := by decide, hc1 := Block60928.hc1765389, hpExp := Block60928.hpExp765389, ht := by decide },
  { original := ⟨61130, by norm_num⟩, p := 765409, hp := Block60928.hp765409, r := 47062, t := 427710, hrt := by decide, hc1 := Block60928.hc1765409, hpExp := Block60928.hpExp765409, ht := by decide },
  { original := ⟨61131, by norm_num⟩, p := 765437, hp := Block60928.hp765437, r := 525346, t := 572969, hrt := by decide, hc1 := Block60928.hc1765437, hpExp := Block60928.hpExp765437, ht := by decide },
  { original := ⟨61132, by norm_num⟩, p := 765439, hp := Block60928.hp765439, r := 511156, t := 475781, hrt := by decide, hc1 := Block60928.hc1765439, hpExp := Block60928.hpExp765439, ht := by decide },
  { original := ⟨61133, by norm_num⟩, p := 765487, hp := Block60928.hp765487, r := 219836, t := 591774, hrt := by decide, hc1 := Block60928.hc1765487, hpExp := Block60928.hpExp765487, ht := by decide },
  { original := ⟨61134, by norm_num⟩, p := 765487, hp := Block60928.hp765487, r := 541157, t := 396225, hrt := by decide, hc1 := Block60928.hc1765487, hpExp := Block60928.hpExp765487, ht := by decide },
  { original := ⟨61135, by norm_num⟩, p := 765487, hp := Block60928.hp765487, r := 576467, t := 542975, hrt := by decide, hc1 := Block60928.hc1765487, hpExp := Block60928.hpExp765487, ht := by decide },
  { original := ⟨61136, by norm_num⟩, p := 765497, hp := Block60928.hp765497, r := 61870, t := 10971, hrt := by decide, hc1 := Block60928.hc1765497, hpExp := Block60928.hpExp765497, ht := by decide },
  { original := ⟨61137, by norm_num⟩, p := 765503, hp := Block60928.hp765503, r := 350531, t := 656244, hrt := by decide, hc1 := Block60928.hc1765503, hpExp := Block60928.hpExp765503, ht := by decide },
  { original := ⟨61138, by norm_num⟩, p := 765533, hp := Block60928.hp765533, r := 698241, t := 575499, hrt := by decide, hc1 := Block60928.hc1765533, hpExp := Block60928.hpExp765533, ht := by decide },
  { original := ⟨61139, by norm_num⟩, p := 765539, hp := Block60928.hp765539, r := 763258, t := 163700, hrt := by decide, hc1 := Block60928.hc1765539, hpExp := Block60928.hpExp765539, ht := by decide },
  { original := ⟨61140, by norm_num⟩, p := 765581, hp := Block60928.hp765581, r := 738000, t := 173602, hrt := by decide, hc1 := Block60928.hc1765581, hpExp := Block60928.hpExp765581, ht := by decide },
  { original := ⟨61141, by norm_num⟩, p := 765587, hp := Block60928.hp765587, r := 597670, t := 157197, hrt := by decide, hc1 := Block60928.hc1765587, hpExp := Block60928.hpExp765587, ht := by decide },
  { original := ⟨61142, by norm_num⟩, p := 765613, hp := Block60928.hp765613, r := 193232, t := 439465, hrt := by decide, hc1 := Block60928.hc1765613, hpExp := Block60928.hpExp765613, ht := by decide },
  { original := ⟨61143, by norm_num⟩, p := 765623, hp := Block60928.hp765623, r := 473371, t := 271546, hrt := by decide, hc1 := Block60928.hc1765623, hpExp := Block60928.hpExp765623, ht := by decide },
  { original := ⟨61144, by norm_num⟩, p := 765649, hp := Block60928.hp765649, r := 21690, t := 609542, hrt := by decide, hc1 := Block60928.hc1765649, hpExp := Block60928.hpExp765649, ht := by decide },
  { original := ⟨61145, by norm_num⟩, p := 765659, hp := Block60928.hp765659, r := 577289, t := 702538, hrt := by decide, hc1 := Block60928.hc1765659, hpExp := Block60928.hpExp765659, ht := by decide },
  { original := ⟨61146, by norm_num⟩, p := 765707, hp := Block60928.hp765707, r := 656827, t := 203568, hrt := by decide, hc1 := Block60928.hc1765707, hpExp := Block60928.hpExp765707, ht := by decide },
  { original := ⟨61147, by norm_num⟩, p := 765749, hp := Block60928.hp765749, r := 504362, t := 653603, hrt := by decide, hc1 := Block60928.hc1765749, hpExp := Block60928.hpExp765749, ht := by decide },
  { original := ⟨61148, by norm_num⟩, p := 765763, hp := Block60928.hp765763, r := 145078, t := 589707, hrt := by decide, hc1 := Block60928.hc1765763, hpExp := Block60928.hpExp765763, ht := by decide },
  { original := ⟨61149, by norm_num⟩, p := 765767, hp := Block60928.hp765767, r := 506980, t := 309581, hrt := by decide, hc1 := Block60928.hc1765767, hpExp := Block60928.hpExp765767, ht := by decide },
  { original := ⟨61150, by norm_num⟩, p := 765847, hp := Block60928.hp765847, r := 3114, t := 402224, hrt := by decide, hc1 := Block60928.hc1765847, hpExp := Block60928.hpExp765847, ht := by decide },
  { original := ⟨61151, by norm_num⟩, p := 765851, hp := Block60928.hp765851, r := 70926, t := 99424, hrt := by decide, hc1 := Block60928.hc1765851, hpExp := Block60928.hpExp765851, ht := by decide },
  { original := ⟨61152, by norm_num⟩, p := 765851, hp := Block60928.hp765851, r := 193136, t := 545511, hrt := by decide, hc1 := Block60928.hc1765851, hpExp := Block60928.hpExp765851, ht := by decide },
  { original := ⟨61153, by norm_num⟩, p := 765851, hp := Block60928.hp765851, r := 686297, t := 120916, hrt := by decide, hc1 := Block60928.hc1765851, hpExp := Block60928.hpExp765851, ht := by decide },
  { original := ⟨61154, by norm_num⟩, p := 765857, hp := Block60928.hp765857, r := 621388, t := 167821, hrt := by decide, hc1 := Block60928.hc1765857, hpExp := Block60928.hpExp765857, ht := by decide },
  { original := ⟨61155, by norm_num⟩, p := 765859, hp := Block60928.hp765859, r := 458171, t := 651977, hrt := by decide, hc1 := Block60928.hc1765859, hpExp := Block60928.hpExp765859, ht := by decide },
  { original := ⟨61156, by norm_num⟩, p := 765859, hp := Block60928.hp765859, r := 626972, t := 58053, hrt := by decide, hc1 := Block60928.hc1765859, hpExp := Block60928.hpExp765859, ht := by decide },
  { original := ⟨61157, by norm_num⟩, p := 765859, hp := Block60928.hp765859, r := 750183, t := 55829, hrt := by decide, hc1 := Block60928.hc1765859, hpExp := Block60928.hpExp765859, ht := by decide },
  { original := ⟨61158, by norm_num⟩, p := 765881, hp := Block60928.hp765881, r := 176891, t := 570549, hrt := by decide, hc1 := Block60928.hc1765881, hpExp := Block60928.hpExp765881, ht := by decide },
  { original := ⟨61159, by norm_num⟩, p := 765889, hp := Block60928.hp765889, r := 734730, t := 633943, hrt := by decide, hc1 := Block60928.hc1765889, hpExp := Block60928.hpExp765889, ht := by decide },
  { original := ⟨61160, by norm_num⟩, p := 765893, hp := Block60928.hp765893, r := 619819, t := 427157, hrt := by decide, hc1 := Block60928.hc1765893, hpExp := Block60928.hpExp765893, ht := by decide },
  { original := ⟨61161, by norm_num⟩, p := 765899, hp := Block60928.hp765899, r := 221074, t := 434075, hrt := by decide, hc1 := Block60928.hc1765899, hpExp := Block60928.hpExp765899, ht := by decide },
  { original := ⟨61162, by norm_num⟩, p := 765907, hp := Block60928.hp765907, r := 120377, t := 486806, hrt := by decide, hc1 := Block60928.hc1765907, hpExp := Block60928.hpExp765907, ht := by decide },
  { original := ⟨61163, by norm_num⟩, p := 765949, hp := Block60928.hp765949, r := 221880, t := 94876, hrt := by decide, hc1 := Block60928.hc1765949, hpExp := Block60928.hpExp765949, ht := by decide },
  { original := ⟨61164, by norm_num⟩, p := 765949, hp := Block60928.hp765949, r := 320078, t := 724712, hrt := by decide, hc1 := Block60928.hc1765949, hpExp := Block60928.hpExp765949, ht := by decide },
  { original := ⟨61165, by norm_num⟩, p := 765949, hp := Block60928.hp765949, r := 411561, t := 712310, hrt := by decide, hc1 := Block60928.hc1765949, hpExp := Block60928.hpExp765949, ht := by decide },
  { original := ⟨61166, by norm_num⟩, p := 765953, hp := Block60928.hp765953, r := 522629, t := 178212, hrt := by decide, hc1 := Block60928.hc1765953, hpExp := Block60928.hpExp765953, ht := by decide },
  { original := ⟨61167, by norm_num⟩, p := 765983, hp := Block60928.hp765983, r := 353799, t := 343872, hrt := by decide, hc1 := Block60928.hc1765983, hpExp := Block60928.hpExp765983, ht := by decide },
  { original := ⟨61168, by norm_num⟩, p := 766021, hp := Block60928.hp766021, r := 278664, t := 110917, hrt := by decide, hc1 := Block60928.hc1766021, hpExp := Block60928.hpExp766021, ht := by decide },
  { original := ⟨61169, by norm_num⟩, p := 766021, hp := Block60928.hp766021, r := 345629, t := 258167, hrt := by decide, hc1 := Block60928.hc1766021, hpExp := Block60928.hpExp766021, ht := by decide },
  { original := ⟨61170, by norm_num⟩, p := 766021, hp := Block60928.hp766021, r := 352554, t := 396937, hrt := by decide, hc1 := Block60928.hc1766021, hpExp := Block60928.hpExp766021, ht := by decide },
  { original := ⟨61171, by norm_num⟩, p := 766039, hp := Block60928.hp766039, r := 554622, t := 519637, hrt := by decide, hc1 := Block60928.hc1766039, hpExp := Block60928.hpExp766039, ht := by decide },
  { original := ⟨61172, by norm_num⟩, p := 766049, hp := Block60928.hp766049, r := 177881, t := 76594, hrt := by decide, hc1 := Block60928.hc1766049, hpExp := Block60928.hpExp766049, ht := by decide },
  { original := ⟨61173, by norm_num⟩, p := 766067, hp := Block60928.hp766067, r := 2759, t := 109538, hrt := by decide, hc1 := Block60928.hc1766067, hpExp := Block60928.hpExp766067, ht := by decide },
  { original := ⟨61174, by norm_num⟩, p := 766079, hp := Block60928.hp766079, r := 619625, t := 729621, hrt := by decide, hc1 := Block60928.hc1766079, hpExp := Block60928.hpExp766079, ht := by decide },
  { original := ⟨61175, by norm_num⟩, p := 766109, hp := Block60928.hp766109, r := 363047, t := 192253, hrt := by decide, hc1 := Block60928.hc1766109, hpExp := Block60928.hpExp766109, ht := by decide },
  { original := ⟨61176, by norm_num⟩, p := 766111, hp := Block60928.hp766111, r := 504308, t := 619537, hrt := by decide, hc1 := Block60928.hc1766111, hpExp := Block60928.hpExp766111, ht := by decide },
  { original := ⟨61177, by norm_num⟩, p := 766127, hp := Block60928.hp766127, r := 116069, t := 560603, hrt := by decide, hc1 := Block60928.hc1766127, hpExp := Block60928.hpExp766127, ht := by decide },
  { original := ⟨61178, by norm_num⟩, p := 766187, hp := Block60928.hp766187, r := 278037, t := 588928, hrt := by decide, hc1 := Block60928.hc1766187, hpExp := Block60928.hpExp766187, ht := by decide },
  { original := ⟨61179, by norm_num⟩, p := 766211, hp := Block60928.hp766211, r := 365820, t := 568167, hrt := by decide, hc1 := Block60928.hc1766211, hpExp := Block60928.hpExp766211, ht := by decide },
  { original := ⟨61180, by norm_num⟩, p := 766223, hp := Block60928.hp766223, r := 50778, t := 550245, hrt := by decide, hc1 := Block60928.hc1766223, hpExp := Block60928.hpExp766223, ht := by decide },
  { original := ⟨61181, by norm_num⟩, p := 766229, hp := Block60928.hp766229, r := 259375, t := 72527, hrt := by decide, hc1 := Block60928.hc1766229, hpExp := Block60928.hpExp766229, ht := by decide },
  { original := ⟨61182, by norm_num⟩, p := 766237, hp := Block60928.hp766237, r := 575149, t := 504554, hrt := by decide, hc1 := Block60928.hc1766237, hpExp := Block60928.hpExp766237, ht := by decide },
  { original := ⟨61183, by norm_num⟩, p := 766261, hp := Block60928.hp766261, r := 66608, t := 711101, hrt := by decide, hc1 := Block60928.hc1766261, hpExp := Block60928.hpExp766261, ht := by decide },
  { original := ⟨61184, by norm_num⟩, p := 766301, hp := Block60928.hp766301, r := 44599, t := 517646, hrt := by decide, hc1 := Block60928.hc1766301, hpExp := Block60928.hpExp766301, ht := by decide },
  { original := ⟨61185, by norm_num⟩, p := 766301, hp := Block60928.hp766301, r := 45175, t := 342212, hrt := by decide, hc1 := Block60928.hc1766301, hpExp := Block60928.hpExp766301, ht := by decide },
  { original := ⟨61186, by norm_num⟩, p := 766301, hp := Block60928.hp766301, r := 212058, t := 672744, hrt := by decide, hc1 := Block60928.hc1766301, hpExp := Block60928.hpExp766301, ht := by decide },
  { original := ⟨61187, by norm_num⟩, p := 766321, hp := Block60928.hp766321, r := 585060, t := 39474, hrt := by decide, hc1 := Block60928.hc1766321, hpExp := Block60928.hpExp766321, ht := by decide },
  { original := ⟨61188, by norm_num⟩, p := 766361, hp := Block60928.hp766361, r := 350402, t := 453316, hrt := by decide, hc1 := Block60928.hc1766361, hpExp := Block60928.hpExp766361, ht := by decide },
  { original := ⟨61189, by norm_num⟩, p := 766369, hp := Block60928.hp766369, r := 27170, t := 71478, hrt := by decide, hc1 := Block60928.hc1766369, hpExp := Block60928.hpExp766369, ht := by decide },
  { original := ⟨61190, by norm_num⟩, p := 766373, hp := Block60928.hp766373, r := 26105, t := 266879, hrt := by decide, hc1 := Block60928.hc1766373, hpExp := Block60928.hpExp766373, ht := by decide },
  { original := ⟨61191, by norm_num⟩, p := 766373, hp := Block60928.hp766373, r := 129868, t := 558474, hrt := by decide, hc1 := Block60928.hc1766373, hpExp := Block60928.hpExp766373, ht := by decide },
  { original := ⟨61192, by norm_num⟩, p := 766373, hp := Block60928.hp766373, r := 637609, t := 707393, hrt := by decide, hc1 := Block60928.hc1766373, hpExp := Block60928.hpExp766373, ht := by decide },
  { original := ⟨61193, by norm_num⟩, p := 766387, hp := Block60928.hp766387, r := 52108, t := 685392, hrt := by decide, hc1 := Block60928.hc1766387, hpExp := Block60928.hpExp766387, ht := by decide },
  { original := ⟨61194, by norm_num⟩, p := 766387, hp := Block60928.hp766387, r := 314504, t := 131434, hrt := by decide, hc1 := Block60928.hc1766387, hpExp := Block60928.hpExp766387, ht := by decide },
  { original := ⟨61195, by norm_num⟩, p := 766387, hp := Block60928.hp766387, r := 719112, t := 715948, hrt := by decide, hc1 := Block60928.hc1766387, hpExp := Block60928.hpExp766387, ht := by decide },
  { original := ⟨61196, by norm_num⟩, p := 766393, hp := Block60928.hp766393, r := 117171, t := 195989, hrt := by decide, hc1 := Block60928.hc1766393, hpExp := Block60928.hpExp766393, ht := by decide },
  { original := ⟨61197, by norm_num⟩, p := 766399, hp := Block60928.hp766399, r := 23099, t := 680957, hrt := by decide, hc1 := Block60928.hc1766399, hpExp := Block60928.hpExp766399, ht := by decide },
  { original := ⟨61198, by norm_num⟩, p := 766421, hp := Block60928.hp766421, r := 256636, t := 224890, hrt := by decide, hc1 := Block60928.hc1766421, hpExp := Block60928.hpExp766421, ht := by decide },
  { original := ⟨61199, by norm_num⟩, p := 766453, hp := Block60928.hp766453, r := 644676, t := 346388, hrt := by decide, hc1 := Block60928.hc1766453, hpExp := Block60928.hpExp766453, ht := by decide },
  { original := ⟨61200, by norm_num⟩, p := 766457, hp := Block60928.hp766457, r := 238465, t := 249446, hrt := by decide, hc1 := Block60928.hc1766457, hpExp := Block60928.hpExp766457, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime60928 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert60928 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert60928_original : CertSeq 60928 cert60928 := by intro i; fin_cases i <;> rfl

theorem cert60928_rawRoot (i : Fin 256) : rawEval (cert60928 i).p (cert60928 i).r = 0 := by
  exact cert_rawRoot (cert60928 i)

@[simp] theorem prime60928_absNorm (i : Fin 256) :
    (prime60928 i).asIdeal.absNorm = (cert60928 i).p := by
  simp [prime60928]

@[simp] theorem prime60928_inertiaDeg (i : Fin 256) :
    (prime60928 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime60928]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert60928_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert60928_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime60928_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime60928_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
