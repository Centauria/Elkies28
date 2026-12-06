import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block59904
theorem hp748817 : Nat.Prime 748817 := by norm_num
theorem hc1748817 : (K28Cubic.c1 : ZMod 748817) ≠ 0 := by decide
theorem hpExp748817 : ¬ 748817 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 748817 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp748819 : Nat.Prime 748819 := by norm_num
theorem hc1748819 : (K28Cubic.c1 : ZMod 748819) ≠ 0 := by decide
theorem hpExp748819 : ¬ 748819 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 748819 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp748823 : Nat.Prime 748823 := by norm_num
theorem hc1748823 : (K28Cubic.c1 : ZMod 748823) ≠ 0 := by decide
theorem hpExp748823 : ¬ 748823 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 748823 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp748829 : Nat.Prime 748829 := by norm_num
theorem hc1748829 : (K28Cubic.c1 : ZMod 748829) ≠ 0 := by decide
theorem hpExp748829 : ¬ 748829 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 748829 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp748849 : Nat.Prime 748849 := by norm_num
theorem hc1748849 : (K28Cubic.c1 : ZMod 748849) ≠ 0 := by decide
theorem hpExp748849 : ¬ 748849 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 748849 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp748871 : Nat.Prime 748871 := by norm_num
theorem hc1748871 : (K28Cubic.c1 : ZMod 748871) ≠ 0 := by decide
theorem hpExp748871 : ¬ 748871 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 748871 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp748877 : Nat.Prime 748877 := by norm_num
theorem hc1748877 : (K28Cubic.c1 : ZMod 748877) ≠ 0 := by decide
theorem hpExp748877 : ¬ 748877 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 748877 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp748883 : Nat.Prime 748883 := by norm_num
theorem hc1748883 : (K28Cubic.c1 : ZMod 748883) ≠ 0 := by decide
theorem hpExp748883 : ¬ 748883 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 748883 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp748973 : Nat.Prime 748973 := by norm_num
theorem hc1748973 : (K28Cubic.c1 : ZMod 748973) ≠ 0 := by decide
theorem hpExp748973 : ¬ 748973 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 748973 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp748981 : Nat.Prime 748981 := by norm_num
theorem hc1748981 : (K28Cubic.c1 : ZMod 748981) ≠ 0 := by decide
theorem hpExp748981 : ¬ 748981 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 748981 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp749027 : Nat.Prime 749027 := by norm_num
theorem hc1749027 : (K28Cubic.c1 : ZMod 749027) ≠ 0 := by decide
theorem hpExp749027 : ¬ 749027 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 749027 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp749051 : Nat.Prime 749051 := by norm_num
theorem hc1749051 : (K28Cubic.c1 : ZMod 749051) ≠ 0 := by decide
theorem hpExp749051 : ¬ 749051 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 749051 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp749069 : Nat.Prime 749069 := by norm_num
theorem hc1749069 : (K28Cubic.c1 : ZMod 749069) ≠ 0 := by decide
theorem hpExp749069 : ¬ 749069 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 749069 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp749081 : Nat.Prime 749081 := by norm_num
theorem hc1749081 : (K28Cubic.c1 : ZMod 749081) ≠ 0 := by decide
theorem hpExp749081 : ¬ 749081 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 749081 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp749083 : Nat.Prime 749083 := by norm_num
theorem hc1749083 : (K28Cubic.c1 : ZMod 749083) ≠ 0 := by decide
theorem hpExp749083 : ¬ 749083 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 749083 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp749093 : Nat.Prime 749093 := by norm_num
theorem hc1749093 : (K28Cubic.c1 : ZMod 749093) ≠ 0 := by decide
theorem hpExp749093 : ¬ 749093 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 749093 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp749129 : Nat.Prime 749129 := by norm_num
theorem hc1749129 : (K28Cubic.c1 : ZMod 749129) ≠ 0 := by decide
theorem hpExp749129 : ¬ 749129 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 749129 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp749149 : Nat.Prime 749149 := by norm_num
theorem hc1749149 : (K28Cubic.c1 : ZMod 749149) ≠ 0 := by decide
theorem hpExp749149 : ¬ 749149 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 749149 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp749153 : Nat.Prime 749153 := by norm_num
theorem hc1749153 : (K28Cubic.c1 : ZMod 749153) ≠ 0 := by decide
theorem hpExp749153 : ¬ 749153 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 749153 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp749167 : Nat.Prime 749167 := by norm_num
theorem hc1749167 : (K28Cubic.c1 : ZMod 749167) ≠ 0 := by decide
theorem hpExp749167 : ¬ 749167 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 749167 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp749171 : Nat.Prime 749171 := by norm_num
theorem hc1749171 : (K28Cubic.c1 : ZMod 749171) ≠ 0 := by decide
theorem hpExp749171 : ¬ 749171 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 749171 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp749183 : Nat.Prime 749183 := by norm_num
theorem hc1749183 : (K28Cubic.c1 : ZMod 749183) ≠ 0 := by decide
theorem hpExp749183 : ¬ 749183 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 749183 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp749197 : Nat.Prime 749197 := by norm_num
theorem hc1749197 : (K28Cubic.c1 : ZMod 749197) ≠ 0 := by decide
theorem hpExp749197 : ¬ 749197 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 749197 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp749237 : Nat.Prime 749237 := by norm_num
theorem hc1749237 : (K28Cubic.c1 : ZMod 749237) ≠ 0 := by decide
theorem hpExp749237 : ¬ 749237 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 749237 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp749249 : Nat.Prime 749249 := by norm_num
theorem hc1749249 : (K28Cubic.c1 : ZMod 749249) ≠ 0 := by decide
theorem hpExp749249 : ¬ 749249 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 749249 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp749267 : Nat.Prime 749267 := by norm_num
theorem hc1749267 : (K28Cubic.c1 : ZMod 749267) ≠ 0 := by decide
theorem hpExp749267 : ¬ 749267 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 749267 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp749279 : Nat.Prime 749279 := by norm_num
theorem hc1749279 : (K28Cubic.c1 : ZMod 749279) ≠ 0 := by decide
theorem hpExp749279 : ¬ 749279 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 749279 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp749297 : Nat.Prime 749297 := by norm_num
theorem hc1749297 : (K28Cubic.c1 : ZMod 749297) ≠ 0 := by decide
theorem hpExp749297 : ¬ 749297 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 749297 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp749299 : Nat.Prime 749299 := by norm_num
theorem hc1749299 : (K28Cubic.c1 : ZMod 749299) ≠ 0 := by decide
theorem hpExp749299 : ¬ 749299 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 749299 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp749323 : Nat.Prime 749323 := by norm_num
theorem hc1749323 : (K28Cubic.c1 : ZMod 749323) ≠ 0 := by decide
theorem hpExp749323 : ¬ 749323 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 749323 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp749339 : Nat.Prime 749339 := by norm_num
theorem hc1749339 : (K28Cubic.c1 : ZMod 749339) ≠ 0 := by decide
theorem hpExp749339 : ¬ 749339 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 749339 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp749347 : Nat.Prime 749347 := by norm_num
theorem hc1749347 : (K28Cubic.c1 : ZMod 749347) ≠ 0 := by decide
theorem hpExp749347 : ¬ 749347 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 749347 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp749383 : Nat.Prime 749383 := by norm_num
theorem hc1749383 : (K28Cubic.c1 : ZMod 749383) ≠ 0 := by decide
theorem hpExp749383 : ¬ 749383 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 749383 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp749393 : Nat.Prime 749393 := by norm_num
theorem hc1749393 : (K28Cubic.c1 : ZMod 749393) ≠ 0 := by decide
theorem hpExp749393 : ¬ 749393 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 749393 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp749401 : Nat.Prime 749401 := by norm_num
theorem hc1749401 : (K28Cubic.c1 : ZMod 749401) ≠ 0 := by decide
theorem hpExp749401 : ¬ 749401 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 749401 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp749423 : Nat.Prime 749423 := by norm_num
theorem hc1749423 : (K28Cubic.c1 : ZMod 749423) ≠ 0 := by decide
theorem hpExp749423 : ¬ 749423 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 749423 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp749431 : Nat.Prime 749431 := by norm_num
theorem hc1749431 : (K28Cubic.c1 : ZMod 749431) ≠ 0 := by decide
theorem hpExp749431 : ¬ 749431 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 749431 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp749453 : Nat.Prime 749453 := by norm_num
theorem hc1749453 : (K28Cubic.c1 : ZMod 749453) ≠ 0 := by decide
theorem hpExp749453 : ¬ 749453 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 749453 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp749461 : Nat.Prime 749461 := by norm_num
theorem hc1749461 : (K28Cubic.c1 : ZMod 749461) ≠ 0 := by decide
theorem hpExp749461 : ¬ 749461 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 749461 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp749557 : Nat.Prime 749557 := by norm_num
theorem hc1749557 : (K28Cubic.c1 : ZMod 749557) ≠ 0 := by decide
theorem hpExp749557 : ¬ 749557 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 749557 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp749587 : Nat.Prime 749587 := by norm_num
theorem hc1749587 : (K28Cubic.c1 : ZMod 749587) ≠ 0 := by decide
theorem hpExp749587 : ¬ 749587 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 749587 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp749653 : Nat.Prime 749653 := by norm_num
theorem hc1749653 : (K28Cubic.c1 : ZMod 749653) ≠ 0 := by decide
theorem hpExp749653 : ¬ 749653 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 749653 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp749677 : Nat.Prime 749677 := by norm_num
theorem hc1749677 : (K28Cubic.c1 : ZMod 749677) ≠ 0 := by decide
theorem hpExp749677 : ¬ 749677 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 749677 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp749701 : Nat.Prime 749701 := by norm_num
theorem hc1749701 : (K28Cubic.c1 : ZMod 749701) ≠ 0 := by decide
theorem hpExp749701 : ¬ 749701 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 749701 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp749729 : Nat.Prime 749729 := by norm_num
theorem hc1749729 : (K28Cubic.c1 : ZMod 749729) ≠ 0 := by decide
theorem hpExp749729 : ¬ 749729 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 749729 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp749741 : Nat.Prime 749741 := by norm_num
theorem hc1749741 : (K28Cubic.c1 : ZMod 749741) ≠ 0 := by decide
theorem hpExp749741 : ¬ 749741 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 749741 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp749761 : Nat.Prime 749761 := by norm_num
theorem hc1749761 : (K28Cubic.c1 : ZMod 749761) ≠ 0 := by decide
theorem hpExp749761 : ¬ 749761 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 749761 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp749779 : Nat.Prime 749779 := by norm_num
theorem hc1749779 : (K28Cubic.c1 : ZMod 749779) ≠ 0 := by decide
theorem hpExp749779 : ¬ 749779 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 749779 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp749803 : Nat.Prime 749803 := by norm_num
theorem hc1749803 : (K28Cubic.c1 : ZMod 749803) ≠ 0 := by decide
theorem hpExp749803 : ¬ 749803 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 749803 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp749807 : Nat.Prime 749807 := by norm_num
theorem hc1749807 : (K28Cubic.c1 : ZMod 749807) ≠ 0 := by decide
theorem hpExp749807 : ¬ 749807 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 749807 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp749851 : Nat.Prime 749851 := by norm_num
theorem hc1749851 : (K28Cubic.c1 : ZMod 749851) ≠ 0 := by decide
theorem hpExp749851 : ¬ 749851 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 749851 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp749909 : Nat.Prime 749909 := by norm_num
theorem hc1749909 : (K28Cubic.c1 : ZMod 749909) ≠ 0 := by decide
theorem hpExp749909 : ¬ 749909 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 749909 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp749923 : Nat.Prime 749923 := by norm_num
theorem hc1749923 : (K28Cubic.c1 : ZMod 749923) ≠ 0 := by decide
theorem hpExp749923 : ¬ 749923 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 749923 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp749927 : Nat.Prime 749927 := by norm_num
theorem hc1749927 : (K28Cubic.c1 : ZMod 749927) ≠ 0 := by decide
theorem hpExp749927 : ¬ 749927 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 749927 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp749941 : Nat.Prime 749941 := by norm_num
theorem hc1749941 : (K28Cubic.c1 : ZMod 749941) ≠ 0 := by decide
theorem hpExp749941 : ¬ 749941 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 749941 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp749971 : Nat.Prime 749971 := by norm_num
theorem hc1749971 : (K28Cubic.c1 : ZMod 749971) ≠ 0 := by decide
theorem hpExp749971 : ¬ 749971 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 749971 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp749993 : Nat.Prime 749993 := by norm_num
theorem hc1749993 : (K28Cubic.c1 : ZMod 749993) ≠ 0 := by decide
theorem hpExp749993 : ¬ 749993 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 749993 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp750019 : Nat.Prime 750019 := by norm_num
theorem hc1750019 : (K28Cubic.c1 : ZMod 750019) ≠ 0 := by decide
theorem hpExp750019 : ¬ 750019 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 750019 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp750077 : Nat.Prime 750077 := by norm_num
theorem hc1750077 : (K28Cubic.c1 : ZMod 750077) ≠ 0 := by decide
theorem hpExp750077 : ¬ 750077 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 750077 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp750083 : Nat.Prime 750083 := by norm_num
theorem hc1750083 : (K28Cubic.c1 : ZMod 750083) ≠ 0 := by decide
theorem hpExp750083 : ¬ 750083 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 750083 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp750097 : Nat.Prime 750097 := by norm_num
theorem hc1750097 : (K28Cubic.c1 : ZMod 750097) ≠ 0 := by decide
theorem hpExp750097 : ¬ 750097 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 750097 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp750119 : Nat.Prime 750119 := by norm_num
theorem hc1750119 : (K28Cubic.c1 : ZMod 750119) ≠ 0 := by decide
theorem hpExp750119 : ¬ 750119 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 750119 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp750131 : Nat.Prime 750131 := by norm_num
theorem hc1750131 : (K28Cubic.c1 : ZMod 750131) ≠ 0 := by decide
theorem hpExp750131 : ¬ 750131 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 750131 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp750137 : Nat.Prime 750137 := by norm_num
theorem hc1750137 : (K28Cubic.c1 : ZMod 750137) ≠ 0 := by decide
theorem hpExp750137 : ¬ 750137 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 750137 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp750157 : Nat.Prime 750157 := by norm_num
theorem hc1750157 : (K28Cubic.c1 : ZMod 750157) ≠ 0 := by decide
theorem hpExp750157 : ¬ 750157 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 750157 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp750161 : Nat.Prime 750161 := by norm_num
theorem hc1750161 : (K28Cubic.c1 : ZMod 750161) ≠ 0 := by decide
theorem hpExp750161 : ¬ 750161 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 750161 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp750163 : Nat.Prime 750163 := by norm_num
theorem hc1750163 : (K28Cubic.c1 : ZMod 750163) ≠ 0 := by decide
theorem hpExp750163 : ¬ 750163 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 750163 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp750173 : Nat.Prime 750173 := by norm_num
theorem hc1750173 : (K28Cubic.c1 : ZMod 750173) ≠ 0 := by decide
theorem hpExp750173 : ¬ 750173 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 750173 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp750179 : Nat.Prime 750179 := by norm_num
theorem hc1750179 : (K28Cubic.c1 : ZMod 750179) ≠ 0 := by decide
theorem hpExp750179 : ¬ 750179 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 750179 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp750223 : Nat.Prime 750223 := by norm_num
theorem hc1750223 : (K28Cubic.c1 : ZMod 750223) ≠ 0 := by decide
theorem hpExp750223 : ¬ 750223 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 750223 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp750229 : Nat.Prime 750229 := by norm_num
theorem hc1750229 : (K28Cubic.c1 : ZMod 750229) ≠ 0 := by decide
theorem hpExp750229 : ¬ 750229 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 750229 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp750313 : Nat.Prime 750313 := by norm_num
theorem hc1750313 : (K28Cubic.c1 : ZMod 750313) ≠ 0 := by decide
theorem hpExp750313 : ¬ 750313 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 750313 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp750353 : Nat.Prime 750353 := by norm_num
theorem hc1750353 : (K28Cubic.c1 : ZMod 750353) ≠ 0 := by decide
theorem hpExp750353 : ¬ 750353 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 750353 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp750383 : Nat.Prime 750383 := by norm_num
theorem hc1750383 : (K28Cubic.c1 : ZMod 750383) ≠ 0 := by decide
theorem hpExp750383 : ¬ 750383 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 750383 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp750413 : Nat.Prime 750413 := by norm_num
theorem hc1750413 : (K28Cubic.c1 : ZMod 750413) ≠ 0 := by decide
theorem hpExp750413 : ¬ 750413 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 750413 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp750419 : Nat.Prime 750419 := by norm_num
theorem hc1750419 : (K28Cubic.c1 : ZMod 750419) ≠ 0 := by decide
theorem hpExp750419 : ¬ 750419 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 750419 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp750437 : Nat.Prime 750437 := by norm_num
theorem hc1750437 : (K28Cubic.c1 : ZMod 750437) ≠ 0 := by decide
theorem hpExp750437 : ¬ 750437 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 750437 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp750457 : Nat.Prime 750457 := by norm_num
theorem hc1750457 : (K28Cubic.c1 : ZMod 750457) ≠ 0 := by decide
theorem hpExp750457 : ¬ 750457 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 750457 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp750487 : Nat.Prime 750487 := by norm_num
theorem hc1750487 : (K28Cubic.c1 : ZMod 750487) ≠ 0 := by decide
theorem hpExp750487 : ¬ 750487 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 750487 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp750509 : Nat.Prime 750509 := by norm_num
theorem hc1750509 : (K28Cubic.c1 : ZMod 750509) ≠ 0 := by decide
theorem hpExp750509 : ¬ 750509 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 750509 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp750517 : Nat.Prime 750517 := by norm_num
theorem hc1750517 : (K28Cubic.c1 : ZMod 750517) ≠ 0 := by decide
theorem hpExp750517 : ¬ 750517 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 750517 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp750521 : Nat.Prime 750521 := by norm_num
theorem hc1750521 : (K28Cubic.c1 : ZMod 750521) ≠ 0 := by decide
theorem hpExp750521 : ¬ 750521 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 750521 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp750553 : Nat.Prime 750553 := by norm_num
theorem hc1750553 : (K28Cubic.c1 : ZMod 750553) ≠ 0 := by decide
theorem hpExp750553 : ¬ 750553 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 750553 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp750571 : Nat.Prime 750571 := by norm_num
theorem hc1750571 : (K28Cubic.c1 : ZMod 750571) ≠ 0 := by decide
theorem hpExp750571 : ¬ 750571 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 750571 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp750613 : Nat.Prime 750613 := by norm_num
theorem hc1750613 : (K28Cubic.c1 : ZMod 750613) ≠ 0 := by decide
theorem hpExp750613 : ¬ 750613 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 750613 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp750641 : Nat.Prime 750641 := by norm_num
theorem hc1750641 : (K28Cubic.c1 : ZMod 750641) ≠ 0 := by decide
theorem hpExp750641 : ¬ 750641 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 750641 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp750653 : Nat.Prime 750653 := by norm_num
theorem hc1750653 : (K28Cubic.c1 : ZMod 750653) ≠ 0 := by decide
theorem hpExp750653 : ¬ 750653 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 750653 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp750661 : Nat.Prime 750661 := by norm_num
theorem hc1750661 : (K28Cubic.c1 : ZMod 750661) ≠ 0 := by decide
theorem hpExp750661 : ¬ 750661 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 750661 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp750679 : Nat.Prime 750679 := by norm_num
theorem hc1750679 : (K28Cubic.c1 : ZMod 750679) ≠ 0 := by decide
theorem hpExp750679 : ¬ 750679 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 750679 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp750707 : Nat.Prime 750707 := by norm_num
theorem hc1750707 : (K28Cubic.c1 : ZMod 750707) ≠ 0 := by decide
theorem hpExp750707 : ¬ 750707 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 750707 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp750713 : Nat.Prime 750713 := by norm_num
theorem hc1750713 : (K28Cubic.c1 : ZMod 750713) ≠ 0 := by decide
theorem hpExp750713 : ¬ 750713 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 750713 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp750719 : Nat.Prime 750719 := by norm_num
theorem hc1750719 : (K28Cubic.c1 : ZMod 750719) ≠ 0 := by decide
theorem hpExp750719 : ¬ 750719 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 750719 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp750721 : Nat.Prime 750721 := by norm_num
theorem hc1750721 : (K28Cubic.c1 : ZMod 750721) ≠ 0 := by decide
theorem hpExp750721 : ¬ 750721 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 750721 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp750749 : Nat.Prime 750749 := by norm_num
theorem hc1750749 : (K28Cubic.c1 : ZMod 750749) ≠ 0 := by decide
theorem hpExp750749 : ¬ 750749 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 750749 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp750787 : Nat.Prime 750787 := by norm_num
theorem hc1750787 : (K28Cubic.c1 : ZMod 750787) ≠ 0 := by decide
theorem hpExp750787 : ¬ 750787 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 750787 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp750791 : Nat.Prime 750791 := by norm_num
theorem hc1750791 : (K28Cubic.c1 : ZMod 750791) ≠ 0 := by decide
theorem hpExp750791 : ¬ 750791 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 750791 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp750797 : Nat.Prime 750797 := by norm_num
theorem hc1750797 : (K28Cubic.c1 : ZMod 750797) ≠ 0 := by decide
theorem hpExp750797 : ¬ 750797 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 750797 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp750803 : Nat.Prime 750803 := by norm_num
theorem hc1750803 : (K28Cubic.c1 : ZMod 750803) ≠ 0 := by decide
theorem hpExp750803 : ¬ 750803 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 750803 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp750817 : Nat.Prime 750817 := by norm_num
theorem hc1750817 : (K28Cubic.c1 : ZMod 750817) ≠ 0 := by decide
theorem hpExp750817 : ¬ 750817 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 750817 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp750829 : Nat.Prime 750829 := by norm_num
theorem hc1750829 : (K28Cubic.c1 : ZMod 750829) ≠ 0 := by decide
theorem hpExp750829 : ¬ 750829 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 750829 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp750853 : Nat.Prime 750853 := by norm_num
theorem hc1750853 : (K28Cubic.c1 : ZMod 750853) ≠ 0 := by decide
theorem hpExp750853 : ¬ 750853 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 750853 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp750857 : Nat.Prime 750857 := by norm_num
theorem hc1750857 : (K28Cubic.c1 : ZMod 750857) ≠ 0 := by decide
theorem hpExp750857 : ¬ 750857 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 750857 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp750863 : Nat.Prime 750863 := by norm_num
theorem hc1750863 : (K28Cubic.c1 : ZMod 750863) ≠ 0 := by decide
theorem hpExp750863 : ¬ 750863 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 750863 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp750917 : Nat.Prime 750917 := by norm_num
theorem hc1750917 : (K28Cubic.c1 : ZMod 750917) ≠ 0 := by decide
theorem hpExp750917 : ¬ 750917 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 750917 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp750943 : Nat.Prime 750943 := by norm_num
theorem hc1750943 : (K28Cubic.c1 : ZMod 750943) ≠ 0 := by decide
theorem hpExp750943 : ¬ 750943 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 750943 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp750983 : Nat.Prime 750983 := by norm_num
theorem hc1750983 : (K28Cubic.c1 : ZMod 750983) ≠ 0 := by decide
theorem hpExp750983 : ¬ 750983 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 750983 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp751001 : Nat.Prime 751001 := by norm_num
theorem hc1751001 : (K28Cubic.c1 : ZMod 751001) ≠ 0 := by decide
theorem hpExp751001 : ¬ 751001 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 751001 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp751021 : Nat.Prime 751021 := by norm_num
theorem hc1751021 : (K28Cubic.c1 : ZMod 751021) ≠ 0 := by decide
theorem hpExp751021 : ¬ 751021 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 751021 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp751027 : Nat.Prime 751027 := by norm_num
theorem hc1751027 : (K28Cubic.c1 : ZMod 751027) ≠ 0 := by decide
theorem hpExp751027 : ¬ 751027 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 751027 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp751057 : Nat.Prime 751057 := by norm_num
theorem hc1751057 : (K28Cubic.c1 : ZMod 751057) ≠ 0 := by decide
theorem hpExp751057 : ¬ 751057 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 751057 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp751061 : Nat.Prime 751061 := by norm_num
theorem hc1751061 : (K28Cubic.c1 : ZMod 751061) ≠ 0 := by decide
theorem hpExp751061 : ¬ 751061 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 751061 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp751087 : Nat.Prime 751087 := by norm_num
theorem hc1751087 : (K28Cubic.c1 : ZMod 751087) ≠ 0 := by decide
theorem hpExp751087 : ¬ 751087 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 751087 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp751123 : Nat.Prime 751123 := by norm_num
theorem hc1751123 : (K28Cubic.c1 : ZMod 751123) ≠ 0 := by decide
theorem hpExp751123 : ¬ 751123 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 751123 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp751133 : Nat.Prime 751133 := by norm_num
theorem hc1751133 : (K28Cubic.c1 : ZMod 751133) ≠ 0 := by decide
theorem hpExp751133 : ¬ 751133 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 751133 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp751139 : Nat.Prime 751139 := by norm_num
theorem hc1751139 : (K28Cubic.c1 : ZMod 751139) ≠ 0 := by decide
theorem hpExp751139 : ¬ 751139 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 751139 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp751147 : Nat.Prime 751147 := by norm_num
theorem hc1751147 : (K28Cubic.c1 : ZMod 751147) ≠ 0 := by decide
theorem hpExp751147 : ¬ 751147 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 751147 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp751181 : Nat.Prime 751181 := by norm_num
theorem hc1751181 : (K28Cubic.c1 : ZMod 751181) ≠ 0 := by decide
theorem hpExp751181 : ¬ 751181 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 751181 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp751189 : Nat.Prime 751189 := by norm_num
theorem hc1751189 : (K28Cubic.c1 : ZMod 751189) ≠ 0 := by decide
theorem hpExp751189 : ¬ 751189 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 751189 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp751193 : Nat.Prime 751193 := by norm_num
theorem hc1751193 : (K28Cubic.c1 : ZMod 751193) ≠ 0 := by decide
theorem hpExp751193 : ¬ 751193 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 751193 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp751217 : Nat.Prime 751217 := by norm_num
theorem hc1751217 : (K28Cubic.c1 : ZMod 751217) ≠ 0 := by decide
theorem hpExp751217 : ¬ 751217 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 751217 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp751237 : Nat.Prime 751237 := by norm_num
theorem hc1751237 : (K28Cubic.c1 : ZMod 751237) ≠ 0 := by decide
theorem hpExp751237 : ¬ 751237 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 751237 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp751277 : Nat.Prime 751277 := by norm_num
theorem hc1751277 : (K28Cubic.c1 : ZMod 751277) ≠ 0 := by decide
theorem hpExp751277 : ¬ 751277 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 751277 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp751291 : Nat.Prime 751291 := by norm_num
theorem hc1751291 : (K28Cubic.c1 : ZMod 751291) ≠ 0 := by decide
theorem hpExp751291 : ¬ 751291 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 751291 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp751297 : Nat.Prime 751297 := by norm_num
theorem hc1751297 : (K28Cubic.c1 : ZMod 751297) ≠ 0 := by decide
theorem hpExp751297 : ¬ 751297 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 751297 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp751307 : Nat.Prime 751307 := by norm_num
theorem hc1751307 : (K28Cubic.c1 : ZMod 751307) ≠ 0 := by decide
theorem hpExp751307 : ¬ 751307 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 751307 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp751319 : Nat.Prime 751319 := by norm_num
theorem hc1751319 : (K28Cubic.c1 : ZMod 751319) ≠ 0 := by decide
theorem hpExp751319 : ¬ 751319 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 751319 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp751321 : Nat.Prime 751321 := by norm_num
theorem hc1751321 : (K28Cubic.c1 : ZMod 751321) ≠ 0 := by decide
theorem hpExp751321 : ¬ 751321 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 751321 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp751327 : Nat.Prime 751327 := by norm_num
theorem hc1751327 : (K28Cubic.c1 : ZMod 751327) ≠ 0 := by decide
theorem hpExp751327 : ¬ 751327 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 751327 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp751343 : Nat.Prime 751343 := by norm_num
theorem hc1751343 : (K28Cubic.c1 : ZMod 751343) ≠ 0 := by decide
theorem hpExp751343 : ¬ 751343 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 751343 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp751351 : Nat.Prime 751351 := by norm_num
theorem hc1751351 : (K28Cubic.c1 : ZMod 751351) ≠ 0 := by decide
theorem hpExp751351 : ¬ 751351 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 751351 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp751357 : Nat.Prime 751357 := by norm_num
theorem hc1751357 : (K28Cubic.c1 : ZMod 751357) ≠ 0 := by decide
theorem hpExp751357 : ¬ 751357 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 751357 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp751379 : Nat.Prime 751379 := by norm_num
theorem hc1751379 : (K28Cubic.c1 : ZMod 751379) ≠ 0 := by decide
theorem hpExp751379 : ¬ 751379 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 751379 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp751411 : Nat.Prime 751411 := by norm_num
theorem hc1751411 : (K28Cubic.c1 : ZMod 751411) ≠ 0 := by decide
theorem hpExp751411 : ¬ 751411 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 751411 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp751453 : Nat.Prime 751453 := by norm_num
theorem hc1751453 : (K28Cubic.c1 : ZMod 751453) ≠ 0 := by decide
theorem hpExp751453 : ¬ 751453 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 751453 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp751463 : Nat.Prime 751463 := by norm_num
theorem hc1751463 : (K28Cubic.c1 : ZMod 751463) ≠ 0 := by decide
theorem hpExp751463 : ¬ 751463 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 751463 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp751523 : Nat.Prime 751523 := by norm_num
theorem hc1751523 : (K28Cubic.c1 : ZMod 751523) ≠ 0 := by decide
theorem hpExp751523 : ¬ 751523 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 751523 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp751529 : Nat.Prime 751529 := by norm_num
theorem hc1751529 : (K28Cubic.c1 : ZMod 751529) ≠ 0 := by decide
theorem hpExp751529 : ¬ 751529 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 751529 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp751549 : Nat.Prime 751549 := by norm_num
theorem hc1751549 : (K28Cubic.c1 : ZMod 751549) ≠ 0 := by decide
theorem hpExp751549 : ¬ 751549 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 751549 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp751567 : Nat.Prime 751567 := by norm_num
theorem hc1751567 : (K28Cubic.c1 : ZMod 751567) ≠ 0 := by decide
theorem hpExp751567 : ¬ 751567 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 751567 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp751579 : Nat.Prime 751579 := by norm_num
theorem hc1751579 : (K28Cubic.c1 : ZMod 751579) ≠ 0 := by decide
theorem hpExp751579 : ¬ 751579 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 751579 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp751627 : Nat.Prime 751627 := by norm_num
theorem hc1751627 : (K28Cubic.c1 : ZMod 751627) ≠ 0 := by decide
theorem hpExp751627 : ¬ 751627 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 751627 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp751631 : Nat.Prime 751631 := by norm_num
theorem hc1751631 : (K28Cubic.c1 : ZMod 751631) ≠ 0 := by decide
theorem hpExp751631 : ¬ 751631 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 751631 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp751633 : Nat.Prime 751633 := by norm_num
theorem hc1751633 : (K28Cubic.c1 : ZMod 751633) ≠ 0 := by decide
theorem hpExp751633 : ¬ 751633 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 751633 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp751637 : Nat.Prime 751637 := by norm_num
theorem hc1751637 : (K28Cubic.c1 : ZMod 751637) ≠ 0 := by decide
theorem hpExp751637 : ¬ 751637 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 751637 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp751661 : Nat.Prime 751661 := by norm_num
theorem hc1751661 : (K28Cubic.c1 : ZMod 751661) ≠ 0 := by decide
theorem hpExp751661 : ¬ 751661 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 751661 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp751669 : Nat.Prime 751669 := by norm_num
theorem hc1751669 : (K28Cubic.c1 : ZMod 751669) ≠ 0 := by decide
theorem hpExp751669 : ¬ 751669 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 751669 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp751691 : Nat.Prime 751691 := by norm_num
theorem hc1751691 : (K28Cubic.c1 : ZMod 751691) ≠ 0 := by decide
theorem hpExp751691 : ¬ 751691 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 751691 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp751711 : Nat.Prime 751711 := by norm_num
theorem hc1751711 : (K28Cubic.c1 : ZMod 751711) ≠ 0 := by decide
theorem hpExp751711 : ¬ 751711 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 751711 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp751717 : Nat.Prime 751717 := by norm_num
theorem hc1751717 : (K28Cubic.c1 : ZMod 751717) ≠ 0 := by decide
theorem hpExp751717 : ¬ 751717 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 751717 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp751739 : Nat.Prime 751739 := by norm_num
theorem hc1751739 : (K28Cubic.c1 : ZMod 751739) ≠ 0 := by decide
theorem hpExp751739 : ¬ 751739 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 751739 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp751747 : Nat.Prime 751747 := by norm_num
theorem hc1751747 : (K28Cubic.c1 : ZMod 751747) ≠ 0 := by decide
theorem hpExp751747 : ¬ 751747 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 751747 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp751763 : Nat.Prime 751763 := by norm_num
theorem hc1751763 : (K28Cubic.c1 : ZMod 751763) ≠ 0 := by decide
theorem hpExp751763 : ¬ 751763 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 751763 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp751787 : Nat.Prime 751787 := by norm_num
theorem hc1751787 : (K28Cubic.c1 : ZMod 751787) ≠ 0 := by decide
theorem hpExp751787 : ¬ 751787 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 751787 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp751813 : Nat.Prime 751813 := by norm_num
theorem hc1751813 : (K28Cubic.c1 : ZMod 751813) ≠ 0 := by decide
theorem hpExp751813 : ¬ 751813 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 751813 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp751823 : Nat.Prime 751823 := by norm_num
theorem hc1751823 : (K28Cubic.c1 : ZMod 751823) ≠ 0 := by decide
theorem hpExp751823 : ¬ 751823 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 751823 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp751853 : Nat.Prime 751853 := by norm_num
theorem hc1751853 : (K28Cubic.c1 : ZMod 751853) ≠ 0 := by decide
theorem hpExp751853 : ¬ 751853 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 751853 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp751871 : Nat.Prime 751871 := by norm_num
theorem hc1751871 : (K28Cubic.c1 : ZMod 751871) ≠ 0 := by decide
theorem hpExp751871 : ¬ 751871 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 751871 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp751879 : Nat.Prime 751879 := by norm_num
theorem hc1751879 : (K28Cubic.c1 : ZMod 751879) ≠ 0 := by decide
theorem hpExp751879 : ¬ 751879 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 751879 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp751901 : Nat.Prime 751901 := by norm_num
theorem hc1751901 : (K28Cubic.c1 : ZMod 751901) ≠ 0 := by decide
theorem hpExp751901 : ¬ 751901 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 751901 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp751921 : Nat.Prime 751921 := by norm_num
theorem hc1751921 : (K28Cubic.c1 : ZMod 751921) ≠ 0 := by decide
theorem hpExp751921 : ¬ 751921 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 751921 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp751943 : Nat.Prime 751943 := by norm_num
theorem hc1751943 : (K28Cubic.c1 : ZMod 751943) ≠ 0 := by decide
theorem hpExp751943 : ¬ 751943 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 751943 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp751957 : Nat.Prime 751957 := by norm_num
theorem hc1751957 : (K28Cubic.c1 : ZMod 751957) ≠ 0 := by decide
theorem hpExp751957 : ¬ 751957 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 751957 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp751969 : Nat.Prime 751969 := by norm_num
theorem hc1751969 : (K28Cubic.c1 : ZMod 751969) ≠ 0 := by decide
theorem hpExp751969 : ¬ 751969 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 751969 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp751987 : Nat.Prime 751987 := by norm_num
theorem hc1751987 : (K28Cubic.c1 : ZMod 751987) ≠ 0 := by decide
theorem hpExp751987 : ¬ 751987 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 751987 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp752023 : Nat.Prime 752023 := by norm_num
theorem hc1752023 : (K28Cubic.c1 : ZMod 752023) ≠ 0 := by decide
theorem hpExp752023 : ¬ 752023 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 752023 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp752033 : Nat.Prime 752033 := by norm_num
theorem hc1752033 : (K28Cubic.c1 : ZMod 752033) ≠ 0 := by decide
theorem hpExp752033 : ¬ 752033 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 752033 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp752053 : Nat.Prime 752053 := by norm_num
theorem hc1752053 : (K28Cubic.c1 : ZMod 752053) ≠ 0 := by decide
theorem hpExp752053 : ¬ 752053 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 752053 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp752083 : Nat.Prime 752083 := by norm_num
theorem hc1752083 : (K28Cubic.c1 : ZMod 752083) ≠ 0 := by decide
theorem hpExp752083 : ¬ 752083 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 752083 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp752107 : Nat.Prime 752107 := by norm_num
theorem hc1752107 : (K28Cubic.c1 : ZMod 752107) ≠ 0 := by decide
theorem hpExp752107 : ¬ 752107 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 752107 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp752117 : Nat.Prime 752117 := by norm_num
theorem hc1752117 : (K28Cubic.c1 : ZMod 752117) ≠ 0 := by decide
theorem hpExp752117 : ¬ 752117 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 752117 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp752137 : Nat.Prime 752137 := by norm_num
theorem hc1752137 : (K28Cubic.c1 : ZMod 752137) ≠ 0 := by decide
theorem hpExp752137 : ¬ 752137 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 752137 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp752149 : Nat.Prime 752149 := by norm_num
theorem hc1752149 : (K28Cubic.c1 : ZMod 752149) ≠ 0 := by decide
theorem hpExp752149 : ¬ 752149 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 752149 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp752177 : Nat.Prime 752177 := by norm_num
theorem hc1752177 : (K28Cubic.c1 : ZMod 752177) ≠ 0 := by decide
theorem hpExp752177 : ¬ 752177 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 752177 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp752197 : Nat.Prime 752197 := by norm_num
theorem hc1752197 : (K28Cubic.c1 : ZMod 752197) ≠ 0 := by decide
theorem hpExp752197 : ¬ 752197 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 752197 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp752203 : Nat.Prime 752203 := by norm_num
theorem hc1752203 : (K28Cubic.c1 : ZMod 752203) ≠ 0 := by decide
theorem hpExp752203 : ¬ 752203 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 752203 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp752207 : Nat.Prime 752207 := by norm_num
theorem hc1752207 : (K28Cubic.c1 : ZMod 752207) ≠ 0 := by decide
theorem hpExp752207 : ¬ 752207 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 752207 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp752273 : Nat.Prime 752273 := by norm_num
theorem hc1752273 : (K28Cubic.c1 : ZMod 752273) ≠ 0 := by decide
theorem hpExp752273 : ¬ 752273 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 752273 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp752359 : Nat.Prime 752359 := by norm_num
theorem hc1752359 : (K28Cubic.c1 : ZMod 752359) ≠ 0 := by decide
theorem hpExp752359 : ¬ 752359 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 752359 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp752413 : Nat.Prime 752413 := by norm_num
theorem hc1752413 : (K28Cubic.c1 : ZMod 752413) ≠ 0 := by decide
theorem hpExp752413 : ¬ 752413 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 752413 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp752431 : Nat.Prime 752431 := by norm_num
theorem hc1752431 : (K28Cubic.c1 : ZMod 752431) ≠ 0 := by decide
theorem hpExp752431 : ¬ 752431 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 752431 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp752447 : Nat.Prime 752447 := by norm_num
theorem hc1752447 : (K28Cubic.c1 : ZMod 752447) ≠ 0 := by decide
theorem hpExp752447 : ¬ 752447 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 752447 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp752449 : Nat.Prime 752449 := by norm_num
theorem hc1752449 : (K28Cubic.c1 : ZMod 752449) ≠ 0 := by decide
theorem hpExp752449 : ¬ 752449 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 752449 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp752459 : Nat.Prime 752459 := by norm_num
theorem hc1752459 : (K28Cubic.c1 : ZMod 752459) ≠ 0 := by decide
theorem hpExp752459 : ¬ 752459 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 752459 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp752483 : Nat.Prime 752483 := by norm_num
theorem hc1752483 : (K28Cubic.c1 : ZMod 752483) ≠ 0 := by decide
theorem hpExp752483 : ¬ 752483 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 752483 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block59904

/-- Raw-root certificates 59904 through 60159; original columns are stored explicitly. -/
def cert59904 : Fin 256 → RootCert := ![
  { original := ⟨59921, by norm_num⟩, p := 748817, hp := Block59904.hp748817, r := 632740, t := 314185, hrt := by decide, hc1 := Block59904.hc1748817, hpExp := Block59904.hpExp748817, ht := by decide },
  { original := ⟨59922, by norm_num⟩, p := 748819, hp := Block59904.hp748819, r := 442095, t := 272952, hrt := by decide, hc1 := Block59904.hc1748819, hpExp := Block59904.hpExp748819, ht := by decide },
  { original := ⟨59923, by norm_num⟩, p := 748823, hp := Block59904.hp748823, r := 373097, t := 251761, hrt := by decide, hc1 := Block59904.hc1748823, hpExp := Block59904.hpExp748823, ht := by decide },
  { original := ⟨59924, by norm_num⟩, p := 748823, hp := Block59904.hp748823, r := 445706, t := 717830, hrt := by decide, hc1 := Block59904.hc1748823, hpExp := Block59904.hpExp748823, ht := by decide },
  { original := ⟨59925, by norm_num⟩, p := 748823, hp := Block59904.hp748823, r := 508112, t := 528055, hrt := by decide, hc1 := Block59904.hc1748823, hpExp := Block59904.hpExp748823, ht := by decide },
  { original := ⟨59926, by norm_num⟩, p := 748829, hp := Block59904.hp748829, r := 294477, t := 176967, hrt := by decide, hc1 := Block59904.hc1748829, hpExp := Block59904.hpExp748829, ht := by decide },
  { original := ⟨59927, by norm_num⟩, p := 748849, hp := Block59904.hp748849, r := 312866, t := 661430, hrt := by decide, hc1 := Block59904.hc1748849, hpExp := Block59904.hpExp748849, ht := by decide },
  { original := ⟨59928, by norm_num⟩, p := 748871, hp := Block59904.hp748871, r := 651868, t := 294822, hrt := by decide, hc1 := Block59904.hc1748871, hpExp := Block59904.hpExp748871, ht := by decide },
  { original := ⟨59929, by norm_num⟩, p := 748877, hp := Block59904.hp748877, r := 577783, t := 632220, hrt := by decide, hc1 := Block59904.hc1748877, hpExp := Block59904.hpExp748877, ht := by decide },
  { original := ⟨59930, by norm_num⟩, p := 748883, hp := Block59904.hp748883, r := 644099, t := 231654, hrt := by decide, hc1 := Block59904.hc1748883, hpExp := Block59904.hpExp748883, ht := by decide },
  { original := ⟨59931, by norm_num⟩, p := 748973, hp := Block59904.hp748973, r := 379778, t := 49039, hrt := by decide, hc1 := Block59904.hc1748973, hpExp := Block59904.hpExp748973, ht := by decide },
  { original := ⟨59932, by norm_num⟩, p := 748981, hp := Block59904.hp748981, r := 29482, t := 491961, hrt := by decide, hc1 := Block59904.hc1748981, hpExp := Block59904.hpExp748981, ht := by decide },
  { original := ⟨59933, by norm_num⟩, p := 748981, hp := Block59904.hp748981, r := 242703, t := 415285, hrt := by decide, hc1 := Block59904.hc1748981, hpExp := Block59904.hpExp748981, ht := by decide },
  { original := ⟨59934, by norm_num⟩, p := 748981, hp := Block59904.hp748981, r := 550800, t := 590716, hrt := by decide, hc1 := Block59904.hc1748981, hpExp := Block59904.hpExp748981, ht := by decide },
  { original := ⟨59935, by norm_num⟩, p := 749027, hp := Block59904.hp749027, r := 318318, t := 669868, hrt := by decide, hc1 := Block59904.hc1749027, hpExp := Block59904.hpExp749027, ht := by decide },
  { original := ⟨59936, by norm_num⟩, p := 749051, hp := Block59904.hp749051, r := 284019, t := 628053, hrt := by decide, hc1 := Block59904.hc1749051, hpExp := Block59904.hpExp749051, ht := by decide },
  { original := ⟨59937, by norm_num⟩, p := 749069, hp := Block59904.hp749069, r := 75219, t := 395557, hrt := by decide, hc1 := Block59904.hc1749069, hpExp := Block59904.hpExp749069, ht := by decide },
  { original := ⟨59938, by norm_num⟩, p := 749081, hp := Block59904.hp749081, r := 73743, t := 377193, hrt := by decide, hc1 := Block59904.hc1749081, hpExp := Block59904.hpExp749081, ht := by decide },
  { original := ⟨59939, by norm_num⟩, p := 749083, hp := Block59904.hp749083, r := 163204, t := 727290, hrt := by decide, hc1 := Block59904.hc1749083, hpExp := Block59904.hpExp749083, ht := by decide },
  { original := ⟨59940, by norm_num⟩, p := 749093, hp := Block59904.hp749093, r := 84539, t := 286779, hrt := by decide, hc1 := Block59904.hc1749093, hpExp := Block59904.hpExp749093, ht := by decide },
  { original := ⟨59941, by norm_num⟩, p := 749129, hp := Block59904.hp749129, r := 33351, t := 2896, hrt := by decide, hc1 := Block59904.hc1749129, hpExp := Block59904.hpExp749129, ht := by decide },
  { original := ⟨59942, by norm_num⟩, p := 749149, hp := Block59904.hp749149, r := 4119, t := 691948, hrt := by decide, hc1 := Block59904.hc1749149, hpExp := Block59904.hpExp749149, ht := by decide },
  { original := ⟨59943, by norm_num⟩, p := 749149, hp := Block59904.hp749149, r := 161751, t := 146326, hrt := by decide, hc1 := Block59904.hc1749149, hpExp := Block59904.hpExp749149, ht := by decide },
  { original := ⟨59944, by norm_num⟩, p := 749149, hp := Block59904.hp749149, r := 496746, t := 660024, hrt := by decide, hc1 := Block59904.hc1749149, hpExp := Block59904.hpExp749149, ht := by decide },
  { original := ⟨59945, by norm_num⟩, p := 749153, hp := Block59904.hp749153, r := 152397, t := 238753, hrt := by decide, hc1 := Block59904.hc1749153, hpExp := Block59904.hpExp749153, ht := by decide },
  { original := ⟨59946, by norm_num⟩, p := 749167, hp := Block59904.hp749167, r := 356438, t := 174671, hrt := by decide, hc1 := Block59904.hc1749167, hpExp := Block59904.hpExp749167, ht := by decide },
  { original := ⟨59947, by norm_num⟩, p := 749171, hp := Block59904.hp749171, r := 242373, t := 4528, hrt := by decide, hc1 := Block59904.hc1749171, hpExp := Block59904.hpExp749171, ht := by decide },
  { original := ⟨59948, by norm_num⟩, p := 749171, hp := Block59904.hp749171, r := 307906, t := 47035, hrt := by decide, hc1 := Block59904.hc1749171, hpExp := Block59904.hpExp749171, ht := by decide },
  { original := ⟨59949, by norm_num⟩, p := 749171, hp := Block59904.hp749171, r := 372998, t := 697608, hrt := by decide, hc1 := Block59904.hc1749171, hpExp := Block59904.hpExp749171, ht := by decide },
  { original := ⟨59950, by norm_num⟩, p := 749183, hp := Block59904.hp749183, r := 409071, t := 215495, hrt := by decide, hc1 := Block59904.hc1749183, hpExp := Block59904.hpExp749183, ht := by decide },
  { original := ⟨59951, by norm_num⟩, p := 749197, hp := Block59904.hp749197, r := 605734, t := 261807, hrt := by decide, hc1 := Block59904.hc1749197, hpExp := Block59904.hpExp749197, ht := by decide },
  { original := ⟨59952, by norm_num⟩, p := 749237, hp := Block59904.hp749237, r := 282051, t := 216079, hrt := by decide, hc1 := Block59904.hc1749237, hpExp := Block59904.hpExp749237, ht := by decide },
  { original := ⟨59953, by norm_num⟩, p := 749249, hp := Block59904.hp749249, r := 290723, t := 552663, hrt := by decide, hc1 := Block59904.hc1749249, hpExp := Block59904.hpExp749249, ht := by decide },
  { original := ⟨59954, by norm_num⟩, p := 749267, hp := Block59904.hp749267, r := 40521, t := 424905, hrt := by decide, hc1 := Block59904.hc1749267, hpExp := Block59904.hpExp749267, ht := by decide },
  { original := ⟨59955, by norm_num⟩, p := 749267, hp := Block59904.hp749267, r := 279936, t := 177649, hrt := by decide, hc1 := Block59904.hc1749267, hpExp := Block59904.hpExp749267, ht := by decide },
  { original := ⟨59956, by norm_num⟩, p := 749267, hp := Block59904.hp749267, r := 286715, t := 146713, hrt := by decide, hc1 := Block59904.hc1749267, hpExp := Block59904.hpExp749267, ht := by decide },
  { original := ⟨59957, by norm_num⟩, p := 749279, hp := Block59904.hp749279, r := 305737, t := 120916, hrt := by decide, hc1 := Block59904.hc1749279, hpExp := Block59904.hpExp749279, ht := by decide },
  { original := ⟨59958, by norm_num⟩, p := 749297, hp := Block59904.hp749297, r := 443339, t := 336079, hrt := by decide, hc1 := Block59904.hc1749297, hpExp := Block59904.hpExp749297, ht := by decide },
  { original := ⟨59959, by norm_num⟩, p := 749299, hp := Block59904.hp749299, r := 355936, t := 626808, hrt := by decide, hc1 := Block59904.hc1749299, hpExp := Block59904.hpExp749299, ht := by decide },
  { original := ⟨59960, by norm_num⟩, p := 749323, hp := Block59904.hp749323, r := 571432, t := 593039, hrt := by decide, hc1 := Block59904.hc1749323, hpExp := Block59904.hpExp749323, ht := by decide },
  { original := ⟨59961, by norm_num⟩, p := 749339, hp := Block59904.hp749339, r := 380647, t := 85538, hrt := by decide, hc1 := Block59904.hc1749339, hpExp := Block59904.hpExp749339, ht := by decide },
  { original := ⟨59962, by norm_num⟩, p := 749339, hp := Block59904.hp749339, r := 421595, t := 119202, hrt := by decide, hc1 := Block59904.hc1749339, hpExp := Block59904.hpExp749339, ht := by decide },
  { original := ⟨59963, by norm_num⟩, p := 749339, hp := Block59904.hp749339, r := 635330, t := 544599, hrt := by decide, hc1 := Block59904.hc1749339, hpExp := Block59904.hpExp749339, ht := by decide },
  { original := ⟨59964, by norm_num⟩, p := 749347, hp := Block59904.hp749347, r := 376008, t := 738063, hrt := by decide, hc1 := Block59904.hc1749347, hpExp := Block59904.hpExp749347, ht := by decide },
  { original := ⟨59965, by norm_num⟩, p := 749383, hp := Block59904.hp749383, r := 301283, t := 57155, hrt := by decide, hc1 := Block59904.hc1749383, hpExp := Block59904.hpExp749383, ht := by decide },
  { original := ⟨59966, by norm_num⟩, p := 749393, hp := Block59904.hp749393, r := 370191, t := 687673, hrt := by decide, hc1 := Block59904.hc1749393, hpExp := Block59904.hpExp749393, ht := by decide },
  { original := ⟨59967, by norm_num⟩, p := 749401, hp := Block59904.hp749401, r := 35856, t := 454871, hrt := by decide, hc1 := Block59904.hc1749401, hpExp := Block59904.hpExp749401, ht := by decide },
  { original := ⟨59968, by norm_num⟩, p := 749423, hp := Block59904.hp749423, r := 540048, t := 327506, hrt := by decide, hc1 := Block59904.hc1749423, hpExp := Block59904.hpExp749423, ht := by decide },
  { original := ⟨59969, by norm_num⟩, p := 749431, hp := Block59904.hp749431, r := 624641, t := 268303, hrt := by decide, hc1 := Block59904.hc1749431, hpExp := Block59904.hpExp749431, ht := by decide },
  { original := ⟨59970, by norm_num⟩, p := 749453, hp := Block59904.hp749453, r := 159033, t := 668549, hrt := by decide, hc1 := Block59904.hc1749453, hpExp := Block59904.hpExp749453, ht := by decide },
  { original := ⟨59971, by norm_num⟩, p := 749461, hp := Block59904.hp749461, r := 137663, t := 133482, hrt := by decide, hc1 := Block59904.hc1749461, hpExp := Block59904.hpExp749461, ht := by decide },
  { original := ⟨59972, by norm_num⟩, p := 749557, hp := Block59904.hp749557, r := 533564, t := 475136, hrt := by decide, hc1 := Block59904.hc1749557, hpExp := Block59904.hpExp749557, ht := by decide },
  { original := ⟨59973, by norm_num⟩, p := 749557, hp := Block59904.hp749557, r := 644807, t := 179605, hrt := by decide, hc1 := Block59904.hc1749557, hpExp := Block59904.hpExp749557, ht := by decide },
  { original := ⟨59974, by norm_num⟩, p := 749557, hp := Block59904.hp749557, r := 685382, t := 94816, hrt := by decide, hc1 := Block59904.hc1749557, hpExp := Block59904.hpExp749557, ht := by decide },
  { original := ⟨59975, by norm_num⟩, p := 749587, hp := Block59904.hp749587, r := 375535, t := 127556, hrt := by decide, hc1 := Block59904.hc1749587, hpExp := Block59904.hpExp749587, ht := by decide },
  { original := ⟨59976, by norm_num⟩, p := 749653, hp := Block59904.hp749653, r := 387526, t := 34223, hrt := by decide, hc1 := Block59904.hc1749653, hpExp := Block59904.hpExp749653, ht := by decide },
  { original := ⟨59977, by norm_num⟩, p := 749653, hp := Block59904.hp749653, r := 507002, t := 289786, hrt := by decide, hc1 := Block59904.hc1749653, hpExp := Block59904.hpExp749653, ht := by decide },
  { original := ⟨59978, by norm_num⟩, p := 749653, hp := Block59904.hp749653, r := 746610, t := 425644, hrt := by decide, hc1 := Block59904.hc1749653, hpExp := Block59904.hpExp749653, ht := by decide },
  { original := ⟨59979, by norm_num⟩, p := 749677, hp := Block59904.hp749677, r := 460067, t := 93835, hrt := by decide, hc1 := Block59904.hc1749677, hpExp := Block59904.hpExp749677, ht := by decide },
  { original := ⟨59980, by norm_num⟩, p := 749701, hp := Block59904.hp749701, r := 200249, t := 636539, hrt := by decide, hc1 := Block59904.hc1749701, hpExp := Block59904.hpExp749701, ht := by decide },
  { original := ⟨59981, by norm_num⟩, p := 749729, hp := Block59904.hp749729, r := 587452, t := 270724, hrt := by decide, hc1 := Block59904.hc1749729, hpExp := Block59904.hpExp749729, ht := by decide },
  { original := ⟨59982, by norm_num⟩, p := 749741, hp := Block59904.hp749741, r := 210664, t := 611813, hrt := by decide, hc1 := Block59904.hc1749741, hpExp := Block59904.hpExp749741, ht := by decide },
  { original := ⟨59983, by norm_num⟩, p := 749761, hp := Block59904.hp749761, r := 244845, t := 528470, hrt := by decide, hc1 := Block59904.hc1749761, hpExp := Block59904.hpExp749761, ht := by decide },
  { original := ⟨59984, by norm_num⟩, p := 749779, hp := Block59904.hp749779, r := 231485, t := 617640, hrt := by decide, hc1 := Block59904.hc1749779, hpExp := Block59904.hpExp749779, ht := by decide },
  { original := ⟨59985, by norm_num⟩, p := 749803, hp := Block59904.hp749803, r := 575142, t := 244867, hrt := by decide, hc1 := Block59904.hc1749803, hpExp := Block59904.hpExp749803, ht := by decide },
  { original := ⟨59986, by norm_num⟩, p := 749807, hp := Block59904.hp749807, r := 516293, t := 631916, hrt := by decide, hc1 := Block59904.hc1749807, hpExp := Block59904.hpExp749807, ht := by decide },
  { original := ⟨59987, by norm_num⟩, p := 749851, hp := Block59904.hp749851, r := 378365, t := 155218, hrt := by decide, hc1 := Block59904.hc1749851, hpExp := Block59904.hpExp749851, ht := by decide },
  { original := ⟨59988, by norm_num⟩, p := 749851, hp := Block59904.hp749851, r := 537622, t := 200789, hrt := by decide, hc1 := Block59904.hc1749851, hpExp := Block59904.hpExp749851, ht := by decide },
  { original := ⟨59989, by norm_num⟩, p := 749851, hp := Block59904.hp749851, r := 565989, t := 393844, hrt := by decide, hc1 := Block59904.hc1749851, hpExp := Block59904.hpExp749851, ht := by decide },
  { original := ⟨59990, by norm_num⟩, p := 749909, hp := Block59904.hp749909, r := 427662, t := 330503, hrt := by decide, hc1 := Block59904.hc1749909, hpExp := Block59904.hpExp749909, ht := by decide },
  { original := ⟨59991, by norm_num⟩, p := 749923, hp := Block59904.hp749923, r := 115090, t := 645424, hrt := by decide, hc1 := Block59904.hc1749923, hpExp := Block59904.hpExp749923, ht := by decide },
  { original := ⟨59992, by norm_num⟩, p := 749927, hp := Block59904.hp749927, r := 435134, t := 285252, hrt := by decide, hc1 := Block59904.hc1749927, hpExp := Block59904.hpExp749927, ht := by decide },
  { original := ⟨59993, by norm_num⟩, p := 749941, hp := Block59904.hp749941, r := 171821, t := 326369, hrt := by decide, hc1 := Block59904.hc1749941, hpExp := Block59904.hpExp749941, ht := by decide },
  { original := ⟨59994, by norm_num⟩, p := 749941, hp := Block59904.hp749941, r := 463667, t := 136450, hrt := by decide, hc1 := Block59904.hc1749941, hpExp := Block59904.hpExp749941, ht := by decide },
  { original := ⟨59995, by norm_num⟩, p := 749941, hp := Block59904.hp749941, r := 529669, t := 287122, hrt := by decide, hc1 := Block59904.hc1749941, hpExp := Block59904.hpExp749941, ht := by decide },
  { original := ⟨59996, by norm_num⟩, p := 749971, hp := Block59904.hp749971, r := 727611, t := 149911, hrt := by decide, hc1 := Block59904.hc1749971, hpExp := Block59904.hpExp749971, ht := by decide },
  { original := ⟨59997, by norm_num⟩, p := 749993, hp := Block59904.hp749993, r := 652310, t := 481238, hrt := by decide, hc1 := Block59904.hc1749993, hpExp := Block59904.hpExp749993, ht := by decide },
  { original := ⟨59998, by norm_num⟩, p := 750019, hp := Block59904.hp750019, r := 319943, t := 316531, hrt := by decide, hc1 := Block59904.hc1750019, hpExp := Block59904.hpExp750019, ht := by decide },
  { original := ⟨59999, by norm_num⟩, p := 750077, hp := Block59904.hp750077, r := 477179, t := 369204, hrt := by decide, hc1 := Block59904.hc1750077, hpExp := Block59904.hpExp750077, ht := by decide },
  { original := ⟨60000, by norm_num⟩, p := 750077, hp := Block59904.hp750077, r := 590361, t := 64698, hrt := by decide, hc1 := Block59904.hc1750077, hpExp := Block59904.hpExp750077, ht := by decide },
  { original := ⟨60001, by norm_num⟩, p := 750077, hp := Block59904.hp750077, r := 623693, t := 316175, hrt := by decide, hc1 := Block59904.hc1750077, hpExp := Block59904.hpExp750077, ht := by decide },
  { original := ⟨60002, by norm_num⟩, p := 750083, hp := Block59904.hp750083, r := 572529, t := 465437, hrt := by decide, hc1 := Block59904.hc1750083, hpExp := Block59904.hpExp750083, ht := by decide },
  { original := ⟨60003, by norm_num⟩, p := 750097, hp := Block59904.hp750097, r := 439275, t := 249312, hrt := by decide, hc1 := Block59904.hc1750097, hpExp := Block59904.hpExp750097, ht := by decide },
  { original := ⟨60004, by norm_num⟩, p := 750119, hp := Block59904.hp750119, r := 71549, t := 86169, hrt := by decide, hc1 := Block59904.hc1750119, hpExp := Block59904.hpExp750119, ht := by decide },
  { original := ⟨60005, by norm_num⟩, p := 750131, hp := Block59904.hp750131, r := 662660, t := 732771, hrt := by decide, hc1 := Block59904.hc1750131, hpExp := Block59904.hpExp750131, ht := by decide },
  { original := ⟨60006, by norm_num⟩, p := 750137, hp := Block59904.hp750137, r := 577271, t := 358856, hrt := by decide, hc1 := Block59904.hc1750137, hpExp := Block59904.hpExp750137, ht := by decide },
  { original := ⟨60007, by norm_num⟩, p := 750157, hp := Block59904.hp750157, r := 620731, t := 114963, hrt := by decide, hc1 := Block59904.hc1750157, hpExp := Block59904.hpExp750157, ht := by decide },
  { original := ⟨60008, by norm_num⟩, p := 750161, hp := Block59904.hp750161, r := 321866, t := 330501, hrt := by decide, hc1 := Block59904.hc1750161, hpExp := Block59904.hpExp750161, ht := by decide },
  { original := ⟨60009, by norm_num⟩, p := 750163, hp := Block59904.hp750163, r := 295447, t := 738750, hrt := by decide, hc1 := Block59904.hc1750163, hpExp := Block59904.hpExp750163, ht := by decide },
  { original := ⟨60010, by norm_num⟩, p := 750173, hp := Block59904.hp750173, r := 1190, t := 222210, hrt := by decide, hc1 := Block59904.hc1750173, hpExp := Block59904.hpExp750173, ht := by decide },
  { original := ⟨60011, by norm_num⟩, p := 750179, hp := Block59904.hp750179, r := 420927, t := 571211, hrt := by decide, hc1 := Block59904.hc1750179, hpExp := Block59904.hpExp750179, ht := by decide },
  { original := ⟨60012, by norm_num⟩, p := 750223, hp := Block59904.hp750223, r := 81020, t := 177309, hrt := by decide, hc1 := Block59904.hc1750223, hpExp := Block59904.hpExp750223, ht := by decide },
  { original := ⟨60013, by norm_num⟩, p := 750223, hp := Block59904.hp750223, r := 237878, t := 594141, hrt := by decide, hc1 := Block59904.hc1750223, hpExp := Block59904.hpExp750223, ht := by decide },
  { original := ⟨60014, by norm_num⟩, p := 750223, hp := Block59904.hp750223, r := 375805, t := 728996, hrt := by decide, hc1 := Block59904.hc1750223, hpExp := Block59904.hpExp750223, ht := by decide },
  { original := ⟨60015, by norm_num⟩, p := 750229, hp := Block59904.hp750229, r := 26972, t := 488643, hrt := by decide, hc1 := Block59904.hc1750229, hpExp := Block59904.hpExp750229, ht := by decide },
  { original := ⟨60016, by norm_num⟩, p := 750313, hp := Block59904.hp750313, r := 443660, t := 685803, hrt := by decide, hc1 := Block59904.hc1750313, hpExp := Block59904.hpExp750313, ht := by decide },
  { original := ⟨60017, by norm_num⟩, p := 750353, hp := Block59904.hp750353, r := 432706, t := 95585, hrt := by decide, hc1 := Block59904.hc1750353, hpExp := Block59904.hpExp750353, ht := by decide },
  { original := ⟨60018, by norm_num⟩, p := 750383, hp := Block59904.hp750383, r := 171216, t := 748929, hrt := by decide, hc1 := Block59904.hc1750383, hpExp := Block59904.hpExp750383, ht := by decide },
  { original := ⟨60019, by norm_num⟩, p := 750383, hp := Block59904.hp750383, r := 547476, t := 302891, hrt := by decide, hc1 := Block59904.hc1750383, hpExp := Block59904.hpExp750383, ht := by decide },
  { original := ⟨60020, by norm_num⟩, p := 750383, hp := Block59904.hp750383, r := 698826, t := 448946, hrt := by decide, hc1 := Block59904.hc1750383, hpExp := Block59904.hpExp750383, ht := by decide },
  { original := ⟨60021, by norm_num⟩, p := 750413, hp := Block59904.hp750413, r := 230224, t := 552454, hrt := by decide, hc1 := Block59904.hc1750413, hpExp := Block59904.hpExp750413, ht := by decide },
  { original := ⟨60022, by norm_num⟩, p := 750419, hp := Block59904.hp750419, r := 682867, t := 140887, hrt := by decide, hc1 := Block59904.hc1750419, hpExp := Block59904.hpExp750419, ht := by decide },
  { original := ⟨60023, by norm_num⟩, p := 750437, hp := Block59904.hp750437, r := 6523, t := 170418, hrt := by decide, hc1 := Block59904.hc1750437, hpExp := Block59904.hpExp750437, ht := by decide },
  { original := ⟨60024, by norm_num⟩, p := 750437, hp := Block59904.hp750437, r := 215244, t := 55809, hrt := by decide, hc1 := Block59904.hc1750437, hpExp := Block59904.hpExp750437, ht := by decide },
  { original := ⟨60025, by norm_num⟩, p := 750437, hp := Block59904.hp750437, r := 607735, t := 524210, hrt := by decide, hc1 := Block59904.hc1750437, hpExp := Block59904.hpExp750437, ht := by decide },
  { original := ⟨60026, by norm_num⟩, p := 750457, hp := Block59904.hp750457, r := 562597, t := 15724, hrt := by decide, hc1 := Block59904.hc1750457, hpExp := Block59904.hpExp750457, ht := by decide },
  { original := ⟨60027, by norm_num⟩, p := 750487, hp := Block59904.hp750487, r := 17812, t := 135372, hrt := by decide, hc1 := Block59904.hc1750487, hpExp := Block59904.hpExp750487, ht := by decide },
  { original := ⟨60028, by norm_num⟩, p := 750509, hp := Block59904.hp750509, r := 702747, t := 254822, hrt := by decide, hc1 := Block59904.hc1750509, hpExp := Block59904.hpExp750509, ht := by decide },
  { original := ⟨60029, by norm_num⟩, p := 750517, hp := Block59904.hp750517, r := 725111, t := 36721, hrt := by decide, hc1 := Block59904.hc1750517, hpExp := Block59904.hpExp750517, ht := by decide },
  { original := ⟨60030, by norm_num⟩, p := 750521, hp := Block59904.hp750521, r := 455470, t := 43447, hrt := by decide, hc1 := Block59904.hc1750521, hpExp := Block59904.hpExp750521, ht := by decide },
  { original := ⟨60031, by norm_num⟩, p := 750553, hp := Block59904.hp750553, r := 560278, t := 155994, hrt := by decide, hc1 := Block59904.hc1750553, hpExp := Block59904.hpExp750553, ht := by decide },
  { original := ⟨60032, by norm_num⟩, p := 750571, hp := Block59904.hp750571, r := 67649, t := 304854, hrt := by decide, hc1 := Block59904.hc1750571, hpExp := Block59904.hpExp750571, ht := by decide },
  { original := ⟨60033, by norm_num⟩, p := 750571, hp := Block59904.hp750571, r := 223168, t := 207432, hrt := by decide, hc1 := Block59904.hc1750571, hpExp := Block59904.hpExp750571, ht := by decide },
  { original := ⟨60034, by norm_num⟩, p := 750571, hp := Block59904.hp750571, r := 470679, t := 238285, hrt := by decide, hc1 := Block59904.hc1750571, hpExp := Block59904.hpExp750571, ht := by decide },
  { original := ⟨60035, by norm_num⟩, p := 750613, hp := Block59904.hp750613, r := 267748, t := 151781, hrt := by decide, hc1 := Block59904.hc1750613, hpExp := Block59904.hpExp750613, ht := by decide },
  { original := ⟨60036, by norm_num⟩, p := 750613, hp := Block59904.hp750613, r := 329181, t := 294344, hrt := by decide, hc1 := Block59904.hc1750613, hpExp := Block59904.hpExp750613, ht := by decide },
  { original := ⟨60037, by norm_num⟩, p := 750613, hp := Block59904.hp750613, r := 534933, t := 304488, hrt := by decide, hc1 := Block59904.hc1750613, hpExp := Block59904.hpExp750613, ht := by decide },
  { original := ⟨60038, by norm_num⟩, p := 750641, hp := Block59904.hp750641, r := 386122, t := 191655, hrt := by decide, hc1 := Block59904.hc1750641, hpExp := Block59904.hpExp750641, ht := by decide },
  { original := ⟨60039, by norm_num⟩, p := 750653, hp := Block59904.hp750653, r := 418353, t := 732658, hrt := by decide, hc1 := Block59904.hc1750653, hpExp := Block59904.hpExp750653, ht := by decide },
  { original := ⟨60040, by norm_num⟩, p := 750653, hp := Block59904.hp750653, r := 494241, t := 723302, hrt := by decide, hc1 := Block59904.hc1750653, hpExp := Block59904.hpExp750653, ht := by decide },
  { original := ⟨60041, by norm_num⟩, p := 750653, hp := Block59904.hp750653, r := 533605, t := 45346, hrt := by decide, hc1 := Block59904.hc1750653, hpExp := Block59904.hpExp750653, ht := by decide },
  { original := ⟨60042, by norm_num⟩, p := 750661, hp := Block59904.hp750661, r := 114083, t := 637094, hrt := by decide, hc1 := Block59904.hc1750661, hpExp := Block59904.hpExp750661, ht := by decide },
  { original := ⟨60043, by norm_num⟩, p := 750679, hp := Block59904.hp750679, r := 634572, t := 485120, hrt := by decide, hc1 := Block59904.hc1750679, hpExp := Block59904.hpExp750679, ht := by decide },
  { original := ⟨60044, by norm_num⟩, p := 750707, hp := Block59904.hp750707, r := 351594, t := 688565, hrt := by decide, hc1 := Block59904.hc1750707, hpExp := Block59904.hpExp750707, ht := by decide },
  { original := ⟨60045, by norm_num⟩, p := 750713, hp := Block59904.hp750713, r := 487557, t := 589857, hrt := by decide, hc1 := Block59904.hc1750713, hpExp := Block59904.hpExp750713, ht := by decide },
  { original := ⟨60046, by norm_num⟩, p := 750719, hp := Block59904.hp750719, r := 142590, t := 388647, hrt := by decide, hc1 := Block59904.hc1750719, hpExp := Block59904.hpExp750719, ht := by decide },
  { original := ⟨60047, by norm_num⟩, p := 750721, hp := Block59904.hp750721, r := 22906, t := 587415, hrt := by decide, hc1 := Block59904.hc1750721, hpExp := Block59904.hpExp750721, ht := by decide },
  { original := ⟨60048, by norm_num⟩, p := 750749, hp := Block59904.hp750749, r := 249183, t := 629343, hrt := by decide, hc1 := Block59904.hc1750749, hpExp := Block59904.hpExp750749, ht := by decide },
  { original := ⟨60049, by norm_num⟩, p := 750749, hp := Block59904.hp750749, r := 330730, t := 718832, hrt := by decide, hc1 := Block59904.hc1750749, hpExp := Block59904.hpExp750749, ht := by decide },
  { original := ⟨60050, by norm_num⟩, p := 750749, hp := Block59904.hp750749, r := 534975, t := 153323, hrt := by decide, hc1 := Block59904.hc1750749, hpExp := Block59904.hpExp750749, ht := by decide },
  { original := ⟨60051, by norm_num⟩, p := 750787, hp := Block59904.hp750787, r := 28391, t := 282736, hrt := by decide, hc1 := Block59904.hc1750787, hpExp := Block59904.hpExp750787, ht := by decide },
  { original := ⟨60052, by norm_num⟩, p := 750787, hp := Block59904.hp750787, r := 568714, t := 734996, hrt := by decide, hc1 := Block59904.hc1750787, hpExp := Block59904.hpExp750787, ht := by decide },
  { original := ⟨60053, by norm_num⟩, p := 750787, hp := Block59904.hp750787, r := 590057, t := 483842, hrt := by decide, hc1 := Block59904.hc1750787, hpExp := Block59904.hpExp750787, ht := by decide },
  { original := ⟨60054, by norm_num⟩, p := 750791, hp := Block59904.hp750791, r := 534250, t := 247175, hrt := by decide, hc1 := Block59904.hc1750791, hpExp := Block59904.hpExp750791, ht := by decide },
  { original := ⟨60055, by norm_num⟩, p := 750797, hp := Block59904.hp750797, r := 574860, t := 621496, hrt := by decide, hc1 := Block59904.hc1750797, hpExp := Block59904.hpExp750797, ht := by decide },
  { original := ⟨60056, by norm_num⟩, p := 750803, hp := Block59904.hp750803, r := 12684, t := 315785, hrt := by decide, hc1 := Block59904.hc1750803, hpExp := Block59904.hpExp750803, ht := by decide },
  { original := ⟨60057, by norm_num⟩, p := 750817, hp := Block59904.hp750817, r := 149683, t := 139222, hrt := by decide, hc1 := Block59904.hc1750817, hpExp := Block59904.hpExp750817, ht := by decide },
  { original := ⟨60058, by norm_num⟩, p := 750829, hp := Block59904.hp750829, r := 175167, t := 731883, hrt := by decide, hc1 := Block59904.hc1750829, hpExp := Block59904.hpExp750829, ht := by decide },
  { original := ⟨60059, by norm_num⟩, p := 750829, hp := Block59904.hp750829, r := 296942, t := 118683, hrt := by decide, hc1 := Block59904.hc1750829, hpExp := Block59904.hpExp750829, ht := by decide },
  { original := ⟨60060, by norm_num⟩, p := 750829, hp := Block59904.hp750829, r := 592186, t := 651092, hrt := by decide, hc1 := Block59904.hc1750829, hpExp := Block59904.hpExp750829, ht := by decide },
  { original := ⟨60061, by norm_num⟩, p := 750853, hp := Block59904.hp750853, r := 98314, t := 598485, hrt := by decide, hc1 := Block59904.hc1750853, hpExp := Block59904.hpExp750853, ht := by decide },
  { original := ⟨60062, by norm_num⟩, p := 750857, hp := Block59904.hp750857, r := 194475, t := 411658, hrt := by decide, hc1 := Block59904.hc1750857, hpExp := Block59904.hpExp750857, ht := by decide },
  { original := ⟨60063, by norm_num⟩, p := 750863, hp := Block59904.hp750863, r := 526544, t := 14900, hrt := by decide, hc1 := Block59904.hc1750863, hpExp := Block59904.hpExp750863, ht := by decide },
  { original := ⟨60064, by norm_num⟩, p := 750917, hp := Block59904.hp750917, r := 214791, t := 651870, hrt := by decide, hc1 := Block59904.hc1750917, hpExp := Block59904.hpExp750917, ht := by decide },
  { original := ⟨60065, by norm_num⟩, p := 750943, hp := Block59904.hp750943, r := 485827, t := 476505, hrt := by decide, hc1 := Block59904.hc1750943, hpExp := Block59904.hpExp750943, ht := by decide },
  { original := ⟨60066, by norm_num⟩, p := 750983, hp := Block59904.hp750983, r := 177210, t := 164240, hrt := by decide, hc1 := Block59904.hc1750983, hpExp := Block59904.hpExp750983, ht := by decide },
  { original := ⟨60067, by norm_num⟩, p := 750983, hp := Block59904.hp750983, r := 469349, t := 121595, hrt := by decide, hc1 := Block59904.hc1750983, hpExp := Block59904.hpExp750983, ht := by decide },
  { original := ⟨60068, by norm_num⟩, p := 750983, hp := Block59904.hp750983, r := 669908, t := 465148, hrt := by decide, hc1 := Block59904.hc1750983, hpExp := Block59904.hpExp750983, ht := by decide },
  { original := ⟨60069, by norm_num⟩, p := 751001, hp := Block59904.hp751001, r := 315209, t := 14176, hrt := by decide, hc1 := Block59904.hc1751001, hpExp := Block59904.hpExp751001, ht := by decide },
  { original := ⟨60070, by norm_num⟩, p := 751021, hp := Block59904.hp751021, r := 340573, t := 542859, hrt := by decide, hc1 := Block59904.hc1751021, hpExp := Block59904.hpExp751021, ht := by decide },
  { original := ⟨60071, by norm_num⟩, p := 751027, hp := Block59904.hp751027, r := 714928, t := 628818, hrt := by decide, hc1 := Block59904.hc1751027, hpExp := Block59904.hpExp751027, ht := by decide },
  { original := ⟨60072, by norm_num⟩, p := 751057, hp := Block59904.hp751057, r := 336023, t := 133719, hrt := by decide, hc1 := Block59904.hc1751057, hpExp := Block59904.hpExp751057, ht := by decide },
  { original := ⟨60073, by norm_num⟩, p := 751061, hp := Block59904.hp751061, r := 27461, t := 649656, hrt := by decide, hc1 := Block59904.hc1751061, hpExp := Block59904.hpExp751061, ht := by decide },
  { original := ⟨60074, by norm_num⟩, p := 751061, hp := Block59904.hp751061, r := 45532, t := 5049, hrt := by decide, hc1 := Block59904.hc1751061, hpExp := Block59904.hpExp751061, ht := by decide },
  { original := ⟨60075, by norm_num⟩, p := 751061, hp := Block59904.hp751061, r := 270566, t := 96356, hrt := by decide, hc1 := Block59904.hc1751061, hpExp := Block59904.hpExp751061, ht := by decide },
  { original := ⟨60076, by norm_num⟩, p := 751087, hp := Block59904.hp751087, r := 723949, t := 557540, hrt := by decide, hc1 := Block59904.hc1751087, hpExp := Block59904.hpExp751087, ht := by decide },
  { original := ⟨60077, by norm_num⟩, p := 751123, hp := Block59904.hp751123, r := 122751, t := 51796, hrt := by decide, hc1 := Block59904.hc1751123, hpExp := Block59904.hpExp751123, ht := by decide },
  { original := ⟨60078, by norm_num⟩, p := 751123, hp := Block59904.hp751123, r := 553169, t := 498772, hrt := by decide, hc1 := Block59904.hc1751123, hpExp := Block59904.hpExp751123, ht := by decide },
  { original := ⟨60079, by norm_num⟩, p := 751123, hp := Block59904.hp751123, r := 637726, t := 200555, hrt := by decide, hc1 := Block59904.hc1751123, hpExp := Block59904.hpExp751123, ht := by decide },
  { original := ⟨60080, by norm_num⟩, p := 751133, hp := Block59904.hp751133, r := 302368, t := 213721, hrt := by decide, hc1 := Block59904.hc1751133, hpExp := Block59904.hpExp751133, ht := by decide },
  { original := ⟨60081, by norm_num⟩, p := 751139, hp := Block59904.hp751139, r := 343129, t := 669948, hrt := by decide, hc1 := Block59904.hc1751139, hpExp := Block59904.hpExp751139, ht := by decide },
  { original := ⟨60082, by norm_num⟩, p := 751147, hp := Block59904.hp751147, r := 492055, t := 572342, hrt := by decide, hc1 := Block59904.hc1751147, hpExp := Block59904.hpExp751147, ht := by decide },
  { original := ⟨60083, by norm_num⟩, p := 751181, hp := Block59904.hp751181, r := 609394, t := 26168, hrt := by decide, hc1 := Block59904.hc1751181, hpExp := Block59904.hpExp751181, ht := by decide },
  { original := ⟨60084, by norm_num⟩, p := 751189, hp := Block59904.hp751189, r := 75891, t := 534745, hrt := by decide, hc1 := Block59904.hc1751189, hpExp := Block59904.hpExp751189, ht := by decide },
  { original := ⟨60085, by norm_num⟩, p := 751193, hp := Block59904.hp751193, r := 672125, t := 584496, hrt := by decide, hc1 := Block59904.hc1751193, hpExp := Block59904.hpExp751193, ht := by decide },
  { original := ⟨60086, by norm_num⟩, p := 751217, hp := Block59904.hp751217, r := 279937, t := 170731, hrt := by decide, hc1 := Block59904.hc1751217, hpExp := Block59904.hpExp751217, ht := by decide },
  { original := ⟨60087, by norm_num⟩, p := 751237, hp := Block59904.hp751237, r := 127651, t := 114374, hrt := by decide, hc1 := Block59904.hc1751237, hpExp := Block59904.hpExp751237, ht := by decide },
  { original := ⟨60088, by norm_num⟩, p := 751277, hp := Block59904.hp751277, r := 415713, t := 273677, hrt := by decide, hc1 := Block59904.hc1751277, hpExp := Block59904.hpExp751277, ht := by decide },
  { original := ⟨60089, by norm_num⟩, p := 751277, hp := Block59904.hp751277, r := 427337, t := 55275, hrt := by decide, hc1 := Block59904.hc1751277, hpExp := Block59904.hpExp751277, ht := by decide },
  { original := ⟨60090, by norm_num⟩, p := 751277, hp := Block59904.hp751277, r := 714178, t := 422325, hrt := by decide, hc1 := Block59904.hc1751277, hpExp := Block59904.hpExp751277, ht := by decide },
  { original := ⟨60091, by norm_num⟩, p := 751291, hp := Block59904.hp751291, r := 182045, t := 607292, hrt := by decide, hc1 := Block59904.hc1751291, hpExp := Block59904.hpExp751291, ht := by decide },
  { original := ⟨60092, by norm_num⟩, p := 751297, hp := Block59904.hp751297, r := 283007, t := 106151, hrt := by decide, hc1 := Block59904.hc1751297, hpExp := Block59904.hpExp751297, ht := by decide },
  { original := ⟨60093, by norm_num⟩, p := 751307, hp := Block59904.hp751307, r := 33504, t := 476667, hrt := by decide, hc1 := Block59904.hc1751307, hpExp := Block59904.hpExp751307, ht := by decide },
  { original := ⟨60094, by norm_num⟩, p := 751319, hp := Block59904.hp751319, r := 700186, t := 252521, hrt := by decide, hc1 := Block59904.hc1751319, hpExp := Block59904.hpExp751319, ht := by decide },
  { original := ⟨60095, by norm_num⟩, p := 751321, hp := Block59904.hp751321, r := 368125, t := 172369, hrt := by decide, hc1 := Block59904.hc1751321, hpExp := Block59904.hpExp751321, ht := by decide },
  { original := ⟨60096, by norm_num⟩, p := 751321, hp := Block59904.hp751321, r := 393074, t := 247393, hrt := by decide, hc1 := Block59904.hc1751321, hpExp := Block59904.hpExp751321, ht := by decide },
  { original := ⟨60097, by norm_num⟩, p := 751321, hp := Block59904.hp751321, r := 648931, t := 331559, hrt := by decide, hc1 := Block59904.hc1751321, hpExp := Block59904.hpExp751321, ht := by decide },
  { original := ⟨60098, by norm_num⟩, p := 751327, hp := Block59904.hp751327, r := 61329, t := 700312, hrt := by decide, hc1 := Block59904.hc1751327, hpExp := Block59904.hpExp751327, ht := by decide },
  { original := ⟨60099, by norm_num⟩, p := 751343, hp := Block59904.hp751343, r := 730888, t := 711935, hrt := by decide, hc1 := Block59904.hc1751343, hpExp := Block59904.hpExp751343, ht := by decide },
  { original := ⟨60100, by norm_num⟩, p := 751351, hp := Block59904.hp751351, r := 496638, t := 496877, hrt := by decide, hc1 := Block59904.hc1751351, hpExp := Block59904.hpExp751351, ht := by decide },
  { original := ⟨60101, by norm_num⟩, p := 751351, hp := Block59904.hp751351, r := 567607, t := 490973, hrt := by decide, hc1 := Block59904.hc1751351, hpExp := Block59904.hpExp751351, ht := by decide },
  { original := ⟨60102, by norm_num⟩, p := 751351, hp := Block59904.hp751351, r := 719494, t := 514852, hrt := by decide, hc1 := Block59904.hc1751351, hpExp := Block59904.hpExp751351, ht := by decide },
  { original := ⟨60103, by norm_num⟩, p := 751357, hp := Block59904.hp751357, r := 77081, t := 286170, hrt := by decide, hc1 := Block59904.hc1751357, hpExp := Block59904.hpExp751357, ht := by decide },
  { original := ⟨60104, by norm_num⟩, p := 751357, hp := Block59904.hp751357, r := 173159, t := 380427, hrt := by decide, hc1 := Block59904.hc1751357, hpExp := Block59904.hpExp751357, ht := by decide },
  { original := ⟨60105, by norm_num⟩, p := 751357, hp := Block59904.hp751357, r := 680722, t := 84760, hrt := by decide, hc1 := Block59904.hc1751357, hpExp := Block59904.hpExp751357, ht := by decide },
  { original := ⟨60106, by norm_num⟩, p := 751379, hp := Block59904.hp751379, r := 598897, t := 456378, hrt := by decide, hc1 := Block59904.hc1751379, hpExp := Block59904.hpExp751379, ht := by decide },
  { original := ⟨60107, by norm_num⟩, p := 751379, hp := Block59904.hp751379, r := 698523, t := 498766, hrt := by decide, hc1 := Block59904.hc1751379, hpExp := Block59904.hpExp751379, ht := by decide },
  { original := ⟨60108, by norm_num⟩, p := 751379, hp := Block59904.hp751379, r := 742640, t := 547614, hrt := by decide, hc1 := Block59904.hc1751379, hpExp := Block59904.hpExp751379, ht := by decide },
  { original := ⟨60109, by norm_num⟩, p := 751411, hp := Block59904.hp751411, r := 16909, t := 234009, hrt := by decide, hc1 := Block59904.hc1751411, hpExp := Block59904.hpExp751411, ht := by decide },
  { original := ⟨60110, by norm_num⟩, p := 751411, hp := Block59904.hp751411, r := 254197, t := 153755, hrt := by decide, hc1 := Block59904.hc1751411, hpExp := Block59904.hpExp751411, ht := by decide },
  { original := ⟨60111, by norm_num⟩, p := 751411, hp := Block59904.hp751411, r := 487991, t := 363647, hrt := by decide, hc1 := Block59904.hc1751411, hpExp := Block59904.hpExp751411, ht := by decide },
  { original := ⟨60112, by norm_num⟩, p := 751453, hp := Block59904.hp751453, r := 154510, t := 632983, hrt := by decide, hc1 := Block59904.hc1751453, hpExp := Block59904.hpExp751453, ht := by decide },
  { original := ⟨60113, by norm_num⟩, p := 751463, hp := Block59904.hp751463, r := 626896, t := 415803, hrt := by decide, hc1 := Block59904.hc1751463, hpExp := Block59904.hpExp751463, ht := by decide },
  { original := ⟨60114, by norm_num⟩, p := 751523, hp := Block59904.hp751523, r := 147509, t := 51654, hrt := by decide, hc1 := Block59904.hc1751523, hpExp := Block59904.hpExp751523, ht := by decide },
  { original := ⟨60115, by norm_num⟩, p := 751529, hp := Block59904.hp751529, r := 83852, t := 63388, hrt := by decide, hc1 := Block59904.hc1751529, hpExp := Block59904.hpExp751529, ht := by decide },
  { original := ⟨60116, by norm_num⟩, p := 751549, hp := Block59904.hp751549, r := 546110, t := 637579, hrt := by decide, hc1 := Block59904.hc1751549, hpExp := Block59904.hpExp751549, ht := by decide },
  { original := ⟨60117, by norm_num⟩, p := 751567, hp := Block59904.hp751567, r := 669766, t := 67466, hrt := by decide, hc1 := Block59904.hc1751567, hpExp := Block59904.hpExp751567, ht := by decide },
  { original := ⟨60118, by norm_num⟩, p := 751579, hp := Block59904.hp751579, r := 465969, t := 540695, hrt := by decide, hc1 := Block59904.hc1751579, hpExp := Block59904.hpExp751579, ht := by decide },
  { original := ⟨60119, by norm_num⟩, p := 751579, hp := Block59904.hp751579, r := 567778, t := 95135, hrt := by decide, hc1 := Block59904.hc1751579, hpExp := Block59904.hpExp751579, ht := by decide },
  { original := ⟨60120, by norm_num⟩, p := 751579, hp := Block59904.hp751579, r := 674860, t := 115749, hrt := by decide, hc1 := Block59904.hc1751579, hpExp := Block59904.hpExp751579, ht := by decide },
  { original := ⟨60121, by norm_num⟩, p := 751627, hp := Block59904.hp751627, r := 184840, t := 713261, hrt := by decide, hc1 := Block59904.hc1751627, hpExp := Block59904.hpExp751627, ht := by decide },
  { original := ⟨60122, by norm_num⟩, p := 751631, hp := Block59904.hp751631, r := 323406, t := 186292, hrt := by decide, hc1 := Block59904.hc1751631, hpExp := Block59904.hpExp751631, ht := by decide },
  { original := ⟨60123, by norm_num⟩, p := 751633, hp := Block59904.hp751633, r := 403261, t := 76474, hrt := by decide, hc1 := Block59904.hc1751633, hpExp := Block59904.hpExp751633, ht := by decide },
  { original := ⟨60124, by norm_num⟩, p := 751637, hp := Block59904.hp751637, r := 634072, t := 37981, hrt := by decide, hc1 := Block59904.hc1751637, hpExp := Block59904.hpExp751637, ht := by decide },
  { original := ⟨60125, by norm_num⟩, p := 751661, hp := Block59904.hp751661, r := 77927, t := 116882, hrt := by decide, hc1 := Block59904.hc1751661, hpExp := Block59904.hpExp751661, ht := by decide },
  { original := ⟨60126, by norm_num⟩, p := 751669, hp := Block59904.hp751669, r := 195774, t := 678643, hrt := by decide, hc1 := Block59904.hc1751669, hpExp := Block59904.hpExp751669, ht := by decide },
  { original := ⟨60127, by norm_num⟩, p := 751691, hp := Block59904.hp751691, r := 309117, t := 459949, hrt := by decide, hc1 := Block59904.hc1751691, hpExp := Block59904.hpExp751691, ht := by decide },
  { original := ⟨60128, by norm_num⟩, p := 751711, hp := Block59904.hp751711, r := 345855, t := 694762, hrt := by decide, hc1 := Block59904.hc1751711, hpExp := Block59904.hpExp751711, ht := by decide },
  { original := ⟨60129, by norm_num⟩, p := 751717, hp := Block59904.hp751717, r := 478421, t := 147190, hrt := by decide, hc1 := Block59904.hc1751717, hpExp := Block59904.hpExp751717, ht := by decide },
  { original := ⟨60130, by norm_num⟩, p := 751739, hp := Block59904.hp751739, r := 43816, t := 636752, hrt := by decide, hc1 := Block59904.hc1751739, hpExp := Block59904.hpExp751739, ht := by decide },
  { original := ⟨60131, by norm_num⟩, p := 751739, hp := Block59904.hp751739, r := 82955, t := 306120, hrt := by decide, hc1 := Block59904.hc1751739, hpExp := Block59904.hpExp751739, ht := by decide },
  { original := ⟨60132, by norm_num⟩, p := 751739, hp := Block59904.hp751739, r := 290903, t := 560606, hrt := by decide, hc1 := Block59904.hc1751739, hpExp := Block59904.hpExp751739, ht := by decide },
  { original := ⟨60133, by norm_num⟩, p := 751747, hp := Block59904.hp751747, r := 412818, t := 2341, hrt := by decide, hc1 := Block59904.hc1751747, hpExp := Block59904.hpExp751747, ht := by decide },
  { original := ⟨60134, by norm_num⟩, p := 751747, hp := Block59904.hp751747, r := 430360, t := 738497, hrt := by decide, hc1 := Block59904.hc1751747, hpExp := Block59904.hpExp751747, ht := by decide },
  { original := ⟨60135, by norm_num⟩, p := 751747, hp := Block59904.hp751747, r := 694214, t := 10909, hrt := by decide, hc1 := Block59904.hc1751747, hpExp := Block59904.hpExp751747, ht := by decide },
  { original := ⟨60136, by norm_num⟩, p := 751763, hp := Block59904.hp751763, r := 57817, t := 357644, hrt := by decide, hc1 := Block59904.hc1751763, hpExp := Block59904.hpExp751763, ht := by decide },
  { original := ⟨60137, by norm_num⟩, p := 751787, hp := Block59904.hp751787, r := 320648, t := 728785, hrt := by decide, hc1 := Block59904.hc1751787, hpExp := Block59904.hpExp751787, ht := by decide },
  { original := ⟨60138, by norm_num⟩, p := 751813, hp := Block59904.hp751813, r := 81424, t := 23028, hrt := by decide, hc1 := Block59904.hc1751813, hpExp := Block59904.hpExp751813, ht := by decide },
  { original := ⟨60139, by norm_num⟩, p := 751823, hp := Block59904.hp751823, r := 458343, t := 151766, hrt := by decide, hc1 := Block59904.hc1751823, hpExp := Block59904.hpExp751823, ht := by decide },
  { original := ⟨60140, by norm_num⟩, p := 751853, hp := Block59904.hp751853, r := 738235, t := 541915, hrt := by decide, hc1 := Block59904.hc1751853, hpExp := Block59904.hpExp751853, ht := by decide },
  { original := ⟨60141, by norm_num⟩, p := 751871, hp := Block59904.hp751871, r := 186593, t := 513983, hrt := by decide, hc1 := Block59904.hc1751871, hpExp := Block59904.hpExp751871, ht := by decide },
  { original := ⟨60142, by norm_num⟩, p := 751879, hp := Block59904.hp751879, r := 99513, t := 228974, hrt := by decide, hc1 := Block59904.hc1751879, hpExp := Block59904.hpExp751879, ht := by decide },
  { original := ⟨60143, by norm_num⟩, p := 751879, hp := Block59904.hp751879, r := 250120, t := 647033, hrt := by decide, hc1 := Block59904.hc1751879, hpExp := Block59904.hpExp751879, ht := by decide },
  { original := ⟨60144, by norm_num⟩, p := 751879, hp := Block59904.hp751879, r := 681932, t := 627751, hrt := by decide, hc1 := Block59904.hc1751879, hpExp := Block59904.hpExp751879, ht := by decide },
  { original := ⟨60145, by norm_num⟩, p := 751901, hp := Block59904.hp751901, r := 114399, t := 573476, hrt := by decide, hc1 := Block59904.hc1751901, hpExp := Block59904.hpExp751901, ht := by decide },
  { original := ⟨60146, by norm_num⟩, p := 751921, hp := Block59904.hp751921, r := 163179, t := 513678, hrt := by decide, hc1 := Block59904.hc1751921, hpExp := Block59904.hpExp751921, ht := by decide },
  { original := ⟨60147, by norm_num⟩, p := 751943, hp := Block59904.hp751943, r := 140169, t := 686410, hrt := by decide, hc1 := Block59904.hc1751943, hpExp := Block59904.hpExp751943, ht := by decide },
  { original := ⟨60148, by norm_num⟩, p := 751957, hp := Block59904.hp751957, r := 313346, t := 379370, hrt := by decide, hc1 := Block59904.hc1751957, hpExp := Block59904.hpExp751957, ht := by decide },
  { original := ⟨60149, by norm_num⟩, p := 751969, hp := Block59904.hp751969, r := 366067, t := 465645, hrt := by decide, hc1 := Block59904.hc1751969, hpExp := Block59904.hpExp751969, ht := by decide },
  { original := ⟨60150, by norm_num⟩, p := 751987, hp := Block59904.hp751987, r := 24225, t := 601585, hrt := by decide, hc1 := Block59904.hc1751987, hpExp := Block59904.hpExp751987, ht := by decide },
  { original := ⟨60151, by norm_num⟩, p := 751987, hp := Block59904.hp751987, r := 541443, t := 213545, hrt := by decide, hc1 := Block59904.hc1751987, hpExp := Block59904.hpExp751987, ht := by decide },
  { original := ⟨60152, by norm_num⟩, p := 751987, hp := Block59904.hp751987, r := 664761, t := 688844, hrt := by decide, hc1 := Block59904.hc1751987, hpExp := Block59904.hpExp751987, ht := by decide },
  { original := ⟨60153, by norm_num⟩, p := 752023, hp := Block59904.hp752023, r := 494440, t := 556947, hrt := by decide, hc1 := Block59904.hc1752023, hpExp := Block59904.hpExp752023, ht := by decide },
  { original := ⟨60154, by norm_num⟩, p := 752033, hp := Block59904.hp752033, r := 444494, t := 99133, hrt := by decide, hc1 := Block59904.hc1752033, hpExp := Block59904.hpExp752033, ht := by decide },
  { original := ⟨60155, by norm_num⟩, p := 752053, hp := Block59904.hp752053, r := 685207, t := 611728, hrt := by decide, hc1 := Block59904.hc1752053, hpExp := Block59904.hpExp752053, ht := by decide },
  { original := ⟨60156, by norm_num⟩, p := 752083, hp := Block59904.hp752083, r := 266878, t := 712122, hrt := by decide, hc1 := Block59904.hc1752083, hpExp := Block59904.hpExp752083, ht := by decide },
  { original := ⟨60157, by norm_num⟩, p := 752107, hp := Block59904.hp752107, r := 717397, t := 644733, hrt := by decide, hc1 := Block59904.hc1752107, hpExp := Block59904.hpExp752107, ht := by decide },
  { original := ⟨60158, by norm_num⟩, p := 752117, hp := Block59904.hp752117, r := 411424, t := 687558, hrt := by decide, hc1 := Block59904.hc1752117, hpExp := Block59904.hpExp752117, ht := by decide },
  { original := ⟨60159, by norm_num⟩, p := 752137, hp := Block59904.hp752137, r := 181633, t := 166470, hrt := by decide, hc1 := Block59904.hc1752137, hpExp := Block59904.hpExp752137, ht := by decide },
  { original := ⟨60160, by norm_num⟩, p := 752149, hp := Block59904.hp752149, r := 601085, t := 659941, hrt := by decide, hc1 := Block59904.hc1752149, hpExp := Block59904.hpExp752149, ht := by decide },
  { original := ⟨60161, by norm_num⟩, p := 752177, hp := Block59904.hp752177, r := 609091, t := 4429, hrt := by decide, hc1 := Block59904.hc1752177, hpExp := Block59904.hpExp752177, ht := by decide },
  { original := ⟨60162, by norm_num⟩, p := 752197, hp := Block59904.hp752197, r := 209219, t := 123314, hrt := by decide, hc1 := Block59904.hc1752197, hpExp := Block59904.hpExp752197, ht := by decide },
  { original := ⟨60163, by norm_num⟩, p := 752203, hp := Block59904.hp752203, r := 290768, t := 732337, hrt := by decide, hc1 := Block59904.hc1752203, hpExp := Block59904.hpExp752203, ht := by decide },
  { original := ⟨60164, by norm_num⟩, p := 752203, hp := Block59904.hp752203, r := 335861, t := 643305, hrt := by decide, hc1 := Block59904.hc1752203, hpExp := Block59904.hpExp752203, ht := by decide },
  { original := ⟨60165, by norm_num⟩, p := 752203, hp := Block59904.hp752203, r := 751491, t := 128764, hrt := by decide, hc1 := Block59904.hc1752203, hpExp := Block59904.hpExp752203, ht := by decide },
  { original := ⟨60166, by norm_num⟩, p := 752207, hp := Block59904.hp752207, r := 43729, t := 190445, hrt := by decide, hc1 := Block59904.hc1752207, hpExp := Block59904.hpExp752207, ht := by decide },
  { original := ⟨60167, by norm_num⟩, p := 752273, hp := Block59904.hp752273, r := 354626, t := 502542, hrt := by decide, hc1 := Block59904.hc1752273, hpExp := Block59904.hpExp752273, ht := by decide },
  { original := ⟨60168, by norm_num⟩, p := 752359, hp := Block59904.hp752359, r := 32213, t := 654282, hrt := by decide, hc1 := Block59904.hc1752359, hpExp := Block59904.hpExp752359, ht := by decide },
  { original := ⟨60169, by norm_num⟩, p := 752413, hp := Block59904.hp752413, r := 745340, t := 435542, hrt := by decide, hc1 := Block59904.hc1752413, hpExp := Block59904.hpExp752413, ht := by decide },
  { original := ⟨60170, by norm_num⟩, p := 752431, hp := Block59904.hp752431, r := 61122, t := 197292, hrt := by decide, hc1 := Block59904.hc1752431, hpExp := Block59904.hpExp752431, ht := by decide },
  { original := ⟨60171, by norm_num⟩, p := 752447, hp := Block59904.hp752447, r := 4975, t := 487717, hrt := by decide, hc1 := Block59904.hc1752447, hpExp := Block59904.hpExp752447, ht := by decide },
  { original := ⟨60172, by norm_num⟩, p := 752449, hp := Block59904.hp752449, r := 475496, t := 81982, hrt := by decide, hc1 := Block59904.hc1752449, hpExp := Block59904.hpExp752449, ht := by decide },
  { original := ⟨60173, by norm_num⟩, p := 752459, hp := Block59904.hp752459, r := 45545, t := 699723, hrt := by decide, hc1 := Block59904.hc1752459, hpExp := Block59904.hpExp752459, ht := by decide },
  { original := ⟨60174, by norm_num⟩, p := 752459, hp := Block59904.hp752459, r := 170849, t := 672904, hrt := by decide, hc1 := Block59904.hc1752459, hpExp := Block59904.hpExp752459, ht := by decide },
  { original := ⟨60175, by norm_num⟩, p := 752459, hp := Block59904.hp752459, r := 335126, t := 132291, hrt := by decide, hc1 := Block59904.hc1752459, hpExp := Block59904.hpExp752459, ht := by decide },
  { original := ⟨60176, by norm_num⟩, p := 752483, hp := Block59904.hp752483, r := 146484, t := 523456, hrt := by decide, hc1 := Block59904.hc1752483, hpExp := Block59904.hpExp752483, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime59904 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert59904 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert59904_original : CertSeq 59904 cert59904 := by intro i; fin_cases i <;> rfl

theorem cert59904_rawRoot (i : Fin 256) : rawEval (cert59904 i).p (cert59904 i).r = 0 := by
  exact cert_rawRoot (cert59904 i)

@[simp] theorem prime59904_absNorm (i : Fin 256) :
    (prime59904 i).asIdeal.absNorm = (cert59904 i).p := by
  simp [prime59904]

@[simp] theorem prime59904_inertiaDeg (i : Fin 256) :
    (prime59904 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime59904]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert59904_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert59904_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime59904_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime59904_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
