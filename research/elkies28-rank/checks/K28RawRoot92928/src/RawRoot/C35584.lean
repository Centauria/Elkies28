import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block35584
theorem hp423749 : Nat.Prime 423749 := by norm_num
theorem hc1423749 : (K28Cubic.c1 : ZMod 423749) ≠ 0 := by decide
theorem hpExp423749 : ¬ 423749 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 423749 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp423751 : Nat.Prime 423751 := by norm_num
theorem hc1423751 : (K28Cubic.c1 : ZMod 423751) ≠ 0 := by decide
theorem hpExp423751 : ¬ 423751 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 423751 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp423763 : Nat.Prime 423763 := by norm_num
theorem hc1423763 : (K28Cubic.c1 : ZMod 423763) ≠ 0 := by decide
theorem hpExp423763 : ¬ 423763 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 423763 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp423781 : Nat.Prime 423781 := by norm_num
theorem hc1423781 : (K28Cubic.c1 : ZMod 423781) ≠ 0 := by decide
theorem hpExp423781 : ¬ 423781 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 423781 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp423803 : Nat.Prime 423803 := by norm_num
theorem hc1423803 : (K28Cubic.c1 : ZMod 423803) ≠ 0 := by decide
theorem hpExp423803 : ¬ 423803 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 423803 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp423823 : Nat.Prime 423823 := by norm_num
theorem hc1423823 : (K28Cubic.c1 : ZMod 423823) ≠ 0 := by decide
theorem hpExp423823 : ¬ 423823 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 423823 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp423853 : Nat.Prime 423853 := by norm_num
theorem hc1423853 : (K28Cubic.c1 : ZMod 423853) ≠ 0 := by decide
theorem hpExp423853 : ¬ 423853 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 423853 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp423869 : Nat.Prime 423869 := by norm_num
theorem hc1423869 : (K28Cubic.c1 : ZMod 423869) ≠ 0 := by decide
theorem hpExp423869 : ¬ 423869 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 423869 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp423883 : Nat.Prime 423883 := by norm_num
theorem hc1423883 : (K28Cubic.c1 : ZMod 423883) ≠ 0 := by decide
theorem hpExp423883 : ¬ 423883 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 423883 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp423887 : Nat.Prime 423887 := by norm_num
theorem hc1423887 : (K28Cubic.c1 : ZMod 423887) ≠ 0 := by decide
theorem hpExp423887 : ¬ 423887 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 423887 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp423931 : Nat.Prime 423931 := by norm_num
theorem hc1423931 : (K28Cubic.c1 : ZMod 423931) ≠ 0 := by decide
theorem hpExp423931 : ¬ 423931 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 423931 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp423961 : Nat.Prime 423961 := by norm_num
theorem hc1423961 : (K28Cubic.c1 : ZMod 423961) ≠ 0 := by decide
theorem hpExp423961 : ¬ 423961 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 423961 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp423977 : Nat.Prime 423977 := by norm_num
theorem hc1423977 : (K28Cubic.c1 : ZMod 423977) ≠ 0 := by decide
theorem hpExp423977 : ¬ 423977 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 423977 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp423989 : Nat.Prime 423989 := by norm_num
theorem hc1423989 : (K28Cubic.c1 : ZMod 423989) ≠ 0 := by decide
theorem hpExp423989 : ¬ 423989 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 423989 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp424007 : Nat.Prime 424007 := by norm_num
theorem hc1424007 : (K28Cubic.c1 : ZMod 424007) ≠ 0 := by decide
theorem hpExp424007 : ¬ 424007 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 424007 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp424019 : Nat.Prime 424019 := by norm_num
theorem hc1424019 : (K28Cubic.c1 : ZMod 424019) ≠ 0 := by decide
theorem hpExp424019 : ¬ 424019 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 424019 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp424027 : Nat.Prime 424027 := by norm_num
theorem hc1424027 : (K28Cubic.c1 : ZMod 424027) ≠ 0 := by decide
theorem hpExp424027 : ¬ 424027 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 424027 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp424037 : Nat.Prime 424037 := by norm_num
theorem hc1424037 : (K28Cubic.c1 : ZMod 424037) ≠ 0 := by decide
theorem hpExp424037 : ¬ 424037 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 424037 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp424079 : Nat.Prime 424079 := by norm_num
theorem hc1424079 : (K28Cubic.c1 : ZMod 424079) ≠ 0 := by decide
theorem hpExp424079 : ¬ 424079 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 424079 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp424093 : Nat.Prime 424093 := by norm_num
theorem hc1424093 : (K28Cubic.c1 : ZMod 424093) ≠ 0 := by decide
theorem hpExp424093 : ¬ 424093 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 424093 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp424121 : Nat.Prime 424121 := by norm_num
theorem hc1424121 : (K28Cubic.c1 : ZMod 424121) ≠ 0 := by decide
theorem hpExp424121 : ¬ 424121 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 424121 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp424147 : Nat.Prime 424147 := by norm_num
theorem hc1424147 : (K28Cubic.c1 : ZMod 424147) ≠ 0 := by decide
theorem hpExp424147 : ¬ 424147 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 424147 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp424169 : Nat.Prime 424169 := by norm_num
theorem hc1424169 : (K28Cubic.c1 : ZMod 424169) ≠ 0 := by decide
theorem hpExp424169 : ¬ 424169 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 424169 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp424187 : Nat.Prime 424187 := by norm_num
theorem hc1424187 : (K28Cubic.c1 : ZMod 424187) ≠ 0 := by decide
theorem hpExp424187 : ¬ 424187 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 424187 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp424199 : Nat.Prime 424199 := by norm_num
theorem hc1424199 : (K28Cubic.c1 : ZMod 424199) ≠ 0 := by decide
theorem hpExp424199 : ¬ 424199 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 424199 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp424223 : Nat.Prime 424223 := by norm_num
theorem hc1424223 : (K28Cubic.c1 : ZMod 424223) ≠ 0 := by decide
theorem hpExp424223 : ¬ 424223 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 424223 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp424243 : Nat.Prime 424243 := by norm_num
theorem hc1424243 : (K28Cubic.c1 : ZMod 424243) ≠ 0 := by decide
theorem hpExp424243 : ¬ 424243 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 424243 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp424261 : Nat.Prime 424261 := by norm_num
theorem hc1424261 : (K28Cubic.c1 : ZMod 424261) ≠ 0 := by decide
theorem hpExp424261 : ¬ 424261 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 424261 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp424267 : Nat.Prime 424267 := by norm_num
theorem hc1424267 : (K28Cubic.c1 : ZMod 424267) ≠ 0 := by decide
theorem hpExp424267 : ¬ 424267 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 424267 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp424271 : Nat.Prime 424271 := by norm_num
theorem hc1424271 : (K28Cubic.c1 : ZMod 424271) ≠ 0 := by decide
theorem hpExp424271 : ¬ 424271 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 424271 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp424273 : Nat.Prime 424273 := by norm_num
theorem hc1424273 : (K28Cubic.c1 : ZMod 424273) ≠ 0 := by decide
theorem hpExp424273 : ¬ 424273 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 424273 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp424313 : Nat.Prime 424313 := by norm_num
theorem hc1424313 : (K28Cubic.c1 : ZMod 424313) ≠ 0 := by decide
theorem hpExp424313 : ¬ 424313 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 424313 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp424331 : Nat.Prime 424331 := by norm_num
theorem hc1424331 : (K28Cubic.c1 : ZMod 424331) ≠ 0 := by decide
theorem hpExp424331 : ¬ 424331 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 424331 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp424339 : Nat.Prime 424339 := by norm_num
theorem hc1424339 : (K28Cubic.c1 : ZMod 424339) ≠ 0 := by decide
theorem hpExp424339 : ¬ 424339 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 424339 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp424343 : Nat.Prime 424343 := by norm_num
theorem hc1424343 : (K28Cubic.c1 : ZMod 424343) ≠ 0 := by decide
theorem hpExp424343 : ¬ 424343 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 424343 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp424397 : Nat.Prime 424397 := by norm_num
theorem hc1424397 : (K28Cubic.c1 : ZMod 424397) ≠ 0 := by decide
theorem hpExp424397 : ¬ 424397 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 424397 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp424423 : Nat.Prime 424423 := by norm_num
theorem hc1424423 : (K28Cubic.c1 : ZMod 424423) ≠ 0 := by decide
theorem hpExp424423 : ¬ 424423 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 424423 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp424433 : Nat.Prime 424433 := by norm_num
theorem hc1424433 : (K28Cubic.c1 : ZMod 424433) ≠ 0 := by decide
theorem hpExp424433 : ¬ 424433 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 424433 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp424451 : Nat.Prime 424451 := by norm_num
theorem hc1424451 : (K28Cubic.c1 : ZMod 424451) ≠ 0 := by decide
theorem hpExp424451 : ¬ 424451 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 424451 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp424471 : Nat.Prime 424471 := by norm_num
theorem hc1424471 : (K28Cubic.c1 : ZMod 424471) ≠ 0 := by decide
theorem hpExp424471 : ¬ 424471 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 424471 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp424493 : Nat.Prime 424493 := by norm_num
theorem hc1424493 : (K28Cubic.c1 : ZMod 424493) ≠ 0 := by decide
theorem hpExp424493 : ¬ 424493 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 424493 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp424519 : Nat.Prime 424519 := by norm_num
theorem hc1424519 : (K28Cubic.c1 : ZMod 424519) ≠ 0 := by decide
theorem hpExp424519 : ¬ 424519 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 424519 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp424537 : Nat.Prime 424537 := by norm_num
theorem hc1424537 : (K28Cubic.c1 : ZMod 424537) ≠ 0 := by decide
theorem hpExp424537 : ¬ 424537 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 424537 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp424547 : Nat.Prime 424547 := by norm_num
theorem hc1424547 : (K28Cubic.c1 : ZMod 424547) ≠ 0 := by decide
theorem hpExp424547 : ¬ 424547 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 424547 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp424549 : Nat.Prime 424549 := by norm_num
theorem hc1424549 : (K28Cubic.c1 : ZMod 424549) ≠ 0 := by decide
theorem hpExp424549 : ¬ 424549 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 424549 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp424559 : Nat.Prime 424559 := by norm_num
theorem hc1424559 : (K28Cubic.c1 : ZMod 424559) ≠ 0 := by decide
theorem hpExp424559 : ¬ 424559 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 424559 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp424577 : Nat.Prime 424577 := by norm_num
theorem hc1424577 : (K28Cubic.c1 : ZMod 424577) ≠ 0 := by decide
theorem hpExp424577 : ¬ 424577 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 424577 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp424597 : Nat.Prime 424597 := by norm_num
theorem hc1424597 : (K28Cubic.c1 : ZMod 424597) ≠ 0 := by decide
theorem hpExp424597 : ¬ 424597 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 424597 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp424601 : Nat.Prime 424601 := by norm_num
theorem hc1424601 : (K28Cubic.c1 : ZMod 424601) ≠ 0 := by decide
theorem hpExp424601 : ¬ 424601 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 424601 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp424639 : Nat.Prime 424639 := by norm_num
theorem hc1424639 : (K28Cubic.c1 : ZMod 424639) ≠ 0 := by decide
theorem hpExp424639 : ¬ 424639 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 424639 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp424661 : Nat.Prime 424661 := by norm_num
theorem hc1424661 : (K28Cubic.c1 : ZMod 424661) ≠ 0 := by decide
theorem hpExp424661 : ¬ 424661 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 424661 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp424667 : Nat.Prime 424667 := by norm_num
theorem hc1424667 : (K28Cubic.c1 : ZMod 424667) ≠ 0 := by decide
theorem hpExp424667 : ¬ 424667 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 424667 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp424729 : Nat.Prime 424729 := by norm_num
theorem hc1424729 : (K28Cubic.c1 : ZMod 424729) ≠ 0 := by decide
theorem hpExp424729 : ¬ 424729 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 424729 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp424757 : Nat.Prime 424757 := by norm_num
theorem hc1424757 : (K28Cubic.c1 : ZMod 424757) ≠ 0 := by decide
theorem hpExp424757 : ¬ 424757 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 424757 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp424769 : Nat.Prime 424769 := by norm_num
theorem hc1424769 : (K28Cubic.c1 : ZMod 424769) ≠ 0 := by decide
theorem hpExp424769 : ¬ 424769 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 424769 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp424771 : Nat.Prime 424771 := by norm_num
theorem hc1424771 : (K28Cubic.c1 : ZMod 424771) ≠ 0 := by decide
theorem hpExp424771 : ¬ 424771 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 424771 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp424777 : Nat.Prime 424777 := by norm_num
theorem hc1424777 : (K28Cubic.c1 : ZMod 424777) ≠ 0 := by decide
theorem hpExp424777 : ¬ 424777 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 424777 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp424811 : Nat.Prime 424811 := by norm_num
theorem hc1424811 : (K28Cubic.c1 : ZMod 424811) ≠ 0 := by decide
theorem hpExp424811 : ¬ 424811 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 424811 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp424817 : Nat.Prime 424817 := by norm_num
theorem hc1424817 : (K28Cubic.c1 : ZMod 424817) ≠ 0 := by decide
theorem hpExp424817 : ¬ 424817 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 424817 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp424819 : Nat.Prime 424819 := by norm_num
theorem hc1424819 : (K28Cubic.c1 : ZMod 424819) ≠ 0 := by decide
theorem hpExp424819 : ¬ 424819 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 424819 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp424829 : Nat.Prime 424829 := by norm_num
theorem hc1424829 : (K28Cubic.c1 : ZMod 424829) ≠ 0 := by decide
theorem hpExp424829 : ¬ 424829 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 424829 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp424843 : Nat.Prime 424843 := by norm_num
theorem hc1424843 : (K28Cubic.c1 : ZMod 424843) ≠ 0 := by decide
theorem hpExp424843 : ¬ 424843 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 424843 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp424849 : Nat.Prime 424849 := by norm_num
theorem hc1424849 : (K28Cubic.c1 : ZMod 424849) ≠ 0 := by decide
theorem hpExp424849 : ¬ 424849 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 424849 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp424861 : Nat.Prime 424861 := by norm_num
theorem hc1424861 : (K28Cubic.c1 : ZMod 424861) ≠ 0 := by decide
theorem hpExp424861 : ¬ 424861 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 424861 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp424867 : Nat.Prime 424867 := by norm_num
theorem hc1424867 : (K28Cubic.c1 : ZMod 424867) ≠ 0 := by decide
theorem hpExp424867 : ¬ 424867 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 424867 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp424889 : Nat.Prime 424889 := by norm_num
theorem hc1424889 : (K28Cubic.c1 : ZMod 424889) ≠ 0 := by decide
theorem hpExp424889 : ¬ 424889 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 424889 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp424903 : Nat.Prime 424903 := by norm_num
theorem hc1424903 : (K28Cubic.c1 : ZMod 424903) ≠ 0 := by decide
theorem hpExp424903 : ¬ 424903 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 424903 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp424961 : Nat.Prime 424961 := by norm_num
theorem hc1424961 : (K28Cubic.c1 : ZMod 424961) ≠ 0 := by decide
theorem hpExp424961 : ¬ 424961 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 424961 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp424967 : Nat.Prime 424967 := by norm_num
theorem hc1424967 : (K28Cubic.c1 : ZMod 424967) ≠ 0 := by decide
theorem hpExp424967 : ¬ 424967 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 424967 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp424997 : Nat.Prime 424997 := by norm_num
theorem hc1424997 : (K28Cubic.c1 : ZMod 424997) ≠ 0 := by decide
theorem hpExp424997 : ¬ 424997 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 424997 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp425027 : Nat.Prime 425027 := by norm_num
theorem hc1425027 : (K28Cubic.c1 : ZMod 425027) ≠ 0 := by decide
theorem hpExp425027 : ¬ 425027 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 425027 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp425057 : Nat.Prime 425057 := by norm_num
theorem hc1425057 : (K28Cubic.c1 : ZMod 425057) ≠ 0 := by decide
theorem hpExp425057 : ¬ 425057 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 425057 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp425071 : Nat.Prime 425071 := by norm_num
theorem hc1425071 : (K28Cubic.c1 : ZMod 425071) ≠ 0 := by decide
theorem hpExp425071 : ¬ 425071 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 425071 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp425083 : Nat.Prime 425083 := by norm_num
theorem hc1425083 : (K28Cubic.c1 : ZMod 425083) ≠ 0 := by decide
theorem hpExp425083 : ¬ 425083 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 425083 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp425101 : Nat.Prime 425101 := by norm_num
theorem hc1425101 : (K28Cubic.c1 : ZMod 425101) ≠ 0 := by decide
theorem hpExp425101 : ¬ 425101 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 425101 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp425107 : Nat.Prime 425107 := by norm_num
theorem hc1425107 : (K28Cubic.c1 : ZMod 425107) ≠ 0 := by decide
theorem hpExp425107 : ¬ 425107 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 425107 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp425123 : Nat.Prime 425123 := by norm_num
theorem hc1425123 : (K28Cubic.c1 : ZMod 425123) ≠ 0 := by decide
theorem hpExp425123 : ¬ 425123 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 425123 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp425147 : Nat.Prime 425147 := by norm_num
theorem hc1425147 : (K28Cubic.c1 : ZMod 425147) ≠ 0 := by decide
theorem hpExp425147 : ¬ 425147 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 425147 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp425189 : Nat.Prime 425189 := by norm_num
theorem hc1425189 : (K28Cubic.c1 : ZMod 425189) ≠ 0 := by decide
theorem hpExp425189 : ¬ 425189 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 425189 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp425197 : Nat.Prime 425197 := by norm_num
theorem hc1425197 : (K28Cubic.c1 : ZMod 425197) ≠ 0 := by decide
theorem hpExp425197 : ¬ 425197 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 425197 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp425207 : Nat.Prime 425207 := by norm_num
theorem hc1425207 : (K28Cubic.c1 : ZMod 425207) ≠ 0 := by decide
theorem hpExp425207 : ¬ 425207 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 425207 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp425233 : Nat.Prime 425233 := by norm_num
theorem hc1425233 : (K28Cubic.c1 : ZMod 425233) ≠ 0 := by decide
theorem hpExp425233 : ¬ 425233 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 425233 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp425251 : Nat.Prime 425251 := by norm_num
theorem hc1425251 : (K28Cubic.c1 : ZMod 425251) ≠ 0 := by decide
theorem hpExp425251 : ¬ 425251 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 425251 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp425273 : Nat.Prime 425273 := by norm_num
theorem hc1425273 : (K28Cubic.c1 : ZMod 425273) ≠ 0 := by decide
theorem hpExp425273 : ¬ 425273 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 425273 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp425279 : Nat.Prime 425279 := by norm_num
theorem hc1425279 : (K28Cubic.c1 : ZMod 425279) ≠ 0 := by decide
theorem hpExp425279 : ¬ 425279 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 425279 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp425281 : Nat.Prime 425281 := by norm_num
theorem hc1425281 : (K28Cubic.c1 : ZMod 425281) ≠ 0 := by decide
theorem hpExp425281 : ¬ 425281 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 425281 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp425291 : Nat.Prime 425291 := by norm_num
theorem hc1425291 : (K28Cubic.c1 : ZMod 425291) ≠ 0 := by decide
theorem hpExp425291 : ¬ 425291 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 425291 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp425297 : Nat.Prime 425297 := by norm_num
theorem hc1425297 : (K28Cubic.c1 : ZMod 425297) ≠ 0 := by decide
theorem hpExp425297 : ¬ 425297 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 425297 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp425309 : Nat.Prime 425309 := by norm_num
theorem hc1425309 : (K28Cubic.c1 : ZMod 425309) ≠ 0 := by decide
theorem hpExp425309 : ¬ 425309 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 425309 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp425317 : Nat.Prime 425317 := by norm_num
theorem hc1425317 : (K28Cubic.c1 : ZMod 425317) ≠ 0 := by decide
theorem hpExp425317 : ¬ 425317 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 425317 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp425329 : Nat.Prime 425329 := by norm_num
theorem hc1425329 : (K28Cubic.c1 : ZMod 425329) ≠ 0 := by decide
theorem hpExp425329 : ¬ 425329 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 425329 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp425333 : Nat.Prime 425333 := by norm_num
theorem hc1425333 : (K28Cubic.c1 : ZMod 425333) ≠ 0 := by decide
theorem hpExp425333 : ¬ 425333 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 425333 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp425363 : Nat.Prime 425363 := by norm_num
theorem hc1425363 : (K28Cubic.c1 : ZMod 425363) ≠ 0 := by decide
theorem hpExp425363 : ¬ 425363 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 425363 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp425377 : Nat.Prime 425377 := by norm_num
theorem hc1425377 : (K28Cubic.c1 : ZMod 425377) ≠ 0 := by decide
theorem hpExp425377 : ¬ 425377 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 425377 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp425393 : Nat.Prime 425393 := by norm_num
theorem hc1425393 : (K28Cubic.c1 : ZMod 425393) ≠ 0 := by decide
theorem hpExp425393 : ¬ 425393 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 425393 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp425417 : Nat.Prime 425417 := by norm_num
theorem hc1425417 : (K28Cubic.c1 : ZMod 425417) ≠ 0 := by decide
theorem hpExp425417 : ¬ 425417 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 425417 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp425423 : Nat.Prime 425423 := by norm_num
theorem hc1425423 : (K28Cubic.c1 : ZMod 425423) ≠ 0 := by decide
theorem hpExp425423 : ¬ 425423 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 425423 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp425441 : Nat.Prime 425441 := by norm_num
theorem hc1425441 : (K28Cubic.c1 : ZMod 425441) ≠ 0 := by decide
theorem hpExp425441 : ¬ 425441 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 425441 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp425443 : Nat.Prime 425443 := by norm_num
theorem hc1425443 : (K28Cubic.c1 : ZMod 425443) ≠ 0 := by decide
theorem hpExp425443 : ¬ 425443 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 425443 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp425471 : Nat.Prime 425471 := by norm_num
theorem hc1425471 : (K28Cubic.c1 : ZMod 425471) ≠ 0 := by decide
theorem hpExp425471 : ¬ 425471 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 425471 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp425473 : Nat.Prime 425473 := by norm_num
theorem hc1425473 : (K28Cubic.c1 : ZMod 425473) ≠ 0 := by decide
theorem hpExp425473 : ¬ 425473 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 425473 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp425489 : Nat.Prime 425489 := by norm_num
theorem hc1425489 : (K28Cubic.c1 : ZMod 425489) ≠ 0 := by decide
theorem hpExp425489 : ¬ 425489 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 425489 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp425501 : Nat.Prime 425501 := by norm_num
theorem hc1425501 : (K28Cubic.c1 : ZMod 425501) ≠ 0 := by decide
theorem hpExp425501 : ¬ 425501 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 425501 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp425521 : Nat.Prime 425521 := by norm_num
theorem hc1425521 : (K28Cubic.c1 : ZMod 425521) ≠ 0 := by decide
theorem hpExp425521 : ¬ 425521 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 425521 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp425533 : Nat.Prime 425533 := by norm_num
theorem hc1425533 : (K28Cubic.c1 : ZMod 425533) ≠ 0 := by decide
theorem hpExp425533 : ¬ 425533 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 425533 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp425603 : Nat.Prime 425603 := by norm_num
theorem hc1425603 : (K28Cubic.c1 : ZMod 425603) ≠ 0 := by decide
theorem hpExp425603 : ¬ 425603 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 425603 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp425641 : Nat.Prime 425641 := by norm_num
theorem hc1425641 : (K28Cubic.c1 : ZMod 425641) ≠ 0 := by decide
theorem hpExp425641 : ¬ 425641 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 425641 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp425653 : Nat.Prime 425653 := by norm_num
theorem hc1425653 : (K28Cubic.c1 : ZMod 425653) ≠ 0 := by decide
theorem hpExp425653 : ¬ 425653 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 425653 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp425681 : Nat.Prime 425681 := by norm_num
theorem hc1425681 : (K28Cubic.c1 : ZMod 425681) ≠ 0 := by decide
theorem hpExp425681 : ¬ 425681 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 425681 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp425713 : Nat.Prime 425713 := by norm_num
theorem hc1425713 : (K28Cubic.c1 : ZMod 425713) ≠ 0 := by decide
theorem hpExp425713 : ¬ 425713 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 425713 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp425779 : Nat.Prime 425779 := by norm_num
theorem hc1425779 : (K28Cubic.c1 : ZMod 425779) ≠ 0 := by decide
theorem hpExp425779 : ¬ 425779 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 425779 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp425783 : Nat.Prime 425783 := by norm_num
theorem hc1425783 : (K28Cubic.c1 : ZMod 425783) ≠ 0 := by decide
theorem hpExp425783 : ¬ 425783 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 425783 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp425791 : Nat.Prime 425791 := by norm_num
theorem hc1425791 : (K28Cubic.c1 : ZMod 425791) ≠ 0 := by decide
theorem hpExp425791 : ¬ 425791 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 425791 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp425801 : Nat.Prime 425801 := by norm_num
theorem hc1425801 : (K28Cubic.c1 : ZMod 425801) ≠ 0 := by decide
theorem hpExp425801 : ¬ 425801 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 425801 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp425813 : Nat.Prime 425813 := by norm_num
theorem hc1425813 : (K28Cubic.c1 : ZMod 425813) ≠ 0 := by decide
theorem hpExp425813 : ¬ 425813 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 425813 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp425819 : Nat.Prime 425819 := by norm_num
theorem hc1425819 : (K28Cubic.c1 : ZMod 425819) ≠ 0 := by decide
theorem hpExp425819 : ¬ 425819 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 425819 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp425839 : Nat.Prime 425839 := by norm_num
theorem hc1425839 : (K28Cubic.c1 : ZMod 425839) ≠ 0 := by decide
theorem hpExp425839 : ¬ 425839 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 425839 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp425851 : Nat.Prime 425851 := by norm_num
theorem hc1425851 : (K28Cubic.c1 : ZMod 425851) ≠ 0 := by decide
theorem hpExp425851 : ¬ 425851 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 425851 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp425879 : Nat.Prime 425879 := by norm_num
theorem hc1425879 : (K28Cubic.c1 : ZMod 425879) ≠ 0 := by decide
theorem hpExp425879 : ¬ 425879 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 425879 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp425899 : Nat.Prime 425899 := by norm_num
theorem hc1425899 : (K28Cubic.c1 : ZMod 425899) ≠ 0 := by decide
theorem hpExp425899 : ¬ 425899 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 425899 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp425903 : Nat.Prime 425903 := by norm_num
theorem hc1425903 : (K28Cubic.c1 : ZMod 425903) ≠ 0 := by decide
theorem hpExp425903 : ¬ 425903 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 425903 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp425911 : Nat.Prime 425911 := by norm_num
theorem hc1425911 : (K28Cubic.c1 : ZMod 425911) ≠ 0 := by decide
theorem hpExp425911 : ¬ 425911 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 425911 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp425939 : Nat.Prime 425939 := by norm_num
theorem hc1425939 : (K28Cubic.c1 : ZMod 425939) ≠ 0 := by decide
theorem hpExp425939 : ¬ 425939 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 425939 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp425959 : Nat.Prime 425959 := by norm_num
theorem hc1425959 : (K28Cubic.c1 : ZMod 425959) ≠ 0 := by decide
theorem hpExp425959 : ¬ 425959 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 425959 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp425977 : Nat.Prime 425977 := by norm_num
theorem hc1425977 : (K28Cubic.c1 : ZMod 425977) ≠ 0 := by decide
theorem hpExp425977 : ¬ 425977 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 425977 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp425989 : Nat.Prime 425989 := by norm_num
theorem hc1425989 : (K28Cubic.c1 : ZMod 425989) ≠ 0 := by decide
theorem hpExp425989 : ¬ 425989 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 425989 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp426011 : Nat.Prime 426011 := by norm_num
theorem hc1426011 : (K28Cubic.c1 : ZMod 426011) ≠ 0 := by decide
theorem hpExp426011 : ¬ 426011 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 426011 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp426061 : Nat.Prime 426061 := by norm_num
theorem hc1426061 : (K28Cubic.c1 : ZMod 426061) ≠ 0 := by decide
theorem hpExp426061 : ¬ 426061 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 426061 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp426077 : Nat.Prime 426077 := by norm_num
theorem hc1426077 : (K28Cubic.c1 : ZMod 426077) ≠ 0 := by decide
theorem hpExp426077 : ¬ 426077 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 426077 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp426091 : Nat.Prime 426091 := by norm_num
theorem hc1426091 : (K28Cubic.c1 : ZMod 426091) ≠ 0 := by decide
theorem hpExp426091 : ¬ 426091 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 426091 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp426103 : Nat.Prime 426103 := by norm_num
theorem hc1426103 : (K28Cubic.c1 : ZMod 426103) ≠ 0 := by decide
theorem hpExp426103 : ¬ 426103 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 426103 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp426131 : Nat.Prime 426131 := by norm_num
theorem hc1426131 : (K28Cubic.c1 : ZMod 426131) ≠ 0 := by decide
theorem hpExp426131 : ¬ 426131 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 426131 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp426161 : Nat.Prime 426161 := by norm_num
theorem hc1426161 : (K28Cubic.c1 : ZMod 426161) ≠ 0 := by decide
theorem hpExp426161 : ¬ 426161 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 426161 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp426163 : Nat.Prime 426163 := by norm_num
theorem hc1426163 : (K28Cubic.c1 : ZMod 426163) ≠ 0 := by decide
theorem hpExp426163 : ¬ 426163 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 426163 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp426193 : Nat.Prime 426193 := by norm_num
theorem hc1426193 : (K28Cubic.c1 : ZMod 426193) ≠ 0 := by decide
theorem hpExp426193 : ¬ 426193 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 426193 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp426197 : Nat.Prime 426197 := by norm_num
theorem hc1426197 : (K28Cubic.c1 : ZMod 426197) ≠ 0 := by decide
theorem hpExp426197 : ¬ 426197 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 426197 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp426211 : Nat.Prime 426211 := by norm_num
theorem hc1426211 : (K28Cubic.c1 : ZMod 426211) ≠ 0 := by decide
theorem hpExp426211 : ¬ 426211 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 426211 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp426229 : Nat.Prime 426229 := by norm_num
theorem hc1426229 : (K28Cubic.c1 : ZMod 426229) ≠ 0 := by decide
theorem hpExp426229 : ¬ 426229 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 426229 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp426233 : Nat.Prime 426233 := by norm_num
theorem hc1426233 : (K28Cubic.c1 : ZMod 426233) ≠ 0 := by decide
theorem hpExp426233 : ¬ 426233 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 426233 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp426287 : Nat.Prime 426287 := by norm_num
theorem hc1426287 : (K28Cubic.c1 : ZMod 426287) ≠ 0 := by decide
theorem hpExp426287 : ¬ 426287 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 426287 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp426301 : Nat.Prime 426301 := by norm_num
theorem hc1426301 : (K28Cubic.c1 : ZMod 426301) ≠ 0 := by decide
theorem hpExp426301 : ¬ 426301 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 426301 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp426319 : Nat.Prime 426319 := by norm_num
theorem hc1426319 : (K28Cubic.c1 : ZMod 426319) ≠ 0 := by decide
theorem hpExp426319 : ¬ 426319 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 426319 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp426331 : Nat.Prime 426331 := by norm_num
theorem hc1426331 : (K28Cubic.c1 : ZMod 426331) ≠ 0 := by decide
theorem hpExp426331 : ¬ 426331 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 426331 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp426353 : Nat.Prime 426353 := by norm_num
theorem hc1426353 : (K28Cubic.c1 : ZMod 426353) ≠ 0 := by decide
theorem hpExp426353 : ¬ 426353 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 426353 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp426383 : Nat.Prime 426383 := by norm_num
theorem hc1426383 : (K28Cubic.c1 : ZMod 426383) ≠ 0 := by decide
theorem hpExp426383 : ¬ 426383 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 426383 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp426389 : Nat.Prime 426389 := by norm_num
theorem hc1426389 : (K28Cubic.c1 : ZMod 426389) ≠ 0 := by decide
theorem hpExp426389 : ¬ 426389 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 426389 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp426401 : Nat.Prime 426401 := by norm_num
theorem hc1426401 : (K28Cubic.c1 : ZMod 426401) ≠ 0 := by decide
theorem hpExp426401 : ¬ 426401 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 426401 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp426407 : Nat.Prime 426407 := by norm_num
theorem hc1426407 : (K28Cubic.c1 : ZMod 426407) ≠ 0 := by decide
theorem hpExp426407 : ¬ 426407 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 426407 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp426421 : Nat.Prime 426421 := by norm_num
theorem hc1426421 : (K28Cubic.c1 : ZMod 426421) ≠ 0 := by decide
theorem hpExp426421 : ¬ 426421 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 426421 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp426427 : Nat.Prime 426427 := by norm_num
theorem hc1426427 : (K28Cubic.c1 : ZMod 426427) ≠ 0 := by decide
theorem hpExp426427 : ¬ 426427 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 426427 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp426469 : Nat.Prime 426469 := by norm_num
theorem hc1426469 : (K28Cubic.c1 : ZMod 426469) ≠ 0 := by decide
theorem hpExp426469 : ¬ 426469 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 426469 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp426527 : Nat.Prime 426527 := by norm_num
theorem hc1426527 : (K28Cubic.c1 : ZMod 426527) ≠ 0 := by decide
theorem hpExp426527 : ¬ 426527 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 426527 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp426551 : Nat.Prime 426551 := by norm_num
theorem hc1426551 : (K28Cubic.c1 : ZMod 426551) ≠ 0 := by decide
theorem hpExp426551 : ¬ 426551 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 426551 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp426553 : Nat.Prime 426553 := by norm_num
theorem hc1426553 : (K28Cubic.c1 : ZMod 426553) ≠ 0 := by decide
theorem hpExp426553 : ¬ 426553 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 426553 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp426563 : Nat.Prime 426563 := by norm_num
theorem hc1426563 : (K28Cubic.c1 : ZMod 426563) ≠ 0 := by decide
theorem hpExp426563 : ¬ 426563 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 426563 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp426583 : Nat.Prime 426583 := by norm_num
theorem hc1426583 : (K28Cubic.c1 : ZMod 426583) ≠ 0 := by decide
theorem hpExp426583 : ¬ 426583 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 426583 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp426611 : Nat.Prime 426611 := by norm_num
theorem hc1426611 : (K28Cubic.c1 : ZMod 426611) ≠ 0 := by decide
theorem hpExp426611 : ¬ 426611 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 426611 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp426691 : Nat.Prime 426691 := by norm_num
theorem hc1426691 : (K28Cubic.c1 : ZMod 426691) ≠ 0 := by decide
theorem hpExp426691 : ¬ 426691 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 426691 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp426697 : Nat.Prime 426697 := by norm_num
theorem hc1426697 : (K28Cubic.c1 : ZMod 426697) ≠ 0 := by decide
theorem hpExp426697 : ¬ 426697 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 426697 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp426707 : Nat.Prime 426707 := by norm_num
theorem hc1426707 : (K28Cubic.c1 : ZMod 426707) ≠ 0 := by decide
theorem hpExp426707 : ¬ 426707 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 426707 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp426709 : Nat.Prime 426709 := by norm_num
theorem hc1426709 : (K28Cubic.c1 : ZMod 426709) ≠ 0 := by decide
theorem hpExp426709 : ¬ 426709 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 426709 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp426731 : Nat.Prime 426731 := by norm_num
theorem hc1426731 : (K28Cubic.c1 : ZMod 426731) ≠ 0 := by decide
theorem hpExp426731 : ¬ 426731 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 426731 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp426737 : Nat.Prime 426737 := by norm_num
theorem hc1426737 : (K28Cubic.c1 : ZMod 426737) ≠ 0 := by decide
theorem hpExp426737 : ¬ 426737 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 426737 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp426743 : Nat.Prime 426743 := by norm_num
theorem hc1426743 : (K28Cubic.c1 : ZMod 426743) ≠ 0 := by decide
theorem hpExp426743 : ¬ 426743 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 426743 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp426761 : Nat.Prime 426761 := by norm_num
theorem hc1426761 : (K28Cubic.c1 : ZMod 426761) ≠ 0 := by decide
theorem hpExp426761 : ¬ 426761 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 426761 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp426773 : Nat.Prime 426773 := by norm_num
theorem hc1426773 : (K28Cubic.c1 : ZMod 426773) ≠ 0 := by decide
theorem hpExp426773 : ¬ 426773 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 426773 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block35584

/-- Raw-root certificates 35584 through 35839; original columns are stored explicitly. -/
def cert35584 : Fin 256 → RootCert := ![
  { original := ⟨35601, by norm_num⟩, p := 423749, hp := Block35584.hp423749, r := 103327, t := 8517, hrt := by decide, hc1 := Block35584.hc1423749, hpExp := Block35584.hpExp423749, ht := by decide },
  { original := ⟨35602, by norm_num⟩, p := 423751, hp := Block35584.hp423751, r := 71109, t := 311712, hrt := by decide, hc1 := Block35584.hc1423751, hpExp := Block35584.hpExp423751, ht := by decide },
  { original := ⟨35603, by norm_num⟩, p := 423763, hp := Block35584.hp423763, r := 201051, t := 270477, hrt := by decide, hc1 := Block35584.hc1423763, hpExp := Block35584.hpExp423763, ht := by decide },
  { original := ⟨35604, by norm_num⟩, p := 423781, hp := Block35584.hp423781, r := 332435, t := 157046, hrt := by decide, hc1 := Block35584.hc1423781, hpExp := Block35584.hpExp423781, ht := by decide },
  { original := ⟨35605, by norm_num⟩, p := 423803, hp := Block35584.hp423803, r := 6531, t := 74235, hrt := by decide, hc1 := Block35584.hc1423803, hpExp := Block35584.hpExp423803, ht := by decide },
  { original := ⟨35606, by norm_num⟩, p := 423823, hp := Block35584.hp423823, r := 113123, t := 167997, hrt := by decide, hc1 := Block35584.hc1423823, hpExp := Block35584.hpExp423823, ht := by decide },
  { original := ⟨35607, by norm_num⟩, p := 423853, hp := Block35584.hp423853, r := 83707, t := 422074, hrt := by decide, hc1 := Block35584.hc1423853, hpExp := Block35584.hpExp423853, ht := by decide },
  { original := ⟨35608, by norm_num⟩, p := 423853, hp := Block35584.hp423853, r := 221049, t := 145254, hrt := by decide, hc1 := Block35584.hc1423853, hpExp := Block35584.hpExp423853, ht := by decide },
  { original := ⟨35609, by norm_num⟩, p := 423853, hp := Block35584.hp423853, r := 379510, t := 280378, hrt := by decide, hc1 := Block35584.hc1423853, hpExp := Block35584.hpExp423853, ht := by decide },
  { original := ⟨35610, by norm_num⟩, p := 423869, hp := Block35584.hp423869, r := 204257, t := 415245, hrt := by decide, hc1 := Block35584.hc1423869, hpExp := Block35584.hpExp423869, ht := by decide },
  { original := ⟨35611, by norm_num⟩, p := 423869, hp := Block35584.hp423869, r := 223935, t := 374094, hrt := by decide, hc1 := Block35584.hc1423869, hpExp := Block35584.hpExp423869, ht := by decide },
  { original := ⟨35612, by norm_num⟩, p := 423869, hp := Block35584.hp423869, r := 352700, t := 58399, hrt := by decide, hc1 := Block35584.hc1423869, hpExp := Block35584.hpExp423869, ht := by decide },
  { original := ⟨35613, by norm_num⟩, p := 423883, hp := Block35584.hp423883, r := 263998, t := 24346, hrt := by decide, hc1 := Block35584.hc1423883, hpExp := Block35584.hpExp423883, ht := by decide },
  { original := ⟨35614, by norm_num⟩, p := 423887, hp := Block35584.hp423887, r := 103507, t := 28915, hrt := by decide, hc1 := Block35584.hc1423887, hpExp := Block35584.hpExp423887, ht := by decide },
  { original := ⟨35615, by norm_num⟩, p := 423887, hp := Block35584.hp423887, r := 158246, t := 72628, hrt := by decide, hc1 := Block35584.hc1423887, hpExp := Block35584.hpExp423887, ht := by decide },
  { original := ⟨35616, by norm_num⟩, p := 423887, hp := Block35584.hp423887, r := 335375, t := 322344, hrt := by decide, hc1 := Block35584.hc1423887, hpExp := Block35584.hpExp423887, ht := by decide },
  { original := ⟨35617, by norm_num⟩, p := 423931, hp := Block35584.hp423931, r := 202615, t := 151265, hrt := by decide, hc1 := Block35584.hc1423931, hpExp := Block35584.hpExp423931, ht := by decide },
  { original := ⟨35618, by norm_num⟩, p := 423961, hp := Block35584.hp423961, r := 172832, t := 160415, hrt := by decide, hc1 := Block35584.hc1423961, hpExp := Block35584.hpExp423961, ht := by decide },
  { original := ⟨35619, by norm_num⟩, p := 423961, hp := Block35584.hp423961, r := 294620, t := 59630, hrt := by decide, hc1 := Block35584.hc1423961, hpExp := Block35584.hpExp423961, ht := by decide },
  { original := ⟨35620, by norm_num⟩, p := 423961, hp := Block35584.hp423961, r := 376144, t := 203916, hrt := by decide, hc1 := Block35584.hc1423961, hpExp := Block35584.hpExp423961, ht := by decide },
  { original := ⟨35621, by norm_num⟩, p := 423977, hp := Block35584.hp423977, r := 171831, t := 300657, hrt := by decide, hc1 := Block35584.hc1423977, hpExp := Block35584.hpExp423977, ht := by decide },
  { original := ⟨35622, by norm_num⟩, p := 423989, hp := Block35584.hp423989, r := 100735, t := 214077, hrt := by decide, hc1 := Block35584.hc1423989, hpExp := Block35584.hpExp423989, ht := by decide },
  { original := ⟨35623, by norm_num⟩, p := 423989, hp := Block35584.hp423989, r := 175054, t := 333965, hrt := by decide, hc1 := Block35584.hc1423989, hpExp := Block35584.hpExp423989, ht := by decide },
  { original := ⟨35624, by norm_num⟩, p := 423989, hp := Block35584.hp423989, r := 417895, t := 299936, hrt := by decide, hc1 := Block35584.hc1423989, hpExp := Block35584.hpExp423989, ht := by decide },
  { original := ⟨35625, by norm_num⟩, p := 424007, hp := Block35584.hp424007, r := 228075, t := 361919, hrt := by decide, hc1 := Block35584.hc1424007, hpExp := Block35584.hpExp424007, ht := by decide },
  { original := ⟨35626, by norm_num⟩, p := 424007, hp := Block35584.hp424007, r := 283289, t := 48955, hrt := by decide, hc1 := Block35584.hc1424007, hpExp := Block35584.hpExp424007, ht := by decide },
  { original := ⟨35627, by norm_num⟩, p := 424007, hp := Block35584.hp424007, r := 298052, t := 13133, hrt := by decide, hc1 := Block35584.hc1424007, hpExp := Block35584.hpExp424007, ht := by decide },
  { original := ⟨35628, by norm_num⟩, p := 424019, hp := Block35584.hp424019, r := 319700, t := 326095, hrt := by decide, hc1 := Block35584.hc1424019, hpExp := Block35584.hpExp424019, ht := by decide },
  { original := ⟨35629, by norm_num⟩, p := 424027, hp := Block35584.hp424027, r := 345332, t := 50348, hrt := by decide, hc1 := Block35584.hc1424027, hpExp := Block35584.hpExp424027, ht := by decide },
  { original := ⟨35630, by norm_num⟩, p := 424037, hp := Block35584.hp424037, r := 218081, t := 153855, hrt := by decide, hc1 := Block35584.hc1424037, hpExp := Block35584.hpExp424037, ht := by decide },
  { original := ⟨35631, by norm_num⟩, p := 424079, hp := Block35584.hp424079, r := 114150, t := 394184, hrt := by decide, hc1 := Block35584.hc1424079, hpExp := Block35584.hpExp424079, ht := by decide },
  { original := ⟨35632, by norm_num⟩, p := 424093, hp := Block35584.hp424093, r := 57664, t := 18260, hrt := by decide, hc1 := Block35584.hc1424093, hpExp := Block35584.hpExp424093, ht := by decide },
  { original := ⟨35633, by norm_num⟩, p := 424121, hp := Block35584.hp424121, r := 192909, t := 247591, hrt := by decide, hc1 := Block35584.hc1424121, hpExp := Block35584.hpExp424121, ht := by decide },
  { original := ⟨35634, by norm_num⟩, p := 424147, hp := Block35584.hp424147, r := 208242, t := 210749, hrt := by decide, hc1 := Block35584.hc1424147, hpExp := Block35584.hpExp424147, ht := by decide },
  { original := ⟨35635, by norm_num⟩, p := 424169, hp := Block35584.hp424169, r := 376378, t := 50679, hrt := by decide, hc1 := Block35584.hc1424169, hpExp := Block35584.hpExp424169, ht := by decide },
  { original := ⟨35636, by norm_num⟩, p := 424187, hp := Block35584.hp424187, r := 355237, t := 40989, hrt := by decide, hc1 := Block35584.hc1424187, hpExp := Block35584.hpExp424187, ht := by decide },
  { original := ⟨35637, by norm_num⟩, p := 424199, hp := Block35584.hp424199, r := 235508, t := 43332, hrt := by decide, hc1 := Block35584.hc1424199, hpExp := Block35584.hpExp424199, ht := by decide },
  { original := ⟨35638, by norm_num⟩, p := 424199, hp := Block35584.hp424199, r := 396208, t := 107452, hrt := by decide, hc1 := Block35584.hc1424199, hpExp := Block35584.hpExp424199, ht := by decide },
  { original := ⟨35639, by norm_num⟩, p := 424199, hp := Block35584.hp424199, r := 407402, t := 273415, hrt := by decide, hc1 := Block35584.hc1424199, hpExp := Block35584.hpExp424199, ht := by decide },
  { original := ⟨35640, by norm_num⟩, p := 424223, hp := Block35584.hp424223, r := 169591, t := 199284, hrt := by decide, hc1 := Block35584.hc1424223, hpExp := Block35584.hpExp424223, ht := by decide },
  { original := ⟨35641, by norm_num⟩, p := 424243, hp := Block35584.hp424243, r := 89574, t := 109961, hrt := by decide, hc1 := Block35584.hc1424243, hpExp := Block35584.hpExp424243, ht := by decide },
  { original := ⟨35642, by norm_num⟩, p := 424243, hp := Block35584.hp424243, r := 180751, t := 36774, hrt := by decide, hc1 := Block35584.hc1424243, hpExp := Block35584.hpExp424243, ht := by decide },
  { original := ⟨35643, by norm_num⟩, p := 424243, hp := Block35584.hp424243, r := 331588, t := 277508, hrt := by decide, hc1 := Block35584.hc1424243, hpExp := Block35584.hpExp424243, ht := by decide },
  { original := ⟨35644, by norm_num⟩, p := 424261, hp := Block35584.hp424261, r := 387249, t := 29459, hrt := by decide, hc1 := Block35584.hc1424261, hpExp := Block35584.hpExp424261, ht := by decide },
  { original := ⟨35645, by norm_num⟩, p := 424267, hp := Block35584.hp424267, r := 114761, t := 386022, hrt := by decide, hc1 := Block35584.hc1424267, hpExp := Block35584.hpExp424267, ht := by decide },
  { original := ⟨35646, by norm_num⟩, p := 424267, hp := Block35584.hp424267, r := 355543, t := 337067, hrt := by decide, hc1 := Block35584.hc1424267, hpExp := Block35584.hpExp424267, ht := by decide },
  { original := ⟨35647, by norm_num⟩, p := 424267, hp := Block35584.hp424267, r := 377328, t := 125445, hrt := by decide, hc1 := Block35584.hc1424267, hpExp := Block35584.hpExp424267, ht := by decide },
  { original := ⟨35648, by norm_num⟩, p := 424271, hp := Block35584.hp424271, r := 282641, t := 86762, hrt := by decide, hc1 := Block35584.hc1424271, hpExp := Block35584.hpExp424271, ht := by decide },
  { original := ⟨35649, by norm_num⟩, p := 424273, hp := Block35584.hp424273, r := 70198, t := 28986, hrt := by decide, hc1 := Block35584.hc1424273, hpExp := Block35584.hpExp424273, ht := by decide },
  { original := ⟨35650, by norm_num⟩, p := 424313, hp := Block35584.hp424313, r := 395223, t := 303340, hrt := by decide, hc1 := Block35584.hc1424313, hpExp := Block35584.hpExp424313, ht := by decide },
  { original := ⟨35651, by norm_num⟩, p := 424331, hp := Block35584.hp424331, r := 150179, t := 358688, hrt := by decide, hc1 := Block35584.hc1424331, hpExp := Block35584.hpExp424331, ht := by decide },
  { original := ⟨35652, by norm_num⟩, p := 424339, hp := Block35584.hp424339, r := 66426, t := 239403, hrt := by decide, hc1 := Block35584.hc1424339, hpExp := Block35584.hpExp424339, ht := by decide },
  { original := ⟨35653, by norm_num⟩, p := 424339, hp := Block35584.hp424339, r := 144659, t := 234593, hrt := by decide, hc1 := Block35584.hc1424339, hpExp := Block35584.hpExp424339, ht := by decide },
  { original := ⟨35654, by norm_num⟩, p := 424339, hp := Block35584.hp424339, r := 236900, t := 374682, hrt := by decide, hc1 := Block35584.hc1424339, hpExp := Block35584.hpExp424339, ht := by decide },
  { original := ⟨35655, by norm_num⟩, p := 424343, hp := Block35584.hp424343, r := 22929, t := 129344, hrt := by decide, hc1 := Block35584.hc1424343, hpExp := Block35584.hpExp424343, ht := by decide },
  { original := ⟨35656, by norm_num⟩, p := 424397, hp := Block35584.hp424397, r := 54221, t := 345452, hrt := by decide, hc1 := Block35584.hc1424397, hpExp := Block35584.hpExp424397, ht := by decide },
  { original := ⟨35657, by norm_num⟩, p := 424423, hp := Block35584.hp424423, r := 58033, t := 119620, hrt := by decide, hc1 := Block35584.hc1424423, hpExp := Block35584.hpExp424423, ht := by decide },
  { original := ⟨35658, by norm_num⟩, p := 424433, hp := Block35584.hp424433, r := 67353, t := 24455, hrt := by decide, hc1 := Block35584.hc1424433, hpExp := Block35584.hpExp424433, ht := by decide },
  { original := ⟨35659, by norm_num⟩, p := 424451, hp := Block35584.hp424451, r := 101148, t := 287865, hrt := by decide, hc1 := Block35584.hc1424451, hpExp := Block35584.hpExp424451, ht := by decide },
  { original := ⟨35660, by norm_num⟩, p := 424471, hp := Block35584.hp424471, r := 116291, t := 218523, hrt := by decide, hc1 := Block35584.hc1424471, hpExp := Block35584.hpExp424471, ht := by decide },
  { original := ⟨35661, by norm_num⟩, p := 424471, hp := Block35584.hp424471, r := 183040, t := 313055, hrt := by decide, hc1 := Block35584.hc1424471, hpExp := Block35584.hpExp424471, ht := by decide },
  { original := ⟨35662, by norm_num⟩, p := 424471, hp := Block35584.hp424471, r := 340641, t := 317364, hrt := by decide, hc1 := Block35584.hc1424471, hpExp := Block35584.hpExp424471, ht := by decide },
  { original := ⟨35663, by norm_num⟩, p := 424493, hp := Block35584.hp424493, r := 352177, t := 210761, hrt := by decide, hc1 := Block35584.hc1424493, hpExp := Block35584.hpExp424493, ht := by decide },
  { original := ⟨35664, by norm_num⟩, p := 424519, hp := Block35584.hp424519, r := 242836, t := 371780, hrt := by decide, hc1 := Block35584.hc1424519, hpExp := Block35584.hpExp424519, ht := by decide },
  { original := ⟨35665, by norm_num⟩, p := 424537, hp := Block35584.hp424537, r := 301499, t := 120667, hrt := by decide, hc1 := Block35584.hc1424537, hpExp := Block35584.hpExp424537, ht := by decide },
  { original := ⟨35666, by norm_num⟩, p := 424547, hp := Block35584.hp424547, r := 30595, t := 90681, hrt := by decide, hc1 := Block35584.hc1424547, hpExp := Block35584.hpExp424547, ht := by decide },
  { original := ⟨35667, by norm_num⟩, p := 424547, hp := Block35584.hp424547, r := 42923, t := 144611, hrt := by decide, hc1 := Block35584.hc1424547, hpExp := Block35584.hpExp424547, ht := by decide },
  { original := ⟨35668, by norm_num⟩, p := 424547, hp := Block35584.hp424547, r := 235086, t := 189255, hrt := by decide, hc1 := Block35584.hc1424547, hpExp := Block35584.hpExp424547, ht := by decide },
  { original := ⟨35669, by norm_num⟩, p := 424549, hp := Block35584.hp424549, r := 105392, t := 110776, hrt := by decide, hc1 := Block35584.hc1424549, hpExp := Block35584.hpExp424549, ht := by decide },
  { original := ⟨35670, by norm_num⟩, p := 424549, hp := Block35584.hp424549, r := 302189, t := 155367, hrt := by decide, hc1 := Block35584.hc1424549, hpExp := Block35584.hpExp424549, ht := by decide },
  { original := ⟨35671, by norm_num⟩, p := 424549, hp := Block35584.hp424549, r := 340470, t := 158406, hrt := by decide, hc1 := Block35584.hc1424549, hpExp := Block35584.hpExp424549, ht := by decide },
  { original := ⟨35672, by norm_num⟩, p := 424559, hp := Block35584.hp424559, r := 181680, t := 252889, hrt := by decide, hc1 := Block35584.hc1424559, hpExp := Block35584.hpExp424559, ht := by decide },
  { original := ⟨35673, by norm_num⟩, p := 424577, hp := Block35584.hp424577, r := 124579, t := 270835, hrt := by decide, hc1 := Block35584.hc1424577, hpExp := Block35584.hpExp424577, ht := by decide },
  { original := ⟨35674, by norm_num⟩, p := 424577, hp := Block35584.hp424577, r := 258180, t := 133140, hrt := by decide, hc1 := Block35584.hc1424577, hpExp := Block35584.hpExp424577, ht := by decide },
  { original := ⟨35675, by norm_num⟩, p := 424577, hp := Block35584.hp424577, r := 345575, t := 20602, hrt := by decide, hc1 := Block35584.hc1424577, hpExp := Block35584.hpExp424577, ht := by decide },
  { original := ⟨35676, by norm_num⟩, p := 424597, hp := Block35584.hp424597, r := 15574, t := 141949, hrt := by decide, hc1 := Block35584.hc1424597, hpExp := Block35584.hpExp424597, ht := by decide },
  { original := ⟨35677, by norm_num⟩, p := 424597, hp := Block35584.hp424597, r := 111457, t := 344797, hrt := by decide, hc1 := Block35584.hc1424597, hpExp := Block35584.hpExp424597, ht := by decide },
  { original := ⟨35678, by norm_num⟩, p := 424597, hp := Block35584.hp424597, r := 175167, t := 362448, hrt := by decide, hc1 := Block35584.hc1424597, hpExp := Block35584.hpExp424597, ht := by decide },
  { original := ⟨35679, by norm_num⟩, p := 424601, hp := Block35584.hp424601, r := 252945, t := 144823, hrt := by decide, hc1 := Block35584.hc1424601, hpExp := Block35584.hpExp424601, ht := by decide },
  { original := ⟨35680, by norm_num⟩, p := 424639, hp := Block35584.hp424639, r := 219969, t := 45832, hrt := by decide, hc1 := Block35584.hc1424639, hpExp := Block35584.hpExp424639, ht := by decide },
  { original := ⟨35681, by norm_num⟩, p := 424661, hp := Block35584.hp424661, r := 316073, t := 292185, hrt := by decide, hc1 := Block35584.hc1424661, hpExp := Block35584.hpExp424661, ht := by decide },
  { original := ⟨35682, by norm_num⟩, p := 424667, hp := Block35584.hp424667, r := 135971, t := 241184, hrt := by decide, hc1 := Block35584.hc1424667, hpExp := Block35584.hpExp424667, ht := by decide },
  { original := ⟨35683, by norm_num⟩, p := 424729, hp := Block35584.hp424729, r := 293120, t := 171459, hrt := by decide, hc1 := Block35584.hc1424729, hpExp := Block35584.hpExp424729, ht := by decide },
  { original := ⟨35684, by norm_num⟩, p := 424757, hp := Block35584.hp424757, r := 149041, t := 149981, hrt := by decide, hc1 := Block35584.hc1424757, hpExp := Block35584.hpExp424757, ht := by decide },
  { original := ⟨35685, by norm_num⟩, p := 424769, hp := Block35584.hp424769, r := 345995, t := 195428, hrt := by decide, hc1 := Block35584.hc1424769, hpExp := Block35584.hpExp424769, ht := by decide },
  { original := ⟨35686, by norm_num⟩, p := 424771, hp := Block35584.hp424771, r := 236114, t := 296833, hrt := by decide, hc1 := Block35584.hc1424771, hpExp := Block35584.hpExp424771, ht := by decide },
  { original := ⟨35687, by norm_num⟩, p := 424777, hp := Block35584.hp424777, r := 174485, t := 169509, hrt := by decide, hc1 := Block35584.hc1424777, hpExp := Block35584.hpExp424777, ht := by decide },
  { original := ⟨35688, by norm_num⟩, p := 424811, hp := Block35584.hp424811, r := 93982, t := 50833, hrt := by decide, hc1 := Block35584.hc1424811, hpExp := Block35584.hpExp424811, ht := by decide },
  { original := ⟨35689, by norm_num⟩, p := 424811, hp := Block35584.hp424811, r := 146935, t := 91947, hrt := by decide, hc1 := Block35584.hc1424811, hpExp := Block35584.hpExp424811, ht := by decide },
  { original := ⟨35690, by norm_num⟩, p := 424811, hp := Block35584.hp424811, r := 354599, t := 282031, hrt := by decide, hc1 := Block35584.hc1424811, hpExp := Block35584.hpExp424811, ht := by decide },
  { original := ⟨35691, by norm_num⟩, p := 424817, hp := Block35584.hp424817, r := 100358, t := 266476, hrt := by decide, hc1 := Block35584.hc1424817, hpExp := Block35584.hpExp424817, ht := by decide },
  { original := ⟨35692, by norm_num⟩, p := 424817, hp := Block35584.hp424817, r := 142373, t := 85950, hrt := by decide, hc1 := Block35584.hc1424817, hpExp := Block35584.hpExp424817, ht := by decide },
  { original := ⟨35693, by norm_num⟩, p := 424817, hp := Block35584.hp424817, r := 145291, t := 72391, hrt := by decide, hc1 := Block35584.hc1424817, hpExp := Block35584.hpExp424817, ht := by decide },
  { original := ⟨35694, by norm_num⟩, p := 424819, hp := Block35584.hp424819, r := 151153, t := 268032, hrt := by decide, hc1 := Block35584.hc1424819, hpExp := Block35584.hpExp424819, ht := by decide },
  { original := ⟨35695, by norm_num⟩, p := 424829, hp := Block35584.hp424829, r := 20522, t := 64261, hrt := by decide, hc1 := Block35584.hc1424829, hpExp := Block35584.hpExp424829, ht := by decide },
  { original := ⟨35696, by norm_num⟩, p := 424843, hp := Block35584.hp424843, r := 217348, t := 40544, hrt := by decide, hc1 := Block35584.hc1424843, hpExp := Block35584.hpExp424843, ht := by decide },
  { original := ⟨35697, by norm_num⟩, p := 424843, hp := Block35584.hp424843, r := 270295, t := 383997, hrt := by decide, hc1 := Block35584.hc1424843, hpExp := Block35584.hpExp424843, ht := by decide },
  { original := ⟨35698, by norm_num⟩, p := 424843, hp := Block35584.hp424843, r := 351327, t := 302, hrt := by decide, hc1 := Block35584.hc1424843, hpExp := Block35584.hpExp424843, ht := by decide },
  { original := ⟨35699, by norm_num⟩, p := 424849, hp := Block35584.hp424849, r := 26840, t := 339443, hrt := by decide, hc1 := Block35584.hc1424849, hpExp := Block35584.hpExp424849, ht := by decide },
  { original := ⟨35700, by norm_num⟩, p := 424849, hp := Block35584.hp424849, r := 135577, t := 236073, hrt := by decide, hc1 := Block35584.hc1424849, hpExp := Block35584.hpExp424849, ht := by decide },
  { original := ⟨35701, by norm_num⟩, p := 424849, hp := Block35584.hp424849, r := 380340, t := 274182, hrt := by decide, hc1 := Block35584.hc1424849, hpExp := Block35584.hpExp424849, ht := by decide },
  { original := ⟨35702, by norm_num⟩, p := 424861, hp := Block35584.hp424861, r := 332275, t := 49855, hrt := by decide, hc1 := Block35584.hc1424861, hpExp := Block35584.hpExp424861, ht := by decide },
  { original := ⟨35703, by norm_num⟩, p := 424867, hp := Block35584.hp424867, r := 141913, t := 413663, hrt := by decide, hc1 := Block35584.hc1424867, hpExp := Block35584.hpExp424867, ht := by decide },
  { original := ⟨35704, by norm_num⟩, p := 424867, hp := Block35584.hp424867, r := 322425, t := 379138, hrt := by decide, hc1 := Block35584.hc1424867, hpExp := Block35584.hpExp424867, ht := by decide },
  { original := ⟨35705, by norm_num⟩, p := 424867, hp := Block35584.hp424867, r := 362288, t := 56933, hrt := by decide, hc1 := Block35584.hc1424867, hpExp := Block35584.hpExp424867, ht := by decide },
  { original := ⟨35706, by norm_num⟩, p := 424889, hp := Block35584.hp424889, r := 274644, t := 222692, hrt := by decide, hc1 := Block35584.hc1424889, hpExp := Block35584.hpExp424889, ht := by decide },
  { original := ⟨35707, by norm_num⟩, p := 424903, hp := Block35584.hp424903, r := 329283, t := 225679, hrt := by decide, hc1 := Block35584.hc1424903, hpExp := Block35584.hpExp424903, ht := by decide },
  { original := ⟨35708, by norm_num⟩, p := 424961, hp := Block35584.hp424961, r := 113619, t := 169136, hrt := by decide, hc1 := Block35584.hc1424961, hpExp := Block35584.hpExp424961, ht := by decide },
  { original := ⟨35709, by norm_num⟩, p := 424961, hp := Block35584.hp424961, r := 230018, t := 213390, hrt := by decide, hc1 := Block35584.hc1424961, hpExp := Block35584.hpExp424961, ht := by decide },
  { original := ⟨35710, by norm_num⟩, p := 424961, hp := Block35584.hp424961, r := 324793, t := 42435, hrt := by decide, hc1 := Block35584.hc1424961, hpExp := Block35584.hpExp424961, ht := by decide },
  { original := ⟨35711, by norm_num⟩, p := 424967, hp := Block35584.hp424967, r := 13667, t := 25415, hrt := by decide, hc1 := Block35584.hc1424967, hpExp := Block35584.hpExp424967, ht := by decide },
  { original := ⟨35712, by norm_num⟩, p := 424997, hp := Block35584.hp424997, r := 107252, t := 211859, hrt := by decide, hc1 := Block35584.hc1424997, hpExp := Block35584.hpExp424997, ht := by decide },
  { original := ⟨35713, by norm_num⟩, p := 425027, hp := Block35584.hp425027, r := 44152, t := 271382, hrt := by decide, hc1 := Block35584.hc1425027, hpExp := Block35584.hpExp425027, ht := by decide },
  { original := ⟨35714, by norm_num⟩, p := 425057, hp := Block35584.hp425057, r := 90374, t := 41364, hrt := by decide, hc1 := Block35584.hc1425057, hpExp := Block35584.hpExp425057, ht := by decide },
  { original := ⟨35715, by norm_num⟩, p := 425071, hp := Block35584.hp425071, r := 12364, t := 38199, hrt := by decide, hc1 := Block35584.hc1425071, hpExp := Block35584.hpExp425071, ht := by decide },
  { original := ⟨35716, by norm_num⟩, p := 425083, hp := Block35584.hp425083, r := 144887, t := 61939, hrt := by decide, hc1 := Block35584.hc1425083, hpExp := Block35584.hpExp425083, ht := by decide },
  { original := ⟨35717, by norm_num⟩, p := 425101, hp := Block35584.hp425101, r := 80288, t := 191879, hrt := by decide, hc1 := Block35584.hc1425101, hpExp := Block35584.hpExp425101, ht := by decide },
  { original := ⟨35718, by norm_num⟩, p := 425107, hp := Block35584.hp425107, r := 269266, t := 362803, hrt := by decide, hc1 := Block35584.hc1425107, hpExp := Block35584.hpExp425107, ht := by decide },
  { original := ⟨35719, by norm_num⟩, p := 425123, hp := Block35584.hp425123, r := 53516, t := 260336, hrt := by decide, hc1 := Block35584.hc1425123, hpExp := Block35584.hpExp425123, ht := by decide },
  { original := ⟨35720, by norm_num⟩, p := 425147, hp := Block35584.hp425147, r := 119960, t := 366760, hrt := by decide, hc1 := Block35584.hc1425147, hpExp := Block35584.hpExp425147, ht := by decide },
  { original := ⟨35721, by norm_num⟩, p := 425147, hp := Block35584.hp425147, r := 244174, t := 204284, hrt := by decide, hc1 := Block35584.hc1425147, hpExp := Block35584.hpExp425147, ht := by decide },
  { original := ⟨35722, by norm_num⟩, p := 425147, hp := Block35584.hp425147, r := 248783, t := 279250, hrt := by decide, hc1 := Block35584.hc1425147, hpExp := Block35584.hpExp425147, ht := by decide },
  { original := ⟨35723, by norm_num⟩, p := 425189, hp := Block35584.hp425189, r := 66653, t := 190388, hrt := by decide, hc1 := Block35584.hc1425189, hpExp := Block35584.hpExp425189, ht := by decide },
  { original := ⟨35724, by norm_num⟩, p := 425197, hp := Block35584.hp425197, r := 20479, t := 262248, hrt := by decide, hc1 := Block35584.hc1425197, hpExp := Block35584.hpExp425197, ht := by decide },
  { original := ⟨35725, by norm_num⟩, p := 425197, hp := Block35584.hp425197, r := 296438, t := 142093, hrt := by decide, hc1 := Block35584.hc1425197, hpExp := Block35584.hpExp425197, ht := by decide },
  { original := ⟨35726, by norm_num⟩, p := 425197, hp := Block35584.hp425197, r := 351662, t := 20856, hrt := by decide, hc1 := Block35584.hc1425197, hpExp := Block35584.hpExp425197, ht := by decide },
  { original := ⟨35727, by norm_num⟩, p := 425207, hp := Block35584.hp425207, r := 180422, t := 41924, hrt := by decide, hc1 := Block35584.hc1425207, hpExp := Block35584.hpExp425207, ht := by decide },
  { original := ⟨35728, by norm_num⟩, p := 425233, hp := Block35584.hp425233, r := 334602, t := 36966, hrt := by decide, hc1 := Block35584.hc1425233, hpExp := Block35584.hpExp425233, ht := by decide },
  { original := ⟨35729, by norm_num⟩, p := 425251, hp := Block35584.hp425251, r := 174444, t := 46417, hrt := by decide, hc1 := Block35584.hc1425251, hpExp := Block35584.hpExp425251, ht := by decide },
  { original := ⟨35730, by norm_num⟩, p := 425273, hp := Block35584.hp425273, r := 169573, t := 4584, hrt := by decide, hc1 := Block35584.hc1425273, hpExp := Block35584.hpExp425273, ht := by decide },
  { original := ⟨35731, by norm_num⟩, p := 425273, hp := Block35584.hp425273, r := 177934, t := 105212, hrt := by decide, hc1 := Block35584.hc1425273, hpExp := Block35584.hpExp425273, ht := by decide },
  { original := ⟨35732, by norm_num⟩, p := 425273, hp := Block35584.hp425273, r := 328221, t := 315477, hrt := by decide, hc1 := Block35584.hc1425273, hpExp := Block35584.hpExp425273, ht := by decide },
  { original := ⟨35733, by norm_num⟩, p := 425279, hp := Block35584.hp425279, r := 137466, t := 135814, hrt := by decide, hc1 := Block35584.hc1425279, hpExp := Block35584.hpExp425279, ht := by decide },
  { original := ⟨35734, by norm_num⟩, p := 425281, hp := Block35584.hp425281, r := 4987, t := 422689, hrt := by decide, hc1 := Block35584.hc1425281, hpExp := Block35584.hpExp425281, ht := by decide },
  { original := ⟨35735, by norm_num⟩, p := 425291, hp := Block35584.hp425291, r := 23132, t := 316655, hrt := by decide, hc1 := Block35584.hc1425291, hpExp := Block35584.hpExp425291, ht := by decide },
  { original := ⟨35736, by norm_num⟩, p := 425291, hp := Block35584.hp425291, r := 178287, t := 236007, hrt := by decide, hc1 := Block35584.hc1425291, hpExp := Block35584.hpExp425291, ht := by decide },
  { original := ⟨35737, by norm_num⟩, p := 425291, hp := Block35584.hp425291, r := 371072, t := 297920, hrt := by decide, hc1 := Block35584.hc1425291, hpExp := Block35584.hpExp425291, ht := by decide },
  { original := ⟨35738, by norm_num⟩, p := 425297, hp := Block35584.hp425297, r := 91960, t := 391400, hrt := by decide, hc1 := Block35584.hc1425297, hpExp := Block35584.hpExp425297, ht := by decide },
  { original := ⟨35739, by norm_num⟩, p := 425309, hp := Block35584.hp425309, r := 295483, t := 405928, hrt := by decide, hc1 := Block35584.hc1425309, hpExp := Block35584.hpExp425309, ht := by decide },
  { original := ⟨35740, by norm_num⟩, p := 425317, hp := Block35584.hp425317, r := 17642, t := 30824, hrt := by decide, hc1 := Block35584.hc1425317, hpExp := Block35584.hpExp425317, ht := by decide },
  { original := ⟨35741, by norm_num⟩, p := 425317, hp := Block35584.hp425317, r := 173626, t := 183447, hrt := by decide, hc1 := Block35584.hc1425317, hpExp := Block35584.hpExp425317, ht := by decide },
  { original := ⟨35742, by norm_num⟩, p := 425317, hp := Block35584.hp425317, r := 366550, t := 211046, hrt := by decide, hc1 := Block35584.hc1425317, hpExp := Block35584.hpExp425317, ht := by decide },
  { original := ⟨35743, by norm_num⟩, p := 425329, hp := Block35584.hp425329, r := 151251, t := 222373, hrt := by decide, hc1 := Block35584.hc1425329, hpExp := Block35584.hpExp425329, ht := by decide },
  { original := ⟨35744, by norm_num⟩, p := 425329, hp := Block35584.hp425329, r := 198502, t := 175106, hrt := by decide, hc1 := Block35584.hc1425329, hpExp := Block35584.hpExp425329, ht := by decide },
  { original := ⟨35745, by norm_num⟩, p := 425329, hp := Block35584.hp425329, r := 369581, t := 27850, hrt := by decide, hc1 := Block35584.hc1425329, hpExp := Block35584.hpExp425329, ht := by decide },
  { original := ⟨35746, by norm_num⟩, p := 425333, hp := Block35584.hp425333, r := 295775, t := 162834, hrt := by decide, hc1 := Block35584.hc1425333, hpExp := Block35584.hpExp425333, ht := by decide },
  { original := ⟨35747, by norm_num⟩, p := 425363, hp := Block35584.hp425363, r := 138549, t := 238153, hrt := by decide, hc1 := Block35584.hc1425363, hpExp := Block35584.hpExp425363, ht := by decide },
  { original := ⟨35748, by norm_num⟩, p := 425377, hp := Block35584.hp425377, r := 213788, t := 259705, hrt := by decide, hc1 := Block35584.hc1425377, hpExp := Block35584.hpExp425377, ht := by decide },
  { original := ⟨35749, by norm_num⟩, p := 425393, hp := Block35584.hp425393, r := 135896, t := 148645, hrt := by decide, hc1 := Block35584.hc1425393, hpExp := Block35584.hpExp425393, ht := by decide },
  { original := ⟨35750, by norm_num⟩, p := 425393, hp := Block35584.hp425393, r := 319845, t := 120631, hrt := by decide, hc1 := Block35584.hc1425393, hpExp := Block35584.hpExp425393, ht := by decide },
  { original := ⟨35751, by norm_num⟩, p := 425393, hp := Block35584.hp425393, r := 349108, t := 156117, hrt := by decide, hc1 := Block35584.hc1425393, hpExp := Block35584.hpExp425393, ht := by decide },
  { original := ⟨35752, by norm_num⟩, p := 425417, hp := Block35584.hp425417, r := 36035, t := 404816, hrt := by decide, hc1 := Block35584.hc1425417, hpExp := Block35584.hpExp425417, ht := by decide },
  { original := ⟨35753, by norm_num⟩, p := 425417, hp := Block35584.hp425417, r := 160193, t := 164320, hrt := by decide, hc1 := Block35584.hc1425417, hpExp := Block35584.hpExp425417, ht := by decide },
  { original := ⟨35754, by norm_num⟩, p := 425417, hp := Block35584.hp425417, r := 391219, t := 281698, hrt := by decide, hc1 := Block35584.hc1425417, hpExp := Block35584.hpExp425417, ht := by decide },
  { original := ⟨35755, by norm_num⟩, p := 425423, hp := Block35584.hp425423, r := 417081, t := 22902, hrt := by decide, hc1 := Block35584.hc1425423, hpExp := Block35584.hpExp425423, ht := by decide },
  { original := ⟨35756, by norm_num⟩, p := 425441, hp := Block35584.hp425441, r := 279663, t := 108542, hrt := by decide, hc1 := Block35584.hc1425441, hpExp := Block35584.hpExp425441, ht := by decide },
  { original := ⟨35757, by norm_num⟩, p := 425443, hp := Block35584.hp425443, r := 400511, t := 398556, hrt := by decide, hc1 := Block35584.hc1425443, hpExp := Block35584.hpExp425443, ht := by decide },
  { original := ⟨35758, by norm_num⟩, p := 425471, hp := Block35584.hp425471, r := 299289, t := 147827, hrt := by decide, hc1 := Block35584.hc1425471, hpExp := Block35584.hpExp425471, ht := by decide },
  { original := ⟨35759, by norm_num⟩, p := 425473, hp := Block35584.hp425473, r := 163892, t := 183895, hrt := by decide, hc1 := Block35584.hc1425473, hpExp := Block35584.hpExp425473, ht := by decide },
  { original := ⟨35760, by norm_num⟩, p := 425473, hp := Block35584.hp425473, r := 306208, t := 140572, hrt := by decide, hc1 := Block35584.hc1425473, hpExp := Block35584.hpExp425473, ht := by decide },
  { original := ⟨35761, by norm_num⟩, p := 425473, hp := Block35584.hp425473, r := 310425, t := 101006, hrt := by decide, hc1 := Block35584.hc1425473, hpExp := Block35584.hpExp425473, ht := by decide },
  { original := ⟨35762, by norm_num⟩, p := 425489, hp := Block35584.hp425489, r := 214135, t := 329670, hrt := by decide, hc1 := Block35584.hc1425489, hpExp := Block35584.hpExp425489, ht := by decide },
  { original := ⟨35763, by norm_num⟩, p := 425501, hp := Block35584.hp425501, r := 351723, t := 314718, hrt := by decide, hc1 := Block35584.hc1425501, hpExp := Block35584.hpExp425501, ht := by decide },
  { original := ⟨35764, by norm_num⟩, p := 425521, hp := Block35584.hp425521, r := 350223, t := 373168, hrt := by decide, hc1 := Block35584.hc1425521, hpExp := Block35584.hpExp425521, ht := by decide },
  { original := ⟨35765, by norm_num⟩, p := 425533, hp := Block35584.hp425533, r := 71597, t := 205556, hrt := by decide, hc1 := Block35584.hc1425533, hpExp := Block35584.hpExp425533, ht := by decide },
  { original := ⟨35766, by norm_num⟩, p := 425533, hp := Block35584.hp425533, r := 105427, t := 377395, hrt := by decide, hc1 := Block35584.hc1425533, hpExp := Block35584.hpExp425533, ht := by decide },
  { original := ⟨35767, by norm_num⟩, p := 425533, hp := Block35584.hp425533, r := 286342, t := 268115, hrt := by decide, hc1 := Block35584.hc1425533, hpExp := Block35584.hpExp425533, ht := by decide },
  { original := ⟨35768, by norm_num⟩, p := 425603, hp := Block35584.hp425603, r := 172782, t := 100011, hrt := by decide, hc1 := Block35584.hc1425603, hpExp := Block35584.hpExp425603, ht := by decide },
  { original := ⟨35769, by norm_num⟩, p := 425641, hp := Block35584.hp425641, r := 398775, t := 342369, hrt := by decide, hc1 := Block35584.hc1425641, hpExp := Block35584.hpExp425641, ht := by decide },
  { original := ⟨35770, by norm_num⟩, p := 425653, hp := Block35584.hp425653, r := 281041, t := 329043, hrt := by decide, hc1 := Block35584.hc1425653, hpExp := Block35584.hpExp425653, ht := by decide },
  { original := ⟨35771, by norm_num⟩, p := 425681, hp := Block35584.hp425681, r := 201266, t := 53111, hrt := by decide, hc1 := Block35584.hc1425681, hpExp := Block35584.hpExp425681, ht := by decide },
  { original := ⟨35772, by norm_num⟩, p := 425713, hp := Block35584.hp425713, r := 46349, t := 380457, hrt := by decide, hc1 := Block35584.hc1425713, hpExp := Block35584.hpExp425713, ht := by decide },
  { original := ⟨35773, by norm_num⟩, p := 425713, hp := Block35584.hp425713, r := 242658, t := 278181, hrt := by decide, hc1 := Block35584.hc1425713, hpExp := Block35584.hpExp425713, ht := by decide },
  { original := ⟨35774, by norm_num⟩, p := 425713, hp := Block35584.hp425713, r := 290177, t := 192788, hrt := by decide, hc1 := Block35584.hc1425713, hpExp := Block35584.hpExp425713, ht := by decide },
  { original := ⟨35775, by norm_num⟩, p := 425779, hp := Block35584.hp425779, r := 234514, t := 200505, hrt := by decide, hc1 := Block35584.hc1425779, hpExp := Block35584.hpExp425779, ht := by decide },
  { original := ⟨35776, by norm_num⟩, p := 425783, hp := Block35584.hp425783, r := 73471, t := 307144, hrt := by decide, hc1 := Block35584.hc1425783, hpExp := Block35584.hpExp425783, ht := by decide },
  { original := ⟨35777, by norm_num⟩, p := 425791, hp := Block35584.hp425791, r := 175060, t := 364672, hrt := by decide, hc1 := Block35584.hc1425791, hpExp := Block35584.hpExp425791, ht := by decide },
  { original := ⟨35778, by norm_num⟩, p := 425801, hp := Block35584.hp425801, r := 84767, t := 63423, hrt := by decide, hc1 := Block35584.hc1425801, hpExp := Block35584.hpExp425801, ht := by decide },
  { original := ⟨35779, by norm_num⟩, p := 425801, hp := Block35584.hp425801, r := 137496, t := 265411, hrt := by decide, hc1 := Block35584.hc1425801, hpExp := Block35584.hpExp425801, ht := by decide },
  { original := ⟨35780, by norm_num⟩, p := 425801, hp := Block35584.hp425801, r := 283653, t := 96967, hrt := by decide, hc1 := Block35584.hc1425801, hpExp := Block35584.hpExp425801, ht := by decide },
  { original := ⟨35781, by norm_num⟩, p := 425813, hp := Block35584.hp425813, r := 282001, t := 178422, hrt := by decide, hc1 := Block35584.hc1425813, hpExp := Block35584.hpExp425813, ht := by decide },
  { original := ⟨35782, by norm_num⟩, p := 425819, hp := Block35584.hp425819, r := 1728, t := 357623, hrt := by decide, hc1 := Block35584.hc1425819, hpExp := Block35584.hpExp425819, ht := by decide },
  { original := ⟨35783, by norm_num⟩, p := 425839, hp := Block35584.hp425839, r := 42338, t := 74809, hrt := by decide, hc1 := Block35584.hc1425839, hpExp := Block35584.hpExp425839, ht := by decide },
  { original := ⟨35784, by norm_num⟩, p := 425851, hp := Block35584.hp425851, r := 414901, t := 150286, hrt := by decide, hc1 := Block35584.hc1425851, hpExp := Block35584.hpExp425851, ht := by decide },
  { original := ⟨35785, by norm_num⟩, p := 425879, hp := Block35584.hp425879, r := 49103, t := 372593, hrt := by decide, hc1 := Block35584.hc1425879, hpExp := Block35584.hpExp425879, ht := by decide },
  { original := ⟨35786, by norm_num⟩, p := 425879, hp := Block35584.hp425879, r := 179524, t := 203502, hrt := by decide, hc1 := Block35584.hc1425879, hpExp := Block35584.hpExp425879, ht := by decide },
  { original := ⟨35787, by norm_num⟩, p := 425879, hp := Block35584.hp425879, r := 378495, t := 275663, hrt := by decide, hc1 := Block35584.hc1425879, hpExp := Block35584.hpExp425879, ht := by decide },
  { original := ⟨35788, by norm_num⟩, p := 425899, hp := Block35584.hp425899, r := 204503, t := 27399, hrt := by decide, hc1 := Block35584.hc1425899, hpExp := Block35584.hpExp425899, ht := by decide },
  { original := ⟨35789, by norm_num⟩, p := 425903, hp := Block35584.hp425903, r := 67973, t := 14349, hrt := by decide, hc1 := Block35584.hc1425903, hpExp := Block35584.hpExp425903, ht := by decide },
  { original := ⟨35790, by norm_num⟩, p := 425903, hp := Block35584.hp425903, r := 93290, t := 226064, hrt := by decide, hc1 := Block35584.hc1425903, hpExp := Block35584.hpExp425903, ht := by decide },
  { original := ⟨35791, by norm_num⟩, p := 425903, hp := Block35584.hp425903, r := 316263, t := 185490, hrt := by decide, hc1 := Block35584.hc1425903, hpExp := Block35584.hpExp425903, ht := by decide },
  { original := ⟨35792, by norm_num⟩, p := 425911, hp := Block35584.hp425911, r := 49725, t := 283159, hrt := by decide, hc1 := Block35584.hc1425911, hpExp := Block35584.hpExp425911, ht := by decide },
  { original := ⟨35793, by norm_num⟩, p := 425939, hp := Block35584.hp425939, r := 300996, t := 275748, hrt := by decide, hc1 := Block35584.hc1425939, hpExp := Block35584.hpExp425939, ht := by decide },
  { original := ⟨35794, by norm_num⟩, p := 425959, hp := Block35584.hp425959, r := 86455, t := 146187, hrt := by decide, hc1 := Block35584.hc1425959, hpExp := Block35584.hpExp425959, ht := by decide },
  { original := ⟨35795, by norm_num⟩, p := 425977, hp := Block35584.hp425977, r := 43155, t := 39916, hrt := by decide, hc1 := Block35584.hc1425977, hpExp := Block35584.hpExp425977, ht := by decide },
  { original := ⟨35796, by norm_num⟩, p := 425977, hp := Block35584.hp425977, r := 91152, t := 308804, hrt := by decide, hc1 := Block35584.hc1425977, hpExp := Block35584.hpExp425977, ht := by decide },
  { original := ⟨35797, by norm_num⟩, p := 425977, hp := Block35584.hp425977, r := 276514, t := 77257, hrt := by decide, hc1 := Block35584.hc1425977, hpExp := Block35584.hpExp425977, ht := by decide },
  { original := ⟨35798, by norm_num⟩, p := 425989, hp := Block35584.hp425989, r := 42908, t := 319314, hrt := by decide, hc1 := Block35584.hc1425989, hpExp := Block35584.hpExp425989, ht := by decide },
  { original := ⟨35799, by norm_num⟩, p := 426011, hp := Block35584.hp426011, r := 181295, t := 421034, hrt := by decide, hc1 := Block35584.hc1426011, hpExp := Block35584.hpExp426011, ht := by decide },
  { original := ⟨35800, by norm_num⟩, p := 426061, hp := Block35584.hp426061, r := 116395, t := 307467, hrt := by decide, hc1 := Block35584.hc1426061, hpExp := Block35584.hpExp426061, ht := by decide },
  { original := ⟨35801, by norm_num⟩, p := 426077, hp := Block35584.hp426077, r := 261625, t := 89078, hrt := by decide, hc1 := Block35584.hc1426077, hpExp := Block35584.hpExp426077, ht := by decide },
  { original := ⟨35802, by norm_num⟩, p := 426077, hp := Block35584.hp426077, r := 358397, t := 257144, hrt := by decide, hc1 := Block35584.hc1426077, hpExp := Block35584.hpExp426077, ht := by decide },
  { original := ⟨35803, by norm_num⟩, p := 426077, hp := Block35584.hp426077, r := 414910, t := 79855, hrt := by decide, hc1 := Block35584.hc1426077, hpExp := Block35584.hpExp426077, ht := by decide },
  { original := ⟨35804, by norm_num⟩, p := 426091, hp := Block35584.hp426091, r := 401055, t := 277530, hrt := by decide, hc1 := Block35584.hc1426091, hpExp := Block35584.hpExp426091, ht := by decide },
  { original := ⟨35805, by norm_num⟩, p := 426103, hp := Block35584.hp426103, r := 371489, t := 163676, hrt := by decide, hc1 := Block35584.hc1426103, hpExp := Block35584.hpExp426103, ht := by decide },
  { original := ⟨35806, by norm_num⟩, p := 426131, hp := Block35584.hp426131, r := 170016, t := 129798, hrt := by decide, hc1 := Block35584.hc1426131, hpExp := Block35584.hpExp426131, ht := by decide },
  { original := ⟨35807, by norm_num⟩, p := 426131, hp := Block35584.hp426131, r := 273482, t := 373629, hrt := by decide, hc1 := Block35584.hc1426131, hpExp := Block35584.hpExp426131, ht := by decide },
  { original := ⟨35808, by norm_num⟩, p := 426131, hp := Block35584.hp426131, r := 425973, t := 348835, hrt := by decide, hc1 := Block35584.hc1426131, hpExp := Block35584.hpExp426131, ht := by decide },
  { original := ⟨35809, by norm_num⟩, p := 426161, hp := Block35584.hp426161, r := 244091, t := 358847, hrt := by decide, hc1 := Block35584.hc1426161, hpExp := Block35584.hpExp426161, ht := by decide },
  { original := ⟨35810, by norm_num⟩, p := 426163, hp := Block35584.hp426163, r := 15489, t := 316236, hrt := by decide, hc1 := Block35584.hc1426163, hpExp := Block35584.hpExp426163, ht := by decide },
  { original := ⟨35811, by norm_num⟩, p := 426193, hp := Block35584.hp426193, r := 174486, t := 147277, hrt := by decide, hc1 := Block35584.hc1426193, hpExp := Block35584.hpExp426193, ht := by decide },
  { original := ⟨35812, by norm_num⟩, p := 426193, hp := Block35584.hp426193, r := 268787, t := 366361, hrt := by decide, hc1 := Block35584.hc1426193, hpExp := Block35584.hpExp426193, ht := by decide },
  { original := ⟨35813, by norm_num⟩, p := 426193, hp := Block35584.hp426193, r := 348420, t := 338748, hrt := by decide, hc1 := Block35584.hc1426193, hpExp := Block35584.hpExp426193, ht := by decide },
  { original := ⟨35814, by norm_num⟩, p := 426197, hp := Block35584.hp426197, r := 316777, t := 253788, hrt := by decide, hc1 := Block35584.hc1426197, hpExp := Block35584.hpExp426197, ht := by decide },
  { original := ⟨35815, by norm_num⟩, p := 426211, hp := Block35584.hp426211, r := 17441, t := 78516, hrt := by decide, hc1 := Block35584.hc1426211, hpExp := Block35584.hpExp426211, ht := by decide },
  { original := ⟨35816, by norm_num⟩, p := 426211, hp := Block35584.hp426211, r := 110041, t := 150327, hrt := by decide, hc1 := Block35584.hc1426211, hpExp := Block35584.hpExp426211, ht := by decide },
  { original := ⟨35817, by norm_num⟩, p := 426211, hp := Block35584.hp426211, r := 378924, t := 197368, hrt := by decide, hc1 := Block35584.hc1426211, hpExp := Block35584.hpExp426211, ht := by decide },
  { original := ⟨35818, by norm_num⟩, p := 426229, hp := Block35584.hp426229, r := 240965, t := 15158, hrt := by decide, hc1 := Block35584.hc1426229, hpExp := Block35584.hpExp426229, ht := by decide },
  { original := ⟨35819, by norm_num⟩, p := 426233, hp := Block35584.hp426233, r := 418340, t := 219679, hrt := by decide, hc1 := Block35584.hc1426233, hpExp := Block35584.hpExp426233, ht := by decide },
  { original := ⟨35820, by norm_num⟩, p := 426287, hp := Block35584.hp426287, r := 211908, t := 209479, hrt := by decide, hc1 := Block35584.hc1426287, hpExp := Block35584.hpExp426287, ht := by decide },
  { original := ⟨35821, by norm_num⟩, p := 426301, hp := Block35584.hp426301, r := 237504, t := 241902, hrt := by decide, hc1 := Block35584.hc1426301, hpExp := Block35584.hpExp426301, ht := by decide },
  { original := ⟨35822, by norm_num⟩, p := 426319, hp := Block35584.hp426319, r := 245613, t := 244863, hrt := by decide, hc1 := Block35584.hc1426319, hpExp := Block35584.hpExp426319, ht := by decide },
  { original := ⟨35823, by norm_num⟩, p := 426331, hp := Block35584.hp426331, r := 315559, t := 123782, hrt := by decide, hc1 := Block35584.hc1426331, hpExp := Block35584.hpExp426331, ht := by decide },
  { original := ⟨35824, by norm_num⟩, p := 426353, hp := Block35584.hp426353, r := 300740, t := 109380, hrt := by decide, hc1 := Block35584.hc1426353, hpExp := Block35584.hpExp426353, ht := by decide },
  { original := ⟨35825, by norm_num⟩, p := 426383, hp := Block35584.hp426383, r := 66439, t := 67823, hrt := by decide, hc1 := Block35584.hc1426383, hpExp := Block35584.hpExp426383, ht := by decide },
  { original := ⟨35826, by norm_num⟩, p := 426389, hp := Block35584.hp426389, r := 42078, t := 282442, hrt := by decide, hc1 := Block35584.hc1426389, hpExp := Block35584.hpExp426389, ht := by decide },
  { original := ⟨35827, by norm_num⟩, p := 426401, hp := Block35584.hp426401, r := 379408, t := 3124, hrt := by decide, hc1 := Block35584.hc1426401, hpExp := Block35584.hpExp426401, ht := by decide },
  { original := ⟨35828, by norm_num⟩, p := 426407, hp := Block35584.hp426407, r := 304797, t := 218950, hrt := by decide, hc1 := Block35584.hc1426407, hpExp := Block35584.hpExp426407, ht := by decide },
  { original := ⟨35829, by norm_num⟩, p := 426421, hp := Block35584.hp426421, r := 374550, t := 262275, hrt := by decide, hc1 := Block35584.hc1426421, hpExp := Block35584.hpExp426421, ht := by decide },
  { original := ⟨35830, by norm_num⟩, p := 426427, hp := Block35584.hp426427, r := 377781, t := 379337, hrt := by decide, hc1 := Block35584.hc1426427, hpExp := Block35584.hpExp426427, ht := by decide },
  { original := ⟨35831, by norm_num⟩, p := 426469, hp := Block35584.hp426469, r := 17843, t := 80960, hrt := by decide, hc1 := Block35584.hc1426469, hpExp := Block35584.hpExp426469, ht := by decide },
  { original := ⟨35832, by norm_num⟩, p := 426469, hp := Block35584.hp426469, r := 28949, t := 283661, hrt := by decide, hc1 := Block35584.hc1426469, hpExp := Block35584.hpExp426469, ht := by decide },
  { original := ⟨35833, by norm_num⟩, p := 426469, hp := Block35584.hp426469, r := 305005, t := 61848, hrt := by decide, hc1 := Block35584.hc1426469, hpExp := Block35584.hpExp426469, ht := by decide },
  { original := ⟨35834, by norm_num⟩, p := 426527, hp := Block35584.hp426527, r := 406253, t := 98525, hrt := by decide, hc1 := Block35584.hc1426527, hpExp := Block35584.hpExp426527, ht := by decide },
  { original := ⟨35835, by norm_num⟩, p := 426551, hp := Block35584.hp426551, r := 11349, t := 14882, hrt := by decide, hc1 := Block35584.hc1426551, hpExp := Block35584.hpExp426551, ht := by decide },
  { original := ⟨35836, by norm_num⟩, p := 426553, hp := Block35584.hp426553, r := 157327, t := 100230, hrt := by decide, hc1 := Block35584.hc1426553, hpExp := Block35584.hpExp426553, ht := by decide },
  { original := ⟨35837, by norm_num⟩, p := 426553, hp := Block35584.hp426553, r := 176189, t := 156866, hrt := by decide, hc1 := Block35584.hc1426553, hpExp := Block35584.hpExp426553, ht := by decide },
  { original := ⟨35838, by norm_num⟩, p := 426553, hp := Block35584.hp426553, r := 331268, t := 169457, hrt := by decide, hc1 := Block35584.hc1426553, hpExp := Block35584.hpExp426553, ht := by decide },
  { original := ⟨35839, by norm_num⟩, p := 426563, hp := Block35584.hp426563, r := 245197, t := 347735, hrt := by decide, hc1 := Block35584.hc1426563, hpExp := Block35584.hpExp426563, ht := by decide },
  { original := ⟨35840, by norm_num⟩, p := 426583, hp := Block35584.hp426583, r := 33822, t := 136234, hrt := by decide, hc1 := Block35584.hc1426583, hpExp := Block35584.hpExp426583, ht := by decide },
  { original := ⟨35841, by norm_num⟩, p := 426583, hp := Block35584.hp426583, r := 264613, t := 213807, hrt := by decide, hc1 := Block35584.hc1426583, hpExp := Block35584.hpExp426583, ht := by decide },
  { original := ⟨35842, by norm_num⟩, p := 426583, hp := Block35584.hp426583, r := 354961, t := 76542, hrt := by decide, hc1 := Block35584.hc1426583, hpExp := Block35584.hpExp426583, ht := by decide },
  { original := ⟨35843, by norm_num⟩, p := 426611, hp := Block35584.hp426611, r := 104614, t := 84704, hrt := by decide, hc1 := Block35584.hc1426611, hpExp := Block35584.hpExp426611, ht := by decide },
  { original := ⟨35844, by norm_num⟩, p := 426611, hp := Block35584.hp426611, r := 138214, t := 230656, hrt := by decide, hc1 := Block35584.hc1426611, hpExp := Block35584.hpExp426611, ht := by decide },
  { original := ⟨35845, by norm_num⟩, p := 426611, hp := Block35584.hp426611, r := 194813, t := 111251, hrt := by decide, hc1 := Block35584.hc1426611, hpExp := Block35584.hpExp426611, ht := by decide },
  { original := ⟨35846, by norm_num⟩, p := 426691, hp := Block35584.hp426691, r := 155052, t := 244253, hrt := by decide, hc1 := Block35584.hc1426691, hpExp := Block35584.hpExp426691, ht := by decide },
  { original := ⟨35847, by norm_num⟩, p := 426697, hp := Block35584.hp426697, r := 126018, t := 249218, hrt := by decide, hc1 := Block35584.hc1426697, hpExp := Block35584.hpExp426697, ht := by decide },
  { original := ⟨35848, by norm_num⟩, p := 426707, hp := Block35584.hp426707, r := 385570, t := 245789, hrt := by decide, hc1 := Block35584.hc1426707, hpExp := Block35584.hpExp426707, ht := by decide },
  { original := ⟨35849, by norm_num⟩, p := 426709, hp := Block35584.hp426709, r := 53456, t := 45402, hrt := by decide, hc1 := Block35584.hc1426709, hpExp := Block35584.hpExp426709, ht := by decide },
  { original := ⟨35850, by norm_num⟩, p := 426731, hp := Block35584.hp426731, r := 216041, t := 134072, hrt := by decide, hc1 := Block35584.hc1426731, hpExp := Block35584.hpExp426731, ht := by decide },
  { original := ⟨35851, by norm_num⟩, p := 426737, hp := Block35584.hp426737, r := 206624, t := 311937, hrt := by decide, hc1 := Block35584.hc1426737, hpExp := Block35584.hpExp426737, ht := by decide },
  { original := ⟨35852, by norm_num⟩, p := 426737, hp := Block35584.hp426737, r := 225097, t := 206752, hrt := by decide, hc1 := Block35584.hc1426737, hpExp := Block35584.hpExp426737, ht := by decide },
  { original := ⟨35853, by norm_num⟩, p := 426737, hp := Block35584.hp426737, r := 311388, t := 334785, hrt := by decide, hc1 := Block35584.hc1426737, hpExp := Block35584.hpExp426737, ht := by decide },
  { original := ⟨35854, by norm_num⟩, p := 426743, hp := Block35584.hp426743, r := 85674, t := 375691, hrt := by decide, hc1 := Block35584.hc1426743, hpExp := Block35584.hpExp426743, ht := by decide },
  { original := ⟨35855, by norm_num⟩, p := 426761, hp := Block35584.hp426761, r := 369594, t := 22555, hrt := by decide, hc1 := Block35584.hc1426761, hpExp := Block35584.hpExp426761, ht := by decide },
  { original := ⟨35856, by norm_num⟩, p := 426773, hp := Block35584.hp426773, r := 319205, t := 294912, hrt := by decide, hc1 := Block35584.hc1426773, hpExp := Block35584.hpExp426773, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime35584 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert35584 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert35584_original : CertSeq 35584 cert35584 := by intro i; fin_cases i <;> rfl

theorem cert35584_rawRoot (i : Fin 256) : rawEval (cert35584 i).p (cert35584 i).r = 0 := by
  exact cert_rawRoot (cert35584 i)

@[simp] theorem prime35584_absNorm (i : Fin 256) :
    (prime35584 i).asIdeal.absNorm = (cert35584 i).p := by
  simp [prime35584]

@[simp] theorem prime35584_inertiaDeg (i : Fin 256) :
    (prime35584 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime35584]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert35584_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert35584_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime35584_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime35584_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
