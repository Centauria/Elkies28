import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block54784
theorem hp679171 : Nat.Prime 679171 := by norm_num
theorem hc1679171 : (K28Cubic.c1 : ZMod 679171) ≠ 0 := by decide
theorem hpExp679171 : ¬ 679171 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 679171 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp679183 : Nat.Prime 679183 := by norm_num
theorem hc1679183 : (K28Cubic.c1 : ZMod 679183) ≠ 0 := by decide
theorem hpExp679183 : ¬ 679183 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 679183 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp679207 : Nat.Prime 679207 := by norm_num
theorem hc1679207 : (K28Cubic.c1 : ZMod 679207) ≠ 0 := by decide
theorem hpExp679207 : ¬ 679207 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 679207 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp679249 : Nat.Prime 679249 := by norm_num
theorem hc1679249 : (K28Cubic.c1 : ZMod 679249) ≠ 0 := by decide
theorem hpExp679249 : ¬ 679249 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 679249 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp679277 : Nat.Prime 679277 := by norm_num
theorem hc1679277 : (K28Cubic.c1 : ZMod 679277) ≠ 0 := by decide
theorem hpExp679277 : ¬ 679277 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 679277 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp679297 : Nat.Prime 679297 := by norm_num
theorem hc1679297 : (K28Cubic.c1 : ZMod 679297) ≠ 0 := by decide
theorem hpExp679297 : ¬ 679297 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 679297 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp679319 : Nat.Prime 679319 := by norm_num
theorem hc1679319 : (K28Cubic.c1 : ZMod 679319) ≠ 0 := by decide
theorem hpExp679319 : ¬ 679319 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 679319 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp679333 : Nat.Prime 679333 := by norm_num
theorem hc1679333 : (K28Cubic.c1 : ZMod 679333) ≠ 0 := by decide
theorem hpExp679333 : ¬ 679333 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 679333 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp679361 : Nat.Prime 679361 := by norm_num
theorem hc1679361 : (K28Cubic.c1 : ZMod 679361) ≠ 0 := by decide
theorem hpExp679361 : ¬ 679361 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 679361 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp679363 : Nat.Prime 679363 := by norm_num
theorem hc1679363 : (K28Cubic.c1 : ZMod 679363) ≠ 0 := by decide
theorem hpExp679363 : ¬ 679363 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 679363 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp679373 : Nat.Prime 679373 := by norm_num
theorem hc1679373 : (K28Cubic.c1 : ZMod 679373) ≠ 0 := by decide
theorem hpExp679373 : ¬ 679373 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 679373 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp679381 : Nat.Prime 679381 := by norm_num
theorem hc1679381 : (K28Cubic.c1 : ZMod 679381) ≠ 0 := by decide
theorem hpExp679381 : ¬ 679381 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 679381 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp679403 : Nat.Prime 679403 := by norm_num
theorem hc1679403 : (K28Cubic.c1 : ZMod 679403) ≠ 0 := by decide
theorem hpExp679403 : ¬ 679403 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 679403 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp679409 : Nat.Prime 679409 := by norm_num
theorem hc1679409 : (K28Cubic.c1 : ZMod 679409) ≠ 0 := by decide
theorem hpExp679409 : ¬ 679409 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 679409 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp679417 : Nat.Prime 679417 := by norm_num
theorem hc1679417 : (K28Cubic.c1 : ZMod 679417) ≠ 0 := by decide
theorem hpExp679417 : ¬ 679417 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 679417 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp679433 : Nat.Prime 679433 := by norm_num
theorem hc1679433 : (K28Cubic.c1 : ZMod 679433) ≠ 0 := by decide
theorem hpExp679433 : ¬ 679433 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 679433 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp679451 : Nat.Prime 679451 := by norm_num
theorem hc1679451 : (K28Cubic.c1 : ZMod 679451) ≠ 0 := by decide
theorem hpExp679451 : ¬ 679451 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 679451 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp679463 : Nat.Prime 679463 := by norm_num
theorem hc1679463 : (K28Cubic.c1 : ZMod 679463) ≠ 0 := by decide
theorem hpExp679463 : ¬ 679463 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 679463 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp679487 : Nat.Prime 679487 := by norm_num
theorem hc1679487 : (K28Cubic.c1 : ZMod 679487) ≠ 0 := by decide
theorem hpExp679487 : ¬ 679487 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 679487 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp679501 : Nat.Prime 679501 := by norm_num
theorem hc1679501 : (K28Cubic.c1 : ZMod 679501) ≠ 0 := by decide
theorem hpExp679501 : ¬ 679501 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 679501 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp679517 : Nat.Prime 679517 := by norm_num
theorem hc1679517 : (K28Cubic.c1 : ZMod 679517) ≠ 0 := by decide
theorem hpExp679517 : ¬ 679517 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 679517 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp679531 : Nat.Prime 679531 := by norm_num
theorem hc1679531 : (K28Cubic.c1 : ZMod 679531) ≠ 0 := by decide
theorem hpExp679531 : ¬ 679531 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 679531 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp679537 : Nat.Prime 679537 := by norm_num
theorem hc1679537 : (K28Cubic.c1 : ZMod 679537) ≠ 0 := by decide
theorem hpExp679537 : ¬ 679537 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 679537 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp679603 : Nat.Prime 679603 := by norm_num
theorem hc1679603 : (K28Cubic.c1 : ZMod 679603) ≠ 0 := by decide
theorem hpExp679603 : ¬ 679603 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 679603 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp679607 : Nat.Prime 679607 := by norm_num
theorem hc1679607 : (K28Cubic.c1 : ZMod 679607) ≠ 0 := by decide
theorem hpExp679607 : ¬ 679607 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 679607 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp679681 : Nat.Prime 679681 := by norm_num
theorem hc1679681 : (K28Cubic.c1 : ZMod 679681) ≠ 0 := by decide
theorem hpExp679681 : ¬ 679681 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 679681 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp679699 : Nat.Prime 679699 := by norm_num
theorem hc1679699 : (K28Cubic.c1 : ZMod 679699) ≠ 0 := by decide
theorem hpExp679699 : ¬ 679699 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 679699 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp679733 : Nat.Prime 679733 := by norm_num
theorem hc1679733 : (K28Cubic.c1 : ZMod 679733) ≠ 0 := by decide
theorem hpExp679733 : ¬ 679733 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 679733 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp679741 : Nat.Prime 679741 := by norm_num
theorem hc1679741 : (K28Cubic.c1 : ZMod 679741) ≠ 0 := by decide
theorem hpExp679741 : ¬ 679741 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 679741 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp679747 : Nat.Prime 679747 := by norm_num
theorem hc1679747 : (K28Cubic.c1 : ZMod 679747) ≠ 0 := by decide
theorem hpExp679747 : ¬ 679747 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 679747 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp679751 : Nat.Prime 679751 := by norm_num
theorem hc1679751 : (K28Cubic.c1 : ZMod 679751) ≠ 0 := by decide
theorem hpExp679751 : ¬ 679751 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 679751 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp679753 : Nat.Prime 679753 := by norm_num
theorem hc1679753 : (K28Cubic.c1 : ZMod 679753) ≠ 0 := by decide
theorem hpExp679753 : ¬ 679753 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 679753 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp679793 : Nat.Prime 679793 := by norm_num
theorem hc1679793 : (K28Cubic.c1 : ZMod 679793) ≠ 0 := by decide
theorem hpExp679793 : ¬ 679793 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 679793 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp679807 : Nat.Prime 679807 := by norm_num
theorem hc1679807 : (K28Cubic.c1 : ZMod 679807) ≠ 0 := by decide
theorem hpExp679807 : ¬ 679807 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 679807 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp679823 : Nat.Prime 679823 := by norm_num
theorem hc1679823 : (K28Cubic.c1 : ZMod 679823) ≠ 0 := by decide
theorem hpExp679823 : ¬ 679823 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 679823 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp679837 : Nat.Prime 679837 := by norm_num
theorem hc1679837 : (K28Cubic.c1 : ZMod 679837) ≠ 0 := by decide
theorem hpExp679837 : ¬ 679837 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 679837 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp679843 : Nat.Prime 679843 := by norm_num
theorem hc1679843 : (K28Cubic.c1 : ZMod 679843) ≠ 0 := by decide
theorem hpExp679843 : ¬ 679843 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 679843 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp679859 : Nat.Prime 679859 := by norm_num
theorem hc1679859 : (K28Cubic.c1 : ZMod 679859) ≠ 0 := by decide
theorem hpExp679859 : ¬ 679859 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 679859 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp679879 : Nat.Prime 679879 := by norm_num
theorem hc1679879 : (K28Cubic.c1 : ZMod 679879) ≠ 0 := by decide
theorem hpExp679879 : ¬ 679879 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 679879 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp679883 : Nat.Prime 679883 := by norm_num
theorem hc1679883 : (K28Cubic.c1 : ZMod 679883) ≠ 0 := by decide
theorem hpExp679883 : ¬ 679883 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 679883 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp679891 : Nat.Prime 679891 := by norm_num
theorem hc1679891 : (K28Cubic.c1 : ZMod 679891) ≠ 0 := by decide
theorem hpExp679891 : ¬ 679891 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 679891 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp679897 : Nat.Prime 679897 := by norm_num
theorem hc1679897 : (K28Cubic.c1 : ZMod 679897) ≠ 0 := by decide
theorem hpExp679897 : ¬ 679897 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 679897 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp679909 : Nat.Prime 679909 := by norm_num
theorem hc1679909 : (K28Cubic.c1 : ZMod 679909) ≠ 0 := by decide
theorem hpExp679909 : ¬ 679909 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 679909 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp679919 : Nat.Prime 679919 := by norm_num
theorem hc1679919 : (K28Cubic.c1 : ZMod 679919) ≠ 0 := by decide
theorem hpExp679919 : ¬ 679919 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 679919 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp679957 : Nat.Prime 679957 := by norm_num
theorem hc1679957 : (K28Cubic.c1 : ZMod 679957) ≠ 0 := by decide
theorem hpExp679957 : ¬ 679957 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 679957 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp679969 : Nat.Prime 679969 := by norm_num
theorem hc1679969 : (K28Cubic.c1 : ZMod 679969) ≠ 0 := by decide
theorem hpExp679969 : ¬ 679969 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 679969 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp679981 : Nat.Prime 679981 := by norm_num
theorem hc1679981 : (K28Cubic.c1 : ZMod 679981) ≠ 0 := by decide
theorem hpExp679981 : ¬ 679981 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 679981 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp679993 : Nat.Prime 679993 := by norm_num
theorem hc1679993 : (K28Cubic.c1 : ZMod 679993) ≠ 0 := by decide
theorem hpExp679993 : ¬ 679993 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 679993 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp679999 : Nat.Prime 679999 := by norm_num
theorem hc1679999 : (K28Cubic.c1 : ZMod 679999) ≠ 0 := by decide
theorem hpExp679999 : ¬ 679999 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 679999 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp680027 : Nat.Prime 680027 := by norm_num
theorem hc1680027 : (K28Cubic.c1 : ZMod 680027) ≠ 0 := by decide
theorem hpExp680027 : ¬ 680027 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 680027 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp680039 : Nat.Prime 680039 := by norm_num
theorem hc1680039 : (K28Cubic.c1 : ZMod 680039) ≠ 0 := by decide
theorem hpExp680039 : ¬ 680039 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 680039 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp680059 : Nat.Prime 680059 := by norm_num
theorem hc1680059 : (K28Cubic.c1 : ZMod 680059) ≠ 0 := by decide
theorem hpExp680059 : ¬ 680059 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 680059 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp680077 : Nat.Prime 680077 := by norm_num
theorem hc1680077 : (K28Cubic.c1 : ZMod 680077) ≠ 0 := by decide
theorem hpExp680077 : ¬ 680077 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 680077 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp680081 : Nat.Prime 680081 := by norm_num
theorem hc1680081 : (K28Cubic.c1 : ZMod 680081) ≠ 0 := by decide
theorem hpExp680081 : ¬ 680081 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 680081 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp680083 : Nat.Prime 680083 := by norm_num
theorem hc1680083 : (K28Cubic.c1 : ZMod 680083) ≠ 0 := by decide
theorem hpExp680083 : ¬ 680083 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 680083 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp680123 : Nat.Prime 680123 := by norm_num
theorem hc1680123 : (K28Cubic.c1 : ZMod 680123) ≠ 0 := by decide
theorem hpExp680123 : ¬ 680123 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 680123 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp680129 : Nat.Prime 680129 := by norm_num
theorem hc1680129 : (K28Cubic.c1 : ZMod 680129) ≠ 0 := by decide
theorem hpExp680129 : ¬ 680129 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 680129 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp680159 : Nat.Prime 680159 := by norm_num
theorem hc1680159 : (K28Cubic.c1 : ZMod 680159) ≠ 0 := by decide
theorem hpExp680159 : ¬ 680159 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 680159 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp680161 : Nat.Prime 680161 := by norm_num
theorem hc1680161 : (K28Cubic.c1 : ZMod 680161) ≠ 0 := by decide
theorem hpExp680161 : ¬ 680161 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 680161 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp680177 : Nat.Prime 680177 := by norm_num
theorem hc1680177 : (K28Cubic.c1 : ZMod 680177) ≠ 0 := by decide
theorem hpExp680177 : ¬ 680177 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 680177 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp680189 : Nat.Prime 680189 := by norm_num
theorem hc1680189 : (K28Cubic.c1 : ZMod 680189) ≠ 0 := by decide
theorem hpExp680189 : ¬ 680189 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 680189 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp680209 : Nat.Prime 680209 := by norm_num
theorem hc1680209 : (K28Cubic.c1 : ZMod 680209) ≠ 0 := by decide
theorem hpExp680209 : ¬ 680209 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 680209 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp680213 : Nat.Prime 680213 := by norm_num
theorem hc1680213 : (K28Cubic.c1 : ZMod 680213) ≠ 0 := by decide
theorem hpExp680213 : ¬ 680213 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 680213 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp680237 : Nat.Prime 680237 := by norm_num
theorem hc1680237 : (K28Cubic.c1 : ZMod 680237) ≠ 0 := by decide
theorem hpExp680237 : ¬ 680237 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 680237 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp680249 : Nat.Prime 680249 := by norm_num
theorem hc1680249 : (K28Cubic.c1 : ZMod 680249) ≠ 0 := by decide
theorem hpExp680249 : ¬ 680249 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 680249 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp680263 : Nat.Prime 680263 := by norm_num
theorem hc1680263 : (K28Cubic.c1 : ZMod 680263) ≠ 0 := by decide
theorem hpExp680263 : ¬ 680263 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 680263 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp680293 : Nat.Prime 680293 := by norm_num
theorem hc1680293 : (K28Cubic.c1 : ZMod 680293) ≠ 0 := by decide
theorem hpExp680293 : ¬ 680293 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 680293 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp680297 : Nat.Prime 680297 := by norm_num
theorem hc1680297 : (K28Cubic.c1 : ZMod 680297) ≠ 0 := by decide
theorem hpExp680297 : ¬ 680297 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 680297 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp680299 : Nat.Prime 680299 := by norm_num
theorem hc1680299 : (K28Cubic.c1 : ZMod 680299) ≠ 0 := by decide
theorem hpExp680299 : ¬ 680299 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 680299 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp680321 : Nat.Prime 680321 := by norm_num
theorem hc1680321 : (K28Cubic.c1 : ZMod 680321) ≠ 0 := by decide
theorem hpExp680321 : ¬ 680321 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 680321 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp680341 : Nat.Prime 680341 := by norm_num
theorem hc1680341 : (K28Cubic.c1 : ZMod 680341) ≠ 0 := by decide
theorem hpExp680341 : ¬ 680341 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 680341 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp680377 : Nat.Prime 680377 := by norm_num
theorem hc1680377 : (K28Cubic.c1 : ZMod 680377) ≠ 0 := by decide
theorem hpExp680377 : ¬ 680377 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 680377 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp680387 : Nat.Prime 680387 := by norm_num
theorem hc1680387 : (K28Cubic.c1 : ZMod 680387) ≠ 0 := by decide
theorem hpExp680387 : ¬ 680387 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 680387 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp680411 : Nat.Prime 680411 := by norm_num
theorem hc1680411 : (K28Cubic.c1 : ZMod 680411) ≠ 0 := by decide
theorem hpExp680411 : ¬ 680411 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 680411 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp680417 : Nat.Prime 680417 := by norm_num
theorem hc1680417 : (K28Cubic.c1 : ZMod 680417) ≠ 0 := by decide
theorem hpExp680417 : ¬ 680417 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 680417 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp680431 : Nat.Prime 680431 := by norm_num
theorem hc1680431 : (K28Cubic.c1 : ZMod 680431) ≠ 0 := by decide
theorem hpExp680431 : ¬ 680431 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 680431 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp680441 : Nat.Prime 680441 := by norm_num
theorem hc1680441 : (K28Cubic.c1 : ZMod 680441) ≠ 0 := by decide
theorem hpExp680441 : ¬ 680441 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 680441 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp680443 : Nat.Prime 680443 := by norm_num
theorem hc1680443 : (K28Cubic.c1 : ZMod 680443) ≠ 0 := by decide
theorem hpExp680443 : ¬ 680443 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 680443 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp680453 : Nat.Prime 680453 := by norm_num
theorem hc1680453 : (K28Cubic.c1 : ZMod 680453) ≠ 0 := by decide
theorem hpExp680453 : ¬ 680453 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 680453 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp680503 : Nat.Prime 680503 := by norm_num
theorem hc1680503 : (K28Cubic.c1 : ZMod 680503) ≠ 0 := by decide
theorem hpExp680503 : ¬ 680503 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 680503 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp680507 : Nat.Prime 680507 := by norm_num
theorem hc1680507 : (K28Cubic.c1 : ZMod 680507) ≠ 0 := by decide
theorem hpExp680507 : ¬ 680507 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 680507 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp680509 : Nat.Prime 680509 := by norm_num
theorem hc1680509 : (K28Cubic.c1 : ZMod 680509) ≠ 0 := by decide
theorem hpExp680509 : ¬ 680509 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 680509 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp680531 : Nat.Prime 680531 := by norm_num
theorem hc1680531 : (K28Cubic.c1 : ZMod 680531) ≠ 0 := by decide
theorem hpExp680531 : ¬ 680531 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 680531 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp680569 : Nat.Prime 680569 := by norm_num
theorem hc1680569 : (K28Cubic.c1 : ZMod 680569) ≠ 0 := by decide
theorem hpExp680569 : ¬ 680569 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 680569 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp680587 : Nat.Prime 680587 := by norm_num
theorem hc1680587 : (K28Cubic.c1 : ZMod 680587) ≠ 0 := by decide
theorem hpExp680587 : ¬ 680587 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 680587 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp680611 : Nat.Prime 680611 := by norm_num
theorem hc1680611 : (K28Cubic.c1 : ZMod 680611) ≠ 0 := by decide
theorem hpExp680611 : ¬ 680611 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 680611 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp680651 : Nat.Prime 680651 := by norm_num
theorem hc1680651 : (K28Cubic.c1 : ZMod 680651) ≠ 0 := by decide
theorem hpExp680651 : ¬ 680651 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 680651 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp680657 : Nat.Prime 680657 := by norm_num
theorem hc1680657 : (K28Cubic.c1 : ZMod 680657) ≠ 0 := by decide
theorem hpExp680657 : ¬ 680657 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 680657 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp680681 : Nat.Prime 680681 := by norm_num
theorem hc1680681 : (K28Cubic.c1 : ZMod 680681) ≠ 0 := by decide
theorem hpExp680681 : ¬ 680681 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 680681 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp680707 : Nat.Prime 680707 := by norm_num
theorem hc1680707 : (K28Cubic.c1 : ZMod 680707) ≠ 0 := by decide
theorem hpExp680707 : ¬ 680707 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 680707 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp680749 : Nat.Prime 680749 := by norm_num
theorem hc1680749 : (K28Cubic.c1 : ZMod 680749) ≠ 0 := by decide
theorem hpExp680749 : ¬ 680749 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 680749 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp680759 : Nat.Prime 680759 := by norm_num
theorem hc1680759 : (K28Cubic.c1 : ZMod 680759) ≠ 0 := by decide
theorem hpExp680759 : ¬ 680759 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 680759 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp680783 : Nat.Prime 680783 := by norm_num
theorem hc1680783 : (K28Cubic.c1 : ZMod 680783) ≠ 0 := by decide
theorem hpExp680783 : ¬ 680783 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 680783 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp680809 : Nat.Prime 680809 := by norm_num
theorem hc1680809 : (K28Cubic.c1 : ZMod 680809) ≠ 0 := by decide
theorem hpExp680809 : ¬ 680809 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 680809 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp680831 : Nat.Prime 680831 := by norm_num
theorem hc1680831 : (K28Cubic.c1 : ZMod 680831) ≠ 0 := by decide
theorem hpExp680831 : ¬ 680831 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 680831 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp680861 : Nat.Prime 680861 := by norm_num
theorem hc1680861 : (K28Cubic.c1 : ZMod 680861) ≠ 0 := by decide
theorem hpExp680861 : ¬ 680861 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 680861 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp680879 : Nat.Prime 680879 := by norm_num
theorem hc1680879 : (K28Cubic.c1 : ZMod 680879) ≠ 0 := by decide
theorem hpExp680879 : ¬ 680879 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 680879 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp680881 : Nat.Prime 680881 := by norm_num
theorem hc1680881 : (K28Cubic.c1 : ZMod 680881) ≠ 0 := by decide
theorem hpExp680881 : ¬ 680881 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 680881 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp680917 : Nat.Prime 680917 := by norm_num
theorem hc1680917 : (K28Cubic.c1 : ZMod 680917) ≠ 0 := by decide
theorem hpExp680917 : ¬ 680917 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 680917 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp680959 : Nat.Prime 680959 := by norm_num
theorem hc1680959 : (K28Cubic.c1 : ZMod 680959) ≠ 0 := by decide
theorem hpExp680959 : ¬ 680959 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 680959 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp680971 : Nat.Prime 680971 := by norm_num
theorem hc1680971 : (K28Cubic.c1 : ZMod 680971) ≠ 0 := by decide
theorem hpExp680971 : ¬ 680971 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 680971 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp681011 : Nat.Prime 681011 := by norm_num
theorem hc1681011 : (K28Cubic.c1 : ZMod 681011) ≠ 0 := by decide
theorem hpExp681011 : ¬ 681011 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 681011 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp681041 : Nat.Prime 681041 := by norm_num
theorem hc1681041 : (K28Cubic.c1 : ZMod 681041) ≠ 0 := by decide
theorem hpExp681041 : ¬ 681041 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 681041 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp681061 : Nat.Prime 681061 := by norm_num
theorem hc1681061 : (K28Cubic.c1 : ZMod 681061) ≠ 0 := by decide
theorem hpExp681061 : ¬ 681061 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 681061 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp681089 : Nat.Prime 681089 := by norm_num
theorem hc1681089 : (K28Cubic.c1 : ZMod 681089) ≠ 0 := by decide
theorem hpExp681089 : ¬ 681089 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 681089 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp681091 : Nat.Prime 681091 := by norm_num
theorem hc1681091 : (K28Cubic.c1 : ZMod 681091) ≠ 0 := by decide
theorem hpExp681091 : ¬ 681091 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 681091 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp681113 : Nat.Prime 681113 := by norm_num
theorem hc1681113 : (K28Cubic.c1 : ZMod 681113) ≠ 0 := by decide
theorem hpExp681113 : ¬ 681113 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 681113 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp681127 : Nat.Prime 681127 := by norm_num
theorem hc1681127 : (K28Cubic.c1 : ZMod 681127) ≠ 0 := by decide
theorem hpExp681127 : ¬ 681127 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 681127 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp681137 : Nat.Prime 681137 := by norm_num
theorem hc1681137 : (K28Cubic.c1 : ZMod 681137) ≠ 0 := by decide
theorem hpExp681137 : ¬ 681137 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 681137 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp681151 : Nat.Prime 681151 := by norm_num
theorem hc1681151 : (K28Cubic.c1 : ZMod 681151) ≠ 0 := by decide
theorem hpExp681151 : ¬ 681151 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 681151 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp681179 : Nat.Prime 681179 := by norm_num
theorem hc1681179 : (K28Cubic.c1 : ZMod 681179) ≠ 0 := by decide
theorem hpExp681179 : ¬ 681179 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 681179 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp681221 : Nat.Prime 681221 := by norm_num
theorem hc1681221 : (K28Cubic.c1 : ZMod 681221) ≠ 0 := by decide
theorem hpExp681221 : ¬ 681221 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 681221 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp681259 : Nat.Prime 681259 := by norm_num
theorem hc1681259 : (K28Cubic.c1 : ZMod 681259) ≠ 0 := by decide
theorem hpExp681259 : ¬ 681259 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 681259 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp681293 : Nat.Prime 681293 := by norm_num
theorem hc1681293 : (K28Cubic.c1 : ZMod 681293) ≠ 0 := by decide
theorem hpExp681293 : ¬ 681293 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 681293 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp681311 : Nat.Prime 681311 := by norm_num
theorem hc1681311 : (K28Cubic.c1 : ZMod 681311) ≠ 0 := by decide
theorem hpExp681311 : ¬ 681311 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 681311 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp681337 : Nat.Prime 681337 := by norm_num
theorem hc1681337 : (K28Cubic.c1 : ZMod 681337) ≠ 0 := by decide
theorem hpExp681337 : ¬ 681337 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 681337 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp681367 : Nat.Prime 681367 := by norm_num
theorem hc1681367 : (K28Cubic.c1 : ZMod 681367) ≠ 0 := by decide
theorem hpExp681367 : ¬ 681367 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 681367 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp681371 : Nat.Prime 681371 := by norm_num
theorem hc1681371 : (K28Cubic.c1 : ZMod 681371) ≠ 0 := by decide
theorem hpExp681371 : ¬ 681371 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 681371 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp681409 : Nat.Prime 681409 := by norm_num
theorem hc1681409 : (K28Cubic.c1 : ZMod 681409) ≠ 0 := by decide
theorem hpExp681409 : ¬ 681409 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 681409 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp681481 : Nat.Prime 681481 := by norm_num
theorem hc1681481 : (K28Cubic.c1 : ZMod 681481) ≠ 0 := by decide
theorem hpExp681481 : ¬ 681481 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 681481 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp681487 : Nat.Prime 681487 := by norm_num
theorem hc1681487 : (K28Cubic.c1 : ZMod 681487) ≠ 0 := by decide
theorem hpExp681487 : ¬ 681487 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 681487 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp681493 : Nat.Prime 681493 := by norm_num
theorem hc1681493 : (K28Cubic.c1 : ZMod 681493) ≠ 0 := by decide
theorem hpExp681493 : ¬ 681493 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 681493 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp681523 : Nat.Prime 681523 := by norm_num
theorem hc1681523 : (K28Cubic.c1 : ZMod 681523) ≠ 0 := by decide
theorem hpExp681523 : ¬ 681523 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 681523 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp681539 : Nat.Prime 681539 := by norm_num
theorem hc1681539 : (K28Cubic.c1 : ZMod 681539) ≠ 0 := by decide
theorem hpExp681539 : ¬ 681539 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 681539 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp681557 : Nat.Prime 681557 := by norm_num
theorem hc1681557 : (K28Cubic.c1 : ZMod 681557) ≠ 0 := by decide
theorem hpExp681557 : ¬ 681557 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 681557 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp681589 : Nat.Prime 681589 := by norm_num
theorem hc1681589 : (K28Cubic.c1 : ZMod 681589) ≠ 0 := by decide
theorem hpExp681589 : ¬ 681589 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 681589 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp681613 : Nat.Prime 681613 := by norm_num
theorem hc1681613 : (K28Cubic.c1 : ZMod 681613) ≠ 0 := by decide
theorem hpExp681613 : ¬ 681613 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 681613 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp681631 : Nat.Prime 681631 := by norm_num
theorem hc1681631 : (K28Cubic.c1 : ZMod 681631) ≠ 0 := by decide
theorem hpExp681631 : ¬ 681631 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 681631 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp681647 : Nat.Prime 681647 := by norm_num
theorem hc1681647 : (K28Cubic.c1 : ZMod 681647) ≠ 0 := by decide
theorem hpExp681647 : ¬ 681647 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 681647 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp681673 : Nat.Prime 681673 := by norm_num
theorem hc1681673 : (K28Cubic.c1 : ZMod 681673) ≠ 0 := by decide
theorem hpExp681673 : ¬ 681673 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 681673 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp681677 : Nat.Prime 681677 := by norm_num
theorem hc1681677 : (K28Cubic.c1 : ZMod 681677) ≠ 0 := by decide
theorem hpExp681677 : ¬ 681677 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 681677 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp681719 : Nat.Prime 681719 := by norm_num
theorem hc1681719 : (K28Cubic.c1 : ZMod 681719) ≠ 0 := by decide
theorem hpExp681719 : ¬ 681719 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 681719 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp681763 : Nat.Prime 681763 := by norm_num
theorem hc1681763 : (K28Cubic.c1 : ZMod 681763) ≠ 0 := by decide
theorem hpExp681763 : ¬ 681763 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 681763 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp681773 : Nat.Prime 681773 := by norm_num
theorem hc1681773 : (K28Cubic.c1 : ZMod 681773) ≠ 0 := by decide
theorem hpExp681773 : ¬ 681773 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 681773 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp681809 : Nat.Prime 681809 := by norm_num
theorem hc1681809 : (K28Cubic.c1 : ZMod 681809) ≠ 0 := by decide
theorem hpExp681809 : ¬ 681809 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 681809 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp681823 : Nat.Prime 681823 := by norm_num
theorem hc1681823 : (K28Cubic.c1 : ZMod 681823) ≠ 0 := by decide
theorem hpExp681823 : ¬ 681823 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 681823 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp681839 : Nat.Prime 681839 := by norm_num
theorem hc1681839 : (K28Cubic.c1 : ZMod 681839) ≠ 0 := by decide
theorem hpExp681839 : ¬ 681839 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 681839 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp681883 : Nat.Prime 681883 := by norm_num
theorem hc1681883 : (K28Cubic.c1 : ZMod 681883) ≠ 0 := by decide
theorem hpExp681883 : ¬ 681883 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 681883 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp681899 : Nat.Prime 681899 := by norm_num
theorem hc1681899 : (K28Cubic.c1 : ZMod 681899) ≠ 0 := by decide
theorem hpExp681899 : ¬ 681899 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 681899 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp681913 : Nat.Prime 681913 := by norm_num
theorem hc1681913 : (K28Cubic.c1 : ZMod 681913) ≠ 0 := by decide
theorem hpExp681913 : ¬ 681913 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 681913 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp681931 : Nat.Prime 681931 := by norm_num
theorem hc1681931 : (K28Cubic.c1 : ZMod 681931) ≠ 0 := by decide
theorem hpExp681931 : ¬ 681931 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 681931 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp681943 : Nat.Prime 681943 := by norm_num
theorem hc1681943 : (K28Cubic.c1 : ZMod 681943) ≠ 0 := by decide
theorem hpExp681943 : ¬ 681943 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 681943 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp681949 : Nat.Prime 681949 := by norm_num
theorem hc1681949 : (K28Cubic.c1 : ZMod 681949) ≠ 0 := by decide
theorem hpExp681949 : ¬ 681949 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 681949 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp681971 : Nat.Prime 681971 := by norm_num
theorem hc1681971 : (K28Cubic.c1 : ZMod 681971) ≠ 0 := by decide
theorem hpExp681971 : ¬ 681971 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 681971 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp681979 : Nat.Prime 681979 := by norm_num
theorem hc1681979 : (K28Cubic.c1 : ZMod 681979) ≠ 0 := by decide
theorem hpExp681979 : ¬ 681979 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 681979 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp681983 : Nat.Prime 681983 := by norm_num
theorem hc1681983 : (K28Cubic.c1 : ZMod 681983) ≠ 0 := by decide
theorem hpExp681983 : ¬ 681983 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 681983 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp682001 : Nat.Prime 682001 := by norm_num
theorem hc1682001 : (K28Cubic.c1 : ZMod 682001) ≠ 0 := by decide
theorem hpExp682001 : ¬ 682001 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 682001 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp682079 : Nat.Prime 682079 := by norm_num
theorem hc1682079 : (K28Cubic.c1 : ZMod 682079) ≠ 0 := by decide
theorem hpExp682079 : ¬ 682079 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 682079 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp682141 : Nat.Prime 682141 := by norm_num
theorem hc1682141 : (K28Cubic.c1 : ZMod 682141) ≠ 0 := by decide
theorem hpExp682141 : ¬ 682141 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 682141 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp682147 : Nat.Prime 682147 := by norm_num
theorem hc1682147 : (K28Cubic.c1 : ZMod 682147) ≠ 0 := by decide
theorem hpExp682147 : ¬ 682147 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 682147 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp682151 : Nat.Prime 682151 := by norm_num
theorem hc1682151 : (K28Cubic.c1 : ZMod 682151) ≠ 0 := by decide
theorem hpExp682151 : ¬ 682151 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 682151 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp682153 : Nat.Prime 682153 := by norm_num
theorem hc1682153 : (K28Cubic.c1 : ZMod 682153) ≠ 0 := by decide
theorem hpExp682153 : ¬ 682153 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 682153 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp682183 : Nat.Prime 682183 := by norm_num
theorem hc1682183 : (K28Cubic.c1 : ZMod 682183) ≠ 0 := by decide
theorem hpExp682183 : ¬ 682183 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 682183 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp682219 : Nat.Prime 682219 := by norm_num
theorem hc1682219 : (K28Cubic.c1 : ZMod 682219) ≠ 0 := by decide
theorem hpExp682219 : ¬ 682219 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 682219 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp682229 : Nat.Prime 682229 := by norm_num
theorem hc1682229 : (K28Cubic.c1 : ZMod 682229) ≠ 0 := by decide
theorem hpExp682229 : ¬ 682229 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 682229 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp682237 : Nat.Prime 682237 := by norm_num
theorem hc1682237 : (K28Cubic.c1 : ZMod 682237) ≠ 0 := by decide
theorem hpExp682237 : ¬ 682237 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 682237 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp682247 : Nat.Prime 682247 := by norm_num
theorem hc1682247 : (K28Cubic.c1 : ZMod 682247) ≠ 0 := by decide
theorem hpExp682247 : ¬ 682247 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 682247 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp682277 : Nat.Prime 682277 := by norm_num
theorem hc1682277 : (K28Cubic.c1 : ZMod 682277) ≠ 0 := by decide
theorem hpExp682277 : ¬ 682277 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 682277 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp682289 : Nat.Prime 682289 := by norm_num
theorem hc1682289 : (K28Cubic.c1 : ZMod 682289) ≠ 0 := by decide
theorem hpExp682289 : ¬ 682289 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 682289 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp682303 : Nat.Prime 682303 := by norm_num
theorem hc1682303 : (K28Cubic.c1 : ZMod 682303) ≠ 0 := by decide
theorem hpExp682303 : ¬ 682303 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 682303 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp682307 : Nat.Prime 682307 := by norm_num
theorem hc1682307 : (K28Cubic.c1 : ZMod 682307) ≠ 0 := by decide
theorem hpExp682307 : ¬ 682307 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 682307 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp682321 : Nat.Prime 682321 := by norm_num
theorem hc1682321 : (K28Cubic.c1 : ZMod 682321) ≠ 0 := by decide
theorem hpExp682321 : ¬ 682321 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 682321 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp682327 : Nat.Prime 682327 := by norm_num
theorem hc1682327 : (K28Cubic.c1 : ZMod 682327) ≠ 0 := by decide
theorem hpExp682327 : ¬ 682327 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 682327 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp682337 : Nat.Prime 682337 := by norm_num
theorem hc1682337 : (K28Cubic.c1 : ZMod 682337) ≠ 0 := by decide
theorem hpExp682337 : ¬ 682337 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 682337 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp682361 : Nat.Prime 682361 := by norm_num
theorem hc1682361 : (K28Cubic.c1 : ZMod 682361) ≠ 0 := by decide
theorem hpExp682361 : ¬ 682361 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 682361 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp682373 : Nat.Prime 682373 := by norm_num
theorem hc1682373 : (K28Cubic.c1 : ZMod 682373) ≠ 0 := by decide
theorem hpExp682373 : ¬ 682373 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 682373 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp682417 : Nat.Prime 682417 := by norm_num
theorem hc1682417 : (K28Cubic.c1 : ZMod 682417) ≠ 0 := by decide
theorem hpExp682417 : ¬ 682417 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 682417 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp682421 : Nat.Prime 682421 := by norm_num
theorem hc1682421 : (K28Cubic.c1 : ZMod 682421) ≠ 0 := by decide
theorem hpExp682421 : ¬ 682421 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 682421 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp682427 : Nat.Prime 682427 := by norm_num
theorem hc1682427 : (K28Cubic.c1 : ZMod 682427) ≠ 0 := by decide
theorem hpExp682427 : ¬ 682427 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 682427 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp682439 : Nat.Prime 682439 := by norm_num
theorem hc1682439 : (K28Cubic.c1 : ZMod 682439) ≠ 0 := by decide
theorem hpExp682439 : ¬ 682439 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 682439 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp682447 : Nat.Prime 682447 := by norm_num
theorem hc1682447 : (K28Cubic.c1 : ZMod 682447) ≠ 0 := by decide
theorem hpExp682447 : ¬ 682447 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 682447 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp682463 : Nat.Prime 682463 := by norm_num
theorem hc1682463 : (K28Cubic.c1 : ZMod 682463) ≠ 0 := by decide
theorem hpExp682463 : ¬ 682463 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 682463 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block54784

/-- Raw-root certificates 54784 through 55039; original columns are stored explicitly. -/
def cert54784 : Fin 256 → RootCert := ![
  { original := ⟨54801, by norm_num⟩, p := 679171, hp := Block54784.hp679171, r := 158175, t := 403786, hrt := by decide, hc1 := Block54784.hc1679171, hpExp := Block54784.hpExp679171, ht := by decide },
  { original := ⟨54802, by norm_num⟩, p := 679183, hp := Block54784.hp679183, r := 520968, t := 125891, hrt := by decide, hc1 := Block54784.hc1679183, hpExp := Block54784.hpExp679183, ht := by decide },
  { original := ⟨54803, by norm_num⟩, p := 679207, hp := Block54784.hp679207, r := 619786, t := 463197, hrt := by decide, hc1 := Block54784.hc1679207, hpExp := Block54784.hpExp679207, ht := by decide },
  { original := ⟨54804, by norm_num⟩, p := 679249, hp := Block54784.hp679249, r := 454290, t := 523942, hrt := by decide, hc1 := Block54784.hc1679249, hpExp := Block54784.hpExp679249, ht := by decide },
  { original := ⟨54805, by norm_num⟩, p := 679277, hp := Block54784.hp679277, r := 655692, t := 411152, hrt := by decide, hc1 := Block54784.hc1679277, hpExp := Block54784.hpExp679277, ht := by decide },
  { original := ⟨54806, by norm_num⟩, p := 679297, hp := Block54784.hp679297, r := 496640, t := 146945, hrt := by decide, hc1 := Block54784.hc1679297, hpExp := Block54784.hpExp679297, ht := by decide },
  { original := ⟨54807, by norm_num⟩, p := 679319, hp := Block54784.hp679319, r := 314066, t := 621800, hrt := by decide, hc1 := Block54784.hc1679319, hpExp := Block54784.hpExp679319, ht := by decide },
  { original := ⟨54808, by norm_num⟩, p := 679333, hp := Block54784.hp679333, r := 224408, t := 473308, hrt := by decide, hc1 := Block54784.hc1679333, hpExp := Block54784.hpExp679333, ht := by decide },
  { original := ⟨54809, by norm_num⟩, p := 679361, hp := Block54784.hp679361, r := 123751, t := 527301, hrt := by decide, hc1 := Block54784.hc1679361, hpExp := Block54784.hpExp679361, ht := by decide },
  { original := ⟨54810, by norm_num⟩, p := 679363, hp := Block54784.hp679363, r := 674641, t := 170759, hrt := by decide, hc1 := Block54784.hc1679363, hpExp := Block54784.hpExp679363, ht := by decide },
  { original := ⟨54811, by norm_num⟩, p := 679373, hp := Block54784.hp679373, r := 49520, t := 497489, hrt := by decide, hc1 := Block54784.hc1679373, hpExp := Block54784.hpExp679373, ht := by decide },
  { original := ⟨54812, by norm_num⟩, p := 679381, hp := Block54784.hp679381, r := 377894, t := 240965, hrt := by decide, hc1 := Block54784.hc1679381, hpExp := Block54784.hpExp679381, ht := by decide },
  { original := ⟨54813, by norm_num⟩, p := 679403, hp := Block54784.hp679403, r := 52001, t := 410965, hrt := by decide, hc1 := Block54784.hc1679403, hpExp := Block54784.hpExp679403, ht := by decide },
  { original := ⟨54814, by norm_num⟩, p := 679409, hp := Block54784.hp679409, r := 652488, t := 601728, hrt := by decide, hc1 := Block54784.hc1679409, hpExp := Block54784.hpExp679409, ht := by decide },
  { original := ⟨54815, by norm_num⟩, p := 679417, hp := Block54784.hp679417, r := 254244, t := 153176, hrt := by decide, hc1 := Block54784.hc1679417, hpExp := Block54784.hpExp679417, ht := by decide },
  { original := ⟨54816, by norm_num⟩, p := 679433, hp := Block54784.hp679433, r := 107436, t := 189366, hrt := by decide, hc1 := Block54784.hc1679433, hpExp := Block54784.hpExp679433, ht := by decide },
  { original := ⟨54817, by norm_num⟩, p := 679451, hp := Block54784.hp679451, r := 472665, t := 349393, hrt := by decide, hc1 := Block54784.hc1679451, hpExp := Block54784.hpExp679451, ht := by decide },
  { original := ⟨54818, by norm_num⟩, p := 679463, hp := Block54784.hp679463, r := 617100, t := 346618, hrt := by decide, hc1 := Block54784.hc1679463, hpExp := Block54784.hpExp679463, ht := by decide },
  { original := ⟨54819, by norm_num⟩, p := 679487, hp := Block54784.hp679487, r := 74222, t := 408400, hrt := by decide, hc1 := Block54784.hc1679487, hpExp := Block54784.hpExp679487, ht := by decide },
  { original := ⟨54820, by norm_num⟩, p := 679487, hp := Block54784.hp679487, r := 149064, t := 379844, hrt := by decide, hc1 := Block54784.hc1679487, hpExp := Block54784.hpExp679487, ht := by decide },
  { original := ⟨54821, by norm_num⟩, p := 679487, hp := Block54784.hp679487, r := 164647, t := 570730, hrt := by decide, hc1 := Block54784.hc1679487, hpExp := Block54784.hpExp679487, ht := by decide },
  { original := ⟨54822, by norm_num⟩, p := 679501, hp := Block54784.hp679501, r := 127375, t := 333665, hrt := by decide, hc1 := Block54784.hc1679501, hpExp := Block54784.hpExp679501, ht := by decide },
  { original := ⟨54823, by norm_num⟩, p := 679501, hp := Block54784.hp679501, r := 492555, t := 501835, hrt := by decide, hc1 := Block54784.hc1679501, hpExp := Block54784.hpExp679501, ht := by decide },
  { original := ⟨54824, by norm_num⟩, p := 679501, hp := Block54784.hp679501, r := 537140, t := 523502, hrt := by decide, hc1 := Block54784.hc1679501, hpExp := Block54784.hpExp679501, ht := by decide },
  { original := ⟨54825, by norm_num⟩, p := 679517, hp := Block54784.hp679517, r := 168278, t := 437629, hrt := by decide, hc1 := Block54784.hc1679517, hpExp := Block54784.hpExp679517, ht := by decide },
  { original := ⟨54826, by norm_num⟩, p := 679517, hp := Block54784.hp679517, r := 260553, t := 508466, hrt := by decide, hc1 := Block54784.hc1679517, hpExp := Block54784.hpExp679517, ht := by decide },
  { original := ⟨54827, by norm_num⟩, p := 679517, hp := Block54784.hp679517, r := 382715, t := 412939, hrt := by decide, hc1 := Block54784.hc1679517, hpExp := Block54784.hpExp679517, ht := by decide },
  { original := ⟨54828, by norm_num⟩, p := 679531, hp := Block54784.hp679531, r := 359048, t := 611969, hrt := by decide, hc1 := Block54784.hc1679531, hpExp := Block54784.hpExp679531, ht := by decide },
  { original := ⟨54829, by norm_num⟩, p := 679531, hp := Block54784.hp679531, r := 359532, t := 429574, hrt := by decide, hc1 := Block54784.hc1679531, hpExp := Block54784.hpExp679531, ht := by decide },
  { original := ⟨54830, by norm_num⟩, p := 679531, hp := Block54784.hp679531, r := 536665, t := 317519, hrt := by decide, hc1 := Block54784.hc1679531, hpExp := Block54784.hpExp679531, ht := by decide },
  { original := ⟨54831, by norm_num⟩, p := 679537, hp := Block54784.hp679537, r := 545645, t := 93466, hrt := by decide, hc1 := Block54784.hc1679537, hpExp := Block54784.hpExp679537, ht := by decide },
  { original := ⟨54832, by norm_num⟩, p := 679603, hp := Block54784.hp679603, r := 349174, t := 555490, hrt := by decide, hc1 := Block54784.hc1679603, hpExp := Block54784.hpExp679603, ht := by decide },
  { original := ⟨54833, by norm_num⟩, p := 679607, hp := Block54784.hp679607, r := 260633, t := 67553, hrt := by decide, hc1 := Block54784.hc1679607, hpExp := Block54784.hpExp679607, ht := by decide },
  { original := ⟨54834, by norm_num⟩, p := 679607, hp := Block54784.hp679607, r := 265195, t := 56698, hrt := by decide, hc1 := Block54784.hc1679607, hpExp := Block54784.hpExp679607, ht := by decide },
  { original := ⟨54835, by norm_num⟩, p := 679607, hp := Block54784.hp679607, r := 353200, t := 555356, hrt := by decide, hc1 := Block54784.hc1679607, hpExp := Block54784.hpExp679607, ht := by decide },
  { original := ⟨54836, by norm_num⟩, p := 679681, hp := Block54784.hp679681, r := 657432, t := 675836, hrt := by decide, hc1 := Block54784.hc1679681, hpExp := Block54784.hpExp679681, ht := by decide },
  { original := ⟨54837, by norm_num⟩, p := 679699, hp := Block54784.hp679699, r := 258868, t := 533657, hrt := by decide, hc1 := Block54784.hc1679699, hpExp := Block54784.hpExp679699, ht := by decide },
  { original := ⟨54838, by norm_num⟩, p := 679733, hp := Block54784.hp679733, r := 440130, t := 596228, hrt := by decide, hc1 := Block54784.hc1679733, hpExp := Block54784.hpExp679733, ht := by decide },
  { original := ⟨54839, by norm_num⟩, p := 679741, hp := Block54784.hp679741, r := 62375, t := 512860, hrt := by decide, hc1 := Block54784.hc1679741, hpExp := Block54784.hpExp679741, ht := by decide },
  { original := ⟨54840, by norm_num⟩, p := 679747, hp := Block54784.hp679747, r := 268972, t := 537903, hrt := by decide, hc1 := Block54784.hc1679747, hpExp := Block54784.hpExp679747, ht := by decide },
  { original := ⟨54841, by norm_num⟩, p := 679751, hp := Block54784.hp679751, r := 325803, t := 440198, hrt := by decide, hc1 := Block54784.hc1679751, hpExp := Block54784.hpExp679751, ht := by decide },
  { original := ⟨54842, by norm_num⟩, p := 679753, hp := Block54784.hp679753, r := 251212, t := 444360, hrt := by decide, hc1 := Block54784.hc1679753, hpExp := Block54784.hpExp679753, ht := by decide },
  { original := ⟨54843, by norm_num⟩, p := 679793, hp := Block54784.hp679793, r := 101886, t := 345900, hrt := by decide, hc1 := Block54784.hc1679793, hpExp := Block54784.hpExp679793, ht := by decide },
  { original := ⟨54844, by norm_num⟩, p := 679807, hp := Block54784.hp679807, r := 618588, t := 201876, hrt := by decide, hc1 := Block54784.hc1679807, hpExp := Block54784.hpExp679807, ht := by decide },
  { original := ⟨54845, by norm_num⟩, p := 679823, hp := Block54784.hp679823, r := 168857, t := 567038, hrt := by decide, hc1 := Block54784.hc1679823, hpExp := Block54784.hpExp679823, ht := by decide },
  { original := ⟨54846, by norm_num⟩, p := 679837, hp := Block54784.hp679837, r := 50414, t := 812, hrt := by decide, hc1 := Block54784.hc1679837, hpExp := Block54784.hpExp679837, ht := by decide },
  { original := ⟨54847, by norm_num⟩, p := 679837, hp := Block54784.hp679837, r := 277782, t := 649186, hrt := by decide, hc1 := Block54784.hc1679837, hpExp := Block54784.hpExp679837, ht := by decide },
  { original := ⟨54848, by norm_num⟩, p := 679837, hp := Block54784.hp679837, r := 646545, t := 29839, hrt := by decide, hc1 := Block54784.hc1679837, hpExp := Block54784.hpExp679837, ht := by decide },
  { original := ⟨54849, by norm_num⟩, p := 679843, hp := Block54784.hp679843, r := 238769, t := 548051, hrt := by decide, hc1 := Block54784.hc1679843, hpExp := Block54784.hpExp679843, ht := by decide },
  { original := ⟨54850, by norm_num⟩, p := 679859, hp := Block54784.hp679859, r := 618863, t := 380450, hrt := by decide, hc1 := Block54784.hc1679859, hpExp := Block54784.hpExp679859, ht := by decide },
  { original := ⟨54851, by norm_num⟩, p := 679879, hp := Block54784.hp679879, r := 230769, t := 396532, hrt := by decide, hc1 := Block54784.hc1679879, hpExp := Block54784.hpExp679879, ht := by decide },
  { original := ⟨54852, by norm_num⟩, p := 679883, hp := Block54784.hp679883, r := 352539, t := 197696, hrt := by decide, hc1 := Block54784.hc1679883, hpExp := Block54784.hpExp679883, ht := by decide },
  { original := ⟨54853, by norm_num⟩, p := 679891, hp := Block54784.hp679891, r := 80022, t := 289292, hrt := by decide, hc1 := Block54784.hc1679891, hpExp := Block54784.hpExp679891, ht := by decide },
  { original := ⟨54854, by norm_num⟩, p := 679897, hp := Block54784.hp679897, r := 406551, t := 384738, hrt := by decide, hc1 := Block54784.hc1679897, hpExp := Block54784.hpExp679897, ht := by decide },
  { original := ⟨54855, by norm_num⟩, p := 679909, hp := Block54784.hp679909, r := 73519, t := 37949, hrt := by decide, hc1 := Block54784.hc1679909, hpExp := Block54784.hpExp679909, ht := by decide },
  { original := ⟨54856, by norm_num⟩, p := 679919, hp := Block54784.hp679919, r := 640083, t := 653288, hrt := by decide, hc1 := Block54784.hc1679919, hpExp := Block54784.hpExp679919, ht := by decide },
  { original := ⟨54857, by norm_num⟩, p := 679957, hp := Block54784.hp679957, r := 592329, t := 35276, hrt := by decide, hc1 := Block54784.hc1679957, hpExp := Block54784.hpExp679957, ht := by decide },
  { original := ⟨54858, by norm_num⟩, p := 679969, hp := Block54784.hp679969, r := 429392, t := 326543, hrt := by decide, hc1 := Block54784.hc1679969, hpExp := Block54784.hpExp679969, ht := by decide },
  { original := ⟨54859, by norm_num⟩, p := 679981, hp := Block54784.hp679981, r := 241884, t := 641712, hrt := by decide, hc1 := Block54784.hc1679981, hpExp := Block54784.hpExp679981, ht := by decide },
  { original := ⟨54860, by norm_num⟩, p := 679981, hp := Block54784.hp679981, r := 397455, t := 35303, hrt := by decide, hc1 := Block54784.hc1679981, hpExp := Block54784.hpExp679981, ht := by decide },
  { original := ⟨54861, by norm_num⟩, p := 679981, hp := Block54784.hp679981, r := 446668, t := 2966, hrt := by decide, hc1 := Block54784.hc1679981, hpExp := Block54784.hpExp679981, ht := by decide },
  { original := ⟨54862, by norm_num⟩, p := 679993, hp := Block54784.hp679993, r := 254332, t := 512969, hrt := by decide, hc1 := Block54784.hc1679993, hpExp := Block54784.hpExp679993, ht := by decide },
  { original := ⟨54863, by norm_num⟩, p := 679999, hp := Block54784.hp679999, r := 459133, t := 423272, hrt := by decide, hc1 := Block54784.hc1679999, hpExp := Block54784.hpExp679999, ht := by decide },
  { original := ⟨54864, by norm_num⟩, p := 680027, hp := Block54784.hp680027, r := 334955, t := 296223, hrt := by decide, hc1 := Block54784.hc1680027, hpExp := Block54784.hpExp680027, ht := by decide },
  { original := ⟨54865, by norm_num⟩, p := 680039, hp := Block54784.hp680039, r := 71058, t := 12801, hrt := by decide, hc1 := Block54784.hc1680039, hpExp := Block54784.hpExp680039, ht := by decide },
  { original := ⟨54866, by norm_num⟩, p := 680059, hp := Block54784.hp680059, r := 105388, t := 335404, hrt := by decide, hc1 := Block54784.hc1680059, hpExp := Block54784.hpExp680059, ht := by decide },
  { original := ⟨54867, by norm_num⟩, p := 680059, hp := Block54784.hp680059, r := 223139, t := 489306, hrt := by decide, hc1 := Block54784.hc1680059, hpExp := Block54784.hpExp680059, ht := by decide },
  { original := ⟨54868, by norm_num⟩, p := 680059, hp := Block54784.hp680059, r := 471777, t := 535408, hrt := by decide, hc1 := Block54784.hc1680059, hpExp := Block54784.hpExp680059, ht := by decide },
  { original := ⟨54869, by norm_num⟩, p := 680077, hp := Block54784.hp680077, r := 306257, t := 410475, hrt := by decide, hc1 := Block54784.hc1680077, hpExp := Block54784.hpExp680077, ht := by decide },
  { original := ⟨54870, by norm_num⟩, p := 680077, hp := Block54784.hp680077, r := 546641, t := 297167, hrt := by decide, hc1 := Block54784.hc1680077, hpExp := Block54784.hpExp680077, ht := by decide },
  { original := ⟨54871, by norm_num⟩, p := 680077, hp := Block54784.hp680077, r := 561344, t := 652512, hrt := by decide, hc1 := Block54784.hc1680077, hpExp := Block54784.hpExp680077, ht := by decide },
  { original := ⟨54872, by norm_num⟩, p := 680081, hp := Block54784.hp680081, r := 214501, t := 121397, hrt := by decide, hc1 := Block54784.hc1680081, hpExp := Block54784.hpExp680081, ht := by decide },
  { original := ⟨54873, by norm_num⟩, p := 680083, hp := Block54784.hp680083, r := 98083, t := 316653, hrt := by decide, hc1 := Block54784.hc1680083, hpExp := Block54784.hpExp680083, ht := by decide },
  { original := ⟨54874, by norm_num⟩, p := 680123, hp := Block54784.hp680123, r := 228677, t := 661759, hrt := by decide, hc1 := Block54784.hc1680123, hpExp := Block54784.hpExp680123, ht := by decide },
  { original := ⟨54875, by norm_num⟩, p := 680123, hp := Block54784.hp680123, r := 548923, t := 644439, hrt := by decide, hc1 := Block54784.hc1680123, hpExp := Block54784.hpExp680123, ht := by decide },
  { original := ⟨54876, by norm_num⟩, p := 680123, hp := Block54784.hp680123, r := 635798, t := 54048, hrt := by decide, hc1 := Block54784.hc1680123, hpExp := Block54784.hpExp680123, ht := by decide },
  { original := ⟨54877, by norm_num⟩, p := 680129, hp := Block54784.hp680129, r := 475172, t := 401189, hrt := by decide, hc1 := Block54784.hc1680129, hpExp := Block54784.hpExp680129, ht := by decide },
  { original := ⟨54878, by norm_num⟩, p := 680159, hp := Block54784.hp680159, r := 495683, t := 6429, hrt := by decide, hc1 := Block54784.hc1680159, hpExp := Block54784.hpExp680159, ht := by decide },
  { original := ⟨54879, by norm_num⟩, p := 680161, hp := Block54784.hp680161, r := 371626, t := 256436, hrt := by decide, hc1 := Block54784.hc1680161, hpExp := Block54784.hpExp680161, ht := by decide },
  { original := ⟨54880, by norm_num⟩, p := 680177, hp := Block54784.hp680177, r := 405741, t := 496094, hrt := by decide, hc1 := Block54784.hc1680177, hpExp := Block54784.hpExp680177, ht := by decide },
  { original := ⟨54881, by norm_num⟩, p := 680177, hp := Block54784.hp680177, r := 631012, t := 81650, hrt := by decide, hc1 := Block54784.hc1680177, hpExp := Block54784.hpExp680177, ht := by decide },
  { original := ⟨54882, by norm_num⟩, p := 680177, hp := Block54784.hp680177, r := 647151, t := 102433, hrt := by decide, hc1 := Block54784.hc1680177, hpExp := Block54784.hpExp680177, ht := by decide },
  { original := ⟨54883, by norm_num⟩, p := 680189, hp := Block54784.hp680189, r := 252297, t := 247066, hrt := by decide, hc1 := Block54784.hc1680189, hpExp := Block54784.hpExp680189, ht := by decide },
  { original := ⟨54884, by norm_num⟩, p := 680209, hp := Block54784.hp680209, r := 99768, t := 628547, hrt := by decide, hc1 := Block54784.hc1680209, hpExp := Block54784.hpExp680209, ht := by decide },
  { original := ⟨54885, by norm_num⟩, p := 680209, hp := Block54784.hp680209, r := 207329, t := 92068, hrt := by decide, hc1 := Block54784.hc1680209, hpExp := Block54784.hpExp680209, ht := by decide },
  { original := ⟨54886, by norm_num⟩, p := 680209, hp := Block54784.hp680209, r := 324166, t := 639803, hrt := by decide, hc1 := Block54784.hc1680209, hpExp := Block54784.hpExp680209, ht := by decide },
  { original := ⟨54887, by norm_num⟩, p := 680213, hp := Block54784.hp680213, r := 42134, t := 48224, hrt := by decide, hc1 := Block54784.hc1680213, hpExp := Block54784.hpExp680213, ht := by decide },
  { original := ⟨54888, by norm_num⟩, p := 680213, hp := Block54784.hp680213, r := 375853, t := 409801, hrt := by decide, hc1 := Block54784.hc1680213, hpExp := Block54784.hpExp680213, ht := by decide },
  { original := ⟨54889, by norm_num⟩, p := 680213, hp := Block54784.hp680213, r := 673127, t := 222188, hrt := by decide, hc1 := Block54784.hc1680213, hpExp := Block54784.hpExp680213, ht := by decide },
  { original := ⟨54890, by norm_num⟩, p := 680237, hp := Block54784.hp680237, r := 667299, t := 630571, hrt := by decide, hc1 := Block54784.hc1680237, hpExp := Block54784.hpExp680237, ht := by decide },
  { original := ⟨54891, by norm_num⟩, p := 680249, hp := Block54784.hp680249, r := 264512, t := 150505, hrt := by decide, hc1 := Block54784.hc1680249, hpExp := Block54784.hpExp680249, ht := by decide },
  { original := ⟨54892, by norm_num⟩, p := 680263, hp := Block54784.hp680263, r := 206443, t := 90945, hrt := by decide, hc1 := Block54784.hc1680263, hpExp := Block54784.hpExp680263, ht := by decide },
  { original := ⟨54893, by norm_num⟩, p := 680263, hp := Block54784.hp680263, r := 455726, t := 284467, hrt := by decide, hc1 := Block54784.hc1680263, hpExp := Block54784.hpExp680263, ht := by decide },
  { original := ⟨54894, by norm_num⟩, p := 680263, hp := Block54784.hp680263, r := 555802, t := 304851, hrt := by decide, hc1 := Block54784.hc1680263, hpExp := Block54784.hpExp680263, ht := by decide },
  { original := ⟨54895, by norm_num⟩, p := 680293, hp := Block54784.hp680293, r := 285775, t := 89171, hrt := by decide, hc1 := Block54784.hc1680293, hpExp := Block54784.hpExp680293, ht := by decide },
  { original := ⟨54896, by norm_num⟩, p := 680297, hp := Block54784.hp680297, r := 324891, t := 449696, hrt := by decide, hc1 := Block54784.hc1680297, hpExp := Block54784.hpExp680297, ht := by decide },
  { original := ⟨54897, by norm_num⟩, p := 680299, hp := Block54784.hp680299, r := 142106, t := 49934, hrt := by decide, hc1 := Block54784.hc1680299, hpExp := Block54784.hpExp680299, ht := by decide },
  { original := ⟨54898, by norm_num⟩, p := 680321, hp := Block54784.hp680321, r := 655204, t := 161394, hrt := by decide, hc1 := Block54784.hc1680321, hpExp := Block54784.hpExp680321, ht := by decide },
  { original := ⟨54899, by norm_num⟩, p := 680341, hp := Block54784.hp680341, r := 52266, t := 287444, hrt := by decide, hc1 := Block54784.hc1680341, hpExp := Block54784.hpExp680341, ht := by decide },
  { original := ⟨54900, by norm_num⟩, p := 680341, hp := Block54784.hp680341, r := 278163, t := 652861, hrt := by decide, hc1 := Block54784.hc1680341, hpExp := Block54784.hpExp680341, ht := by decide },
  { original := ⟨54901, by norm_num⟩, p := 680341, hp := Block54784.hp680341, r := 579877, t := 420377, hrt := by decide, hc1 := Block54784.hc1680341, hpExp := Block54784.hpExp680341, ht := by decide },
  { original := ⟨54902, by norm_num⟩, p := 680377, hp := Block54784.hp680377, r := 183555, t := 417009, hrt := by decide, hc1 := Block54784.hc1680377, hpExp := Block54784.hpExp680377, ht := by decide },
  { original := ⟨54903, by norm_num⟩, p := 680377, hp := Block54784.hp680377, r := 318488, t := 204002, hrt := by decide, hc1 := Block54784.hc1680377, hpExp := Block54784.hpExp680377, ht := by decide },
  { original := ⟨54904, by norm_num⟩, p := 680377, hp := Block54784.hp680377, r := 632567, t := 59366, hrt := by decide, hc1 := Block54784.hc1680377, hpExp := Block54784.hpExp680377, ht := by decide },
  { original := ⟨54905, by norm_num⟩, p := 680387, hp := Block54784.hp680387, r := 252913, t := 663185, hrt := by decide, hc1 := Block54784.hc1680387, hpExp := Block54784.hpExp680387, ht := by decide },
  { original := ⟨54906, by norm_num⟩, p := 680411, hp := Block54784.hp680411, r := 245702, t := 487397, hrt := by decide, hc1 := Block54784.hc1680411, hpExp := Block54784.hpExp680411, ht := by decide },
  { original := ⟨54907, by norm_num⟩, p := 680417, hp := Block54784.hp680417, r := 379592, t := 428693, hrt := by decide, hc1 := Block54784.hc1680417, hpExp := Block54784.hpExp680417, ht := by decide },
  { original := ⟨54908, by norm_num⟩, p := 680431, hp := Block54784.hp680431, r := 172935, t := 494498, hrt := by decide, hc1 := Block54784.hc1680431, hpExp := Block54784.hpExp680431, ht := by decide },
  { original := ⟨54909, by norm_num⟩, p := 680441, hp := Block54784.hp680441, r := 30700, t := 358414, hrt := by decide, hc1 := Block54784.hc1680441, hpExp := Block54784.hpExp680441, ht := by decide },
  { original := ⟨54910, by norm_num⟩, p := 680443, hp := Block54784.hp680443, r := 249925, t := 78223, hrt := by decide, hc1 := Block54784.hc1680443, hpExp := Block54784.hpExp680443, ht := by decide },
  { original := ⟨54911, by norm_num⟩, p := 680453, hp := Block54784.hp680453, r := 262524, t := 209847, hrt := by decide, hc1 := Block54784.hc1680453, hpExp := Block54784.hpExp680453, ht := by decide },
  { original := ⟨54912, by norm_num⟩, p := 680503, hp := Block54784.hp680503, r := 316080, t := 235499, hrt := by decide, hc1 := Block54784.hc1680503, hpExp := Block54784.hpExp680503, ht := by decide },
  { original := ⟨54913, by norm_num⟩, p := 680507, hp := Block54784.hp680507, r := 53381, t := 600417, hrt := by decide, hc1 := Block54784.hc1680507, hpExp := Block54784.hpExp680507, ht := by decide },
  { original := ⟨54914, by norm_num⟩, p := 680507, hp := Block54784.hp680507, r := 234108, t := 314222, hrt := by decide, hc1 := Block54784.hc1680507, hpExp := Block54784.hpExp680507, ht := by decide },
  { original := ⟨54915, by norm_num⟩, p := 680507, hp := Block54784.hp680507, r := 558677, t := 446375, hrt := by decide, hc1 := Block54784.hc1680507, hpExp := Block54784.hpExp680507, ht := by decide },
  { original := ⟨54916, by norm_num⟩, p := 680509, hp := Block54784.hp680509, r := 210159, t := 570796, hrt := by decide, hc1 := Block54784.hc1680509, hpExp := Block54784.hpExp680509, ht := by decide },
  { original := ⟨54917, by norm_num⟩, p := 680509, hp := Block54784.hp680509, r := 315757, t := 524638, hrt := by decide, hc1 := Block54784.hc1680509, hpExp := Block54784.hpExp680509, ht := by decide },
  { original := ⟨54918, by norm_num⟩, p := 680509, hp := Block54784.hp680509, r := 534790, t := 265584, hrt := by decide, hc1 := Block54784.hc1680509, hpExp := Block54784.hpExp680509, ht := by decide },
  { original := ⟨54919, by norm_num⟩, p := 680531, hp := Block54784.hp680531, r := 122861, t := 142830, hrt := by decide, hc1 := Block54784.hc1680531, hpExp := Block54784.hpExp680531, ht := by decide },
  { original := ⟨54920, by norm_num⟩, p := 680569, hp := Block54784.hp680569, r := 155720, t := 154396, hrt := by decide, hc1 := Block54784.hc1680569, hpExp := Block54784.hpExp680569, ht := by decide },
  { original := ⟨54921, by norm_num⟩, p := 680569, hp := Block54784.hp680569, r := 284304, t := 357494, hrt := by decide, hc1 := Block54784.hc1680569, hpExp := Block54784.hpExp680569, ht := by decide },
  { original := ⟨54922, by norm_num⟩, p := 680569, hp := Block54784.hp680569, r := 332303, t := 168679, hrt := by decide, hc1 := Block54784.hc1680569, hpExp := Block54784.hpExp680569, ht := by decide },
  { original := ⟨54923, by norm_num⟩, p := 680587, hp := Block54784.hp680587, r := 14548, t := 77269, hrt := by decide, hc1 := Block54784.hc1680587, hpExp := Block54784.hpExp680587, ht := by decide },
  { original := ⟨54924, by norm_num⟩, p := 680611, hp := Block54784.hp680611, r := 509907, t := 203600, hrt := by decide, hc1 := Block54784.hc1680611, hpExp := Block54784.hpExp680611, ht := by decide },
  { original := ⟨54925, by norm_num⟩, p := 680651, hp := Block54784.hp680651, r := 676567, t := 664968, hrt := by decide, hc1 := Block54784.hc1680651, hpExp := Block54784.hpExp680651, ht := by decide },
  { original := ⟨54926, by norm_num⟩, p := 680657, hp := Block54784.hp680657, r := 417093, t := 108575, hrt := by decide, hc1 := Block54784.hc1680657, hpExp := Block54784.hpExp680657, ht := by decide },
  { original := ⟨54927, by norm_num⟩, p := 680681, hp := Block54784.hp680681, r := 381360, t := 624085, hrt := by decide, hc1 := Block54784.hc1680681, hpExp := Block54784.hpExp680681, ht := by decide },
  { original := ⟨54928, by norm_num⟩, p := 680681, hp := Block54784.hp680681, r := 450540, t := 37280, hrt := by decide, hc1 := Block54784.hc1680681, hpExp := Block54784.hpExp680681, ht := by decide },
  { original := ⟨54929, by norm_num⟩, p := 680681, hp := Block54784.hp680681, r := 592180, t := 19316, hrt := by decide, hc1 := Block54784.hc1680681, hpExp := Block54784.hpExp680681, ht := by decide },
  { original := ⟨54930, by norm_num⟩, p := 680707, hp := Block54784.hp680707, r := 675548, t := 469660, hrt := by decide, hc1 := Block54784.hc1680707, hpExp := Block54784.hpExp680707, ht := by decide },
  { original := ⟨54931, by norm_num⟩, p := 680749, hp := Block54784.hp680749, r := 471340, t := 157651, hrt := by decide, hc1 := Block54784.hc1680749, hpExp := Block54784.hpExp680749, ht := by decide },
  { original := ⟨54932, by norm_num⟩, p := 680759, hp := Block54784.hp680759, r := 365653, t := 146805, hrt := by decide, hc1 := Block54784.hc1680759, hpExp := Block54784.hpExp680759, ht := by decide },
  { original := ⟨54933, by norm_num⟩, p := 680783, hp := Block54784.hp680783, r := 445254, t := 532637, hrt := by decide, hc1 := Block54784.hc1680783, hpExp := Block54784.hpExp680783, ht := by decide },
  { original := ⟨54934, by norm_num⟩, p := 680809, hp := Block54784.hp680809, r := 103430, t := 241204, hrt := by decide, hc1 := Block54784.hc1680809, hpExp := Block54784.hpExp680809, ht := by decide },
  { original := ⟨54935, by norm_num⟩, p := 680809, hp := Block54784.hp680809, r := 260596, t := 307463, hrt := by decide, hc1 := Block54784.hc1680809, hpExp := Block54784.hpExp680809, ht := by decide },
  { original := ⟨54936, by norm_num⟩, p := 680809, hp := Block54784.hp680809, r := 413496, t := 132142, hrt := by decide, hc1 := Block54784.hc1680809, hpExp := Block54784.hpExp680809, ht := by decide },
  { original := ⟨54937, by norm_num⟩, p := 680831, hp := Block54784.hp680831, r := 98234, t := 551776, hrt := by decide, hc1 := Block54784.hc1680831, hpExp := Block54784.hpExp680831, ht := by decide },
  { original := ⟨54938, by norm_num⟩, p := 680861, hp := Block54784.hp680861, r := 108184, t := 77855, hrt := by decide, hc1 := Block54784.hc1680861, hpExp := Block54784.hpExp680861, ht := by decide },
  { original := ⟨54939, by norm_num⟩, p := 680879, hp := Block54784.hp680879, r := 48223, t := 375922, hrt := by decide, hc1 := Block54784.hc1680879, hpExp := Block54784.hpExp680879, ht := by decide },
  { original := ⟨54940, by norm_num⟩, p := 680879, hp := Block54784.hp680879, r := 492608, t := 634303, hrt := by decide, hc1 := Block54784.hc1680879, hpExp := Block54784.hpExp680879, ht := by decide },
  { original := ⟨54941, by norm_num⟩, p := 680879, hp := Block54784.hp680879, r := 676399, t := 351533, hrt := by decide, hc1 := Block54784.hc1680879, hpExp := Block54784.hpExp680879, ht := by decide },
  { original := ⟨54942, by norm_num⟩, p := 680881, hp := Block54784.hp680881, r := 195964, t := 67627, hrt := by decide, hc1 := Block54784.hc1680881, hpExp := Block54784.hpExp680881, ht := by decide },
  { original := ⟨54943, by norm_num⟩, p := 680917, hp := Block54784.hp680917, r := 206430, t := 483862, hrt := by decide, hc1 := Block54784.hc1680917, hpExp := Block54784.hpExp680917, ht := by decide },
  { original := ⟨54944, by norm_num⟩, p := 680959, hp := Block54784.hp680959, r := 571910, t := 626616, hrt := by decide, hc1 := Block54784.hc1680959, hpExp := Block54784.hpExp680959, ht := by decide },
  { original := ⟨54945, by norm_num⟩, p := 680971, hp := Block54784.hp680971, r := 232374, t := 677639, hrt := by decide, hc1 := Block54784.hc1680971, hpExp := Block54784.hpExp680971, ht := by decide },
  { original := ⟨54946, by norm_num⟩, p := 681011, hp := Block54784.hp681011, r := 5599, t := 203909, hrt := by decide, hc1 := Block54784.hc1681011, hpExp := Block54784.hpExp681011, ht := by decide },
  { original := ⟨54947, by norm_num⟩, p := 681041, hp := Block54784.hp681041, r := 151849, t := 334929, hrt := by decide, hc1 := Block54784.hc1681041, hpExp := Block54784.hpExp681041, ht := by decide },
  { original := ⟨54948, by norm_num⟩, p := 681061, hp := Block54784.hp681061, r := 530574, t := 410802, hrt := by decide, hc1 := Block54784.hc1681061, hpExp := Block54784.hpExp681061, ht := by decide },
  { original := ⟨54949, by norm_num⟩, p := 681089, hp := Block54784.hp681089, r := 558859, t := 669095, hrt := by decide, hc1 := Block54784.hc1681089, hpExp := Block54784.hpExp681089, ht := by decide },
  { original := ⟨54950, by norm_num⟩, p := 681091, hp := Block54784.hp681091, r := 284083, t := 14740, hrt := by decide, hc1 := Block54784.hc1681091, hpExp := Block54784.hpExp681091, ht := by decide },
  { original := ⟨54951, by norm_num⟩, p := 681113, hp := Block54784.hp681113, r := 442921, t := 583131, hrt := by decide, hc1 := Block54784.hc1681113, hpExp := Block54784.hpExp681113, ht := by decide },
  { original := ⟨54952, by norm_num⟩, p := 681127, hp := Block54784.hp681127, r := 353448, t := 555089, hrt := by decide, hc1 := Block54784.hc1681127, hpExp := Block54784.hpExp681127, ht := by decide },
  { original := ⟨54953, by norm_num⟩, p := 681137, hp := Block54784.hp681137, r := 376561, t := 416259, hrt := by decide, hc1 := Block54784.hc1681137, hpExp := Block54784.hpExp681137, ht := by decide },
  { original := ⟨54954, by norm_num⟩, p := 681137, hp := Block54784.hp681137, r := 652826, t := 136115, hrt := by decide, hc1 := Block54784.hc1681137, hpExp := Block54784.hpExp681137, ht := by decide },
  { original := ⟨54955, by norm_num⟩, p := 681137, hp := Block54784.hp681137, r := 653599, t := 128763, hrt := by decide, hc1 := Block54784.hc1681137, hpExp := Block54784.hpExp681137, ht := by decide },
  { original := ⟨54956, by norm_num⟩, p := 681151, hp := Block54784.hp681151, r := 523135, t := 261519, hrt := by decide, hc1 := Block54784.hc1681151, hpExp := Block54784.hpExp681151, ht := by decide },
  { original := ⟨54957, by norm_num⟩, p := 681179, hp := Block54784.hp681179, r := 379418, t := 436233, hrt := by decide, hc1 := Block54784.hc1681179, hpExp := Block54784.hpExp681179, ht := by decide },
  { original := ⟨54958, by norm_num⟩, p := 681221, hp := Block54784.hp681221, r := 227566, t := 280600, hrt := by decide, hc1 := Block54784.hc1681221, hpExp := Block54784.hpExp681221, ht := by decide },
  { original := ⟨54959, by norm_num⟩, p := 681221, hp := Block54784.hp681221, r := 244722, t := 581655, hrt := by decide, hc1 := Block54784.hc1681221, hpExp := Block54784.hpExp681221, ht := by decide },
  { original := ⟨54960, by norm_num⟩, p := 681221, hp := Block54784.hp681221, r := 343054, t := 500187, hrt := by decide, hc1 := Block54784.hc1681221, hpExp := Block54784.hpExp681221, ht := by decide },
  { original := ⟨54961, by norm_num⟩, p := 681259, hp := Block54784.hp681259, r := 481916, t := 180911, hrt := by decide, hc1 := Block54784.hc1681259, hpExp := Block54784.hpExp681259, ht := by decide },
  { original := ⟨54962, by norm_num⟩, p := 681293, hp := Block54784.hp681293, r := 28769, t := 333340, hrt := by decide, hc1 := Block54784.hc1681293, hpExp := Block54784.hpExp681293, ht := by decide },
  { original := ⟨54963, by norm_num⟩, p := 681311, hp := Block54784.hp681311, r := 122462, t := 601122, hrt := by decide, hc1 := Block54784.hc1681311, hpExp := Block54784.hpExp681311, ht := by decide },
  { original := ⟨54964, by norm_num⟩, p := 681311, hp := Block54784.hp681311, r := 171104, t := 145789, hrt := by decide, hc1 := Block54784.hc1681311, hpExp := Block54784.hpExp681311, ht := by decide },
  { original := ⟨54965, by norm_num⟩, p := 681311, hp := Block54784.hp681311, r := 242154, t := 615711, hrt := by decide, hc1 := Block54784.hc1681311, hpExp := Block54784.hpExp681311, ht := by decide },
  { original := ⟨54966, by norm_num⟩, p := 681337, hp := Block54784.hp681337, r := 403420, t := 604469, hrt := by decide, hc1 := Block54784.hc1681337, hpExp := Block54784.hpExp681337, ht := by decide },
  { original := ⟨54967, by norm_num⟩, p := 681367, hp := Block54784.hp681367, r := 541324, t := 587720, hrt := by decide, hc1 := Block54784.hc1681367, hpExp := Block54784.hpExp681367, ht := by decide },
  { original := ⟨54968, by norm_num⟩, p := 681371, hp := Block54784.hp681371, r := 20877, t := 510087, hrt := by decide, hc1 := Block54784.hc1681371, hpExp := Block54784.hpExp681371, ht := by decide },
  { original := ⟨54969, by norm_num⟩, p := 681409, hp := Block54784.hp681409, r := 41066, t := 81675, hrt := by decide, hc1 := Block54784.hc1681409, hpExp := Block54784.hpExp681409, ht := by decide },
  { original := ⟨54970, by norm_num⟩, p := 681481, hp := Block54784.hp681481, r := 461666, t := 405176, hrt := by decide, hc1 := Block54784.hc1681481, hpExp := Block54784.hpExp681481, ht := by decide },
  { original := ⟨54971, by norm_num⟩, p := 681487, hp := Block54784.hp681487, r := 146992, t := 646893, hrt := by decide, hc1 := Block54784.hc1681487, hpExp := Block54784.hpExp681487, ht := by decide },
  { original := ⟨54972, by norm_num⟩, p := 681487, hp := Block54784.hp681487, r := 196269, t := 58658, hrt := by decide, hc1 := Block54784.hc1681487, hpExp := Block54784.hpExp681487, ht := by decide },
  { original := ⟨54973, by norm_num⟩, p := 681487, hp := Block54784.hp681487, r := 547233, t := 657423, hrt := by decide, hc1 := Block54784.hc1681487, hpExp := Block54784.hpExp681487, ht := by decide },
  { original := ⟨54974, by norm_num⟩, p := 681493, hp := Block54784.hp681493, r := 241953, t := 520268, hrt := by decide, hc1 := Block54784.hc1681493, hpExp := Block54784.hpExp681493, ht := by decide },
  { original := ⟨54975, by norm_num⟩, p := 681523, hp := Block54784.hp681523, r := 60607, t := 47253, hrt := by decide, hc1 := Block54784.hc1681523, hpExp := Block54784.hpExp681523, ht := by decide },
  { original := ⟨54976, by norm_num⟩, p := 681539, hp := Block54784.hp681539, r := 632483, t := 328285, hrt := by decide, hc1 := Block54784.hc1681539, hpExp := Block54784.hpExp681539, ht := by decide },
  { original := ⟨54977, by norm_num⟩, p := 681557, hp := Block54784.hp681557, r := 260230, t := 451145, hrt := by decide, hc1 := Block54784.hc1681557, hpExp := Block54784.hpExp681557, ht := by decide },
  { original := ⟨54978, by norm_num⟩, p := 681557, hp := Block54784.hp681557, r := 420180, t := 595117, hrt := by decide, hc1 := Block54784.hc1681557, hpExp := Block54784.hpExp681557, ht := by decide },
  { original := ⟨54979, by norm_num⟩, p := 681557, hp := Block54784.hp681557, r := 428407, t := 316852, hrt := by decide, hc1 := Block54784.hc1681557, hpExp := Block54784.hpExp681557, ht := by decide },
  { original := ⟨54980, by norm_num⟩, p := 681589, hp := Block54784.hp681589, r := 539729, t := 101058, hrt := by decide, hc1 := Block54784.hc1681589, hpExp := Block54784.hpExp681589, ht := by decide },
  { original := ⟨54981, by norm_num⟩, p := 681589, hp := Block54784.hp681589, r := 646052, t := 528940, hrt := by decide, hc1 := Block54784.hc1681589, hpExp := Block54784.hpExp681589, ht := by decide },
  { original := ⟨54982, by norm_num⟩, p := 681589, hp := Block54784.hp681589, r := 658222, t := 51591, hrt := by decide, hc1 := Block54784.hc1681589, hpExp := Block54784.hpExp681589, ht := by decide },
  { original := ⟨54983, by norm_num⟩, p := 681613, hp := Block54784.hp681613, r := 22538, t := 229920, hrt := by decide, hc1 := Block54784.hc1681613, hpExp := Block54784.hpExp681613, ht := by decide },
  { original := ⟨54984, by norm_num⟩, p := 681613, hp := Block54784.hp681613, r := 187756, t := 280549, hrt := by decide, hc1 := Block54784.hc1681613, hpExp := Block54784.hpExp681613, ht := by decide },
  { original := ⟨54985, by norm_num⟩, p := 681613, hp := Block54784.hp681613, r := 497228, t := 171144, hrt := by decide, hc1 := Block54784.hc1681613, hpExp := Block54784.hpExp681613, ht := by decide },
  { original := ⟨54986, by norm_num⟩, p := 681631, hp := Block54784.hp681631, r := 62512, t := 325804, hrt := by decide, hc1 := Block54784.hc1681631, hpExp := Block54784.hpExp681631, ht := by decide },
  { original := ⟨54987, by norm_num⟩, p := 681647, hp := Block54784.hp681647, r := 357583, t := 309965, hrt := by decide, hc1 := Block54784.hc1681647, hpExp := Block54784.hpExp681647, ht := by decide },
  { original := ⟨54988, by norm_num⟩, p := 681647, hp := Block54784.hp681647, r := 491599, t := 665968, hrt := by decide, hc1 := Block54784.hc1681647, hpExp := Block54784.hpExp681647, ht := by decide },
  { original := ⟨54989, by norm_num⟩, p := 681647, hp := Block54784.hp681647, r := 639615, t := 387361, hrt := by decide, hc1 := Block54784.hc1681647, hpExp := Block54784.hpExp681647, ht := by decide },
  { original := ⟨54990, by norm_num⟩, p := 681673, hp := Block54784.hp681673, r := 266796, t := 326296, hrt := by decide, hc1 := Block54784.hc1681673, hpExp := Block54784.hpExp681673, ht := by decide },
  { original := ⟨54991, by norm_num⟩, p := 681673, hp := Block54784.hp681673, r := 371855, t := 465038, hrt := by decide, hc1 := Block54784.hc1681673, hpExp := Block54784.hpExp681673, ht := by decide },
  { original := ⟨54992, by norm_num⟩, p := 681673, hp := Block54784.hp681673, r := 428646, t := 572012, hrt := by decide, hc1 := Block54784.hc1681673, hpExp := Block54784.hpExp681673, ht := by decide },
  { original := ⟨54993, by norm_num⟩, p := 681677, hp := Block54784.hp681677, r := 400561, t := 331950, hrt := by decide, hc1 := Block54784.hc1681677, hpExp := Block54784.hpExp681677, ht := by decide },
  { original := ⟨54994, by norm_num⟩, p := 681719, hp := Block54784.hp681719, r := 415907, t := 67116, hrt := by decide, hc1 := Block54784.hc1681719, hpExp := Block54784.hpExp681719, ht := by decide },
  { original := ⟨54995, by norm_num⟩, p := 681763, hp := Block54784.hp681763, r := 440052, t := 110176, hrt := by decide, hc1 := Block54784.hc1681763, hpExp := Block54784.hpExp681763, ht := by decide },
  { original := ⟨54996, by norm_num⟩, p := 681773, hp := Block54784.hp681773, r := 391725, t := 345668, hrt := by decide, hc1 := Block54784.hc1681773, hpExp := Block54784.hpExp681773, ht := by decide },
  { original := ⟨54997, by norm_num⟩, p := 681809, hp := Block54784.hp681809, r := 174456, t := 207599, hrt := by decide, hc1 := Block54784.hc1681809, hpExp := Block54784.hpExp681809, ht := by decide },
  { original := ⟨54998, by norm_num⟩, p := 681809, hp := Block54784.hp681809, r := 228693, t := 593496, hrt := by decide, hc1 := Block54784.hc1681809, hpExp := Block54784.hpExp681809, ht := by decide },
  { original := ⟨54999, by norm_num⟩, p := 681809, hp := Block54784.hp681809, r := 586212, t := 562523, hrt := by decide, hc1 := Block54784.hc1681809, hpExp := Block54784.hpExp681809, ht := by decide },
  { original := ⟨55000, by norm_num⟩, p := 681823, hp := Block54784.hp681823, r := 101448, t := 242373, hrt := by decide, hc1 := Block54784.hc1681823, hpExp := Block54784.hpExp681823, ht := by decide },
  { original := ⟨55001, by norm_num⟩, p := 681839, hp := Block54784.hp681839, r := 14480, t := 528283, hrt := by decide, hc1 := Block54784.hc1681839, hpExp := Block54784.hpExp681839, ht := by decide },
  { original := ⟨55002, by norm_num⟩, p := 681883, hp := Block54784.hp681883, r := 112968, t := 614141, hrt := by decide, hc1 := Block54784.hc1681883, hpExp := Block54784.hpExp681883, ht := by decide },
  { original := ⟨55003, by norm_num⟩, p := 681883, hp := Block54784.hp681883, r := 345563, t := 60219, hrt := by decide, hc1 := Block54784.hc1681883, hpExp := Block54784.hpExp681883, ht := by decide },
  { original := ⟨55004, by norm_num⟩, p := 681883, hp := Block54784.hp681883, r := 608717, t := 7523, hrt := by decide, hc1 := Block54784.hc1681883, hpExp := Block54784.hpExp681883, ht := by decide },
  { original := ⟨55005, by norm_num⟩, p := 681899, hp := Block54784.hp681899, r := 554789, t := 101275, hrt := by decide, hc1 := Block54784.hc1681899, hpExp := Block54784.hpExp681899, ht := by decide },
  { original := ⟨55006, by norm_num⟩, p := 681913, hp := Block54784.hp681913, r := 404707, t := 554423, hrt := by decide, hc1 := Block54784.hc1681913, hpExp := Block54784.hpExp681913, ht := by decide },
  { original := ⟨55007, by norm_num⟩, p := 681931, hp := Block54784.hp681931, r := 209261, t := 602913, hrt := by decide, hc1 := Block54784.hc1681931, hpExp := Block54784.hpExp681931, ht := by decide },
  { original := ⟨55008, by norm_num⟩, p := 681943, hp := Block54784.hp681943, r := 680492, t := 679029, hrt := by decide, hc1 := Block54784.hc1681943, hpExp := Block54784.hpExp681943, ht := by decide },
  { original := ⟨55009, by norm_num⟩, p := 681949, hp := Block54784.hp681949, r := 112080, t := 251202, hrt := by decide, hc1 := Block54784.hc1681949, hpExp := Block54784.hpExp681949, ht := by decide },
  { original := ⟨55010, by norm_num⟩, p := 681949, hp := Block54784.hp681949, r := 163391, t := 410912, hrt := by decide, hc1 := Block54784.hc1681949, hpExp := Block54784.hpExp681949, ht := by decide },
  { original := ⟨55011, by norm_num⟩, p := 681949, hp := Block54784.hp681949, r := 366971, t := 19835, hrt := by decide, hc1 := Block54784.hc1681949, hpExp := Block54784.hpExp681949, ht := by decide },
  { original := ⟨55012, by norm_num⟩, p := 681971, hp := Block54784.hp681971, r := 630215, t := 465195, hrt := by decide, hc1 := Block54784.hc1681971, hpExp := Block54784.hpExp681971, ht := by decide },
  { original := ⟨55013, by norm_num⟩, p := 681979, hp := Block54784.hp681979, r := 85663, t := 145670, hrt := by decide, hc1 := Block54784.hc1681979, hpExp := Block54784.hpExp681979, ht := by decide },
  { original := ⟨55014, by norm_num⟩, p := 681979, hp := Block54784.hp681979, r := 137729, t := 103196, hrt := by decide, hc1 := Block54784.hc1681979, hpExp := Block54784.hpExp681979, ht := by decide },
  { original := ⟨55015, by norm_num⟩, p := 681979, hp := Block54784.hp681979, r := 499260, t := 433113, hrt := by decide, hc1 := Block54784.hc1681979, hpExp := Block54784.hpExp681979, ht := by decide },
  { original := ⟨55016, by norm_num⟩, p := 681983, hp := Block54784.hp681983, r := 21041, t := 491182, hrt := by decide, hc1 := Block54784.hc1681983, hpExp := Block54784.hpExp681983, ht := by decide },
  { original := ⟨55017, by norm_num⟩, p := 681983, hp := Block54784.hp681983, r := 275606, t := 150966, hrt := by decide, hc1 := Block54784.hc1681983, hpExp := Block54784.hpExp681983, ht := by decide },
  { original := ⟨55018, by norm_num⟩, p := 681983, hp := Block54784.hp681983, r := 415815, t := 39835, hrt := by decide, hc1 := Block54784.hc1681983, hpExp := Block54784.hpExp681983, ht := by decide },
  { original := ⟨55019, by norm_num⟩, p := 682001, hp := Block54784.hp682001, r := 638765, t := 165821, hrt := by decide, hc1 := Block54784.hc1682001, hpExp := Block54784.hpExp682001, ht := by decide },
  { original := ⟨55020, by norm_num⟩, p := 682079, hp := Block54784.hp682079, r := 250939, t := 214843, hrt := by decide, hc1 := Block54784.hc1682079, hpExp := Block54784.hpExp682079, ht := by decide },
  { original := ⟨55021, by norm_num⟩, p := 682079, hp := Block54784.hp682079, r := 353278, t := 274857, hrt := by decide, hc1 := Block54784.hc1682079, hpExp := Block54784.hpExp682079, ht := by decide },
  { original := ⟨55022, by norm_num⟩, p := 682079, hp := Block54784.hp682079, r := 406843, t := 192379, hrt := by decide, hc1 := Block54784.hc1682079, hpExp := Block54784.hpExp682079, ht := by decide },
  { original := ⟨55023, by norm_num⟩, p := 682141, hp := Block54784.hp682141, r := 540029, t := 534365, hrt := by decide, hc1 := Block54784.hc1682141, hpExp := Block54784.hpExp682141, ht := by decide },
  { original := ⟨55024, by norm_num⟩, p := 682147, hp := Block54784.hp682147, r := 320191, t := 193248, hrt := by decide, hc1 := Block54784.hc1682147, hpExp := Block54784.hpExp682147, ht := by decide },
  { original := ⟨55025, by norm_num⟩, p := 682151, hp := Block54784.hp682151, r := 16300, t := 209760, hrt := by decide, hc1 := Block54784.hc1682151, hpExp := Block54784.hpExp682151, ht := by decide },
  { original := ⟨55026, by norm_num⟩, p := 682153, hp := Block54784.hp682153, r := 537055, t := 529335, hrt := by decide, hc1 := Block54784.hc1682153, hpExp := Block54784.hpExp682153, ht := by decide },
  { original := ⟨55027, by norm_num⟩, p := 682183, hp := Block54784.hp682183, r := 380239, t := 441995, hrt := by decide, hc1 := Block54784.hc1682183, hpExp := Block54784.hpExp682183, ht := by decide },
  { original := ⟨55028, by norm_num⟩, p := 682219, hp := Block54784.hp682219, r := 269301, t := 225725, hrt := by decide, hc1 := Block54784.hc1682219, hpExp := Block54784.hpExp682219, ht := by decide },
  { original := ⟨55029, by norm_num⟩, p := 682229, hp := Block54784.hp682229, r := 57515, t := 613106, hrt := by decide, hc1 := Block54784.hc1682229, hpExp := Block54784.hpExp682229, ht := by decide },
  { original := ⟨55030, by norm_num⟩, p := 682237, hp := Block54784.hp682237, r := 470726, t := 308413, hrt := by decide, hc1 := Block54784.hc1682237, hpExp := Block54784.hpExp682237, ht := by decide },
  { original := ⟨55031, by norm_num⟩, p := 682247, hp := Block54784.hp682247, r := 71512, t := 426084, hrt := by decide, hc1 := Block54784.hc1682247, hpExp := Block54784.hpExp682247, ht := by decide },
  { original := ⟨55032, by norm_num⟩, p := 682277, hp := Block54784.hp682277, r := 210884, t := 477056, hrt := by decide, hc1 := Block54784.hc1682277, hpExp := Block54784.hpExp682277, ht := by decide },
  { original := ⟨55033, by norm_num⟩, p := 682289, hp := Block54784.hp682289, r := 655877, t := 631670, hrt := by decide, hc1 := Block54784.hc1682289, hpExp := Block54784.hpExp682289, ht := by decide },
  { original := ⟨55034, by norm_num⟩, p := 682303, hp := Block54784.hp682303, r := 644904, t := 675532, hrt := by decide, hc1 := Block54784.hc1682303, hpExp := Block54784.hpExp682303, ht := by decide },
  { original := ⟨55035, by norm_num⟩, p := 682307, hp := Block54784.hp682307, r := 181000, t := 22220, hrt := by decide, hc1 := Block54784.hc1682307, hpExp := Block54784.hpExp682307, ht := by decide },
  { original := ⟨55036, by norm_num⟩, p := 682307, hp := Block54784.hp682307, r := 244087, t := 545209, hrt := by decide, hc1 := Block54784.hc1682307, hpExp := Block54784.hpExp682307, ht := by decide },
  { original := ⟨55037, by norm_num⟩, p := 682307, hp := Block54784.hp682307, r := 611309, t := 114878, hrt := by decide, hc1 := Block54784.hc1682307, hpExp := Block54784.hpExp682307, ht := by decide },
  { original := ⟨55038, by norm_num⟩, p := 682321, hp := Block54784.hp682321, r := 511112, t := 536546, hrt := by decide, hc1 := Block54784.hc1682321, hpExp := Block54784.hpExp682321, ht := by decide },
  { original := ⟨55039, by norm_num⟩, p := 682327, hp := Block54784.hp682327, r := 401780, t := 139608, hrt := by decide, hc1 := Block54784.hc1682327, hpExp := Block54784.hpExp682327, ht := by decide },
  { original := ⟨55040, by norm_num⟩, p := 682337, hp := Block54784.hp682337, r := 266428, t := 59015, hrt := by decide, hc1 := Block54784.hc1682337, hpExp := Block54784.hpExp682337, ht := by decide },
  { original := ⟨55041, by norm_num⟩, p := 682361, hp := Block54784.hp682361, r := 376021, t := 11396, hrt := by decide, hc1 := Block54784.hc1682361, hpExp := Block54784.hpExp682361, ht := by decide },
  { original := ⟨55042, by norm_num⟩, p := 682373, hp := Block54784.hp682373, r := 253583, t := 339585, hrt := by decide, hc1 := Block54784.hc1682373, hpExp := Block54784.hpExp682373, ht := by decide },
  { original := ⟨55043, by norm_num⟩, p := 682373, hp := Block54784.hp682373, r := 322462, t := 124788, hrt := by decide, hc1 := Block54784.hc1682373, hpExp := Block54784.hpExp682373, ht := by decide },
  { original := ⟨55044, by norm_num⟩, p := 682373, hp := Block54784.hp682373, r := 448268, t := 218000, hrt := by decide, hc1 := Block54784.hc1682373, hpExp := Block54784.hpExp682373, ht := by decide },
  { original := ⟨55045, by norm_num⟩, p := 682417, hp := Block54784.hp682417, r := 260256, t := 213316, hrt := by decide, hc1 := Block54784.hc1682417, hpExp := Block54784.hpExp682417, ht := by decide },
  { original := ⟨55046, by norm_num⟩, p := 682417, hp := Block54784.hp682417, r := 473843, t := 662018, hrt := by decide, hc1 := Block54784.hc1682417, hpExp := Block54784.hpExp682417, ht := by decide },
  { original := ⟨55047, by norm_num⟩, p := 682417, hp := Block54784.hp682417, r := 681293, t := 489500, hrt := by decide, hc1 := Block54784.hc1682417, hpExp := Block54784.hpExp682417, ht := by decide },
  { original := ⟨55048, by norm_num⟩, p := 682421, hp := Block54784.hp682421, r := 42398, t := 345600, hrt := by decide, hc1 := Block54784.hc1682421, hpExp := Block54784.hpExp682421, ht := by decide },
  { original := ⟨55049, by norm_num⟩, p := 682421, hp := Block54784.hp682421, r := 199617, t := 383752, hrt := by decide, hc1 := Block54784.hc1682421, hpExp := Block54784.hpExp682421, ht := by decide },
  { original := ⟨55050, by norm_num⟩, p := 682421, hp := Block54784.hp682421, r := 447144, t := 635490, hrt := by decide, hc1 := Block54784.hc1682421, hpExp := Block54784.hpExp682421, ht := by decide },
  { original := ⟨55051, by norm_num⟩, p := 682427, hp := Block54784.hp682427, r := 111694, t := 598756, hrt := by decide, hc1 := Block54784.hc1682427, hpExp := Block54784.hpExp682427, ht := by decide },
  { original := ⟨55052, by norm_num⟩, p := 682427, hp := Block54784.hp682427, r := 144553, t := 347210, hrt := by decide, hc1 := Block54784.hc1682427, hpExp := Block54784.hpExp682427, ht := by decide },
  { original := ⟨55053, by norm_num⟩, p := 682427, hp := Block54784.hp682427, r := 260180, t := 418888, hrt := by decide, hc1 := Block54784.hc1682427, hpExp := Block54784.hpExp682427, ht := by decide },
  { original := ⟨55054, by norm_num⟩, p := 682439, hp := Block54784.hp682439, r := 266484, t := 135753, hrt := by decide, hc1 := Block54784.hc1682439, hpExp := Block54784.hpExp682439, ht := by decide },
  { original := ⟨55055, by norm_num⟩, p := 682447, hp := Block54784.hp682447, r := 285154, t := 569656, hrt := by decide, hc1 := Block54784.hc1682447, hpExp := Block54784.hpExp682447, ht := by decide },
  { original := ⟨55056, by norm_num⟩, p := 682463, hp := Block54784.hp682463, r := 33434, t := 662329, hrt := by decide, hc1 := Block54784.hc1682463, hpExp := Block54784.hpExp682463, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime54784 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert54784 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert54784_original : CertSeq 54784 cert54784 := by intro i; fin_cases i <;> rfl

theorem cert54784_rawRoot (i : Fin 256) : rawEval (cert54784 i).p (cert54784 i).r = 0 := by
  exact cert_rawRoot (cert54784 i)

@[simp] theorem prime54784_absNorm (i : Fin 256) :
    (prime54784 i).asIdeal.absNorm = (cert54784 i).p := by
  simp [prime54784]

@[simp] theorem prime54784_inertiaDeg (i : Fin 256) :
    (prime54784 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime54784]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert54784_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert54784_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime54784_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime54784_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
