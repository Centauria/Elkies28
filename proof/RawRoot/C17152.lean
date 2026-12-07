import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block17152
theorem hp189019 : Nat.Prime 189019 := by norm_num
theorem hc1189019 : (K28Cubic.c1 : ZMod 189019) ≠ 0 := by decide
theorem hpExp189019 : ¬ 189019 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 189019 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp189043 : Nat.Prime 189043 := by norm_num
theorem hc1189043 : (K28Cubic.c1 : ZMod 189043) ≠ 0 := by decide
theorem hpExp189043 : ¬ 189043 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 189043 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp189061 : Nat.Prime 189061 := by norm_num
theorem hc1189061 : (K28Cubic.c1 : ZMod 189061) ≠ 0 := by decide
theorem hpExp189061 : ¬ 189061 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 189061 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp189067 : Nat.Prime 189067 := by norm_num
theorem hc1189067 : (K28Cubic.c1 : ZMod 189067) ≠ 0 := by decide
theorem hpExp189067 : ¬ 189067 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 189067 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp189149 : Nat.Prime 189149 := by norm_num
theorem hc1189149 : (K28Cubic.c1 : ZMod 189149) ≠ 0 := by decide
theorem hpExp189149 : ¬ 189149 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 189149 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp189169 : Nat.Prime 189169 := by norm_num
theorem hc1189169 : (K28Cubic.c1 : ZMod 189169) ≠ 0 := by decide
theorem hpExp189169 : ¬ 189169 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 189169 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp189199 : Nat.Prime 189199 := by norm_num
theorem hc1189199 : (K28Cubic.c1 : ZMod 189199) ≠ 0 := by decide
theorem hpExp189199 : ¬ 189199 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 189199 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp189229 : Nat.Prime 189229 := by norm_num
theorem hc1189229 : (K28Cubic.c1 : ZMod 189229) ≠ 0 := by decide
theorem hpExp189229 : ¬ 189229 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 189229 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp189251 : Nat.Prime 189251 := by norm_num
theorem hc1189251 : (K28Cubic.c1 : ZMod 189251) ≠ 0 := by decide
theorem hpExp189251 : ¬ 189251 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 189251 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp189253 : Nat.Prime 189253 := by norm_num
theorem hc1189253 : (K28Cubic.c1 : ZMod 189253) ≠ 0 := by decide
theorem hpExp189253 : ¬ 189253 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 189253 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp189271 : Nat.Prime 189271 := by norm_num
theorem hc1189271 : (K28Cubic.c1 : ZMod 189271) ≠ 0 := by decide
theorem hpExp189271 : ¬ 189271 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 189271 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp189311 : Nat.Prime 189311 := by norm_num
theorem hc1189311 : (K28Cubic.c1 : ZMod 189311) ≠ 0 := by decide
theorem hpExp189311 : ¬ 189311 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 189311 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp189349 : Nat.Prime 189349 := by norm_num
theorem hc1189349 : (K28Cubic.c1 : ZMod 189349) ≠ 0 := by decide
theorem hpExp189349 : ¬ 189349 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 189349 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp189353 : Nat.Prime 189353 := by norm_num
theorem hc1189353 : (K28Cubic.c1 : ZMod 189353) ≠ 0 := by decide
theorem hpExp189353 : ¬ 189353 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 189353 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp189361 : Nat.Prime 189361 := by norm_num
theorem hc1189361 : (K28Cubic.c1 : ZMod 189361) ≠ 0 := by decide
theorem hpExp189361 : ¬ 189361 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 189361 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp189377 : Nat.Prime 189377 := by norm_num
theorem hc1189377 : (K28Cubic.c1 : ZMod 189377) ≠ 0 := by decide
theorem hpExp189377 : ¬ 189377 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 189377 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp189389 : Nat.Prime 189389 := by norm_num
theorem hc1189389 : (K28Cubic.c1 : ZMod 189389) ≠ 0 := by decide
theorem hpExp189389 : ¬ 189389 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 189389 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp189407 : Nat.Prime 189407 := by norm_num
theorem hc1189407 : (K28Cubic.c1 : ZMod 189407) ≠ 0 := by decide
theorem hpExp189407 : ¬ 189407 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 189407 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp189421 : Nat.Prime 189421 := by norm_num
theorem hc1189421 : (K28Cubic.c1 : ZMod 189421) ≠ 0 := by decide
theorem hpExp189421 : ¬ 189421 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 189421 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp189463 : Nat.Prime 189463 := by norm_num
theorem hc1189463 : (K28Cubic.c1 : ZMod 189463) ≠ 0 := by decide
theorem hpExp189463 : ¬ 189463 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 189463 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp189467 : Nat.Prime 189467 := by norm_num
theorem hc1189467 : (K28Cubic.c1 : ZMod 189467) ≠ 0 := by decide
theorem hpExp189467 : ¬ 189467 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 189467 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp189473 : Nat.Prime 189473 := by norm_num
theorem hc1189473 : (K28Cubic.c1 : ZMod 189473) ≠ 0 := by decide
theorem hpExp189473 : ¬ 189473 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 189473 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp189491 : Nat.Prime 189491 := by norm_num
theorem hc1189491 : (K28Cubic.c1 : ZMod 189491) ≠ 0 := by decide
theorem hpExp189491 : ¬ 189491 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 189491 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp189493 : Nat.Prime 189493 := by norm_num
theorem hc1189493 : (K28Cubic.c1 : ZMod 189493) ≠ 0 := by decide
theorem hpExp189493 : ¬ 189493 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 189493 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp189509 : Nat.Prime 189509 := by norm_num
theorem hc1189509 : (K28Cubic.c1 : ZMod 189509) ≠ 0 := by decide
theorem hpExp189509 : ¬ 189509 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 189509 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp189529 : Nat.Prime 189529 := by norm_num
theorem hc1189529 : (K28Cubic.c1 : ZMod 189529) ≠ 0 := by decide
theorem hpExp189529 : ¬ 189529 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 189529 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp189547 : Nat.Prime 189547 := by norm_num
theorem hc1189547 : (K28Cubic.c1 : ZMod 189547) ≠ 0 := by decide
theorem hpExp189547 : ¬ 189547 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 189547 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp189583 : Nat.Prime 189583 := by norm_num
theorem hc1189583 : (K28Cubic.c1 : ZMod 189583) ≠ 0 := by decide
theorem hpExp189583 : ¬ 189583 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 189583 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp189593 : Nat.Prime 189593 := by norm_num
theorem hc1189593 : (K28Cubic.c1 : ZMod 189593) ≠ 0 := by decide
theorem hpExp189593 : ¬ 189593 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 189593 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp189599 : Nat.Prime 189599 := by norm_num
theorem hc1189599 : (K28Cubic.c1 : ZMod 189599) ≠ 0 := by decide
theorem hpExp189599 : ¬ 189599 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 189599 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp189613 : Nat.Prime 189613 := by norm_num
theorem hc1189613 : (K28Cubic.c1 : ZMod 189613) ≠ 0 := by decide
theorem hpExp189613 : ¬ 189613 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 189613 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp189617 : Nat.Prime 189617 := by norm_num
theorem hc1189617 : (K28Cubic.c1 : ZMod 189617) ≠ 0 := by decide
theorem hpExp189617 : ¬ 189617 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 189617 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp189619 : Nat.Prime 189619 := by norm_num
theorem hc1189619 : (K28Cubic.c1 : ZMod 189619) ≠ 0 := by decide
theorem hpExp189619 : ¬ 189619 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 189619 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp189643 : Nat.Prime 189643 := by norm_num
theorem hc1189643 : (K28Cubic.c1 : ZMod 189643) ≠ 0 := by decide
theorem hpExp189643 : ¬ 189643 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 189643 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp189653 : Nat.Prime 189653 := by norm_num
theorem hc1189653 : (K28Cubic.c1 : ZMod 189653) ≠ 0 := by decide
theorem hpExp189653 : ¬ 189653 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 189653 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp189671 : Nat.Prime 189671 := by norm_num
theorem hc1189671 : (K28Cubic.c1 : ZMod 189671) ≠ 0 := by decide
theorem hpExp189671 : ¬ 189671 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 189671 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp189691 : Nat.Prime 189691 := by norm_num
theorem hc1189691 : (K28Cubic.c1 : ZMod 189691) ≠ 0 := by decide
theorem hpExp189691 : ¬ 189691 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 189691 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp189697 : Nat.Prime 189697 := by norm_num
theorem hc1189697 : (K28Cubic.c1 : ZMod 189697) ≠ 0 := by decide
theorem hpExp189697 : ¬ 189697 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 189697 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp189701 : Nat.Prime 189701 := by norm_num
theorem hc1189701 : (K28Cubic.c1 : ZMod 189701) ≠ 0 := by decide
theorem hpExp189701 : ¬ 189701 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 189701 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp189743 : Nat.Prime 189743 := by norm_num
theorem hc1189743 : (K28Cubic.c1 : ZMod 189743) ≠ 0 := by decide
theorem hpExp189743 : ¬ 189743 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 189743 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp189757 : Nat.Prime 189757 := by norm_num
theorem hc1189757 : (K28Cubic.c1 : ZMod 189757) ≠ 0 := by decide
theorem hpExp189757 : ¬ 189757 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 189757 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp189799 : Nat.Prime 189799 := by norm_num
theorem hc1189799 : (K28Cubic.c1 : ZMod 189799) ≠ 0 := by decide
theorem hpExp189799 : ¬ 189799 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 189799 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp189817 : Nat.Prime 189817 := by norm_num
theorem hc1189817 : (K28Cubic.c1 : ZMod 189817) ≠ 0 := by decide
theorem hpExp189817 : ¬ 189817 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 189817 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp189823 : Nat.Prime 189823 := by norm_num
theorem hc1189823 : (K28Cubic.c1 : ZMod 189823) ≠ 0 := by decide
theorem hpExp189823 : ¬ 189823 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 189823 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp189877 : Nat.Prime 189877 := by norm_num
theorem hc1189877 : (K28Cubic.c1 : ZMod 189877) ≠ 0 := by decide
theorem hpExp189877 : ¬ 189877 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 189877 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp189887 : Nat.Prime 189887 := by norm_num
theorem hc1189887 : (K28Cubic.c1 : ZMod 189887) ≠ 0 := by decide
theorem hpExp189887 : ¬ 189887 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 189887 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp189901 : Nat.Prime 189901 := by norm_num
theorem hc1189901 : (K28Cubic.c1 : ZMod 189901) ≠ 0 := by decide
theorem hpExp189901 : ¬ 189901 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 189901 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp189913 : Nat.Prime 189913 := by norm_num
theorem hc1189913 : (K28Cubic.c1 : ZMod 189913) ≠ 0 := by decide
theorem hpExp189913 : ¬ 189913 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 189913 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp189949 : Nat.Prime 189949 := by norm_num
theorem hc1189949 : (K28Cubic.c1 : ZMod 189949) ≠ 0 := by decide
theorem hpExp189949 : ¬ 189949 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 189949 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp189967 : Nat.Prime 189967 := by norm_num
theorem hc1189967 : (K28Cubic.c1 : ZMod 189967) ≠ 0 := by decide
theorem hpExp189967 : ¬ 189967 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 189967 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp189989 : Nat.Prime 189989 := by norm_num
theorem hc1189989 : (K28Cubic.c1 : ZMod 189989) ≠ 0 := by decide
theorem hpExp189989 : ¬ 189989 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 189989 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp190031 : Nat.Prime 190031 := by norm_num
theorem hc1190031 : (K28Cubic.c1 : ZMod 190031) ≠ 0 := by decide
theorem hpExp190031 : ¬ 190031 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 190031 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp190051 : Nat.Prime 190051 := by norm_num
theorem hc1190051 : (K28Cubic.c1 : ZMod 190051) ≠ 0 := by decide
theorem hpExp190051 : ¬ 190051 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 190051 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp190063 : Nat.Prime 190063 := by norm_num
theorem hc1190063 : (K28Cubic.c1 : ZMod 190063) ≠ 0 := by decide
theorem hpExp190063 : ¬ 190063 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 190063 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp190093 : Nat.Prime 190093 := by norm_num
theorem hc1190093 : (K28Cubic.c1 : ZMod 190093) ≠ 0 := by decide
theorem hpExp190093 : ¬ 190093 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 190093 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp190097 : Nat.Prime 190097 := by norm_num
theorem hc1190097 : (K28Cubic.c1 : ZMod 190097) ≠ 0 := by decide
theorem hpExp190097 : ¬ 190097 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 190097 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp190129 : Nat.Prime 190129 := by norm_num
theorem hc1190129 : (K28Cubic.c1 : ZMod 190129) ≠ 0 := by decide
theorem hpExp190129 : ¬ 190129 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 190129 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp190147 : Nat.Prime 190147 := by norm_num
theorem hc1190147 : (K28Cubic.c1 : ZMod 190147) ≠ 0 := by decide
theorem hpExp190147 : ¬ 190147 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 190147 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp190181 : Nat.Prime 190181 := by norm_num
theorem hc1190181 : (K28Cubic.c1 : ZMod 190181) ≠ 0 := by decide
theorem hpExp190181 : ¬ 190181 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 190181 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp190243 : Nat.Prime 190243 := by norm_num
theorem hc1190243 : (K28Cubic.c1 : ZMod 190243) ≠ 0 := by decide
theorem hpExp190243 : ¬ 190243 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 190243 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp190271 : Nat.Prime 190271 := by norm_num
theorem hc1190271 : (K28Cubic.c1 : ZMod 190271) ≠ 0 := by decide
theorem hpExp190271 : ¬ 190271 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 190271 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp190297 : Nat.Prime 190297 := by norm_num
theorem hc1190297 : (K28Cubic.c1 : ZMod 190297) ≠ 0 := by decide
theorem hpExp190297 : ¬ 190297 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 190297 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp190301 : Nat.Prime 190301 := by norm_num
theorem hc1190301 : (K28Cubic.c1 : ZMod 190301) ≠ 0 := by decide
theorem hpExp190301 : ¬ 190301 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 190301 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp190321 : Nat.Prime 190321 := by norm_num
theorem hc1190321 : (K28Cubic.c1 : ZMod 190321) ≠ 0 := by decide
theorem hpExp190321 : ¬ 190321 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 190321 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp190331 : Nat.Prime 190331 := by norm_num
theorem hc1190331 : (K28Cubic.c1 : ZMod 190331) ≠ 0 := by decide
theorem hpExp190331 : ¬ 190331 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 190331 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp190339 : Nat.Prime 190339 := by norm_num
theorem hc1190339 : (K28Cubic.c1 : ZMod 190339) ≠ 0 := by decide
theorem hpExp190339 : ¬ 190339 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 190339 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp190357 : Nat.Prime 190357 := by norm_num
theorem hc1190357 : (K28Cubic.c1 : ZMod 190357) ≠ 0 := by decide
theorem hpExp190357 : ¬ 190357 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 190357 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp190369 : Nat.Prime 190369 := by norm_num
theorem hc1190369 : (K28Cubic.c1 : ZMod 190369) ≠ 0 := by decide
theorem hpExp190369 : ¬ 190369 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 190369 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp190391 : Nat.Prime 190391 := by norm_num
theorem hc1190391 : (K28Cubic.c1 : ZMod 190391) ≠ 0 := by decide
theorem hpExp190391 : ¬ 190391 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 190391 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp190403 : Nat.Prime 190403 := by norm_num
theorem hc1190403 : (K28Cubic.c1 : ZMod 190403) ≠ 0 := by decide
theorem hpExp190403 : ¬ 190403 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 190403 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp190507 : Nat.Prime 190507 := by norm_num
theorem hc1190507 : (K28Cubic.c1 : ZMod 190507) ≠ 0 := by decide
theorem hpExp190507 : ¬ 190507 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 190507 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp190529 : Nat.Prime 190529 := by norm_num
theorem hc1190529 : (K28Cubic.c1 : ZMod 190529) ≠ 0 := by decide
theorem hpExp190529 : ¬ 190529 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 190529 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp190543 : Nat.Prime 190543 := by norm_num
theorem hc1190543 : (K28Cubic.c1 : ZMod 190543) ≠ 0 := by decide
theorem hpExp190543 : ¬ 190543 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 190543 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp190573 : Nat.Prime 190573 := by norm_num
theorem hc1190573 : (K28Cubic.c1 : ZMod 190573) ≠ 0 := by decide
theorem hpExp190573 : ¬ 190573 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 190573 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp190583 : Nat.Prime 190583 := by norm_num
theorem hc1190583 : (K28Cubic.c1 : ZMod 190583) ≠ 0 := by decide
theorem hpExp190583 : ¬ 190583 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 190583 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp190591 : Nat.Prime 190591 := by norm_num
theorem hc1190591 : (K28Cubic.c1 : ZMod 190591) ≠ 0 := by decide
theorem hpExp190591 : ¬ 190591 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 190591 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp190607 : Nat.Prime 190607 := by norm_num
theorem hc1190607 : (K28Cubic.c1 : ZMod 190607) ≠ 0 := by decide
theorem hpExp190607 : ¬ 190607 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 190607 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp190633 : Nat.Prime 190633 := by norm_num
theorem hc1190633 : (K28Cubic.c1 : ZMod 190633) ≠ 0 := by decide
theorem hpExp190633 : ¬ 190633 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 190633 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp190699 : Nat.Prime 190699 := by norm_num
theorem hc1190699 : (K28Cubic.c1 : ZMod 190699) ≠ 0 := by decide
theorem hpExp190699 : ¬ 190699 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 190699 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp190763 : Nat.Prime 190763 := by norm_num
theorem hc1190763 : (K28Cubic.c1 : ZMod 190763) ≠ 0 := by decide
theorem hpExp190763 : ¬ 190763 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 190763 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp190769 : Nat.Prime 190769 := by norm_num
theorem hc1190769 : (K28Cubic.c1 : ZMod 190769) ≠ 0 := by decide
theorem hpExp190769 : ¬ 190769 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 190769 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp190807 : Nat.Prime 190807 := by norm_num
theorem hc1190807 : (K28Cubic.c1 : ZMod 190807) ≠ 0 := by decide
theorem hpExp190807 : ¬ 190807 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 190807 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp190811 : Nat.Prime 190811 := by norm_num
theorem hc1190811 : (K28Cubic.c1 : ZMod 190811) ≠ 0 := by decide
theorem hpExp190811 : ¬ 190811 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 190811 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp190829 : Nat.Prime 190829 := by norm_num
theorem hc1190829 : (K28Cubic.c1 : ZMod 190829) ≠ 0 := by decide
theorem hpExp190829 : ¬ 190829 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 190829 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp190871 : Nat.Prime 190871 := by norm_num
theorem hc1190871 : (K28Cubic.c1 : ZMod 190871) ≠ 0 := by decide
theorem hpExp190871 : ¬ 190871 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 190871 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp190889 : Nat.Prime 190889 := by norm_num
theorem hc1190889 : (K28Cubic.c1 : ZMod 190889) ≠ 0 := by decide
theorem hpExp190889 : ¬ 190889 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 190889 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp190901 : Nat.Prime 190901 := by norm_num
theorem hc1190901 : (K28Cubic.c1 : ZMod 190901) ≠ 0 := by decide
theorem hpExp190901 : ¬ 190901 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 190901 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp190913 : Nat.Prime 190913 := by norm_num
theorem hc1190913 : (K28Cubic.c1 : ZMod 190913) ≠ 0 := by decide
theorem hpExp190913 : ¬ 190913 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 190913 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp190921 : Nat.Prime 190921 := by norm_num
theorem hc1190921 : (K28Cubic.c1 : ZMod 190921) ≠ 0 := by decide
theorem hpExp190921 : ¬ 190921 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 190921 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp190979 : Nat.Prime 190979 := by norm_num
theorem hc1190979 : (K28Cubic.c1 : ZMod 190979) ≠ 0 := by decide
theorem hpExp190979 : ¬ 190979 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 190979 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp190997 : Nat.Prime 190997 := by norm_num
theorem hc1190997 : (K28Cubic.c1 : ZMod 190997) ≠ 0 := by decide
theorem hpExp190997 : ¬ 190997 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 190997 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp191027 : Nat.Prime 191027 := by norm_num
theorem hc1191027 : (K28Cubic.c1 : ZMod 191027) ≠ 0 := by decide
theorem hpExp191027 : ¬ 191027 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 191027 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp191071 : Nat.Prime 191071 := by norm_num
theorem hc1191071 : (K28Cubic.c1 : ZMod 191071) ≠ 0 := by decide
theorem hpExp191071 : ¬ 191071 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 191071 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp191089 : Nat.Prime 191089 := by norm_num
theorem hc1191089 : (K28Cubic.c1 : ZMod 191089) ≠ 0 := by decide
theorem hpExp191089 : ¬ 191089 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 191089 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp191099 : Nat.Prime 191099 := by norm_num
theorem hc1191099 : (K28Cubic.c1 : ZMod 191099) ≠ 0 := by decide
theorem hpExp191099 : ¬ 191099 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 191099 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp191119 : Nat.Prime 191119 := by norm_num
theorem hc1191119 : (K28Cubic.c1 : ZMod 191119) ≠ 0 := by decide
theorem hpExp191119 : ¬ 191119 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 191119 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp191123 : Nat.Prime 191123 := by norm_num
theorem hc1191123 : (K28Cubic.c1 : ZMod 191123) ≠ 0 := by decide
theorem hpExp191123 : ¬ 191123 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 191123 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp191141 : Nat.Prime 191141 := by norm_num
theorem hc1191141 : (K28Cubic.c1 : ZMod 191141) ≠ 0 := by decide
theorem hpExp191141 : ¬ 191141 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 191141 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp191143 : Nat.Prime 191143 := by norm_num
theorem hc1191143 : (K28Cubic.c1 : ZMod 191143) ≠ 0 := by decide
theorem hpExp191143 : ¬ 191143 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 191143 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp191161 : Nat.Prime 191161 := by norm_num
theorem hc1191161 : (K28Cubic.c1 : ZMod 191161) ≠ 0 := by decide
theorem hpExp191161 : ¬ 191161 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 191161 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp191173 : Nat.Prime 191173 := by norm_num
theorem hc1191173 : (K28Cubic.c1 : ZMod 191173) ≠ 0 := by decide
theorem hpExp191173 : ¬ 191173 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 191173 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp191189 : Nat.Prime 191189 := by norm_num
theorem hc1191189 : (K28Cubic.c1 : ZMod 191189) ≠ 0 := by decide
theorem hpExp191189 : ¬ 191189 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 191189 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp191227 : Nat.Prime 191227 := by norm_num
theorem hc1191227 : (K28Cubic.c1 : ZMod 191227) ≠ 0 := by decide
theorem hpExp191227 : ¬ 191227 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 191227 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp191237 : Nat.Prime 191237 := by norm_num
theorem hc1191237 : (K28Cubic.c1 : ZMod 191237) ≠ 0 := by decide
theorem hpExp191237 : ¬ 191237 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 191237 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp191251 : Nat.Prime 191251 := by norm_num
theorem hc1191251 : (K28Cubic.c1 : ZMod 191251) ≠ 0 := by decide
theorem hpExp191251 : ¬ 191251 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 191251 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp191297 : Nat.Prime 191297 := by norm_num
theorem hc1191297 : (K28Cubic.c1 : ZMod 191297) ≠ 0 := by decide
theorem hpExp191297 : ¬ 191297 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 191297 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp191299 : Nat.Prime 191299 := by norm_num
theorem hc1191299 : (K28Cubic.c1 : ZMod 191299) ≠ 0 := by decide
theorem hpExp191299 : ¬ 191299 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 191299 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp191339 : Nat.Prime 191339 := by norm_num
theorem hc1191339 : (K28Cubic.c1 : ZMod 191339) ≠ 0 := by decide
theorem hpExp191339 : ¬ 191339 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 191339 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp191341 : Nat.Prime 191341 := by norm_num
theorem hc1191341 : (K28Cubic.c1 : ZMod 191341) ≠ 0 := by decide
theorem hpExp191341 : ¬ 191341 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 191341 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp191353 : Nat.Prime 191353 := by norm_num
theorem hc1191353 : (K28Cubic.c1 : ZMod 191353) ≠ 0 := by decide
theorem hpExp191353 : ¬ 191353 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 191353 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp191441 : Nat.Prime 191441 := by norm_num
theorem hc1191441 : (K28Cubic.c1 : ZMod 191441) ≠ 0 := by decide
theorem hpExp191441 : ¬ 191441 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 191441 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp191449 : Nat.Prime 191449 := by norm_num
theorem hc1191449 : (K28Cubic.c1 : ZMod 191449) ≠ 0 := by decide
theorem hpExp191449 : ¬ 191449 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 191449 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp191459 : Nat.Prime 191459 := by norm_num
theorem hc1191459 : (K28Cubic.c1 : ZMod 191459) ≠ 0 := by decide
theorem hpExp191459 : ¬ 191459 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 191459 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp191461 : Nat.Prime 191461 := by norm_num
theorem hc1191461 : (K28Cubic.c1 : ZMod 191461) ≠ 0 := by decide
theorem hpExp191461 : ¬ 191461 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 191461 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp191467 : Nat.Prime 191467 := by norm_num
theorem hc1191467 : (K28Cubic.c1 : ZMod 191467) ≠ 0 := by decide
theorem hpExp191467 : ¬ 191467 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 191467 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp191491 : Nat.Prime 191491 := by norm_num
theorem hc1191491 : (K28Cubic.c1 : ZMod 191491) ≠ 0 := by decide
theorem hpExp191491 : ¬ 191491 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 191491 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp191497 : Nat.Prime 191497 := by norm_num
theorem hc1191497 : (K28Cubic.c1 : ZMod 191497) ≠ 0 := by decide
theorem hpExp191497 : ¬ 191497 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 191497 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp191507 : Nat.Prime 191507 := by norm_num
theorem hc1191507 : (K28Cubic.c1 : ZMod 191507) ≠ 0 := by decide
theorem hpExp191507 : ¬ 191507 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 191507 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp191509 : Nat.Prime 191509 := by norm_num
theorem hc1191509 : (K28Cubic.c1 : ZMod 191509) ≠ 0 := by decide
theorem hpExp191509 : ¬ 191509 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 191509 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp191531 : Nat.Prime 191531 := by norm_num
theorem hc1191531 : (K28Cubic.c1 : ZMod 191531) ≠ 0 := by decide
theorem hpExp191531 : ¬ 191531 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 191531 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp191533 : Nat.Prime 191533 := by norm_num
theorem hc1191533 : (K28Cubic.c1 : ZMod 191533) ≠ 0 := by decide
theorem hpExp191533 : ¬ 191533 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 191533 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp191537 : Nat.Prime 191537 := by norm_num
theorem hc1191537 : (K28Cubic.c1 : ZMod 191537) ≠ 0 := by decide
theorem hpExp191537 : ¬ 191537 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 191537 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp191561 : Nat.Prime 191561 := by norm_num
theorem hc1191561 : (K28Cubic.c1 : ZMod 191561) ≠ 0 := by decide
theorem hpExp191561 : ¬ 191561 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 191561 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp191563 : Nat.Prime 191563 := by norm_num
theorem hc1191563 : (K28Cubic.c1 : ZMod 191563) ≠ 0 := by decide
theorem hpExp191563 : ¬ 191563 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 191563 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp191579 : Nat.Prime 191579 := by norm_num
theorem hc1191579 : (K28Cubic.c1 : ZMod 191579) ≠ 0 := by decide
theorem hpExp191579 : ¬ 191579 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 191579 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp191621 : Nat.Prime 191621 := by norm_num
theorem hc1191621 : (K28Cubic.c1 : ZMod 191621) ≠ 0 := by decide
theorem hpExp191621 : ¬ 191621 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 191621 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp191657 : Nat.Prime 191657 := by norm_num
theorem hc1191657 : (K28Cubic.c1 : ZMod 191657) ≠ 0 := by decide
theorem hpExp191657 : ¬ 191657 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 191657 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp191669 : Nat.Prime 191669 := by norm_num
theorem hc1191669 : (K28Cubic.c1 : ZMod 191669) ≠ 0 := by decide
theorem hpExp191669 : ¬ 191669 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 191669 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp191671 : Nat.Prime 191671 := by norm_num
theorem hc1191671 : (K28Cubic.c1 : ZMod 191671) ≠ 0 := by decide
theorem hpExp191671 : ¬ 191671 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 191671 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp191677 : Nat.Prime 191677 := by norm_num
theorem hc1191677 : (K28Cubic.c1 : ZMod 191677) ≠ 0 := by decide
theorem hpExp191677 : ¬ 191677 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 191677 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp191689 : Nat.Prime 191689 := by norm_num
theorem hc1191689 : (K28Cubic.c1 : ZMod 191689) ≠ 0 := by decide
theorem hpExp191689 : ¬ 191689 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 191689 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp191693 : Nat.Prime 191693 := by norm_num
theorem hc1191693 : (K28Cubic.c1 : ZMod 191693) ≠ 0 := by decide
theorem hpExp191693 : ¬ 191693 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 191693 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp191717 : Nat.Prime 191717 := by norm_num
theorem hc1191717 : (K28Cubic.c1 : ZMod 191717) ≠ 0 := by decide
theorem hpExp191717 : ¬ 191717 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 191717 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp191749 : Nat.Prime 191749 := by norm_num
theorem hc1191749 : (K28Cubic.c1 : ZMod 191749) ≠ 0 := by decide
theorem hpExp191749 : ¬ 191749 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 191749 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp191773 : Nat.Prime 191773 := by norm_num
theorem hc1191773 : (K28Cubic.c1 : ZMod 191773) ≠ 0 := by decide
theorem hpExp191773 : ¬ 191773 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 191773 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp191783 : Nat.Prime 191783 := by norm_num
theorem hc1191783 : (K28Cubic.c1 : ZMod 191783) ≠ 0 := by decide
theorem hpExp191783 : ¬ 191783 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 191783 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp191791 : Nat.Prime 191791 := by norm_num
theorem hc1191791 : (K28Cubic.c1 : ZMod 191791) ≠ 0 := by decide
theorem hpExp191791 : ¬ 191791 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 191791 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp191801 : Nat.Prime 191801 := by norm_num
theorem hc1191801 : (K28Cubic.c1 : ZMod 191801) ≠ 0 := by decide
theorem hpExp191801 : ¬ 191801 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 191801 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp191803 : Nat.Prime 191803 := by norm_num
theorem hc1191803 : (K28Cubic.c1 : ZMod 191803) ≠ 0 := by decide
theorem hpExp191803 : ¬ 191803 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 191803 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp191827 : Nat.Prime 191827 := by norm_num
theorem hc1191827 : (K28Cubic.c1 : ZMod 191827) ≠ 0 := by decide
theorem hpExp191827 : ¬ 191827 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 191827 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp191833 : Nat.Prime 191833 := by norm_num
theorem hc1191833 : (K28Cubic.c1 : ZMod 191833) ≠ 0 := by decide
theorem hpExp191833 : ¬ 191833 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 191833 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp191899 : Nat.Prime 191899 := by norm_num
theorem hc1191899 : (K28Cubic.c1 : ZMod 191899) ≠ 0 := by decide
theorem hpExp191899 : ¬ 191899 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 191899 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp191903 : Nat.Prime 191903 := by norm_num
theorem hc1191903 : (K28Cubic.c1 : ZMod 191903) ≠ 0 := by decide
theorem hpExp191903 : ¬ 191903 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 191903 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp191953 : Nat.Prime 191953 := by norm_num
theorem hc1191953 : (K28Cubic.c1 : ZMod 191953) ≠ 0 := by decide
theorem hpExp191953 : ¬ 191953 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 191953 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp191969 : Nat.Prime 191969 := by norm_num
theorem hc1191969 : (K28Cubic.c1 : ZMod 191969) ≠ 0 := by decide
theorem hpExp191969 : ¬ 191969 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 191969 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp191977 : Nat.Prime 191977 := by norm_num
theorem hc1191977 : (K28Cubic.c1 : ZMod 191977) ≠ 0 := by decide
theorem hpExp191977 : ¬ 191977 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 191977 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp191999 : Nat.Prime 191999 := by norm_num
theorem hc1191999 : (K28Cubic.c1 : ZMod 191999) ≠ 0 := by decide
theorem hpExp191999 : ¬ 191999 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 191999 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp192013 : Nat.Prime 192013 := by norm_num
theorem hc1192013 : (K28Cubic.c1 : ZMod 192013) ≠ 0 := by decide
theorem hpExp192013 : ¬ 192013 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 192013 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp192029 : Nat.Prime 192029 := by norm_num
theorem hc1192029 : (K28Cubic.c1 : ZMod 192029) ≠ 0 := by decide
theorem hpExp192029 : ¬ 192029 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 192029 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp192037 : Nat.Prime 192037 := by norm_num
theorem hc1192037 : (K28Cubic.c1 : ZMod 192037) ≠ 0 := by decide
theorem hpExp192037 : ¬ 192037 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 192037 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp192103 : Nat.Prime 192103 := by norm_num
theorem hc1192103 : (K28Cubic.c1 : ZMod 192103) ≠ 0 := by decide
theorem hpExp192103 : ¬ 192103 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 192103 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp192113 : Nat.Prime 192113 := by norm_num
theorem hc1192113 : (K28Cubic.c1 : ZMod 192113) ≠ 0 := by decide
theorem hpExp192113 : ¬ 192113 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 192113 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp192121 : Nat.Prime 192121 := by norm_num
theorem hc1192121 : (K28Cubic.c1 : ZMod 192121) ≠ 0 := by decide
theorem hpExp192121 : ¬ 192121 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 192121 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp192133 : Nat.Prime 192133 := by norm_num
theorem hc1192133 : (K28Cubic.c1 : ZMod 192133) ≠ 0 := by decide
theorem hpExp192133 : ¬ 192133 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 192133 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp192149 : Nat.Prime 192149 := by norm_num
theorem hc1192149 : (K28Cubic.c1 : ZMod 192149) ≠ 0 := by decide
theorem hpExp192149 : ¬ 192149 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 192149 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp192173 : Nat.Prime 192173 := by norm_num
theorem hc1192173 : (K28Cubic.c1 : ZMod 192173) ≠ 0 := by decide
theorem hpExp192173 : ¬ 192173 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 192173 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp192191 : Nat.Prime 192191 := by norm_num
theorem hc1192191 : (K28Cubic.c1 : ZMod 192191) ≠ 0 := by decide
theorem hpExp192191 : ¬ 192191 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 192191 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp192229 : Nat.Prime 192229 := by norm_num
theorem hc1192229 : (K28Cubic.c1 : ZMod 192229) ≠ 0 := by decide
theorem hpExp192229 : ¬ 192229 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 192229 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp192239 : Nat.Prime 192239 := by norm_num
theorem hc1192239 : (K28Cubic.c1 : ZMod 192239) ≠ 0 := by decide
theorem hpExp192239 : ¬ 192239 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 192239 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp192259 : Nat.Prime 192259 := by norm_num
theorem hc1192259 : (K28Cubic.c1 : ZMod 192259) ≠ 0 := by decide
theorem hpExp192259 : ¬ 192259 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 192259 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp192263 : Nat.Prime 192263 := by norm_num
theorem hc1192263 : (K28Cubic.c1 : ZMod 192263) ≠ 0 := by decide
theorem hpExp192263 : ¬ 192263 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 192263 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp192271 : Nat.Prime 192271 := by norm_num
theorem hc1192271 : (K28Cubic.c1 : ZMod 192271) ≠ 0 := by decide
theorem hpExp192271 : ¬ 192271 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 192271 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp192307 : Nat.Prime 192307 := by norm_num
theorem hc1192307 : (K28Cubic.c1 : ZMod 192307) ≠ 0 := by decide
theorem hpExp192307 : ¬ 192307 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 192307 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp192323 : Nat.Prime 192323 := by norm_num
theorem hc1192323 : (K28Cubic.c1 : ZMod 192323) ≠ 0 := by decide
theorem hpExp192323 : ¬ 192323 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 192323 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp192341 : Nat.Prime 192341 := by norm_num
theorem hc1192341 : (K28Cubic.c1 : ZMod 192341) ≠ 0 := by decide
theorem hpExp192341 : ¬ 192341 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 192341 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp192343 : Nat.Prime 192343 := by norm_num
theorem hc1192343 : (K28Cubic.c1 : ZMod 192343) ≠ 0 := by decide
theorem hpExp192343 : ¬ 192343 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 192343 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp192347 : Nat.Prime 192347 := by norm_num
theorem hc1192347 : (K28Cubic.c1 : ZMod 192347) ≠ 0 := by decide
theorem hpExp192347 : ¬ 192347 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 192347 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp192377 : Nat.Prime 192377 := by norm_num
theorem hc1192377 : (K28Cubic.c1 : ZMod 192377) ≠ 0 := by decide
theorem hpExp192377 : ¬ 192377 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 192377 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp192383 : Nat.Prime 192383 := by norm_num
theorem hc1192383 : (K28Cubic.c1 : ZMod 192383) ≠ 0 := by decide
theorem hpExp192383 : ¬ 192383 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 192383 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp192391 : Nat.Prime 192391 := by norm_num
theorem hc1192391 : (K28Cubic.c1 : ZMod 192391) ≠ 0 := by decide
theorem hpExp192391 : ¬ 192391 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 192391 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp192461 : Nat.Prime 192461 := by norm_num
theorem hc1192461 : (K28Cubic.c1 : ZMod 192461) ≠ 0 := by decide
theorem hpExp192461 : ¬ 192461 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 192461 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp192463 : Nat.Prime 192463 := by norm_num
theorem hc1192463 : (K28Cubic.c1 : ZMod 192463) ≠ 0 := by decide
theorem hpExp192463 : ¬ 192463 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 192463 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp192497 : Nat.Prime 192497 := by norm_num
theorem hc1192497 : (K28Cubic.c1 : ZMod 192497) ≠ 0 := by decide
theorem hpExp192497 : ¬ 192497 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 192497 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp192547 : Nat.Prime 192547 := by norm_num
theorem hc1192547 : (K28Cubic.c1 : ZMod 192547) ≠ 0 := by decide
theorem hpExp192547 : ¬ 192547 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 192547 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block17152

/-- Raw-root certificates 17152 through 17407; original columns are stored explicitly. -/
def cert17152 : Fin 256 → RootCert := ![
  { original := ⟨17169, by norm_num⟩, p := 189019, hp := Block17152.hp189019, r := 188301, t := 163332, hrt := by decide, hc1 := Block17152.hc1189019, hpExp := Block17152.hpExp189019, ht := by decide },
  { original := ⟨17170, by norm_num⟩, p := 189043, hp := Block17152.hp189043, r := 166038, t := 10353, hrt := by decide, hc1 := Block17152.hc1189043, hpExp := Block17152.hpExp189043, ht := by decide },
  { original := ⟨17171, by norm_num⟩, p := 189061, hp := Block17152.hp189061, r := 4314, t := 102907, hrt := by decide, hc1 := Block17152.hc1189061, hpExp := Block17152.hpExp189061, ht := by decide },
  { original := ⟨17172, by norm_num⟩, p := 189067, hp := Block17152.hp189067, r := 26439, t := 154569, hrt := by decide, hc1 := Block17152.hc1189067, hpExp := Block17152.hpExp189067, ht := by decide },
  { original := ⟨17173, by norm_num⟩, p := 189067, hp := Block17152.hp189067, r := 73567, t := 4769, hrt := by decide, hc1 := Block17152.hc1189067, hpExp := Block17152.hpExp189067, ht := by decide },
  { original := ⟨17174, by norm_num⟩, p := 189067, hp := Block17152.hp189067, r := 152347, t := 29729, hrt := by decide, hc1 := Block17152.hc1189067, hpExp := Block17152.hpExp189067, ht := by decide },
  { original := ⟨17175, by norm_num⟩, p := 189149, hp := Block17152.hp189149, r := 106085, t := 67051, hrt := by decide, hc1 := Block17152.hc1189149, hpExp := Block17152.hpExp189149, ht := by decide },
  { original := ⟨17176, by norm_num⟩, p := 189149, hp := Block17152.hp189149, r := 119823, t := 33862, hrt := by decide, hc1 := Block17152.hc1189149, hpExp := Block17152.hpExp189149, ht := by decide },
  { original := ⟨17177, by norm_num⟩, p := 189149, hp := Block17152.hp189149, r := 157761, t := 88236, hrt := by decide, hc1 := Block17152.hc1189149, hpExp := Block17152.hpExp189149, ht := by decide },
  { original := ⟨17178, by norm_num⟩, p := 189169, hp := Block17152.hp189169, r := 35469, t := 10700, hrt := by decide, hc1 := Block17152.hc1189169, hpExp := Block17152.hpExp189169, ht := by decide },
  { original := ⟨17179, by norm_num⟩, p := 189199, hp := Block17152.hp189199, r := 181180, t := 120823, hrt := by decide, hc1 := Block17152.hc1189199, hpExp := Block17152.hpExp189199, ht := by decide },
  { original := ⟨17180, by norm_num⟩, p := 189229, hp := Block17152.hp189229, r := 23619, t := 29329, hrt := by decide, hc1 := Block17152.hc1189229, hpExp := Block17152.hpExp189229, ht := by decide },
  { original := ⟨17181, by norm_num⟩, p := 189251, hp := Block17152.hp189251, r := 77267, t := 161265, hrt := by decide, hc1 := Block17152.hc1189251, hpExp := Block17152.hpExp189251, ht := by decide },
  { original := ⟨17182, by norm_num⟩, p := 189253, hp := Block17152.hp189253, r := 124777, t := 64098, hrt := by decide, hc1 := Block17152.hc1189253, hpExp := Block17152.hpExp189253, ht := by decide },
  { original := ⟨17183, by norm_num⟩, p := 189271, hp := Block17152.hp189271, r := 8828, t := 153277, hrt := by decide, hc1 := Block17152.hc1189271, hpExp := Block17152.hpExp189271, ht := by decide },
  { original := ⟨17184, by norm_num⟩, p := 189271, hp := Block17152.hp189271, r := 136965, t := 58000, hrt := by decide, hc1 := Block17152.hc1189271, hpExp := Block17152.hpExp189271, ht := by decide },
  { original := ⟨17185, by norm_num⟩, p := 189271, hp := Block17152.hp189271, r := 141918, t := 167265, hrt := by decide, hc1 := Block17152.hc1189271, hpExp := Block17152.hpExp189271, ht := by decide },
  { original := ⟨17186, by norm_num⟩, p := 189311, hp := Block17152.hp189311, r := 11462, t := 78048, hrt := by decide, hc1 := Block17152.hc1189311, hpExp := Block17152.hpExp189311, ht := by decide },
  { original := ⟨17187, by norm_num⟩, p := 189349, hp := Block17152.hp189349, r := 81802, t := 71366, hrt := by decide, hc1 := Block17152.hc1189349, hpExp := Block17152.hpExp189349, ht := by decide },
  { original := ⟨17188, by norm_num⟩, p := 189353, hp := Block17152.hp189353, r := 98004, t := 111460, hrt := by decide, hc1 := Block17152.hc1189353, hpExp := Block17152.hpExp189353, ht := by decide },
  { original := ⟨17189, by norm_num⟩, p := 189361, hp := Block17152.hp189361, r := 112379, t := 80736, hrt := by decide, hc1 := Block17152.hc1189361, hpExp := Block17152.hpExp189361, ht := by decide },
  { original := ⟨17190, by norm_num⟩, p := 189361, hp := Block17152.hp189361, r := 123692, t := 117863, hrt := by decide, hc1 := Block17152.hc1189361, hpExp := Block17152.hpExp189361, ht := by decide },
  { original := ⟨17191, by norm_num⟩, p := 189361, hp := Block17152.hp189361, r := 155506, t := 180123, hrt := by decide, hc1 := Block17152.hc1189361, hpExp := Block17152.hpExp189361, ht := by decide },
  { original := ⟨17192, by norm_num⟩, p := 189377, hp := Block17152.hp189377, r := 72223, t := 16673, hrt := by decide, hc1 := Block17152.hc1189377, hpExp := Block17152.hpExp189377, ht := by decide },
  { original := ⟨17193, by norm_num⟩, p := 189389, hp := Block17152.hp189389, r := 124529, t := 156926, hrt := by decide, hc1 := Block17152.hc1189389, hpExp := Block17152.hpExp189389, ht := by decide },
  { original := ⟨17194, by norm_num⟩, p := 189407, hp := Block17152.hp189407, r := 129028, t := 155401, hrt := by decide, hc1 := Block17152.hc1189407, hpExp := Block17152.hpExp189407, ht := by decide },
  { original := ⟨17195, by norm_num⟩, p := 189421, hp := Block17152.hp189421, r := 6316, t := 1713, hrt := by decide, hc1 := Block17152.hc1189421, hpExp := Block17152.hpExp189421, ht := by decide },
  { original := ⟨17196, by norm_num⟩, p := 189463, hp := Block17152.hp189463, r := 93648, t := 115035, hrt := by decide, hc1 := Block17152.hc1189463, hpExp := Block17152.hpExp189463, ht := by decide },
  { original := ⟨17197, by norm_num⟩, p := 189467, hp := Block17152.hp189467, r := 157198, t := 60364, hrt := by decide, hc1 := Block17152.hc1189467, hpExp := Block17152.hpExp189467, ht := by decide },
  { original := ⟨17198, by norm_num⟩, p := 189473, hp := Block17152.hp189473, r := 71557, t := 34108, hrt := by decide, hc1 := Block17152.hc1189473, hpExp := Block17152.hpExp189473, ht := by decide },
  { original := ⟨17199, by norm_num⟩, p := 189473, hp := Block17152.hp189473, r := 114974, t := 142634, hrt := by decide, hc1 := Block17152.hc1189473, hpExp := Block17152.hpExp189473, ht := by decide },
  { original := ⟨17200, by norm_num⟩, p := 189473, hp := Block17152.hp189473, r := 177599, t := 12731, hrt := by decide, hc1 := Block17152.hc1189473, hpExp := Block17152.hpExp189473, ht := by decide },
  { original := ⟨17201, by norm_num⟩, p := 189491, hp := Block17152.hp189491, r := 33722, t := 166311, hrt := by decide, hc1 := Block17152.hc1189491, hpExp := Block17152.hpExp189491, ht := by decide },
  { original := ⟨17202, by norm_num⟩, p := 189491, hp := Block17152.hp189491, r := 68068, t := 114402, hrt := by decide, hc1 := Block17152.hc1189491, hpExp := Block17152.hpExp189491, ht := by decide },
  { original := ⟨17203, by norm_num⟩, p := 189491, hp := Block17152.hp189491, r := 69109, t := 98269, hrt := by decide, hc1 := Block17152.hc1189491, hpExp := Block17152.hpExp189491, ht := by decide },
  { original := ⟨17204, by norm_num⟩, p := 189493, hp := Block17152.hp189493, r := 82268, t := 162441, hrt := by decide, hc1 := Block17152.hc1189493, hpExp := Block17152.hpExp189493, ht := by decide },
  { original := ⟨17205, by norm_num⟩, p := 189509, hp := Block17152.hp189509, r := 171121, t := 182988, hrt := by decide, hc1 := Block17152.hc1189509, hpExp := Block17152.hpExp189509, ht := by decide },
  { original := ⟨17206, by norm_num⟩, p := 189529, hp := Block17152.hp189529, r := 3738, t := 173094, hrt := by decide, hc1 := Block17152.hc1189529, hpExp := Block17152.hpExp189529, ht := by decide },
  { original := ⟨17207, by norm_num⟩, p := 189547, hp := Block17152.hp189547, r := 60306, t := 124296, hrt := by decide, hc1 := Block17152.hc1189547, hpExp := Block17152.hpExp189547, ht := by decide },
  { original := ⟨17208, by norm_num⟩, p := 189547, hp := Block17152.hp189547, r := 64031, t := 43080, hrt := by decide, hc1 := Block17152.hc1189547, hpExp := Block17152.hpExp189547, ht := by decide },
  { original := ⟨17209, by norm_num⟩, p := 189547, hp := Block17152.hp189547, r := 141403, t := 22171, hrt := by decide, hc1 := Block17152.hc1189547, hpExp := Block17152.hpExp189547, ht := by decide },
  { original := ⟨17210, by norm_num⟩, p := 189583, hp := Block17152.hp189583, r := 183987, t := 7058, hrt := by decide, hc1 := Block17152.hc1189583, hpExp := Block17152.hpExp189583, ht := by decide },
  { original := ⟨17211, by norm_num⟩, p := 189593, hp := Block17152.hp189593, r := 178547, t := 24950, hrt := by decide, hc1 := Block17152.hc1189593, hpExp := Block17152.hpExp189593, ht := by decide },
  { original := ⟨17212, by norm_num⟩, p := 189599, hp := Block17152.hp189599, r := 103257, t := 78017, hrt := by decide, hc1 := Block17152.hc1189599, hpExp := Block17152.hpExp189599, ht := by decide },
  { original := ⟨17213, by norm_num⟩, p := 189613, hp := Block17152.hp189613, r := 185179, t := 68849, hrt := by decide, hc1 := Block17152.hc1189613, hpExp := Block17152.hpExp189613, ht := by decide },
  { original := ⟨17214, by norm_num⟩, p := 189617, hp := Block17152.hp189617, r := 39538, t := 82741, hrt := by decide, hc1 := Block17152.hc1189617, hpExp := Block17152.hpExp189617, ht := by decide },
  { original := ⟨17215, by norm_num⟩, p := 189617, hp := Block17152.hp189617, r := 50759, t := 139094, hrt := by decide, hc1 := Block17152.hc1189617, hpExp := Block17152.hpExp189617, ht := by decide },
  { original := ⟨17216, by norm_num⟩, p := 189617, hp := Block17152.hp189617, r := 116885, t := 157399, hrt := by decide, hc1 := Block17152.hc1189617, hpExp := Block17152.hpExp189617, ht := by decide },
  { original := ⟨17217, by norm_num⟩, p := 189619, hp := Block17152.hp189619, r := 61729, t := 99056, hrt := by decide, hc1 := Block17152.hc1189619, hpExp := Block17152.hpExp189619, ht := by decide },
  { original := ⟨17218, by norm_num⟩, p := 189643, hp := Block17152.hp189643, r := 110450, t := 110742, hrt := by decide, hc1 := Block17152.hc1189643, hpExp := Block17152.hpExp189643, ht := by decide },
  { original := ⟨17219, by norm_num⟩, p := 189653, hp := Block17152.hp189653, r := 65738, t := 121161, hrt := by decide, hc1 := Block17152.hc1189653, hpExp := Block17152.hpExp189653, ht := by decide },
  { original := ⟨17220, by norm_num⟩, p := 189671, hp := Block17152.hp189671, r := 186509, t := 92405, hrt := by decide, hc1 := Block17152.hc1189671, hpExp := Block17152.hpExp189671, ht := by decide },
  { original := ⟨17221, by norm_num⟩, p := 189691, hp := Block17152.hp189691, r := 106976, t := 182795, hrt := by decide, hc1 := Block17152.hc1189691, hpExp := Block17152.hpExp189691, ht := by decide },
  { original := ⟨17222, by norm_num⟩, p := 189697, hp := Block17152.hp189697, r := 169132, t := 184759, hrt := by decide, hc1 := Block17152.hc1189697, hpExp := Block17152.hpExp189697, ht := by decide },
  { original := ⟨17223, by norm_num⟩, p := 189701, hp := Block17152.hp189701, r := 79811, t := 77761, hrt := by decide, hc1 := Block17152.hc1189701, hpExp := Block17152.hpExp189701, ht := by decide },
  { original := ⟨17224, by norm_num⟩, p := 189743, hp := Block17152.hp189743, r := 168136, t := 161260, hrt := by decide, hc1 := Block17152.hc1189743, hpExp := Block17152.hpExp189743, ht := by decide },
  { original := ⟨17225, by norm_num⟩, p := 189757, hp := Block17152.hp189757, r := 84758, t := 95139, hrt := by decide, hc1 := Block17152.hc1189757, hpExp := Block17152.hpExp189757, ht := by decide },
  { original := ⟨17226, by norm_num⟩, p := 189799, hp := Block17152.hp189799, r := 84935, t := 99319, hrt := by decide, hc1 := Block17152.hc1189799, hpExp := Block17152.hpExp189799, ht := by decide },
  { original := ⟨17227, by norm_num⟩, p := 189799, hp := Block17152.hp189799, r := 95599, t := 59124, hrt := by decide, hc1 := Block17152.hc1189799, hpExp := Block17152.hpExp189799, ht := by decide },
  { original := ⟨17228, by norm_num⟩, p := 189799, hp := Block17152.hp189799, r := 113411, t := 31356, hrt := by decide, hc1 := Block17152.hc1189799, hpExp := Block17152.hpExp189799, ht := by decide },
  { original := ⟨17229, by norm_num⟩, p := 189817, hp := Block17152.hp189817, r := 113341, t := 100788, hrt := by decide, hc1 := Block17152.hc1189817, hpExp := Block17152.hpExp189817, ht := by decide },
  { original := ⟨17230, by norm_num⟩, p := 189817, hp := Block17152.hp189817, r := 145476, t := 165964, hrt := by decide, hc1 := Block17152.hc1189817, hpExp := Block17152.hpExp189817, ht := by decide },
  { original := ⟨17231, by norm_num⟩, p := 189817, hp := Block17152.hp189817, r := 175938, t := 112882, hrt := by decide, hc1 := Block17152.hc1189817, hpExp := Block17152.hpExp189817, ht := by decide },
  { original := ⟨17232, by norm_num⟩, p := 189823, hp := Block17152.hp189823, r := 91194, t := 167953, hrt := by decide, hc1 := Block17152.hc1189823, hpExp := Block17152.hpExp189823, ht := by decide },
  { original := ⟨17233, by norm_num⟩, p := 189877, hp := Block17152.hp189877, r := 15584, t := 49977, hrt := by decide, hc1 := Block17152.hc1189877, hpExp := Block17152.hpExp189877, ht := by decide },
  { original := ⟨17234, by norm_num⟩, p := 189887, hp := Block17152.hp189887, r := 80015, t := 175677, hrt := by decide, hc1 := Block17152.hc1189887, hpExp := Block17152.hpExp189887, ht := by decide },
  { original := ⟨17235, by norm_num⟩, p := 189887, hp := Block17152.hp189887, r := 113802, t := 53428, hrt := by decide, hc1 := Block17152.hc1189887, hpExp := Block17152.hpExp189887, ht := by decide },
  { original := ⟨17236, by norm_num⟩, p := 189887, hp := Block17152.hp189887, r := 181610, t := 150669, hrt := by decide, hc1 := Block17152.hc1189887, hpExp := Block17152.hpExp189887, ht := by decide },
  { original := ⟨17237, by norm_num⟩, p := 189901, hp := Block17152.hp189901, r := 55648, t := 27993, hrt := by decide, hc1 := Block17152.hc1189901, hpExp := Block17152.hpExp189901, ht := by decide },
  { original := ⟨17238, by norm_num⟩, p := 189913, hp := Block17152.hp189913, r := 117806, t := 56064, hrt := by decide, hc1 := Block17152.hc1189913, hpExp := Block17152.hpExp189913, ht := by decide },
  { original := ⟨17239, by norm_num⟩, p := 189949, hp := Block17152.hp189949, r := 51622, t := 59867, hrt := by decide, hc1 := Block17152.hc1189949, hpExp := Block17152.hpExp189949, ht := by decide },
  { original := ⟨17240, by norm_num⟩, p := 189967, hp := Block17152.hp189967, r := 45640, t := 43946, hrt := by decide, hc1 := Block17152.hc1189967, hpExp := Block17152.hpExp189967, ht := by decide },
  { original := ⟨17241, by norm_num⟩, p := 189989, hp := Block17152.hp189989, r := 25069, t := 152954, hrt := by decide, hc1 := Block17152.hc1189989, hpExp := Block17152.hpExp189989, ht := by decide },
  { original := ⟨17242, by norm_num⟩, p := 189989, hp := Block17152.hp189989, r := 30713, t := 61452, hrt := by decide, hc1 := Block17152.hc1189989, hpExp := Block17152.hpExp189989, ht := by decide },
  { original := ⟨17243, by norm_num⟩, p := 189989, hp := Block17152.hp189989, r := 167151, t := 165572, hrt := by decide, hc1 := Block17152.hc1189989, hpExp := Block17152.hpExp189989, ht := by decide },
  { original := ⟨17244, by norm_num⟩, p := 190031, hp := Block17152.hp190031, r := 59806, t := 85891, hrt := by decide, hc1 := Block17152.hc1190031, hpExp := Block17152.hpExp190031, ht := by decide },
  { original := ⟨17245, by norm_num⟩, p := 190031, hp := Block17152.hp190031, r := 91823, t := 145146, hrt := by decide, hc1 := Block17152.hc1190031, hpExp := Block17152.hpExp190031, ht := by decide },
  { original := ⟨17246, by norm_num⟩, p := 190031, hp := Block17152.hp190031, r := 175736, t := 149025, hrt := by decide, hc1 := Block17152.hc1190031, hpExp := Block17152.hpExp190031, ht := by decide },
  { original := ⟨17247, by norm_num⟩, p := 190051, hp := Block17152.hp190051, r := 169325, t := 108379, hrt := by decide, hc1 := Block17152.hc1190051, hpExp := Block17152.hpExp190051, ht := by decide },
  { original := ⟨17248, by norm_num⟩, p := 190063, hp := Block17152.hp190063, r := 62688, t := 32603, hrt := by decide, hc1 := Block17152.hc1190063, hpExp := Block17152.hpExp190063, ht := by decide },
  { original := ⟨17249, by norm_num⟩, p := 190093, hp := Block17152.hp190093, r := 138122, t := 27504, hrt := by decide, hc1 := Block17152.hc1190093, hpExp := Block17152.hpExp190093, ht := by decide },
  { original := ⟨17250, by norm_num⟩, p := 190097, hp := Block17152.hp190097, r := 7650, t := 153403, hrt := by decide, hc1 := Block17152.hc1190097, hpExp := Block17152.hpExp190097, ht := by decide },
  { original := ⟨17251, by norm_num⟩, p := 190129, hp := Block17152.hp190129, r := 108826, t := 66752, hrt := by decide, hc1 := Block17152.hc1190129, hpExp := Block17152.hpExp190129, ht := by decide },
  { original := ⟨17252, by norm_num⟩, p := 190147, hp := Block17152.hp190147, r := 25671, t := 144338, hrt := by decide, hc1 := Block17152.hc1190147, hpExp := Block17152.hpExp190147, ht := by decide },
  { original := ⟨17253, by norm_num⟩, p := 190181, hp := Block17152.hp190181, r := 19940, t := 24995, hrt := by decide, hc1 := Block17152.hc1190181, hpExp := Block17152.hpExp190181, ht := by decide },
  { original := ⟨17254, by norm_num⟩, p := 190243, hp := Block17152.hp190243, r := 179120, t := 174666, hrt := by decide, hc1 := Block17152.hc1190243, hpExp := Block17152.hpExp190243, ht := by decide },
  { original := ⟨17255, by norm_num⟩, p := 190271, hp := Block17152.hp190271, r := 27881, t := 5330, hrt := by decide, hc1 := Block17152.hc1190271, hpExp := Block17152.hpExp190271, ht := by decide },
  { original := ⟨17256, by norm_num⟩, p := 190271, hp := Block17152.hp190271, r := 122982, t := 65976, hrt := by decide, hc1 := Block17152.hc1190271, hpExp := Block17152.hpExp190271, ht := by decide },
  { original := ⟨17257, by norm_num⟩, p := 190271, hp := Block17152.hp190271, r := 184594, t := 118965, hrt := by decide, hc1 := Block17152.hc1190271, hpExp := Block17152.hpExp190271, ht := by decide },
  { original := ⟨17258, by norm_num⟩, p := 190297, hp := Block17152.hp190297, r := 150615, t := 103041, hrt := by decide, hc1 := Block17152.hc1190297, hpExp := Block17152.hpExp190297, ht := by decide },
  { original := ⟨17259, by norm_num⟩, p := 190301, hp := Block17152.hp190301, r := 64531, t := 94364, hrt := by decide, hc1 := Block17152.hc1190301, hpExp := Block17152.hpExp190301, ht := by decide },
  { original := ⟨17260, by norm_num⟩, p := 190321, hp := Block17152.hp190321, r := 119750, t := 40258, hrt := by decide, hc1 := Block17152.hc1190321, hpExp := Block17152.hpExp190321, ht := by decide },
  { original := ⟨17261, by norm_num⟩, p := 190321, hp := Block17152.hp190321, r := 124953, t := 172270, hrt := by decide, hc1 := Block17152.hc1190321, hpExp := Block17152.hpExp190321, ht := by decide },
  { original := ⟨17262, by norm_num⟩, p := 190321, hp := Block17152.hp190321, r := 172838, t := 168114, hrt := by decide, hc1 := Block17152.hc1190321, hpExp := Block17152.hpExp190321, ht := by decide },
  { original := ⟨17263, by norm_num⟩, p := 190331, hp := Block17152.hp190331, r := 92747, t := 176507, hrt := by decide, hc1 := Block17152.hc1190331, hpExp := Block17152.hpExp190331, ht := by decide },
  { original := ⟨17264, by norm_num⟩, p := 190339, hp := Block17152.hp190339, r := 91642, t := 3899, hrt := by decide, hc1 := Block17152.hc1190339, hpExp := Block17152.hpExp190339, ht := by decide },
  { original := ⟨17265, by norm_num⟩, p := 190357, hp := Block17152.hp190357, r := 117849, t := 350, hrt := by decide, hc1 := Block17152.hc1190357, hpExp := Block17152.hpExp190357, ht := by decide },
  { original := ⟨17266, by norm_num⟩, p := 190357, hp := Block17152.hp190357, r := 149838, t := 39695, hrt := by decide, hc1 := Block17152.hc1190357, hpExp := Block17152.hpExp190357, ht := by decide },
  { original := ⟨17267, by norm_num⟩, p := 190357, hp := Block17152.hp190357, r := 159030, t := 150312, hrt := by decide, hc1 := Block17152.hc1190357, hpExp := Block17152.hpExp190357, ht := by decide },
  { original := ⟨17268, by norm_num⟩, p := 190369, hp := Block17152.hp190369, r := 21321, t := 110716, hrt := by decide, hc1 := Block17152.hc1190369, hpExp := Block17152.hpExp190369, ht := by decide },
  { original := ⟨17269, by norm_num⟩, p := 190369, hp := Block17152.hp190369, r := 54599, t := 56268, hrt := by decide, hc1 := Block17152.hc1190369, hpExp := Block17152.hpExp190369, ht := by decide },
  { original := ⟨17270, by norm_num⟩, p := 190369, hp := Block17152.hp190369, r := 114604, t := 23385, hrt := by decide, hc1 := Block17152.hc1190369, hpExp := Block17152.hpExp190369, ht := by decide },
  { original := ⟨17271, by norm_num⟩, p := 190391, hp := Block17152.hp190391, r := 164607, t := 188061, hrt := by decide, hc1 := Block17152.hc1190391, hpExp := Block17152.hpExp190391, ht := by decide },
  { original := ⟨17272, by norm_num⟩, p := 190403, hp := Block17152.hp190403, r := 51294, t := 28624, hrt := by decide, hc1 := Block17152.hc1190403, hpExp := Block17152.hpExp190403, ht := by decide },
  { original := ⟨17273, by norm_num⟩, p := 190507, hp := Block17152.hp190507, r := 156008, t := 72743, hrt := by decide, hc1 := Block17152.hc1190507, hpExp := Block17152.hpExp190507, ht := by decide },
  { original := ⟨17274, by norm_num⟩, p := 190529, hp := Block17152.hp190529, r := 55419, t := 66547, hrt := by decide, hc1 := Block17152.hc1190529, hpExp := Block17152.hpExp190529, ht := by decide },
  { original := ⟨17275, by norm_num⟩, p := 190543, hp := Block17152.hp190543, r := 119207, t := 30242, hrt := by decide, hc1 := Block17152.hc1190543, hpExp := Block17152.hpExp190543, ht := by decide },
  { original := ⟨17276, by norm_num⟩, p := 190573, hp := Block17152.hp190573, r := 5856, t := 71915, hrt := by decide, hc1 := Block17152.hc1190573, hpExp := Block17152.hpExp190573, ht := by decide },
  { original := ⟨17277, by norm_num⟩, p := 190583, hp := Block17152.hp190583, r := 62866, t := 84636, hrt := by decide, hc1 := Block17152.hc1190583, hpExp := Block17152.hpExp190583, ht := by decide },
  { original := ⟨17278, by norm_num⟩, p := 190591, hp := Block17152.hp190591, r := 63942, t := 151292, hrt := by decide, hc1 := Block17152.hc1190591, hpExp := Block17152.hpExp190591, ht := by decide },
  { original := ⟨17279, by norm_num⟩, p := 190607, hp := Block17152.hp190607, r := 15725, t := 115013, hrt := by decide, hc1 := Block17152.hc1190607, hpExp := Block17152.hpExp190607, ht := by decide },
  { original := ⟨17280, by norm_num⟩, p := 190633, hp := Block17152.hp190633, r := 27305, t := 169246, hrt := by decide, hc1 := Block17152.hc1190633, hpExp := Block17152.hpExp190633, ht := by decide },
  { original := ⟨17281, by norm_num⟩, p := 190633, hp := Block17152.hp190633, r := 79027, t := 178026, hrt := by decide, hc1 := Block17152.hc1190633, hpExp := Block17152.hpExp190633, ht := by decide },
  { original := ⟨17282, by norm_num⟩, p := 190633, hp := Block17152.hp190633, r := 167388, t := 33994, hrt := by decide, hc1 := Block17152.hc1190633, hpExp := Block17152.hpExp190633, ht := by decide },
  { original := ⟨17283, by norm_num⟩, p := 190699, hp := Block17152.hp190699, r := 26518, t := 77468, hrt := by decide, hc1 := Block17152.hc1190699, hpExp := Block17152.hpExp190699, ht := by decide },
  { original := ⟨17284, by norm_num⟩, p := 190699, hp := Block17152.hp190699, r := 30570, t := 128275, hrt := by decide, hc1 := Block17152.hc1190699, hpExp := Block17152.hpExp190699, ht := by decide },
  { original := ⟨17285, by norm_num⟩, p := 190699, hp := Block17152.hp190699, r := 34694, t := 175655, hrt := by decide, hc1 := Block17152.hc1190699, hpExp := Block17152.hpExp190699, ht := by decide },
  { original := ⟨17286, by norm_num⟩, p := 190763, hp := Block17152.hp190763, r := 96927, t := 34070, hrt := by decide, hc1 := Block17152.hc1190763, hpExp := Block17152.hpExp190763, ht := by decide },
  { original := ⟨17287, by norm_num⟩, p := 190769, hp := Block17152.hp190769, r := 24785, t := 97338, hrt := by decide, hc1 := Block17152.hc1190769, hpExp := Block17152.hpExp190769, ht := by decide },
  { original := ⟨17288, by norm_num⟩, p := 190769, hp := Block17152.hp190769, r := 33999, t := 21190, hrt := by decide, hc1 := Block17152.hc1190769, hpExp := Block17152.hpExp190769, ht := by decide },
  { original := ⟨17289, by norm_num⟩, p := 190769, hp := Block17152.hp190769, r := 169934, t := 72241, hrt := by decide, hc1 := Block17152.hc1190769, hpExp := Block17152.hpExp190769, ht := by decide },
  { original := ⟨17290, by norm_num⟩, p := 190807, hp := Block17152.hp190807, r := 189711, t := 147447, hrt := by decide, hc1 := Block17152.hc1190807, hpExp := Block17152.hpExp190807, ht := by decide },
  { original := ⟨17291, by norm_num⟩, p := 190811, hp := Block17152.hp190811, r := 139880, t := 92750, hrt := by decide, hc1 := Block17152.hc1190811, hpExp := Block17152.hpExp190811, ht := by decide },
  { original := ⟨17292, by norm_num⟩, p := 190829, hp := Block17152.hp190829, r := 74568, t := 26309, hrt := by decide, hc1 := Block17152.hc1190829, hpExp := Block17152.hpExp190829, ht := by decide },
  { original := ⟨17293, by norm_num⟩, p := 190829, hp := Block17152.hp190829, r := 142431, t := 144319, hrt := by decide, hc1 := Block17152.hc1190829, hpExp := Block17152.hpExp190829, ht := by decide },
  { original := ⟨17294, by norm_num⟩, p := 190829, hp := Block17152.hp190829, r := 177597, t := 20201, hrt := by decide, hc1 := Block17152.hc1190829, hpExp := Block17152.hpExp190829, ht := by decide },
  { original := ⟨17295, by norm_num⟩, p := 190871, hp := Block17152.hp190871, r := 101391, t := 83693, hrt := by decide, hc1 := Block17152.hc1190871, hpExp := Block17152.hpExp190871, ht := by decide },
  { original := ⟨17296, by norm_num⟩, p := 190889, hp := Block17152.hp190889, r := 174799, t := 124899, hrt := by decide, hc1 := Block17152.hc1190889, hpExp := Block17152.hpExp190889, ht := by decide },
  { original := ⟨17297, by norm_num⟩, p := 190901, hp := Block17152.hp190901, r := 26007, t := 96419, hrt := by decide, hc1 := Block17152.hc1190901, hpExp := Block17152.hpExp190901, ht := by decide },
  { original := ⟨17298, by norm_num⟩, p := 190913, hp := Block17152.hp190913, r := 83074, t := 181767, hrt := by decide, hc1 := Block17152.hc1190913, hpExp := Block17152.hpExp190913, ht := by decide },
  { original := ⟨17299, by norm_num⟩, p := 190921, hp := Block17152.hp190921, r := 35853, t := 66590, hrt := by decide, hc1 := Block17152.hc1190921, hpExp := Block17152.hpExp190921, ht := by decide },
  { original := ⟨17300, by norm_num⟩, p := 190979, hp := Block17152.hp190979, r := 19813, t := 100628, hrt := by decide, hc1 := Block17152.hc1190979, hpExp := Block17152.hpExp190979, ht := by decide },
  { original := ⟨17301, by norm_num⟩, p := 190997, hp := Block17152.hp190997, r := 10314, t := 71381, hrt := by decide, hc1 := Block17152.hc1190997, hpExp := Block17152.hpExp190997, ht := by decide },
  { original := ⟨17302, by norm_num⟩, p := 191027, hp := Block17152.hp191027, r := 88094, t := 114181, hrt := by decide, hc1 := Block17152.hc1191027, hpExp := Block17152.hpExp191027, ht := by decide },
  { original := ⟨17303, by norm_num⟩, p := 191071, hp := Block17152.hp191071, r := 106303, t := 38216, hrt := by decide, hc1 := Block17152.hc1191071, hpExp := Block17152.hpExp191071, ht := by decide },
  { original := ⟨17304, by norm_num⟩, p := 191071, hp := Block17152.hp191071, r := 115390, t := 189759, hrt := by decide, hc1 := Block17152.hc1191071, hpExp := Block17152.hpExp191071, ht := by decide },
  { original := ⟨17305, by norm_num⟩, p := 191071, hp := Block17152.hp191071, r := 152111, t := 154167, hrt := by decide, hc1 := Block17152.hc1191071, hpExp := Block17152.hpExp191071, ht := by decide },
  { original := ⟨17306, by norm_num⟩, p := 191089, hp := Block17152.hp191089, r := 48249, t := 112988, hrt := by decide, hc1 := Block17152.hc1191089, hpExp := Block17152.hpExp191089, ht := by decide },
  { original := ⟨17307, by norm_num⟩, p := 191099, hp := Block17152.hp191099, r := 48152, t := 98488, hrt := by decide, hc1 := Block17152.hc1191099, hpExp := Block17152.hpExp191099, ht := by decide },
  { original := ⟨17308, by norm_num⟩, p := 191099, hp := Block17152.hp191099, r := 147432, t := 178241, hrt := by decide, hc1 := Block17152.hc1191099, hpExp := Block17152.hpExp191099, ht := by decide },
  { original := ⟨17309, by norm_num⟩, p := 191099, hp := Block17152.hp191099, r := 164019, t := 105469, hrt := by decide, hc1 := Block17152.hc1191099, hpExp := Block17152.hpExp191099, ht := by decide },
  { original := ⟨17310, by norm_num⟩, p := 191119, hp := Block17152.hp191119, r := 68551, t := 91974, hrt := by decide, hc1 := Block17152.hc1191119, hpExp := Block17152.hpExp191119, ht := by decide },
  { original := ⟨17311, by norm_num⟩, p := 191119, hp := Block17152.hp191119, r := 127784, t := 126313, hrt := by decide, hc1 := Block17152.hc1191119, hpExp := Block17152.hpExp191119, ht := by decide },
  { original := ⟨17312, by norm_num⟩, p := 191119, hp := Block17152.hp191119, r := 165063, t := 163951, hrt := by decide, hc1 := Block17152.hc1191119, hpExp := Block17152.hpExp191119, ht := by decide },
  { original := ⟨17313, by norm_num⟩, p := 191123, hp := Block17152.hp191123, r := 12600, t := 111338, hrt := by decide, hc1 := Block17152.hc1191123, hpExp := Block17152.hpExp191123, ht := by decide },
  { original := ⟨17314, by norm_num⟩, p := 191123, hp := Block17152.hp191123, r := 56382, t := 42384, hrt := by decide, hc1 := Block17152.hc1191123, hpExp := Block17152.hpExp191123, ht := by decide },
  { original := ⟨17315, by norm_num⟩, p := 191123, hp := Block17152.hp191123, r := 127426, t := 37401, hrt := by decide, hc1 := Block17152.hc1191123, hpExp := Block17152.hpExp191123, ht := by decide },
  { original := ⟨17316, by norm_num⟩, p := 191141, hp := Block17152.hp191141, r := 39818, t := 15253, hrt := by decide, hc1 := Block17152.hc1191141, hpExp := Block17152.hpExp191141, ht := by decide },
  { original := ⟨17317, by norm_num⟩, p := 191143, hp := Block17152.hp191143, r := 164518, t := 161267, hrt := by decide, hc1 := Block17152.hc1191143, hpExp := Block17152.hpExp191143, ht := by decide },
  { original := ⟨17318, by norm_num⟩, p := 191161, hp := Block17152.hp191161, r := 4794, t := 143076, hrt := by decide, hc1 := Block17152.hc1191161, hpExp := Block17152.hpExp191161, ht := by decide },
  { original := ⟨17319, by norm_num⟩, p := 191173, hp := Block17152.hp191173, r := 37169, t := 124038, hrt := by decide, hc1 := Block17152.hc1191173, hpExp := Block17152.hpExp191173, ht := by decide },
  { original := ⟨17320, by norm_num⟩, p := 191189, hp := Block17152.hp191189, r := 8458, t := 71260, hrt := by decide, hc1 := Block17152.hc1191189, hpExp := Block17152.hpExp191189, ht := by decide },
  { original := ⟨17321, by norm_num⟩, p := 191189, hp := Block17152.hp191189, r := 60372, t := 14447, hrt := by decide, hc1 := Block17152.hc1191189, hpExp := Block17152.hpExp191189, ht := by decide },
  { original := ⟨17322, by norm_num⟩, p := 191189, hp := Block17152.hp191189, r := 117285, t := 105482, hrt := by decide, hc1 := Block17152.hc1191189, hpExp := Block17152.hpExp191189, ht := by decide },
  { original := ⟨17323, by norm_num⟩, p := 191227, hp := Block17152.hp191227, r := 120482, t := 33344, hrt := by decide, hc1 := Block17152.hc1191227, hpExp := Block17152.hpExp191227, ht := by decide },
  { original := ⟨17324, by norm_num⟩, p := 191237, hp := Block17152.hp191237, r := 49475, t := 34403, hrt := by decide, hc1 := Block17152.hc1191237, hpExp := Block17152.hpExp191237, ht := by decide },
  { original := ⟨17325, by norm_num⟩, p := 191251, hp := Block17152.hp191251, r := 33656, t := 24981, hrt := by decide, hc1 := Block17152.hc1191251, hpExp := Block17152.hpExp191251, ht := by decide },
  { original := ⟨17326, by norm_num⟩, p := 191251, hp := Block17152.hp191251, r := 75856, t := 98416, hrt := by decide, hc1 := Block17152.hc1191251, hpExp := Block17152.hpExp191251, ht := by decide },
  { original := ⟨17327, by norm_num⟩, p := 191251, hp := Block17152.hp191251, r := 179435, t := 67854, hrt := by decide, hc1 := Block17152.hc1191251, hpExp := Block17152.hpExp191251, ht := by decide },
  { original := ⟨17328, by norm_num⟩, p := 191297, hp := Block17152.hp191297, r := 2077, t := 38238, hrt := by decide, hc1 := Block17152.hc1191297, hpExp := Block17152.hpExp191297, ht := by decide },
  { original := ⟨17329, by norm_num⟩, p := 191297, hp := Block17152.hp191297, r := 31837, t := 58014, hrt := by decide, hc1 := Block17152.hc1191297, hpExp := Block17152.hpExp191297, ht := by decide },
  { original := ⟨17330, by norm_num⟩, p := 191297, hp := Block17152.hp191297, r := 78277, t := 95045, hrt := by decide, hc1 := Block17152.hc1191297, hpExp := Block17152.hpExp191297, ht := by decide },
  { original := ⟨17331, by norm_num⟩, p := 191299, hp := Block17152.hp191299, r := 38554, t := 170232, hrt := by decide, hc1 := Block17152.hc1191299, hpExp := Block17152.hpExp191299, ht := by decide },
  { original := ⟨17332, by norm_num⟩, p := 191299, hp := Block17152.hp191299, r := 91799, t := 89919, hrt := by decide, hc1 := Block17152.hc1191299, hpExp := Block17152.hpExp191299, ht := by decide },
  { original := ⟨17333, by norm_num⟩, p := 191299, hp := Block17152.hp191299, r := 156538, t := 122447, hrt := by decide, hc1 := Block17152.hc1191299, hpExp := Block17152.hpExp191299, ht := by decide },
  { original := ⟨17334, by norm_num⟩, p := 191339, hp := Block17152.hp191339, r := 39020, t := 161911, hrt := by decide, hc1 := Block17152.hc1191339, hpExp := Block17152.hpExp191339, ht := by decide },
  { original := ⟨17335, by norm_num⟩, p := 191341, hp := Block17152.hp191341, r := 183747, t := 44942, hrt := by decide, hc1 := Block17152.hc1191341, hpExp := Block17152.hpExp191341, ht := by decide },
  { original := ⟨17336, by norm_num⟩, p := 191353, hp := Block17152.hp191353, r := 82776, t := 182758, hrt := by decide, hc1 := Block17152.hc1191353, hpExp := Block17152.hpExp191353, ht := by decide },
  { original := ⟨17337, by norm_num⟩, p := 191441, hp := Block17152.hp191441, r := 104151, t := 185227, hrt := by decide, hc1 := Block17152.hc1191441, hpExp := Block17152.hpExp191441, ht := by decide },
  { original := ⟨17338, by norm_num⟩, p := 191449, hp := Block17152.hp191449, r := 176470, t := 179618, hrt := by decide, hc1 := Block17152.hc1191449, hpExp := Block17152.hpExp191449, ht := by decide },
  { original := ⟨17339, by norm_num⟩, p := 191459, hp := Block17152.hp191459, r := 13967, t := 160775, hrt := by decide, hc1 := Block17152.hc1191459, hpExp := Block17152.hpExp191459, ht := by decide },
  { original := ⟨17340, by norm_num⟩, p := 191461, hp := Block17152.hp191461, r := 34434, t := 15638, hrt := by decide, hc1 := Block17152.hc1191461, hpExp := Block17152.hpExp191461, ht := by decide },
  { original := ⟨17341, by norm_num⟩, p := 191467, hp := Block17152.hp191467, r := 98761, t := 91479, hrt := by decide, hc1 := Block17152.hc1191467, hpExp := Block17152.hpExp191467, ht := by decide },
  { original := ⟨17342, by norm_num⟩, p := 191491, hp := Block17152.hp191491, r := 68179, t := 48917, hrt := by decide, hc1 := Block17152.hc1191491, hpExp := Block17152.hpExp191491, ht := by decide },
  { original := ⟨17343, by norm_num⟩, p := 191497, hp := Block17152.hp191497, r := 100345, t := 46775, hrt := by decide, hc1 := Block17152.hc1191497, hpExp := Block17152.hpExp191497, ht := by decide },
  { original := ⟨17344, by norm_num⟩, p := 191507, hp := Block17152.hp191507, r := 26294, t := 173938, hrt := by decide, hc1 := Block17152.hc1191507, hpExp := Block17152.hpExp191507, ht := by decide },
  { original := ⟨17345, by norm_num⟩, p := 191509, hp := Block17152.hp191509, r := 40721, t := 184636, hrt := by decide, hc1 := Block17152.hc1191509, hpExp := Block17152.hpExp191509, ht := by decide },
  { original := ⟨17346, by norm_num⟩, p := 191531, hp := Block17152.hp191531, r := 138657, t := 107400, hrt := by decide, hc1 := Block17152.hc1191531, hpExp := Block17152.hpExp191531, ht := by decide },
  { original := ⟨17347, by norm_num⟩, p := 191533, hp := Block17152.hp191533, r := 89301, t := 11994, hrt := by decide, hc1 := Block17152.hc1191533, hpExp := Block17152.hpExp191533, ht := by decide },
  { original := ⟨17348, by norm_num⟩, p := 191537, hp := Block17152.hp191537, r := 106257, t := 57243, hrt := by decide, hc1 := Block17152.hc1191537, hpExp := Block17152.hpExp191537, ht := by decide },
  { original := ⟨17349, by norm_num⟩, p := 191537, hp := Block17152.hp191537, r := 127252, t := 17315, hrt := by decide, hc1 := Block17152.hc1191537, hpExp := Block17152.hpExp191537, ht := by decide },
  { original := ⟨17350, by norm_num⟩, p := 191537, hp := Block17152.hp191537, r := 145536, t := 116979, hrt := by decide, hc1 := Block17152.hc1191537, hpExp := Block17152.hpExp191537, ht := by decide },
  { original := ⟨17351, by norm_num⟩, p := 191561, hp := Block17152.hp191561, r := 185872, t := 91024, hrt := by decide, hc1 := Block17152.hc1191561, hpExp := Block17152.hpExp191561, ht := by decide },
  { original := ⟨17352, by norm_num⟩, p := 191563, hp := Block17152.hp191563, r := 1046, t := 137779, hrt := by decide, hc1 := Block17152.hc1191563, hpExp := Block17152.hpExp191563, ht := by decide },
  { original := ⟨17353, by norm_num⟩, p := 191579, hp := Block17152.hp191579, r := 94024, t := 8534, hrt := by decide, hc1 := Block17152.hc1191579, hpExp := Block17152.hpExp191579, ht := by decide },
  { original := ⟨17354, by norm_num⟩, p := 191621, hp := Block17152.hp191621, r := 53294, t := 50609, hrt := by decide, hc1 := Block17152.hc1191621, hpExp := Block17152.hpExp191621, ht := by decide },
  { original := ⟨17355, by norm_num⟩, p := 191621, hp := Block17152.hp191621, r := 105523, t := 148931, hrt := by decide, hc1 := Block17152.hc1191621, hpExp := Block17152.hpExp191621, ht := by decide },
  { original := ⟨17356, by norm_num⟩, p := 191621, hp := Block17152.hp191621, r := 144841, t := 183702, hrt := by decide, hc1 := Block17152.hc1191621, hpExp := Block17152.hpExp191621, ht := by decide },
  { original := ⟨17357, by norm_num⟩, p := 191657, hp := Block17152.hp191657, r := 178939, t := 100227, hrt := by decide, hc1 := Block17152.hc1191657, hpExp := Block17152.hpExp191657, ht := by decide },
  { original := ⟨17358, by norm_num⟩, p := 191669, hp := Block17152.hp191669, r := 116538, t := 92943, hrt := by decide, hc1 := Block17152.hc1191669, hpExp := Block17152.hpExp191669, ht := by decide },
  { original := ⟨17359, by norm_num⟩, p := 191669, hp := Block17152.hp191669, r := 118716, t := 63710, hrt := by decide, hc1 := Block17152.hc1191669, hpExp := Block17152.hpExp191669, ht := by decide },
  { original := ⟨17360, by norm_num⟩, p := 191669, hp := Block17152.hp191669, r := 177811, t := 35016, hrt := by decide, hc1 := Block17152.hc1191669, hpExp := Block17152.hpExp191669, ht := by decide },
  { original := ⟨17361, by norm_num⟩, p := 191671, hp := Block17152.hp191671, r := 115261, t := 6769, hrt := by decide, hc1 := Block17152.hc1191671, hpExp := Block17152.hpExp191671, ht := by decide },
  { original := ⟨17362, by norm_num⟩, p := 191677, hp := Block17152.hp191677, r := 89714, t := 94088, hrt := by decide, hc1 := Block17152.hc1191677, hpExp := Block17152.hpExp191677, ht := by decide },
  { original := ⟨17363, by norm_num⟩, p := 191689, hp := Block17152.hp191689, r := 95412, t := 4580, hrt := by decide, hc1 := Block17152.hc1191689, hpExp := Block17152.hpExp191689, ht := by decide },
  { original := ⟨17364, by norm_num⟩, p := 191693, hp := Block17152.hp191693, r := 23028, t := 176391, hrt := by decide, hc1 := Block17152.hc1191693, hpExp := Block17152.hpExp191693, ht := by decide },
  { original := ⟨17365, by norm_num⟩, p := 191717, hp := Block17152.hp191717, r := 32218, t := 7428, hrt := by decide, hc1 := Block17152.hc1191717, hpExp := Block17152.hpExp191717, ht := by decide },
  { original := ⟨17366, by norm_num⟩, p := 191749, hp := Block17152.hp191749, r := 56273, t := 99326, hrt := by decide, hc1 := Block17152.hc1191749, hpExp := Block17152.hpExp191749, ht := by decide },
  { original := ⟨17367, by norm_num⟩, p := 191773, hp := Block17152.hp191773, r := 170793, t := 101622, hrt := by decide, hc1 := Block17152.hc1191773, hpExp := Block17152.hpExp191773, ht := by decide },
  { original := ⟨17368, by norm_num⟩, p := 191783, hp := Block17152.hp191783, r := 54033, t := 116929, hrt := by decide, hc1 := Block17152.hc1191783, hpExp := Block17152.hpExp191783, ht := by decide },
  { original := ⟨17369, by norm_num⟩, p := 191791, hp := Block17152.hp191791, r := 39537, t := 51712, hrt := by decide, hc1 := Block17152.hc1191791, hpExp := Block17152.hpExp191791, ht := by decide },
  { original := ⟨17370, by norm_num⟩, p := 191791, hp := Block17152.hp191791, r := 140706, t := 17158, hrt := by decide, hc1 := Block17152.hc1191791, hpExp := Block17152.hpExp191791, ht := by decide },
  { original := ⟨17371, by norm_num⟩, p := 191791, hp := Block17152.hp191791, r := 157765, t := 122921, hrt := by decide, hc1 := Block17152.hc1191791, hpExp := Block17152.hpExp191791, ht := by decide },
  { original := ⟨17372, by norm_num⟩, p := 191801, hp := Block17152.hp191801, r := 51419, t := 3190, hrt := by decide, hc1 := Block17152.hc1191801, hpExp := Block17152.hpExp191801, ht := by decide },
  { original := ⟨17373, by norm_num⟩, p := 191803, hp := Block17152.hp191803, r := 7889, t := 170335, hrt := by decide, hc1 := Block17152.hc1191803, hpExp := Block17152.hpExp191803, ht := by decide },
  { original := ⟨17374, by norm_num⟩, p := 191827, hp := Block17152.hp191827, r := 74764, t := 125524, hrt := by decide, hc1 := Block17152.hc1191827, hpExp := Block17152.hpExp191827, ht := by decide },
  { original := ⟨17375, by norm_num⟩, p := 191827, hp := Block17152.hp191827, r := 122766, t := 110871, hrt := by decide, hc1 := Block17152.hc1191827, hpExp := Block17152.hpExp191827, ht := by decide },
  { original := ⟨17376, by norm_num⟩, p := 191827, hp := Block17152.hp191827, r := 173029, t := 147259, hrt := by decide, hc1 := Block17152.hc1191827, hpExp := Block17152.hpExp191827, ht := by decide },
  { original := ⟨17377, by norm_num⟩, p := 191833, hp := Block17152.hp191833, r := 92688, t := 37173, hrt := by decide, hc1 := Block17152.hc1191833, hpExp := Block17152.hpExp191833, ht := by decide },
  { original := ⟨17378, by norm_num⟩, p := 191899, hp := Block17152.hp191899, r := 56024, t := 98735, hrt := by decide, hc1 := Block17152.hc1191899, hpExp := Block17152.hpExp191899, ht := by decide },
  { original := ⟨17379, by norm_num⟩, p := 191899, hp := Block17152.hp191899, r := 108347, t := 24344, hrt := by decide, hc1 := Block17152.hc1191899, hpExp := Block17152.hpExp191899, ht := by decide },
  { original := ⟨17380, by norm_num⟩, p := 191899, hp := Block17152.hp191899, r := 141320, t := 68820, hrt := by decide, hc1 := Block17152.hc1191899, hpExp := Block17152.hpExp191899, ht := by decide },
  { original := ⟨17381, by norm_num⟩, p := 191903, hp := Block17152.hp191903, r := 58116, t := 166340, hrt := by decide, hc1 := Block17152.hc1191903, hpExp := Block17152.hpExp191903, ht := by decide },
  { original := ⟨17382, by norm_num⟩, p := 191953, hp := Block17152.hp191953, r := 43291, t := 7156, hrt := by decide, hc1 := Block17152.hc1191953, hpExp := Block17152.hpExp191953, ht := by decide },
  { original := ⟨17383, by norm_num⟩, p := 191969, hp := Block17152.hp191969, r := 115517, t := 160932, hrt := by decide, hc1 := Block17152.hc1191969, hpExp := Block17152.hpExp191969, ht := by decide },
  { original := ⟨17384, by norm_num⟩, p := 191977, hp := Block17152.hp191977, r := 132723, t := 10611, hrt := by decide, hc1 := Block17152.hc1191977, hpExp := Block17152.hpExp191977, ht := by decide },
  { original := ⟨17385, by norm_num⟩, p := 191999, hp := Block17152.hp191999, r := 152076, t := 177108, hrt := by decide, hc1 := Block17152.hc1191999, hpExp := Block17152.hpExp191999, ht := by decide },
  { original := ⟨17386, by norm_num⟩, p := 192013, hp := Block17152.hp192013, r := 123196, t := 13553, hrt := by decide, hc1 := Block17152.hc1192013, hpExp := Block17152.hpExp192013, ht := by decide },
  { original := ⟨17387, by norm_num⟩, p := 192029, hp := Block17152.hp192029, r := 94012, t := 99600, hrt := by decide, hc1 := Block17152.hc1192029, hpExp := Block17152.hpExp192029, ht := by decide },
  { original := ⟨17388, by norm_num⟩, p := 192037, hp := Block17152.hp192037, r := 98423, t := 14315, hrt := by decide, hc1 := Block17152.hc1192037, hpExp := Block17152.hpExp192037, ht := by decide },
  { original := ⟨17389, by norm_num⟩, p := 192037, hp := Block17152.hp192037, r := 174889, t := 64259, hrt := by decide, hc1 := Block17152.hc1192037, hpExp := Block17152.hpExp192037, ht := by decide },
  { original := ⟨17390, by norm_num⟩, p := 192037, hp := Block17152.hp192037, r := 181165, t := 113463, hrt := by decide, hc1 := Block17152.hc1192037, hpExp := Block17152.hpExp192037, ht := by decide },
  { original := ⟨17391, by norm_num⟩, p := 192103, hp := Block17152.hp192103, r := 35805, t := 119866, hrt := by decide, hc1 := Block17152.hc1192103, hpExp := Block17152.hpExp192103, ht := by decide },
  { original := ⟨17392, by norm_num⟩, p := 192103, hp := Block17152.hp192103, r := 109804, t := 149735, hrt := by decide, hc1 := Block17152.hc1192103, hpExp := Block17152.hpExp192103, ht := by decide },
  { original := ⟨17393, by norm_num⟩, p := 192103, hp := Block17152.hp192103, r := 138815, t := 114605, hrt := by decide, hc1 := Block17152.hc1192103, hpExp := Block17152.hpExp192103, ht := by decide },
  { original := ⟨17394, by norm_num⟩, p := 192113, hp := Block17152.hp192113, r := 19640, t := 131664, hrt := by decide, hc1 := Block17152.hc1192113, hpExp := Block17152.hpExp192113, ht := by decide },
  { original := ⟨17395, by norm_num⟩, p := 192121, hp := Block17152.hp192121, r := 131104, t := 147209, hrt := by decide, hc1 := Block17152.hc1192121, hpExp := Block17152.hpExp192121, ht := by decide },
  { original := ⟨17396, by norm_num⟩, p := 192133, hp := Block17152.hp192133, r := 33889, t := 90748, hrt := by decide, hc1 := Block17152.hc1192133, hpExp := Block17152.hpExp192133, ht := by decide },
  { original := ⟨17397, by norm_num⟩, p := 192149, hp := Block17152.hp192149, r := 163393, t := 146929, hrt := by decide, hc1 := Block17152.hc1192149, hpExp := Block17152.hpExp192149, ht := by decide },
  { original := ⟨17398, by norm_num⟩, p := 192173, hp := Block17152.hp192173, r := 188800, t := 124725, hrt := by decide, hc1 := Block17152.hc1192173, hpExp := Block17152.hpExp192173, ht := by decide },
  { original := ⟨17399, by norm_num⟩, p := 192191, hp := Block17152.hp192191, r := 156253, t := 154507, hrt := by decide, hc1 := Block17152.hc1192191, hpExp := Block17152.hpExp192191, ht := by decide },
  { original := ⟨17400, by norm_num⟩, p := 192191, hp := Block17152.hp192191, r := 182628, t := 5759, hrt := by decide, hc1 := Block17152.hc1192191, hpExp := Block17152.hpExp192191, ht := by decide },
  { original := ⟨17401, by norm_num⟩, p := 192191, hp := Block17152.hp192191, r := 189542, t := 31925, hrt := by decide, hc1 := Block17152.hc1192191, hpExp := Block17152.hpExp192191, ht := by decide },
  { original := ⟨17402, by norm_num⟩, p := 192229, hp := Block17152.hp192229, r := 172332, t := 188556, hrt := by decide, hc1 := Block17152.hc1192229, hpExp := Block17152.hpExp192229, ht := by decide },
  { original := ⟨17403, by norm_num⟩, p := 192239, hp := Block17152.hp192239, r := 158493, t := 153721, hrt := by decide, hc1 := Block17152.hc1192239, hpExp := Block17152.hpExp192239, ht := by decide },
  { original := ⟨17404, by norm_num⟩, p := 192259, hp := Block17152.hp192259, r := 157116, t := 81625, hrt := by decide, hc1 := Block17152.hc1192259, hpExp := Block17152.hpExp192259, ht := by decide },
  { original := ⟨17405, by norm_num⟩, p := 192263, hp := Block17152.hp192263, r := 103247, t := 81001, hrt := by decide, hc1 := Block17152.hc1192263, hpExp := Block17152.hpExp192263, ht := by decide },
  { original := ⟨17406, by norm_num⟩, p := 192271, hp := Block17152.hp192271, r := 167876, t := 111689, hrt := by decide, hc1 := Block17152.hc1192271, hpExp := Block17152.hpExp192271, ht := by decide },
  { original := ⟨17407, by norm_num⟩, p := 192307, hp := Block17152.hp192307, r := 41928, t := 131034, hrt := by decide, hc1 := Block17152.hc1192307, hpExp := Block17152.hpExp192307, ht := by decide },
  { original := ⟨17408, by norm_num⟩, p := 192323, hp := Block17152.hp192323, r := 101546, t := 127505, hrt := by decide, hc1 := Block17152.hc1192323, hpExp := Block17152.hpExp192323, ht := by decide },
  { original := ⟨17409, by norm_num⟩, p := 192341, hp := Block17152.hp192341, r := 26345, t := 158742, hrt := by decide, hc1 := Block17152.hc1192341, hpExp := Block17152.hpExp192341, ht := by decide },
  { original := ⟨17410, by norm_num⟩, p := 192343, hp := Block17152.hp192343, r := 15523, t := 18899, hrt := by decide, hc1 := Block17152.hc1192343, hpExp := Block17152.hpExp192343, ht := by decide },
  { original := ⟨17411, by norm_num⟩, p := 192343, hp := Block17152.hp192343, r := 63239, t := 111971, hrt := by decide, hc1 := Block17152.hc1192343, hpExp := Block17152.hpExp192343, ht := by decide },
  { original := ⟨17412, by norm_num⟩, p := 192343, hp := Block17152.hp192343, r := 80517, t := 61473, hrt := by decide, hc1 := Block17152.hc1192343, hpExp := Block17152.hpExp192343, ht := by decide },
  { original := ⟨17413, by norm_num⟩, p := 192347, hp := Block17152.hp192347, r := 64242, t := 32965, hrt := by decide, hc1 := Block17152.hc1192347, hpExp := Block17152.hpExp192347, ht := by decide },
  { original := ⟨17414, by norm_num⟩, p := 192377, hp := Block17152.hp192377, r := 90851, t := 118395, hrt := by decide, hc1 := Block17152.hc1192377, hpExp := Block17152.hpExp192377, ht := by decide },
  { original := ⟨17415, by norm_num⟩, p := 192383, hp := Block17152.hp192383, r := 57317, t := 10127, hrt := by decide, hc1 := Block17152.hc1192383, hpExp := Block17152.hpExp192383, ht := by decide },
  { original := ⟨17416, by norm_num⟩, p := 192391, hp := Block17152.hp192391, r := 1130, t := 135879, hrt := by decide, hc1 := Block17152.hc1192391, hpExp := Block17152.hpExp192391, ht := by decide },
  { original := ⟨17417, by norm_num⟩, p := 192391, hp := Block17152.hp192391, r := 132785, t := 64341, hrt := by decide, hc1 := Block17152.hc1192391, hpExp := Block17152.hpExp192391, ht := by decide },
  { original := ⟨17418, by norm_num⟩, p := 192391, hp := Block17152.hp192391, r := 165543, t := 184562, hrt := by decide, hc1 := Block17152.hc1192391, hpExp := Block17152.hpExp192391, ht := by decide },
  { original := ⟨17419, by norm_num⟩, p := 192461, hp := Block17152.hp192461, r := 5682, t := 154537, hrt := by decide, hc1 := Block17152.hc1192461, hpExp := Block17152.hpExp192461, ht := by decide },
  { original := ⟨17420, by norm_num⟩, p := 192463, hp := Block17152.hp192463, r := 161718, t := 63234, hrt := by decide, hc1 := Block17152.hc1192463, hpExp := Block17152.hpExp192463, ht := by decide },
  { original := ⟨17421, by norm_num⟩, p := 192497, hp := Block17152.hp192497, r := 121658, t := 183652, hrt := by decide, hc1 := Block17152.hc1192497, hpExp := Block17152.hpExp192497, ht := by decide },
  { original := ⟨17422, by norm_num⟩, p := 192497, hp := Block17152.hp192497, r := 181056, t := 145897, hrt := by decide, hc1 := Block17152.hc1192497, hpExp := Block17152.hpExp192497, ht := by decide },
  { original := ⟨17423, by norm_num⟩, p := 192497, hp := Block17152.hp192497, r := 181884, t := 55445, hrt := by decide, hc1 := Block17152.hc1192497, hpExp := Block17152.hpExp192497, ht := by decide },
  { original := ⟨17424, by norm_num⟩, p := 192547, hp := Block17152.hp192547, r := 52321, t := 119935, hrt := by decide, hc1 := Block17152.hc1192547, hpExp := Block17152.hpExp192547, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime17152 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert17152 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert17152_original : CertSeq 17152 cert17152 := by intro i; fin_cases i <;> rfl

theorem cert17152_rawRoot (i : Fin 256) : rawEval (cert17152 i).p (cert17152 i).r = 0 := by
  exact cert_rawRoot (cert17152 i)

@[simp] theorem prime17152_absNorm (i : Fin 256) :
    (prime17152 i).asIdeal.absNorm = (cert17152 i).p := by
  simp [prime17152]

@[simp] theorem prime17152_inertiaDeg (i : Fin 256) :
    (prime17152 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime17152]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert17152_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert17152_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime17152_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime17152_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
