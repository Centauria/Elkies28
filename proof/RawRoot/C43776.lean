import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block43776
theorem hp531173 : Nat.Prime 531173 := by norm_num
theorem hc1531173 : (K28Cubic.c1 : ZMod 531173) ≠ 0 := by decide
theorem hpExp531173 : ¬ 531173 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 531173 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp531197 : Nat.Prime 531197 := by norm_num
theorem hc1531197 : (K28Cubic.c1 : ZMod 531197) ≠ 0 := by decide
theorem hpExp531197 : ¬ 531197 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 531197 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp531203 : Nat.Prime 531203 := by norm_num
theorem hc1531203 : (K28Cubic.c1 : ZMod 531203) ≠ 0 := by decide
theorem hpExp531203 : ¬ 531203 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 531203 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp531229 : Nat.Prime 531229 := by norm_num
theorem hc1531229 : (K28Cubic.c1 : ZMod 531229) ≠ 0 := by decide
theorem hpExp531229 : ¬ 531229 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 531229 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp531239 : Nat.Prime 531239 := by norm_num
theorem hc1531239 : (K28Cubic.c1 : ZMod 531239) ≠ 0 := by decide
theorem hpExp531239 : ¬ 531239 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 531239 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp531253 : Nat.Prime 531253 := by norm_num
theorem hc1531253 : (K28Cubic.c1 : ZMod 531253) ≠ 0 := by decide
theorem hpExp531253 : ¬ 531253 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 531253 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp531263 : Nat.Prime 531263 := by norm_num
theorem hc1531263 : (K28Cubic.c1 : ZMod 531263) ≠ 0 := by decide
theorem hpExp531263 : ¬ 531263 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 531263 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp531281 : Nat.Prime 531281 := by norm_num
theorem hc1531281 : (K28Cubic.c1 : ZMod 531281) ≠ 0 := by decide
theorem hpExp531281 : ¬ 531281 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 531281 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp531287 : Nat.Prime 531287 := by norm_num
theorem hc1531287 : (K28Cubic.c1 : ZMod 531287) ≠ 0 := by decide
theorem hpExp531287 : ¬ 531287 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 531287 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp531299 : Nat.Prime 531299 := by norm_num
theorem hc1531299 : (K28Cubic.c1 : ZMod 531299) ≠ 0 := by decide
theorem hpExp531299 : ¬ 531299 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 531299 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp531331 : Nat.Prime 531331 := by norm_num
theorem hc1531331 : (K28Cubic.c1 : ZMod 531331) ≠ 0 := by decide
theorem hpExp531331 : ¬ 531331 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 531331 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp531337 : Nat.Prime 531337 := by norm_num
theorem hc1531337 : (K28Cubic.c1 : ZMod 531337) ≠ 0 := by decide
theorem hpExp531337 : ¬ 531337 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 531337 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp531343 : Nat.Prime 531343 := by norm_num
theorem hc1531343 : (K28Cubic.c1 : ZMod 531343) ≠ 0 := by decide
theorem hpExp531343 : ¬ 531343 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 531343 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp531347 : Nat.Prime 531347 := by norm_num
theorem hc1531347 : (K28Cubic.c1 : ZMod 531347) ≠ 0 := by decide
theorem hpExp531347 : ¬ 531347 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 531347 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp531353 : Nat.Prime 531353 := by norm_num
theorem hc1531353 : (K28Cubic.c1 : ZMod 531353) ≠ 0 := by decide
theorem hpExp531353 : ¬ 531353 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 531353 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp531457 : Nat.Prime 531457 := by norm_num
theorem hc1531457 : (K28Cubic.c1 : ZMod 531457) ≠ 0 := by decide
theorem hpExp531457 : ¬ 531457 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 531457 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp531481 : Nat.Prime 531481 := by norm_num
theorem hc1531481 : (K28Cubic.c1 : ZMod 531481) ≠ 0 := by decide
theorem hpExp531481 : ¬ 531481 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 531481 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp531521 : Nat.Prime 531521 := by norm_num
theorem hc1531521 : (K28Cubic.c1 : ZMod 531521) ≠ 0 := by decide
theorem hpExp531521 : ¬ 531521 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 531521 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp531547 : Nat.Prime 531547 := by norm_num
theorem hc1531547 : (K28Cubic.c1 : ZMod 531547) ≠ 0 := by decide
theorem hpExp531547 : ¬ 531547 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 531547 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp531551 : Nat.Prime 531551 := by norm_num
theorem hc1531551 : (K28Cubic.c1 : ZMod 531551) ≠ 0 := by decide
theorem hpExp531551 : ¬ 531551 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 531551 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp531571 : Nat.Prime 531571 := by norm_num
theorem hc1531571 : (K28Cubic.c1 : ZMod 531571) ≠ 0 := by decide
theorem hpExp531571 : ¬ 531571 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 531571 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp531589 : Nat.Prime 531589 := by norm_num
theorem hc1531589 : (K28Cubic.c1 : ZMod 531589) ≠ 0 := by decide
theorem hpExp531589 : ¬ 531589 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 531589 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp531613 : Nat.Prime 531613 := by norm_num
theorem hc1531613 : (K28Cubic.c1 : ZMod 531613) ≠ 0 := by decide
theorem hpExp531613 : ¬ 531613 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 531613 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp531637 : Nat.Prime 531637 := by norm_num
theorem hc1531637 : (K28Cubic.c1 : ZMod 531637) ≠ 0 := by decide
theorem hpExp531637 : ¬ 531637 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 531637 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp531667 : Nat.Prime 531667 := by norm_num
theorem hc1531667 : (K28Cubic.c1 : ZMod 531667) ≠ 0 := by decide
theorem hpExp531667 : ¬ 531667 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 531667 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp531673 : Nat.Prime 531673 := by norm_num
theorem hc1531673 : (K28Cubic.c1 : ZMod 531673) ≠ 0 := by decide
theorem hpExp531673 : ¬ 531673 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 531673 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp531689 : Nat.Prime 531689 := by norm_num
theorem hc1531689 : (K28Cubic.c1 : ZMod 531689) ≠ 0 := by decide
theorem hpExp531689 : ¬ 531689 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 531689 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp531701 : Nat.Prime 531701 := by norm_num
theorem hc1531701 : (K28Cubic.c1 : ZMod 531701) ≠ 0 := by decide
theorem hpExp531701 : ¬ 531701 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 531701 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp531793 : Nat.Prime 531793 := by norm_num
theorem hc1531793 : (K28Cubic.c1 : ZMod 531793) ≠ 0 := by decide
theorem hpExp531793 : ¬ 531793 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 531793 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp531821 : Nat.Prime 531821 := by norm_num
theorem hc1531821 : (K28Cubic.c1 : ZMod 531821) ≠ 0 := by decide
theorem hpExp531821 : ¬ 531821 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 531821 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp531841 : Nat.Prime 531841 := by norm_num
theorem hc1531841 : (K28Cubic.c1 : ZMod 531841) ≠ 0 := by decide
theorem hpExp531841 : ¬ 531841 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 531841 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp531857 : Nat.Prime 531857 := by norm_num
theorem hc1531857 : (K28Cubic.c1 : ZMod 531857) ≠ 0 := by decide
theorem hpExp531857 : ¬ 531857 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 531857 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp531863 : Nat.Prime 531863 := by norm_num
theorem hc1531863 : (K28Cubic.c1 : ZMod 531863) ≠ 0 := by decide
theorem hpExp531863 : ¬ 531863 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 531863 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp531871 : Nat.Prime 531871 := by norm_num
theorem hc1531871 : (K28Cubic.c1 : ZMod 531871) ≠ 0 := by decide
theorem hpExp531871 : ¬ 531871 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 531871 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp531901 : Nat.Prime 531901 := by norm_num
theorem hc1531901 : (K28Cubic.c1 : ZMod 531901) ≠ 0 := by decide
theorem hpExp531901 : ¬ 531901 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 531901 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp531911 : Nat.Prime 531911 := by norm_num
theorem hc1531911 : (K28Cubic.c1 : ZMod 531911) ≠ 0 := by decide
theorem hpExp531911 : ¬ 531911 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 531911 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp531977 : Nat.Prime 531977 := by norm_num
theorem hc1531977 : (K28Cubic.c1 : ZMod 531977) ≠ 0 := by decide
theorem hpExp531977 : ¬ 531977 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 531977 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp531983 : Nat.Prime 531983 := by norm_num
theorem hc1531983 : (K28Cubic.c1 : ZMod 531983) ≠ 0 := by decide
theorem hpExp531983 : ¬ 531983 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 531983 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp531989 : Nat.Prime 531989 := by norm_num
theorem hc1531989 : (K28Cubic.c1 : ZMod 531989) ≠ 0 := by decide
theorem hpExp531989 : ¬ 531989 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 531989 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp531997 : Nat.Prime 531997 := by norm_num
theorem hc1531997 : (K28Cubic.c1 : ZMod 531997) ≠ 0 := by decide
theorem hpExp531997 : ¬ 531997 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 531997 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp532001 : Nat.Prime 532001 := by norm_num
theorem hc1532001 : (K28Cubic.c1 : ZMod 532001) ≠ 0 := by decide
theorem hpExp532001 : ¬ 532001 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 532001 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp532009 : Nat.Prime 532009 := by norm_num
theorem hc1532009 : (K28Cubic.c1 : ZMod 532009) ≠ 0 := by decide
theorem hpExp532009 : ¬ 532009 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 532009 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp532027 : Nat.Prime 532027 := by norm_num
theorem hc1532027 : (K28Cubic.c1 : ZMod 532027) ≠ 0 := by decide
theorem hpExp532027 : ¬ 532027 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 532027 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp532033 : Nat.Prime 532033 := by norm_num
theorem hc1532033 : (K28Cubic.c1 : ZMod 532033) ≠ 0 := by decide
theorem hpExp532033 : ¬ 532033 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 532033 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp532061 : Nat.Prime 532061 := by norm_num
theorem hc1532061 : (K28Cubic.c1 : ZMod 532061) ≠ 0 := by decide
theorem hpExp532061 : ¬ 532061 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 532061 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp532069 : Nat.Prime 532069 := by norm_num
theorem hc1532069 : (K28Cubic.c1 : ZMod 532069) ≠ 0 := by decide
theorem hpExp532069 : ¬ 532069 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 532069 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp532093 : Nat.Prime 532093 := by norm_num
theorem hc1532093 : (K28Cubic.c1 : ZMod 532093) ≠ 0 := by decide
theorem hpExp532093 : ¬ 532093 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 532093 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp532099 : Nat.Prime 532099 := by norm_num
theorem hc1532099 : (K28Cubic.c1 : ZMod 532099) ≠ 0 := by decide
theorem hpExp532099 : ¬ 532099 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 532099 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp532153 : Nat.Prime 532153 := by norm_num
theorem hc1532153 : (K28Cubic.c1 : ZMod 532153) ≠ 0 := by decide
theorem hpExp532153 : ¬ 532153 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 532153 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp532163 : Nat.Prime 532163 := by norm_num
theorem hc1532163 : (K28Cubic.c1 : ZMod 532163) ≠ 0 := by decide
theorem hpExp532163 : ¬ 532163 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 532163 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp532183 : Nat.Prime 532183 := by norm_num
theorem hc1532183 : (K28Cubic.c1 : ZMod 532183) ≠ 0 := by decide
theorem hpExp532183 : ¬ 532183 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 532183 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp532187 : Nat.Prime 532187 := by norm_num
theorem hc1532187 : (K28Cubic.c1 : ZMod 532187) ≠ 0 := by decide
theorem hpExp532187 : ¬ 532187 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 532187 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp532199 : Nat.Prime 532199 := by norm_num
theorem hc1532199 : (K28Cubic.c1 : ZMod 532199) ≠ 0 := by decide
theorem hpExp532199 : ¬ 532199 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 532199 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp532241 : Nat.Prime 532241 := by norm_num
theorem hc1532241 : (K28Cubic.c1 : ZMod 532241) ≠ 0 := by decide
theorem hpExp532241 : ¬ 532241 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 532241 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp532261 : Nat.Prime 532261 := by norm_num
theorem hc1532261 : (K28Cubic.c1 : ZMod 532261) ≠ 0 := by decide
theorem hpExp532261 : ¬ 532261 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 532261 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp532283 : Nat.Prime 532283 := by norm_num
theorem hc1532283 : (K28Cubic.c1 : ZMod 532283) ≠ 0 := by decide
theorem hpExp532283 : ¬ 532283 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 532283 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp532307 : Nat.Prime 532307 := by norm_num
theorem hc1532307 : (K28Cubic.c1 : ZMod 532307) ≠ 0 := by decide
theorem hpExp532307 : ¬ 532307 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 532307 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp532313 : Nat.Prime 532313 := by norm_num
theorem hc1532313 : (K28Cubic.c1 : ZMod 532313) ≠ 0 := by decide
theorem hpExp532313 : ¬ 532313 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 532313 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp532327 : Nat.Prime 532327 := by norm_num
theorem hc1532327 : (K28Cubic.c1 : ZMod 532327) ≠ 0 := by decide
theorem hpExp532327 : ¬ 532327 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 532327 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp532331 : Nat.Prime 532331 := by norm_num
theorem hc1532331 : (K28Cubic.c1 : ZMod 532331) ≠ 0 := by decide
theorem hpExp532331 : ¬ 532331 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 532331 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp532333 : Nat.Prime 532333 := by norm_num
theorem hc1532333 : (K28Cubic.c1 : ZMod 532333) ≠ 0 := by decide
theorem hpExp532333 : ¬ 532333 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 532333 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp532349 : Nat.Prime 532349 := by norm_num
theorem hc1532349 : (K28Cubic.c1 : ZMod 532349) ≠ 0 := by decide
theorem hpExp532349 : ¬ 532349 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 532349 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp532379 : Nat.Prime 532379 := by norm_num
theorem hc1532379 : (K28Cubic.c1 : ZMod 532379) ≠ 0 := by decide
theorem hpExp532379 : ¬ 532379 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 532379 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp532403 : Nat.Prime 532403 := by norm_num
theorem hc1532403 : (K28Cubic.c1 : ZMod 532403) ≠ 0 := by decide
theorem hpExp532403 : ¬ 532403 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 532403 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp532417 : Nat.Prime 532417 := by norm_num
theorem hc1532417 : (K28Cubic.c1 : ZMod 532417) ≠ 0 := by decide
theorem hpExp532417 : ¬ 532417 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 532417 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp532421 : Nat.Prime 532421 := by norm_num
theorem hc1532421 : (K28Cubic.c1 : ZMod 532421) ≠ 0 := by decide
theorem hpExp532421 : ¬ 532421 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 532421 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp532453 : Nat.Prime 532453 := by norm_num
theorem hc1532453 : (K28Cubic.c1 : ZMod 532453) ≠ 0 := by decide
theorem hpExp532453 : ¬ 532453 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 532453 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp532489 : Nat.Prime 532489 := by norm_num
theorem hc1532489 : (K28Cubic.c1 : ZMod 532489) ≠ 0 := by decide
theorem hpExp532489 : ¬ 532489 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 532489 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp532529 : Nat.Prime 532529 := by norm_num
theorem hc1532529 : (K28Cubic.c1 : ZMod 532529) ≠ 0 := by decide
theorem hpExp532529 : ¬ 532529 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 532529 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp532531 : Nat.Prime 532531 := by norm_num
theorem hc1532531 : (K28Cubic.c1 : ZMod 532531) ≠ 0 := by decide
theorem hpExp532531 : ¬ 532531 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 532531 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp532603 : Nat.Prime 532603 := by norm_num
theorem hc1532603 : (K28Cubic.c1 : ZMod 532603) ≠ 0 := by decide
theorem hpExp532603 : ¬ 532603 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 532603 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp532607 : Nat.Prime 532607 := by norm_num
theorem hc1532607 : (K28Cubic.c1 : ZMod 532607) ≠ 0 := by decide
theorem hpExp532607 : ¬ 532607 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 532607 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp532621 : Nat.Prime 532621 := by norm_num
theorem hc1532621 : (K28Cubic.c1 : ZMod 532621) ≠ 0 := by decide
theorem hpExp532621 : ¬ 532621 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 532621 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp532633 : Nat.Prime 532633 := by norm_num
theorem hc1532633 : (K28Cubic.c1 : ZMod 532633) ≠ 0 := by decide
theorem hpExp532633 : ¬ 532633 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 532633 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp532639 : Nat.Prime 532639 := by norm_num
theorem hc1532639 : (K28Cubic.c1 : ZMod 532639) ≠ 0 := by decide
theorem hpExp532639 : ¬ 532639 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 532639 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp532663 : Nat.Prime 532663 := by norm_num
theorem hc1532663 : (K28Cubic.c1 : ZMod 532663) ≠ 0 := by decide
theorem hpExp532663 : ¬ 532663 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 532663 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp532687 : Nat.Prime 532687 := by norm_num
theorem hc1532687 : (K28Cubic.c1 : ZMod 532687) ≠ 0 := by decide
theorem hpExp532687 : ¬ 532687 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 532687 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp532691 : Nat.Prime 532691 := by norm_num
theorem hc1532691 : (K28Cubic.c1 : ZMod 532691) ≠ 0 := by decide
theorem hpExp532691 : ¬ 532691 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 532691 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp532709 : Nat.Prime 532709 := by norm_num
theorem hc1532709 : (K28Cubic.c1 : ZMod 532709) ≠ 0 := by decide
theorem hpExp532709 : ¬ 532709 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 532709 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp532733 : Nat.Prime 532733 := by norm_num
theorem hc1532733 : (K28Cubic.c1 : ZMod 532733) ≠ 0 := by decide
theorem hpExp532733 : ¬ 532733 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 532733 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp532751 : Nat.Prime 532751 := by norm_num
theorem hc1532751 : (K28Cubic.c1 : ZMod 532751) ≠ 0 := by decide
theorem hpExp532751 : ¬ 532751 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 532751 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp532757 : Nat.Prime 532757 := by norm_num
theorem hc1532757 : (K28Cubic.c1 : ZMod 532757) ≠ 0 := by decide
theorem hpExp532757 : ¬ 532757 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 532757 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp532771 : Nat.Prime 532771 := by norm_num
theorem hc1532771 : (K28Cubic.c1 : ZMod 532771) ≠ 0 := by decide
theorem hpExp532771 : ¬ 532771 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 532771 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp532783 : Nat.Prime 532783 := by norm_num
theorem hc1532783 : (K28Cubic.c1 : ZMod 532783) ≠ 0 := by decide
theorem hpExp532783 : ¬ 532783 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 532783 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp532789 : Nat.Prime 532789 := by norm_num
theorem hc1532789 : (K28Cubic.c1 : ZMod 532789) ≠ 0 := by decide
theorem hpExp532789 : ¬ 532789 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 532789 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp532801 : Nat.Prime 532801 := by norm_num
theorem hc1532801 : (K28Cubic.c1 : ZMod 532801) ≠ 0 := by decide
theorem hpExp532801 : ¬ 532801 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 532801 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp532811 : Nat.Prime 532811 := by norm_num
theorem hc1532811 : (K28Cubic.c1 : ZMod 532811) ≠ 0 := by decide
theorem hpExp532811 : ¬ 532811 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 532811 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp532849 : Nat.Prime 532849 := by norm_num
theorem hc1532849 : (K28Cubic.c1 : ZMod 532849) ≠ 0 := by decide
theorem hpExp532849 : ¬ 532849 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 532849 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp532853 : Nat.Prime 532853 := by norm_num
theorem hc1532853 : (K28Cubic.c1 : ZMod 532853) ≠ 0 := by decide
theorem hpExp532853 : ¬ 532853 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 532853 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp532867 : Nat.Prime 532867 := by norm_num
theorem hc1532867 : (K28Cubic.c1 : ZMod 532867) ≠ 0 := by decide
theorem hpExp532867 : ¬ 532867 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 532867 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp532907 : Nat.Prime 532907 := by norm_num
theorem hc1532907 : (K28Cubic.c1 : ZMod 532907) ≠ 0 := by decide
theorem hpExp532907 : ¬ 532907 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 532907 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp532919 : Nat.Prime 532919 := by norm_num
theorem hc1532919 : (K28Cubic.c1 : ZMod 532919) ≠ 0 := by decide
theorem hpExp532919 : ¬ 532919 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 532919 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp532949 : Nat.Prime 532949 := by norm_num
theorem hc1532949 : (K28Cubic.c1 : ZMod 532949) ≠ 0 := by decide
theorem hpExp532949 : ¬ 532949 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 532949 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp532981 : Nat.Prime 532981 := by norm_num
theorem hc1532981 : (K28Cubic.c1 : ZMod 532981) ≠ 0 := by decide
theorem hpExp532981 : ¬ 532981 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 532981 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp532999 : Nat.Prime 532999 := by norm_num
theorem hc1532999 : (K28Cubic.c1 : ZMod 532999) ≠ 0 := by decide
theorem hpExp532999 : ¬ 532999 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 532999 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp533003 : Nat.Prime 533003 := by norm_num
theorem hc1533003 : (K28Cubic.c1 : ZMod 533003) ≠ 0 := by decide
theorem hpExp533003 : ¬ 533003 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 533003 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp533009 : Nat.Prime 533009 := by norm_num
theorem hc1533009 : (K28Cubic.c1 : ZMod 533009) ≠ 0 := by decide
theorem hpExp533009 : ¬ 533009 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 533009 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp533011 : Nat.Prime 533011 := by norm_num
theorem hc1533011 : (K28Cubic.c1 : ZMod 533011) ≠ 0 := by decide
theorem hpExp533011 : ¬ 533011 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 533011 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp533033 : Nat.Prime 533033 := by norm_num
theorem hc1533033 : (K28Cubic.c1 : ZMod 533033) ≠ 0 := by decide
theorem hpExp533033 : ¬ 533033 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 533033 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp533051 : Nat.Prime 533051 := by norm_num
theorem hc1533051 : (K28Cubic.c1 : ZMod 533051) ≠ 0 := by decide
theorem hpExp533051 : ¬ 533051 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 533051 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp533053 : Nat.Prime 533053 := by norm_num
theorem hc1533053 : (K28Cubic.c1 : ZMod 533053) ≠ 0 := by decide
theorem hpExp533053 : ¬ 533053 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 533053 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp533063 : Nat.Prime 533063 := by norm_num
theorem hc1533063 : (K28Cubic.c1 : ZMod 533063) ≠ 0 := by decide
theorem hpExp533063 : ¬ 533063 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 533063 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp533077 : Nat.Prime 533077 := by norm_num
theorem hc1533077 : (K28Cubic.c1 : ZMod 533077) ≠ 0 := by decide
theorem hpExp533077 : ¬ 533077 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 533077 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp533089 : Nat.Prime 533089 := by norm_num
theorem hc1533089 : (K28Cubic.c1 : ZMod 533089) ≠ 0 := by decide
theorem hpExp533089 : ¬ 533089 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 533089 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp533111 : Nat.Prime 533111 := by norm_num
theorem hc1533111 : (K28Cubic.c1 : ZMod 533111) ≠ 0 := by decide
theorem hpExp533111 : ¬ 533111 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 533111 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp533129 : Nat.Prime 533129 := by norm_num
theorem hc1533129 : (K28Cubic.c1 : ZMod 533129) ≠ 0 := by decide
theorem hpExp533129 : ¬ 533129 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 533129 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp533149 : Nat.Prime 533149 := by norm_num
theorem hc1533149 : (K28Cubic.c1 : ZMod 533149) ≠ 0 := by decide
theorem hpExp533149 : ¬ 533149 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 533149 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp533177 : Nat.Prime 533177 := by norm_num
theorem hc1533177 : (K28Cubic.c1 : ZMod 533177) ≠ 0 := by decide
theorem hpExp533177 : ¬ 533177 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 533177 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp533189 : Nat.Prime 533189 := by norm_num
theorem hc1533189 : (K28Cubic.c1 : ZMod 533189) ≠ 0 := by decide
theorem hpExp533189 : ¬ 533189 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 533189 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp533213 : Nat.Prime 533213 := by norm_num
theorem hc1533213 : (K28Cubic.c1 : ZMod 533213) ≠ 0 := by decide
theorem hpExp533213 : ¬ 533213 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 533213 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp533227 : Nat.Prime 533227 := by norm_num
theorem hc1533227 : (K28Cubic.c1 : ZMod 533227) ≠ 0 := by decide
theorem hpExp533227 : ¬ 533227 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 533227 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp533237 : Nat.Prime 533237 := by norm_num
theorem hc1533237 : (K28Cubic.c1 : ZMod 533237) ≠ 0 := by decide
theorem hpExp533237 : ¬ 533237 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 533237 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp533249 : Nat.Prime 533249 := by norm_num
theorem hc1533249 : (K28Cubic.c1 : ZMod 533249) ≠ 0 := by decide
theorem hpExp533249 : ¬ 533249 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 533249 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp533257 : Nat.Prime 533257 := by norm_num
theorem hc1533257 : (K28Cubic.c1 : ZMod 533257) ≠ 0 := by decide
theorem hpExp533257 : ¬ 533257 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 533257 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp533263 : Nat.Prime 533263 := by norm_num
theorem hc1533263 : (K28Cubic.c1 : ZMod 533263) ≠ 0 := by decide
theorem hpExp533263 : ¬ 533263 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 533263 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp533303 : Nat.Prime 533303 := by norm_num
theorem hc1533303 : (K28Cubic.c1 : ZMod 533303) ≠ 0 := by decide
theorem hpExp533303 : ¬ 533303 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 533303 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp533317 : Nat.Prime 533317 := by norm_num
theorem hc1533317 : (K28Cubic.c1 : ZMod 533317) ≠ 0 := by decide
theorem hpExp533317 : ¬ 533317 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 533317 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp533353 : Nat.Prime 533353 := by norm_num
theorem hc1533353 : (K28Cubic.c1 : ZMod 533353) ≠ 0 := by decide
theorem hpExp533353 : ¬ 533353 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 533353 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp533363 : Nat.Prime 533363 := by norm_num
theorem hc1533363 : (K28Cubic.c1 : ZMod 533363) ≠ 0 := by decide
theorem hpExp533363 : ¬ 533363 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 533363 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp533389 : Nat.Prime 533389 := by norm_num
theorem hc1533389 : (K28Cubic.c1 : ZMod 533389) ≠ 0 := by decide
theorem hpExp533389 : ¬ 533389 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 533389 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp533399 : Nat.Prime 533399 := by norm_num
theorem hc1533399 : (K28Cubic.c1 : ZMod 533399) ≠ 0 := by decide
theorem hpExp533399 : ¬ 533399 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 533399 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp533413 : Nat.Prime 533413 := by norm_num
theorem hc1533413 : (K28Cubic.c1 : ZMod 533413) ≠ 0 := by decide
theorem hpExp533413 : ¬ 533413 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 533413 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp533447 : Nat.Prime 533447 := by norm_num
theorem hc1533447 : (K28Cubic.c1 : ZMod 533447) ≠ 0 := by decide
theorem hpExp533447 : ¬ 533447 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 533447 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp533453 : Nat.Prime 533453 := by norm_num
theorem hc1533453 : (K28Cubic.c1 : ZMod 533453) ≠ 0 := by decide
theorem hpExp533453 : ¬ 533453 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 533453 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp533543 : Nat.Prime 533543 := by norm_num
theorem hc1533543 : (K28Cubic.c1 : ZMod 533543) ≠ 0 := by decide
theorem hpExp533543 : ¬ 533543 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 533543 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp533549 : Nat.Prime 533549 := by norm_num
theorem hc1533549 : (K28Cubic.c1 : ZMod 533549) ≠ 0 := by decide
theorem hpExp533549 : ¬ 533549 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 533549 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp533573 : Nat.Prime 533573 := by norm_num
theorem hc1533573 : (K28Cubic.c1 : ZMod 533573) ≠ 0 := by decide
theorem hpExp533573 : ¬ 533573 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 533573 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp533581 : Nat.Prime 533581 := by norm_num
theorem hc1533581 : (K28Cubic.c1 : ZMod 533581) ≠ 0 := by decide
theorem hpExp533581 : ¬ 533581 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 533581 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp533593 : Nat.Prime 533593 := by norm_num
theorem hc1533593 : (K28Cubic.c1 : ZMod 533593) ≠ 0 := by decide
theorem hpExp533593 : ¬ 533593 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 533593 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp533633 : Nat.Prime 533633 := by norm_num
theorem hc1533633 : (K28Cubic.c1 : ZMod 533633) ≠ 0 := by decide
theorem hpExp533633 : ¬ 533633 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 533633 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp533641 : Nat.Prime 533641 := by norm_num
theorem hc1533641 : (K28Cubic.c1 : ZMod 533641) ≠ 0 := by decide
theorem hpExp533641 : ¬ 533641 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 533641 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp533671 : Nat.Prime 533671 := by norm_num
theorem hc1533671 : (K28Cubic.c1 : ZMod 533671) ≠ 0 := by decide
theorem hpExp533671 : ¬ 533671 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 533671 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp533693 : Nat.Prime 533693 := by norm_num
theorem hc1533693 : (K28Cubic.c1 : ZMod 533693) ≠ 0 := by decide
theorem hpExp533693 : ¬ 533693 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 533693 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp533711 : Nat.Prime 533711 := by norm_num
theorem hc1533711 : (K28Cubic.c1 : ZMod 533711) ≠ 0 := by decide
theorem hpExp533711 : ¬ 533711 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 533711 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp533713 : Nat.Prime 533713 := by norm_num
theorem hc1533713 : (K28Cubic.c1 : ZMod 533713) ≠ 0 := by decide
theorem hpExp533713 : ¬ 533713 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 533713 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp533723 : Nat.Prime 533723 := by norm_num
theorem hc1533723 : (K28Cubic.c1 : ZMod 533723) ≠ 0 := by decide
theorem hpExp533723 : ¬ 533723 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 533723 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp533747 : Nat.Prime 533747 := by norm_num
theorem hc1533747 : (K28Cubic.c1 : ZMod 533747) ≠ 0 := by decide
theorem hpExp533747 : ¬ 533747 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 533747 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp533801 : Nat.Prime 533801 := by norm_num
theorem hc1533801 : (K28Cubic.c1 : ZMod 533801) ≠ 0 := by decide
theorem hpExp533801 : ¬ 533801 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 533801 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp533809 : Nat.Prime 533809 := by norm_num
theorem hc1533809 : (K28Cubic.c1 : ZMod 533809) ≠ 0 := by decide
theorem hpExp533809 : ¬ 533809 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 533809 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp533821 : Nat.Prime 533821 := by norm_num
theorem hc1533821 : (K28Cubic.c1 : ZMod 533821) ≠ 0 := by decide
theorem hpExp533821 : ¬ 533821 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 533821 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp533831 : Nat.Prime 533831 := by norm_num
theorem hc1533831 : (K28Cubic.c1 : ZMod 533831) ≠ 0 := by decide
theorem hpExp533831 : ¬ 533831 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 533831 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp533857 : Nat.Prime 533857 := by norm_num
theorem hc1533857 : (K28Cubic.c1 : ZMod 533857) ≠ 0 := by decide
theorem hpExp533857 : ¬ 533857 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 533857 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp533879 : Nat.Prime 533879 := by norm_num
theorem hc1533879 : (K28Cubic.c1 : ZMod 533879) ≠ 0 := by decide
theorem hpExp533879 : ¬ 533879 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 533879 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp533893 : Nat.Prime 533893 := by norm_num
theorem hc1533893 : (K28Cubic.c1 : ZMod 533893) ≠ 0 := by decide
theorem hpExp533893 : ¬ 533893 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 533893 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp533909 : Nat.Prime 533909 := by norm_num
theorem hc1533909 : (K28Cubic.c1 : ZMod 533909) ≠ 0 := by decide
theorem hpExp533909 : ¬ 533909 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 533909 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp533921 : Nat.Prime 533921 := by norm_num
theorem hc1533921 : (K28Cubic.c1 : ZMod 533921) ≠ 0 := by decide
theorem hpExp533921 : ¬ 533921 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 533921 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp533959 : Nat.Prime 533959 := by norm_num
theorem hc1533959 : (K28Cubic.c1 : ZMod 533959) ≠ 0 := by decide
theorem hpExp533959 : ¬ 533959 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 533959 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp533963 : Nat.Prime 533963 := by norm_num
theorem hc1533963 : (K28Cubic.c1 : ZMod 533963) ≠ 0 := by decide
theorem hpExp533963 : ¬ 533963 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 533963 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp533989 : Nat.Prime 533989 := by norm_num
theorem hc1533989 : (K28Cubic.c1 : ZMod 533989) ≠ 0 := by decide
theorem hpExp533989 : ¬ 533989 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 533989 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp533993 : Nat.Prime 533993 := by norm_num
theorem hc1533993 : (K28Cubic.c1 : ZMod 533993) ≠ 0 := by decide
theorem hpExp533993 : ¬ 533993 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 533993 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp533999 : Nat.Prime 533999 := by norm_num
theorem hc1533999 : (K28Cubic.c1 : ZMod 533999) ≠ 0 := by decide
theorem hpExp533999 : ¬ 533999 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 533999 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp534007 : Nat.Prime 534007 := by norm_num
theorem hc1534007 : (K28Cubic.c1 : ZMod 534007) ≠ 0 := by decide
theorem hpExp534007 : ¬ 534007 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 534007 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp534019 : Nat.Prime 534019 := by norm_num
theorem hc1534019 : (K28Cubic.c1 : ZMod 534019) ≠ 0 := by decide
theorem hpExp534019 : ¬ 534019 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 534019 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp534029 : Nat.Prime 534029 := by norm_num
theorem hc1534029 : (K28Cubic.c1 : ZMod 534029) ≠ 0 := by decide
theorem hpExp534029 : ¬ 534029 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 534029 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp534043 : Nat.Prime 534043 := by norm_num
theorem hc1534043 : (K28Cubic.c1 : ZMod 534043) ≠ 0 := by decide
theorem hpExp534043 : ¬ 534043 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 534043 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp534049 : Nat.Prime 534049 := by norm_num
theorem hc1534049 : (K28Cubic.c1 : ZMod 534049) ≠ 0 := by decide
theorem hpExp534049 : ¬ 534049 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 534049 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp534059 : Nat.Prime 534059 := by norm_num
theorem hc1534059 : (K28Cubic.c1 : ZMod 534059) ≠ 0 := by decide
theorem hpExp534059 : ¬ 534059 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 534059 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp534073 : Nat.Prime 534073 := by norm_num
theorem hc1534073 : (K28Cubic.c1 : ZMod 534073) ≠ 0 := by decide
theorem hpExp534073 : ¬ 534073 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 534073 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp534101 : Nat.Prime 534101 := by norm_num
theorem hc1534101 : (K28Cubic.c1 : ZMod 534101) ≠ 0 := by decide
theorem hpExp534101 : ¬ 534101 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 534101 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp534113 : Nat.Prime 534113 := by norm_num
theorem hc1534113 : (K28Cubic.c1 : ZMod 534113) ≠ 0 := by decide
theorem hpExp534113 : ¬ 534113 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 534113 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp534167 : Nat.Prime 534167 := by norm_num
theorem hc1534167 : (K28Cubic.c1 : ZMod 534167) ≠ 0 := by decide
theorem hpExp534167 : ¬ 534167 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 534167 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp534173 : Nat.Prime 534173 := by norm_num
theorem hc1534173 : (K28Cubic.c1 : ZMod 534173) ≠ 0 := by decide
theorem hpExp534173 : ¬ 534173 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 534173 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp534203 : Nat.Prime 534203 := by norm_num
theorem hc1534203 : (K28Cubic.c1 : ZMod 534203) ≠ 0 := by decide
theorem hpExp534203 : ¬ 534203 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 534203 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp534211 : Nat.Prime 534211 := by norm_num
theorem hc1534211 : (K28Cubic.c1 : ZMod 534211) ≠ 0 := by decide
theorem hpExp534211 : ¬ 534211 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 534211 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp534253 : Nat.Prime 534253 := by norm_num
theorem hc1534253 : (K28Cubic.c1 : ZMod 534253) ≠ 0 := by decide
theorem hpExp534253 : ¬ 534253 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 534253 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp534283 : Nat.Prime 534283 := by norm_num
theorem hc1534283 : (K28Cubic.c1 : ZMod 534283) ≠ 0 := by decide
theorem hpExp534283 : ¬ 534283 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 534283 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp534301 : Nat.Prime 534301 := by norm_num
theorem hc1534301 : (K28Cubic.c1 : ZMod 534301) ≠ 0 := by decide
theorem hpExp534301 : ¬ 534301 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 534301 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp534323 : Nat.Prime 534323 := by norm_num
theorem hc1534323 : (K28Cubic.c1 : ZMod 534323) ≠ 0 := by decide
theorem hpExp534323 : ¬ 534323 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 534323 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block43776

/-- Raw-root certificates 43776 through 44031; original columns are stored explicitly. -/
def cert43776 : Fin 256 → RootCert := ![
  { original := ⟨43793, by norm_num⟩, p := 531173, hp := Block43776.hp531173, r := 501816, t := 277060, hrt := by decide, hc1 := Block43776.hc1531173, hpExp := Block43776.hpExp531173, ht := by decide },
  { original := ⟨43794, by norm_num⟩, p := 531197, hp := Block43776.hp531197, r := 308038, t := 59867, hrt := by decide, hc1 := Block43776.hc1531197, hpExp := Block43776.hpExp531197, ht := by decide },
  { original := ⟨43795, by norm_num⟩, p := 531203, hp := Block43776.hp531203, r := 153187, t := 111528, hrt := by decide, hc1 := Block43776.hc1531203, hpExp := Block43776.hpExp531203, ht := by decide },
  { original := ⟨43796, by norm_num⟩, p := 531229, hp := Block43776.hp531229, r := 476009, t := 448881, hrt := by decide, hc1 := Block43776.hc1531229, hpExp := Block43776.hpExp531229, ht := by decide },
  { original := ⟨43797, by norm_num⟩, p := 531239, hp := Block43776.hp531239, r := 456861, t := 228190, hrt := by decide, hc1 := Block43776.hc1531239, hpExp := Block43776.hpExp531239, ht := by decide },
  { original := ⟨43798, by norm_num⟩, p := 531253, hp := Block43776.hp531253, r := 521208, t := 36785, hrt := by decide, hc1 := Block43776.hc1531253, hpExp := Block43776.hpExp531253, ht := by decide },
  { original := ⟨43799, by norm_num⟩, p := 531263, hp := Block43776.hp531263, r := 113277, t := 496063, hrt := by decide, hc1 := Block43776.hc1531263, hpExp := Block43776.hpExp531263, ht := by decide },
  { original := ⟨43800, by norm_num⟩, p := 531263, hp := Block43776.hp531263, r := 443064, t := 434703, hrt := by decide, hc1 := Block43776.hc1531263, hpExp := Block43776.hpExp531263, ht := by decide },
  { original := ⟨43801, by norm_num⟩, p := 531263, hp := Block43776.hp531263, r := 475861, t := 131760, hrt := by decide, hc1 := Block43776.hc1531263, hpExp := Block43776.hpExp531263, ht := by decide },
  { original := ⟨43802, by norm_num⟩, p := 531281, hp := Block43776.hp531281, r := 106161, t := 382732, hrt := by decide, hc1 := Block43776.hc1531281, hpExp := Block43776.hpExp531281, ht := by decide },
  { original := ⟨43803, by norm_num⟩, p := 531287, hp := Block43776.hp531287, r := 336405, t := 218754, hrt := by decide, hc1 := Block43776.hc1531287, hpExp := Block43776.hpExp531287, ht := by decide },
  { original := ⟨43804, by norm_num⟩, p := 531299, hp := Block43776.hp531299, r := 70216, t := 409076, hrt := by decide, hc1 := Block43776.hc1531299, hpExp := Block43776.hpExp531299, ht := by decide },
  { original := ⟨43805, by norm_num⟩, p := 531331, hp := Block43776.hp531331, r := 246239, t := 37060, hrt := by decide, hc1 := Block43776.hc1531331, hpExp := Block43776.hpExp531331, ht := by decide },
  { original := ⟨43806, by norm_num⟩, p := 531331, hp := Block43776.hp531331, r := 311750, t := 370893, hrt := by decide, hc1 := Block43776.hc1531331, hpExp := Block43776.hpExp531331, ht := by decide },
  { original := ⟨43807, by norm_num⟩, p := 531331, hp := Block43776.hp531331, r := 364245, t := 123378, hrt := by decide, hc1 := Block43776.hc1531331, hpExp := Block43776.hpExp531331, ht := by decide },
  { original := ⟨43808, by norm_num⟩, p := 531337, hp := Block43776.hp531337, r := 240740, t := 88971, hrt := by decide, hc1 := Block43776.hc1531337, hpExp := Block43776.hpExp531337, ht := by decide },
  { original := ⟨43809, by norm_num⟩, p := 531337, hp := Block43776.hp531337, r := 275027, t := 89640, hrt := by decide, hc1 := Block43776.hc1531337, hpExp := Block43776.hpExp531337, ht := by decide },
  { original := ⟨43810, by norm_num⟩, p := 531337, hp := Block43776.hp531337, r := 374982, t := 352726, hrt := by decide, hc1 := Block43776.hc1531337, hpExp := Block43776.hpExp531337, ht := by decide },
  { original := ⟨43811, by norm_num⟩, p := 531343, hp := Block43776.hp531343, r := 271688, t := 424647, hrt := by decide, hc1 := Block43776.hc1531343, hpExp := Block43776.hpExp531343, ht := by decide },
  { original := ⟨43812, by norm_num⟩, p := 531347, hp := Block43776.hp531347, r := 12925, t := 375397, hrt := by decide, hc1 := Block43776.hc1531347, hpExp := Block43776.hpExp531347, ht := by decide },
  { original := ⟨43813, by norm_num⟩, p := 531353, hp := Block43776.hp531353, r := 48089, t := 320080, hrt := by decide, hc1 := Block43776.hc1531353, hpExp := Block43776.hpExp531353, ht := by decide },
  { original := ⟨43814, by norm_num⟩, p := 531457, hp := Block43776.hp531457, r := 306791, t := 527516, hrt := by decide, hc1 := Block43776.hc1531457, hpExp := Block43776.hpExp531457, ht := by decide },
  { original := ⟨43815, by norm_num⟩, p := 531481, hp := Block43776.hp531481, r := 369822, t := 485379, hrt := by decide, hc1 := Block43776.hc1531481, hpExp := Block43776.hpExp531481, ht := by decide },
  { original := ⟨43816, by norm_num⟩, p := 531521, hp := Block43776.hp531521, r := 299756, t := 487173, hrt := by decide, hc1 := Block43776.hc1531521, hpExp := Block43776.hpExp531521, ht := by decide },
  { original := ⟨43817, by norm_num⟩, p := 531547, hp := Block43776.hp531547, r := 254138, t := 168008, hrt := by decide, hc1 := Block43776.hc1531547, hpExp := Block43776.hpExp531547, ht := by decide },
  { original := ⟨43818, by norm_num⟩, p := 531551, hp := Block43776.hp531551, r := 8225, t := 160785, hrt := by decide, hc1 := Block43776.hc1531551, hpExp := Block43776.hpExp531551, ht := by decide },
  { original := ⟨43819, by norm_num⟩, p := 531551, hp := Block43776.hp531551, r := 180115, t := 23211, hrt := by decide, hc1 := Block43776.hc1531551, hpExp := Block43776.hpExp531551, ht := by decide },
  { original := ⟨43820, by norm_num⟩, p := 531551, hp := Block43776.hp531551, r := 351725, t := 347555, hrt := by decide, hc1 := Block43776.hc1531551, hpExp := Block43776.hpExp531551, ht := by decide },
  { original := ⟨43821, by norm_num⟩, p := 531571, hp := Block43776.hp531571, r := 25366, t := 89778, hrt := by decide, hc1 := Block43776.hc1531571, hpExp := Block43776.hpExp531571, ht := by decide },
  { original := ⟨43822, by norm_num⟩, p := 531589, hp := Block43776.hp531589, r := 483575, t := 496205, hrt := by decide, hc1 := Block43776.hc1531589, hpExp := Block43776.hpExp531589, ht := by decide },
  { original := ⟨43823, by norm_num⟩, p := 531613, hp := Block43776.hp531613, r := 470907, t := 334228, hrt := by decide, hc1 := Block43776.hc1531613, hpExp := Block43776.hpExp531613, ht := by decide },
  { original := ⟨43824, by norm_num⟩, p := 531613, hp := Block43776.hp531613, r := 489243, t := 390092, hrt := by decide, hc1 := Block43776.hc1531613, hpExp := Block43776.hpExp531613, ht := by decide },
  { original := ⟨43825, by norm_num⟩, p := 531613, hp := Block43776.hp531613, r := 508604, t := 338906, hrt := by decide, hc1 := Block43776.hc1531613, hpExp := Block43776.hpExp531613, ht := by decide },
  { original := ⟨43826, by norm_num⟩, p := 531637, hp := Block43776.hp531637, r := 241308, t := 171610, hrt := by decide, hc1 := Block43776.hc1531637, hpExp := Block43776.hpExp531637, ht := by decide },
  { original := ⟨43827, by norm_num⟩, p := 531667, hp := Block43776.hp531667, r := 442264, t := 83340, hrt := by decide, hc1 := Block43776.hc1531667, hpExp := Block43776.hpExp531667, ht := by decide },
  { original := ⟨43828, by norm_num⟩, p := 531673, hp := Block43776.hp531673, r := 169138, t := 238702, hrt := by decide, hc1 := Block43776.hc1531673, hpExp := Block43776.hpExp531673, ht := by decide },
  { original := ⟨43829, by norm_num⟩, p := 531673, hp := Block43776.hp531673, r := 405907, t := 518683, hrt := by decide, hc1 := Block43776.hc1531673, hpExp := Block43776.hpExp531673, ht := by decide },
  { original := ⟨43830, by norm_num⟩, p := 531673, hp := Block43776.hp531673, r := 463451, t := 305961, hrt := by decide, hc1 := Block43776.hc1531673, hpExp := Block43776.hpExp531673, ht := by decide },
  { original := ⟨43831, by norm_num⟩, p := 531689, hp := Block43776.hp531689, r := 175061, t := 247783, hrt := by decide, hc1 := Block43776.hc1531689, hpExp := Block43776.hpExp531689, ht := by decide },
  { original := ⟨43832, by norm_num⟩, p := 531689, hp := Block43776.hp531689, r := 246378, t := 480176, hrt := by decide, hc1 := Block43776.hc1531689, hpExp := Block43776.hpExp531689, ht := by decide },
  { original := ⟨43833, by norm_num⟩, p := 531689, hp := Block43776.hp531689, r := 492425, t := 335419, hrt := by decide, hc1 := Block43776.hc1531689, hpExp := Block43776.hpExp531689, ht := by decide },
  { original := ⟨43834, by norm_num⟩, p := 531701, hp := Block43776.hp531701, r := 8886, t := 144957, hrt := by decide, hc1 := Block43776.hc1531701, hpExp := Block43776.hpExp531701, ht := by decide },
  { original := ⟨43835, by norm_num⟩, p := 531793, hp := Block43776.hp531793, r := 23986, t := 17010, hrt := by decide, hc1 := Block43776.hc1531793, hpExp := Block43776.hpExp531793, ht := by decide },
  { original := ⟨43836, by norm_num⟩, p := 531821, hp := Block43776.hp531821, r := 103887, t := 201950, hrt := by decide, hc1 := Block43776.hc1531821, hpExp := Block43776.hpExp531821, ht := by decide },
  { original := ⟨43837, by norm_num⟩, p := 531841, hp := Block43776.hp531841, r := 332841, t := 188831, hrt := by decide, hc1 := Block43776.hc1531841, hpExp := Block43776.hpExp531841, ht := by decide },
  { original := ⟨43838, by norm_num⟩, p := 531857, hp := Block43776.hp531857, r := 64698, t := 14704, hrt := by decide, hc1 := Block43776.hc1531857, hpExp := Block43776.hpExp531857, ht := by decide },
  { original := ⟨43839, by norm_num⟩, p := 531857, hp := Block43776.hp531857, r := 173902, t := 411625, hrt := by decide, hc1 := Block43776.hc1531857, hpExp := Block43776.hpExp531857, ht := by decide },
  { original := ⟨43840, by norm_num⟩, p := 531857, hp := Block43776.hp531857, r := 493915, t := 105528, hrt := by decide, hc1 := Block43776.hc1531857, hpExp := Block43776.hpExp531857, ht := by decide },
  { original := ⟨43841, by norm_num⟩, p := 531863, hp := Block43776.hp531863, r := 31605, t := 14726, hrt := by decide, hc1 := Block43776.hc1531863, hpExp := Block43776.hpExp531863, ht := by decide },
  { original := ⟨43842, by norm_num⟩, p := 531863, hp := Block43776.hp531863, r := 353918, t := 315891, hrt := by decide, hc1 := Block43776.hc1531863, hpExp := Block43776.hpExp531863, ht := by decide },
  { original := ⟨43843, by norm_num⟩, p := 531863, hp := Block43776.hp531863, r := 385343, t := 201246, hrt := by decide, hc1 := Block43776.hc1531863, hpExp := Block43776.hpExp531863, ht := by decide },
  { original := ⟨43844, by norm_num⟩, p := 531871, hp := Block43776.hp531871, r := 29768, t := 132820, hrt := by decide, hc1 := Block43776.hc1531871, hpExp := Block43776.hpExp531871, ht := by decide },
  { original := ⟨43845, by norm_num⟩, p := 531901, hp := Block43776.hp531901, r := 175397, t := 456312, hrt := by decide, hc1 := Block43776.hc1531901, hpExp := Block43776.hpExp531901, ht := by decide },
  { original := ⟨43846, by norm_num⟩, p := 531911, hp := Block43776.hp531911, r := 211958, t := 326225, hrt := by decide, hc1 := Block43776.hc1531911, hpExp := Block43776.hpExp531911, ht := by decide },
  { original := ⟨43847, by norm_num⟩, p := 531977, hp := Block43776.hp531977, r := 95337, t := 125440, hrt := by decide, hc1 := Block43776.hc1531977, hpExp := Block43776.hpExp531977, ht := by decide },
  { original := ⟨43848, by norm_num⟩, p := 531983, hp := Block43776.hp531983, r := 501499, t := 43206, hrt := by decide, hc1 := Block43776.hc1531983, hpExp := Block43776.hpExp531983, ht := by decide },
  { original := ⟨43849, by norm_num⟩, p := 531989, hp := Block43776.hp531989, r := 205316, t := 42320, hrt := by decide, hc1 := Block43776.hc1531989, hpExp := Block43776.hpExp531989, ht := by decide },
  { original := ⟨43850, by norm_num⟩, p := 531997, hp := Block43776.hp531997, r := 146328, t := 337855, hrt := by decide, hc1 := Block43776.hc1531997, hpExp := Block43776.hpExp531997, ht := by decide },
  { original := ⟨43851, by norm_num⟩, p := 532001, hp := Block43776.hp532001, r := 57589, t := 228017, hrt := by decide, hc1 := Block43776.hc1532001, hpExp := Block43776.hpExp532001, ht := by decide },
  { original := ⟨43852, by norm_num⟩, p := 532009, hp := Block43776.hp532009, r := 8555, t := 117321, hrt := by decide, hc1 := Block43776.hc1532009, hpExp := Block43776.hpExp532009, ht := by decide },
  { original := ⟨43853, by norm_num⟩, p := 532027, hp := Block43776.hp532027, r := 8264, t := 116506, hrt := by decide, hc1 := Block43776.hc1532027, hpExp := Block43776.hpExp532027, ht := by decide },
  { original := ⟨43854, by norm_num⟩, p := 532033, hp := Block43776.hp532033, r := 110066, t := 201371, hrt := by decide, hc1 := Block43776.hc1532033, hpExp := Block43776.hpExp532033, ht := by decide },
  { original := ⟨43855, by norm_num⟩, p := 532033, hp := Block43776.hp532033, r := 221151, t := 182720, hrt := by decide, hc1 := Block43776.hc1532033, hpExp := Block43776.hpExp532033, ht := by decide },
  { original := ⟨43856, by norm_num⟩, p := 532033, hp := Block43776.hp532033, r := 341627, t := 147942, hrt := by decide, hc1 := Block43776.hc1532033, hpExp := Block43776.hpExp532033, ht := by decide },
  { original := ⟨43857, by norm_num⟩, p := 532061, hp := Block43776.hp532061, r := 117260, t := 318756, hrt := by decide, hc1 := Block43776.hc1532061, hpExp := Block43776.hpExp532061, ht := by decide },
  { original := ⟨43858, by norm_num⟩, p := 532061, hp := Block43776.hp532061, r := 238627, t := 335342, hrt := by decide, hc1 := Block43776.hc1532061, hpExp := Block43776.hpExp532061, ht := by decide },
  { original := ⟨43859, by norm_num⟩, p := 532061, hp := Block43776.hp532061, r := 379951, t := 410024, hrt := by decide, hc1 := Block43776.hc1532061, hpExp := Block43776.hpExp532061, ht := by decide },
  { original := ⟨43860, by norm_num⟩, p := 532069, hp := Block43776.hp532069, r := 233274, t := 59672, hrt := by decide, hc1 := Block43776.hc1532069, hpExp := Block43776.hpExp532069, ht := by decide },
  { original := ⟨43861, by norm_num⟩, p := 532093, hp := Block43776.hp532093, r := 357035, t := 98136, hrt := by decide, hc1 := Block43776.hc1532093, hpExp := Block43776.hpExp532093, ht := by decide },
  { original := ⟨43862, by norm_num⟩, p := 532099, hp := Block43776.hp532099, r := 79651, t := 315726, hrt := by decide, hc1 := Block43776.hc1532099, hpExp := Block43776.hpExp532099, ht := by decide },
  { original := ⟨43863, by norm_num⟩, p := 532099, hp := Block43776.hp532099, r := 272459, t := 221116, hrt := by decide, hc1 := Block43776.hc1532099, hpExp := Block43776.hpExp532099, ht := by decide },
  { original := ⟨43864, by norm_num⟩, p := 532099, hp := Block43776.hp532099, r := 326804, t := 527356, hrt := by decide, hc1 := Block43776.hc1532099, hpExp := Block43776.hpExp532099, ht := by decide },
  { original := ⟨43865, by norm_num⟩, p := 532153, hp := Block43776.hp532153, r := 418165, t := 287387, hrt := by decide, hc1 := Block43776.hc1532153, hpExp := Block43776.hpExp532153, ht := by decide },
  { original := ⟨43866, by norm_num⟩, p := 532163, hp := Block43776.hp532163, r := 243022, t := 473164, hrt := by decide, hc1 := Block43776.hc1532163, hpExp := Block43776.hpExp532163, ht := by decide },
  { original := ⟨43867, by norm_num⟩, p := 532163, hp := Block43776.hp532163, r := 257314, t := 285590, hrt := by decide, hc1 := Block43776.hc1532163, hpExp := Block43776.hpExp532163, ht := by decide },
  { original := ⟨43868, by norm_num⟩, p := 532163, hp := Block43776.hp532163, r := 515447, t := 305572, hrt := by decide, hc1 := Block43776.hc1532163, hpExp := Block43776.hpExp532163, ht := by decide },
  { original := ⟨43869, by norm_num⟩, p := 532183, hp := Block43776.hp532183, r := 489542, t := 219926, hrt := by decide, hc1 := Block43776.hc1532183, hpExp := Block43776.hpExp532183, ht := by decide },
  { original := ⟨43870, by norm_num⟩, p := 532187, hp := Block43776.hp532187, r := 183243, t := 345874, hrt := by decide, hc1 := Block43776.hc1532187, hpExp := Block43776.hpExp532187, ht := by decide },
  { original := ⟨43871, by norm_num⟩, p := 532199, hp := Block43776.hp532199, r := 129812, t := 313375, hrt := by decide, hc1 := Block43776.hc1532199, hpExp := Block43776.hpExp532199, ht := by decide },
  { original := ⟨43872, by norm_num⟩, p := 532241, hp := Block43776.hp532241, r := 1649, t := 121565, hrt := by decide, hc1 := Block43776.hc1532241, hpExp := Block43776.hpExp532241, ht := by decide },
  { original := ⟨43873, by norm_num⟩, p := 532261, hp := Block43776.hp532261, r := 302352, t := 503301, hrt := by decide, hc1 := Block43776.hc1532261, hpExp := Block43776.hpExp532261, ht := by decide },
  { original := ⟨43874, by norm_num⟩, p := 532261, hp := Block43776.hp532261, r := 314582, t := 165666, hrt := by decide, hc1 := Block43776.hc1532261, hpExp := Block43776.hpExp532261, ht := by decide },
  { original := ⟨43875, by norm_num⟩, p := 532261, hp := Block43776.hp532261, r := 512658, t := 395555, hrt := by decide, hc1 := Block43776.hc1532261, hpExp := Block43776.hpExp532261, ht := by decide },
  { original := ⟨43876, by norm_num⟩, p := 532283, hp := Block43776.hp532283, r := 339135, t := 77183, hrt := by decide, hc1 := Block43776.hc1532283, hpExp := Block43776.hpExp532283, ht := by decide },
  { original := ⟨43877, by norm_num⟩, p := 532307, hp := Block43776.hp532307, r := 337902, t := 300146, hrt := by decide, hc1 := Block43776.hc1532307, hpExp := Block43776.hpExp532307, ht := by decide },
  { original := ⟨43878, by norm_num⟩, p := 532313, hp := Block43776.hp532313, r := 224804, t := 437103, hrt := by decide, hc1 := Block43776.hc1532313, hpExp := Block43776.hpExp532313, ht := by decide },
  { original := ⟨43879, by norm_num⟩, p := 532313, hp := Block43776.hp532313, r := 242187, t := 335716, hrt := by decide, hc1 := Block43776.hc1532313, hpExp := Block43776.hpExp532313, ht := by decide },
  { original := ⟨43880, by norm_num⟩, p := 532313, hp := Block43776.hp532313, r := 508902, t := 291807, hrt := by decide, hc1 := Block43776.hc1532313, hpExp := Block43776.hpExp532313, ht := by decide },
  { original := ⟨43881, by norm_num⟩, p := 532327, hp := Block43776.hp532327, r := 41839, t := 136457, hrt := by decide, hc1 := Block43776.hc1532327, hpExp := Block43776.hpExp532327, ht := by decide },
  { original := ⟨43882, by norm_num⟩, p := 532327, hp := Block43776.hp532327, r := 116811, t := 372830, hrt := by decide, hc1 := Block43776.hc1532327, hpExp := Block43776.hpExp532327, ht := by decide },
  { original := ⟨43883, by norm_num⟩, p := 532327, hp := Block43776.hp532327, r := 468863, t := 23040, hrt := by decide, hc1 := Block43776.hc1532327, hpExp := Block43776.hpExp532327, ht := by decide },
  { original := ⟨43884, by norm_num⟩, p := 532331, hp := Block43776.hp532331, r := 234910, t := 267896, hrt := by decide, hc1 := Block43776.hc1532331, hpExp := Block43776.hpExp532331, ht := by decide },
  { original := ⟨43885, by norm_num⟩, p := 532331, hp := Block43776.hp532331, r := 385475, t := 421700, hrt := by decide, hc1 := Block43776.hc1532331, hpExp := Block43776.hpExp532331, ht := by decide },
  { original := ⟨43886, by norm_num⟩, p := 532331, hp := Block43776.hp532331, r := 449090, t := 375066, hrt := by decide, hc1 := Block43776.hc1532331, hpExp := Block43776.hpExp532331, ht := by decide },
  { original := ⟨43887, by norm_num⟩, p := 532333, hp := Block43776.hp532333, r := 456407, t := 243139, hrt := by decide, hc1 := Block43776.hc1532333, hpExp := Block43776.hpExp532333, ht := by decide },
  { original := ⟨43888, by norm_num⟩, p := 532349, hp := Block43776.hp532349, r := 174974, t := 454960, hrt := by decide, hc1 := Block43776.hc1532349, hpExp := Block43776.hpExp532349, ht := by decide },
  { original := ⟨43889, by norm_num⟩, p := 532379, hp := Block43776.hp532379, r := 484385, t := 307786, hrt := by decide, hc1 := Block43776.hc1532379, hpExp := Block43776.hpExp532379, ht := by decide },
  { original := ⟨43890, by norm_num⟩, p := 532403, hp := Block43776.hp532403, r := 305739, t := 222343, hrt := by decide, hc1 := Block43776.hc1532403, hpExp := Block43776.hpExp532403, ht := by decide },
  { original := ⟨43891, by norm_num⟩, p := 532417, hp := Block43776.hp532417, r := 439385, t := 473644, hrt := by decide, hc1 := Block43776.hc1532417, hpExp := Block43776.hpExp532417, ht := by decide },
  { original := ⟨43892, by norm_num⟩, p := 532421, hp := Block43776.hp532421, r := 470323, t := 332905, hrt := by decide, hc1 := Block43776.hc1532421, hpExp := Block43776.hpExp532421, ht := by decide },
  { original := ⟨43893, by norm_num⟩, p := 532453, hp := Block43776.hp532453, r := 161508, t := 325967, hrt := by decide, hc1 := Block43776.hc1532453, hpExp := Block43776.hpExp532453, ht := by decide },
  { original := ⟨43894, by norm_num⟩, p := 532489, hp := Block43776.hp532489, r := 303681, t := 434404, hrt := by decide, hc1 := Block43776.hc1532489, hpExp := Block43776.hpExp532489, ht := by decide },
  { original := ⟨43895, by norm_num⟩, p := 532529, hp := Block43776.hp532529, r := 260620, t := 454234, hrt := by decide, hc1 := Block43776.hc1532529, hpExp := Block43776.hpExp532529, ht := by decide },
  { original := ⟨43896, by norm_num⟩, p := 532531, hp := Block43776.hp532531, r := 25396, t := 370479, hrt := by decide, hc1 := Block43776.hc1532531, hpExp := Block43776.hpExp532531, ht := by decide },
  { original := ⟨43897, by norm_num⟩, p := 532531, hp := Block43776.hp532531, r := 49322, t := 456254, hrt := by decide, hc1 := Block43776.hc1532531, hpExp := Block43776.hpExp532531, ht := by decide },
  { original := ⟨43898, by norm_num⟩, p := 532531, hp := Block43776.hp532531, r := 66140, t := 238329, hrt := by decide, hc1 := Block43776.hc1532531, hpExp := Block43776.hpExp532531, ht := by decide },
  { original := ⟨43899, by norm_num⟩, p := 532603, hp := Block43776.hp532603, r := 491052, t := 410382, hrt := by decide, hc1 := Block43776.hc1532603, hpExp := Block43776.hpExp532603, ht := by decide },
  { original := ⟨43900, by norm_num⟩, p := 532607, hp := Block43776.hp532607, r := 145114, t := 118985, hrt := by decide, hc1 := Block43776.hc1532607, hpExp := Block43776.hpExp532607, ht := by decide },
  { original := ⟨43901, by norm_num⟩, p := 532621, hp := Block43776.hp532621, r := 418922, t := 30080, hrt := by decide, hc1 := Block43776.hc1532621, hpExp := Block43776.hpExp532621, ht := by decide },
  { original := ⟨43902, by norm_num⟩, p := 532633, hp := Block43776.hp532633, r := 38543, t := 60910, hrt := by decide, hc1 := Block43776.hc1532633, hpExp := Block43776.hpExp532633, ht := by decide },
  { original := ⟨43903, by norm_num⟩, p := 532633, hp := Block43776.hp532633, r := 204067, t := 468649, hrt := by decide, hc1 := Block43776.hc1532633, hpExp := Block43776.hpExp532633, ht := by decide },
  { original := ⟨43904, by norm_num⟩, p := 532633, hp := Block43776.hp532633, r := 494597, t := 3074, hrt := by decide, hc1 := Block43776.hc1532633, hpExp := Block43776.hpExp532633, ht := by decide },
  { original := ⟨43905, by norm_num⟩, p := 532639, hp := Block43776.hp532639, r := 351278, t := 513149, hrt := by decide, hc1 := Block43776.hc1532639, hpExp := Block43776.hpExp532639, ht := by decide },
  { original := ⟨43906, by norm_num⟩, p := 532663, hp := Block43776.hp532663, r := 195159, t := 310493, hrt := by decide, hc1 := Block43776.hc1532663, hpExp := Block43776.hpExp532663, ht := by decide },
  { original := ⟨43907, by norm_num⟩, p := 532687, hp := Block43776.hp532687, r := 164258, t := 433282, hrt := by decide, hc1 := Block43776.hc1532687, hpExp := Block43776.hpExp532687, ht := by decide },
  { original := ⟨43908, by norm_num⟩, p := 532691, hp := Block43776.hp532691, r := 425728, t := 449182, hrt := by decide, hc1 := Block43776.hc1532691, hpExp := Block43776.hpExp532691, ht := by decide },
  { original := ⟨43909, by norm_num⟩, p := 532709, hp := Block43776.hp532709, r := 185267, t := 215919, hrt := by decide, hc1 := Block43776.hc1532709, hpExp := Block43776.hpExp532709, ht := by decide },
  { original := ⟨43910, by norm_num⟩, p := 532733, hp := Block43776.hp532733, r := 470459, t := 383859, hrt := by decide, hc1 := Block43776.hc1532733, hpExp := Block43776.hpExp532733, ht := by decide },
  { original := ⟨43911, by norm_num⟩, p := 532751, hp := Block43776.hp532751, r := 192795, t := 107865, hrt := by decide, hc1 := Block43776.hc1532751, hpExp := Block43776.hpExp532751, ht := by decide },
  { original := ⟨43912, by norm_num⟩, p := 532757, hp := Block43776.hp532757, r := 157994, t := 492007, hrt := by decide, hc1 := Block43776.hc1532757, hpExp := Block43776.hpExp532757, ht := by decide },
  { original := ⟨43913, by norm_num⟩, p := 532757, hp := Block43776.hp532757, r := 369406, t := 224864, hrt := by decide, hc1 := Block43776.hc1532757, hpExp := Block43776.hpExp532757, ht := by decide },
  { original := ⟨43914, by norm_num⟩, p := 532757, hp := Block43776.hp532757, r := 402671, t := 348643, hrt := by decide, hc1 := Block43776.hc1532757, hpExp := Block43776.hpExp532757, ht := by decide },
  { original := ⟨43915, by norm_num⟩, p := 532771, hp := Block43776.hp532771, r := 87662, t := 436338, hrt := by decide, hc1 := Block43776.hc1532771, hpExp := Block43776.hpExp532771, ht := by decide },
  { original := ⟨43916, by norm_num⟩, p := 532783, hp := Block43776.hp532783, r := 184188, t := 496561, hrt := by decide, hc1 := Block43776.hc1532783, hpExp := Block43776.hpExp532783, ht := by decide },
  { original := ⟨43917, by norm_num⟩, p := 532783, hp := Block43776.hp532783, r := 309482, t := 276096, hrt := by decide, hc1 := Block43776.hc1532783, hpExp := Block43776.hpExp532783, ht := by decide },
  { original := ⟨43918, by norm_num⟩, p := 532783, hp := Block43776.hp532783, r := 453429, t := 292909, hrt := by decide, hc1 := Block43776.hc1532783, hpExp := Block43776.hpExp532783, ht := by decide },
  { original := ⟨43919, by norm_num⟩, p := 532789, hp := Block43776.hp532789, r := 314428, t := 337791, hrt := by decide, hc1 := Block43776.hc1532789, hpExp := Block43776.hpExp532789, ht := by decide },
  { original := ⟨43920, by norm_num⟩, p := 532801, hp := Block43776.hp532801, r := 336096, t := 82568, hrt := by decide, hc1 := Block43776.hc1532801, hpExp := Block43776.hpExp532801, ht := by decide },
  { original := ⟨43921, by norm_num⟩, p := 532811, hp := Block43776.hp532811, r := 496403, t := 162272, hrt := by decide, hc1 := Block43776.hc1532811, hpExp := Block43776.hpExp532811, ht := by decide },
  { original := ⟨43922, by norm_num⟩, p := 532849, hp := Block43776.hp532849, r := 24539, t := 38648, hrt := by decide, hc1 := Block43776.hc1532849, hpExp := Block43776.hpExp532849, ht := by decide },
  { original := ⟨43923, by norm_num⟩, p := 532853, hp := Block43776.hp532853, r := 196440, t := 446033, hrt := by decide, hc1 := Block43776.hc1532853, hpExp := Block43776.hpExp532853, ht := by decide },
  { original := ⟨43924, by norm_num⟩, p := 532867, hp := Block43776.hp532867, r := 246793, t := 237490, hrt := by decide, hc1 := Block43776.hc1532867, hpExp := Block43776.hpExp532867, ht := by decide },
  { original := ⟨43925, by norm_num⟩, p := 532867, hp := Block43776.hp532867, r := 291288, t := 115955, hrt := by decide, hc1 := Block43776.hc1532867, hpExp := Block43776.hpExp532867, ht := by decide },
  { original := ⟨43926, by norm_num⟩, p := 532867, hp := Block43776.hp532867, r := 528468, t := 179422, hrt := by decide, hc1 := Block43776.hc1532867, hpExp := Block43776.hpExp532867, ht := by decide },
  { original := ⟨43927, by norm_num⟩, p := 532907, hp := Block43776.hp532907, r := 245810, t := 432645, hrt := by decide, hc1 := Block43776.hc1532907, hpExp := Block43776.hpExp532907, ht := by decide },
  { original := ⟨43928, by norm_num⟩, p := 532919, hp := Block43776.hp532919, r := 253503, t := 34332, hrt := by decide, hc1 := Block43776.hc1532919, hpExp := Block43776.hpExp532919, ht := by decide },
  { original := ⟨43929, by norm_num⟩, p := 532949, hp := Block43776.hp532949, r := 39848, t := 385662, hrt := by decide, hc1 := Block43776.hc1532949, hpExp := Block43776.hpExp532949, ht := by decide },
  { original := ⟨43930, by norm_num⟩, p := 532981, hp := Block43776.hp532981, r := 12036, t := 439080, hrt := by decide, hc1 := Block43776.hc1532981, hpExp := Block43776.hpExp532981, ht := by decide },
  { original := ⟨43931, by norm_num⟩, p := 532981, hp := Block43776.hp532981, r := 194873, t := 297658, hrt := by decide, hc1 := Block43776.hc1532981, hpExp := Block43776.hpExp532981, ht := by decide },
  { original := ⟨43932, by norm_num⟩, p := 532981, hp := Block43776.hp532981, r := 521627, t := 329224, hrt := by decide, hc1 := Block43776.hc1532981, hpExp := Block43776.hpExp532981, ht := by decide },
  { original := ⟨43933, by norm_num⟩, p := 532999, hp := Block43776.hp532999, r := 124953, t := 273097, hrt := by decide, hc1 := Block43776.hc1532999, hpExp := Block43776.hpExp532999, ht := by decide },
  { original := ⟨43934, by norm_num⟩, p := 533003, hp := Block43776.hp533003, r := 199582, t := 20552, hrt := by decide, hc1 := Block43776.hc1533003, hpExp := Block43776.hpExp533003, ht := by decide },
  { original := ⟨43935, by norm_num⟩, p := 533003, hp := Block43776.hp533003, r := 483644, t := 373613, hrt := by decide, hc1 := Block43776.hc1533003, hpExp := Block43776.hpExp533003, ht := by decide },
  { original := ⟨43936, by norm_num⟩, p := 533003, hp := Block43776.hp533003, r := 500239, t := 138838, hrt := by decide, hc1 := Block43776.hc1533003, hpExp := Block43776.hpExp533003, ht := by decide },
  { original := ⟨43937, by norm_num⟩, p := 533009, hp := Block43776.hp533009, r := 430322, t := 477608, hrt := by decide, hc1 := Block43776.hc1533009, hpExp := Block43776.hpExp533009, ht := by decide },
  { original := ⟨43938, by norm_num⟩, p := 533011, hp := Block43776.hp533011, r := 94319, t := 237172, hrt := by decide, hc1 := Block43776.hc1533011, hpExp := Block43776.hpExp533011, ht := by decide },
  { original := ⟨43939, by norm_num⟩, p := 533033, hp := Block43776.hp533033, r := 149745, t := 314292, hrt := by decide, hc1 := Block43776.hc1533033, hpExp := Block43776.hpExp533033, ht := by decide },
  { original := ⟨43940, by norm_num⟩, p := 533051, hp := Block43776.hp533051, r := 354666, t := 443738, hrt := by decide, hc1 := Block43776.hc1533051, hpExp := Block43776.hpExp533051, ht := by decide },
  { original := ⟨43941, by norm_num⟩, p := 533053, hp := Block43776.hp533053, r := 243432, t := 503130, hrt := by decide, hc1 := Block43776.hc1533053, hpExp := Block43776.hpExp533053, ht := by decide },
  { original := ⟨43942, by norm_num⟩, p := 533053, hp := Block43776.hp533053, r := 512260, t := 120724, hrt := by decide, hc1 := Block43776.hc1533053, hpExp := Block43776.hpExp533053, ht := by decide },
  { original := ⟨43943, by norm_num⟩, p := 533053, hp := Block43776.hp533053, r := 514306, t := 442252, hrt := by decide, hc1 := Block43776.hc1533053, hpExp := Block43776.hpExp533053, ht := by decide },
  { original := ⟨43944, by norm_num⟩, p := 533063, hp := Block43776.hp533063, r := 251622, t := 171828, hrt := by decide, hc1 := Block43776.hc1533063, hpExp := Block43776.hpExp533063, ht := by decide },
  { original := ⟨43945, by norm_num⟩, p := 533063, hp := Block43776.hp533063, r := 292496, t := 35812, hrt := by decide, hc1 := Block43776.hc1533063, hpExp := Block43776.hpExp533063, ht := by decide },
  { original := ⟨43946, by norm_num⟩, p := 533063, hp := Block43776.hp533063, r := 385690, t := 325423, hrt := by decide, hc1 := Block43776.hc1533063, hpExp := Block43776.hpExp533063, ht := by decide },
  { original := ⟨43947, by norm_num⟩, p := 533077, hp := Block43776.hp533077, r := 65359, t := 86859, hrt := by decide, hc1 := Block43776.hc1533077, hpExp := Block43776.hpExp533077, ht := by decide },
  { original := ⟨43948, by norm_num⟩, p := 533077, hp := Block43776.hp533077, r := 340163, t := 227844, hrt := by decide, hc1 := Block43776.hc1533077, hpExp := Block43776.hpExp533077, ht := by decide },
  { original := ⟨43949, by norm_num⟩, p := 533077, hp := Block43776.hp533077, r := 342368, t := 218374, hrt := by decide, hc1 := Block43776.hc1533077, hpExp := Block43776.hpExp533077, ht := by decide },
  { original := ⟨43950, by norm_num⟩, p := 533089, hp := Block43776.hp533089, r := 64182, t := 202622, hrt := by decide, hc1 := Block43776.hc1533089, hpExp := Block43776.hpExp533089, ht := by decide },
  { original := ⟨43951, by norm_num⟩, p := 533111, hp := Block43776.hp533111, r := 120832, t := 344007, hrt := by decide, hc1 := Block43776.hc1533111, hpExp := Block43776.hpExp533111, ht := by decide },
  { original := ⟨43952, by norm_num⟩, p := 533111, hp := Block43776.hp533111, r := 287241, t := 73770, hrt := by decide, hc1 := Block43776.hc1533111, hpExp := Block43776.hpExp533111, ht := by decide },
  { original := ⟨43953, by norm_num⟩, p := 533111, hp := Block43776.hp533111, r := 356810, t := 115334, hrt := by decide, hc1 := Block43776.hc1533111, hpExp := Block43776.hpExp533111, ht := by decide },
  { original := ⟨43954, by norm_num⟩, p := 533129, hp := Block43776.hp533129, r := 95935, t := 356188, hrt := by decide, hc1 := Block43776.hc1533129, hpExp := Block43776.hpExp533129, ht := by decide },
  { original := ⟨43955, by norm_num⟩, p := 533149, hp := Block43776.hp533149, r := 21785, t := 201038, hrt := by decide, hc1 := Block43776.hc1533149, hpExp := Block43776.hpExp533149, ht := by decide },
  { original := ⟨43956, by norm_num⟩, p := 533177, hp := Block43776.hp533177, r := 352482, t := 269647, hrt := by decide, hc1 := Block43776.hc1533177, hpExp := Block43776.hpExp533177, ht := by decide },
  { original := ⟨43957, by norm_num⟩, p := 533177, hp := Block43776.hp533177, r := 396859, t := 217207, hrt := by decide, hc1 := Block43776.hc1533177, hpExp := Block43776.hpExp533177, ht := by decide },
  { original := ⟨43958, by norm_num⟩, p := 533177, hp := Block43776.hp533177, r := 467816, t := 46323, hrt := by decide, hc1 := Block43776.hc1533177, hpExp := Block43776.hpExp533177, ht := by decide },
  { original := ⟨43959, by norm_num⟩, p := 533189, hp := Block43776.hp533189, r := 287379, t := 56141, hrt := by decide, hc1 := Block43776.hc1533189, hpExp := Block43776.hpExp533189, ht := by decide },
  { original := ⟨43960, by norm_num⟩, p := 533213, hp := Block43776.hp533213, r := 28595, t := 349744, hrt := by decide, hc1 := Block43776.hc1533213, hpExp := Block43776.hpExp533213, ht := by decide },
  { original := ⟨43961, by norm_num⟩, p := 533213, hp := Block43776.hp533213, r := 393441, t := 362115, hrt := by decide, hc1 := Block43776.hc1533213, hpExp := Block43776.hpExp533213, ht := by decide },
  { original := ⟨43962, by norm_num⟩, p := 533213, hp := Block43776.hp533213, r := 508495, t := 354567, hrt := by decide, hc1 := Block43776.hc1533213, hpExp := Block43776.hpExp533213, ht := by decide },
  { original := ⟨43963, by norm_num⟩, p := 533227, hp := Block43776.hp533227, r := 9076, t := 347011, hrt := by decide, hc1 := Block43776.hc1533227, hpExp := Block43776.hpExp533227, ht := by decide },
  { original := ⟨43964, by norm_num⟩, p := 533227, hp := Block43776.hp533227, r := 93520, t := 367932, hrt := by decide, hc1 := Block43776.hc1533227, hpExp := Block43776.hpExp533227, ht := by decide },
  { original := ⟨43965, by norm_num⟩, p := 533227, hp := Block43776.hp533227, r := 445925, t := 351511, hrt := by decide, hc1 := Block43776.hc1533227, hpExp := Block43776.hpExp533227, ht := by decide },
  { original := ⟨43966, by norm_num⟩, p := 533237, hp := Block43776.hp533237, r := 480699, t := 243856, hrt := by decide, hc1 := Block43776.hc1533237, hpExp := Block43776.hpExp533237, ht := by decide },
  { original := ⟨43967, by norm_num⟩, p := 533249, hp := Block43776.hp533249, r := 156917, t := 347223, hrt := by decide, hc1 := Block43776.hc1533249, hpExp := Block43776.hpExp533249, ht := by decide },
  { original := ⟨43968, by norm_num⟩, p := 533249, hp := Block43776.hp533249, r := 177803, t := 211904, hrt := by decide, hc1 := Block43776.hc1533249, hpExp := Block43776.hpExp533249, ht := by decide },
  { original := ⟨43969, by norm_num⟩, p := 533249, hp := Block43776.hp533249, r := 409800, t := 507371, hrt := by decide, hc1 := Block43776.hc1533249, hpExp := Block43776.hpExp533249, ht := by decide },
  { original := ⟨43970, by norm_num⟩, p := 533257, hp := Block43776.hp533257, r := 357257, t := 205766, hrt := by decide, hc1 := Block43776.hc1533257, hpExp := Block43776.hpExp533257, ht := by decide },
  { original := ⟨43971, by norm_num⟩, p := 533263, hp := Block43776.hp533263, r := 131414, t := 67760, hrt := by decide, hc1 := Block43776.hc1533263, hpExp := Block43776.hpExp533263, ht := by decide },
  { original := ⟨43972, by norm_num⟩, p := 533263, hp := Block43776.hp533263, r := 190451, t := 112475, hrt := by decide, hc1 := Block43776.hc1533263, hpExp := Block43776.hpExp533263, ht := by decide },
  { original := ⟨43973, by norm_num⟩, p := 533263, hp := Block43776.hp533263, r := 455316, t := 353028, hrt := by decide, hc1 := Block43776.hc1533263, hpExp := Block43776.hpExp533263, ht := by decide },
  { original := ⟨43974, by norm_num⟩, p := 533303, hp := Block43776.hp533303, r := 460638, t := 12856, hrt := by decide, hc1 := Block43776.hc1533303, hpExp := Block43776.hpExp533303, ht := by decide },
  { original := ⟨43975, by norm_num⟩, p := 533317, hp := Block43776.hp533317, r := 29122, t := 234980, hrt := by decide, hc1 := Block43776.hc1533317, hpExp := Block43776.hpExp533317, ht := by decide },
  { original := ⟨43976, by norm_num⟩, p := 533353, hp := Block43776.hp533353, r := 332326, t := 493414, hrt := by decide, hc1 := Block43776.hc1533353, hpExp := Block43776.hpExp533353, ht := by decide },
  { original := ⟨43977, by norm_num⟩, p := 533363, hp := Block43776.hp533363, r := 51432, t := 357978, hrt := by decide, hc1 := Block43776.hc1533363, hpExp := Block43776.hpExp533363, ht := by decide },
  { original := ⟨43978, by norm_num⟩, p := 533389, hp := Block43776.hp533389, r := 99963, t := 185377, hrt := by decide, hc1 := Block43776.hc1533389, hpExp := Block43776.hpExp533389, ht := by decide },
  { original := ⟨43979, by norm_num⟩, p := 533389, hp := Block43776.hp533389, r := 192630, t := 412319, hrt := by decide, hc1 := Block43776.hc1533389, hpExp := Block43776.hpExp533389, ht := by decide },
  { original := ⟨43980, by norm_num⟩, p := 533389, hp := Block43776.hp533389, r := 410399, t := 469082, hrt := by decide, hc1 := Block43776.hc1533389, hpExp := Block43776.hpExp533389, ht := by decide },
  { original := ⟨43981, by norm_num⟩, p := 533399, hp := Block43776.hp533399, r := 320737, t := 106220, hrt := by decide, hc1 := Block43776.hc1533399, hpExp := Block43776.hpExp533399, ht := by decide },
  { original := ⟨43982, by norm_num⟩, p := 533413, hp := Block43776.hp533413, r := 289948, t := 437813, hrt := by decide, hc1 := Block43776.hc1533413, hpExp := Block43776.hpExp533413, ht := by decide },
  { original := ⟨43983, by norm_num⟩, p := 533447, hp := Block43776.hp533447, r := 9459, t := 302174, hrt := by decide, hc1 := Block43776.hc1533447, hpExp := Block43776.hpExp533447, ht := by decide },
  { original := ⟨43984, by norm_num⟩, p := 533453, hp := Block43776.hp533453, r := 182133, t := 214131, hrt := by decide, hc1 := Block43776.hc1533453, hpExp := Block43776.hpExp533453, ht := by decide },
  { original := ⟨43985, by norm_num⟩, p := 533453, hp := Block43776.hp533453, r := 269383, t := 494987, hrt := by decide, hc1 := Block43776.hc1533453, hpExp := Block43776.hpExp533453, ht := by decide },
  { original := ⟨43986, by norm_num⟩, p := 533453, hp := Block43776.hp533453, r := 480606, t := 357788, hrt := by decide, hc1 := Block43776.hc1533453, hpExp := Block43776.hpExp533453, ht := by decide },
  { original := ⟨43987, by norm_num⟩, p := 533543, hp := Block43776.hp533543, r := 229348, t := 10501, hrt := by decide, hc1 := Block43776.hc1533543, hpExp := Block43776.hpExp533543, ht := by decide },
  { original := ⟨43988, by norm_num⟩, p := 533543, hp := Block43776.hp533543, r := 365242, t := 243217, hrt := by decide, hc1 := Block43776.hc1533543, hpExp := Block43776.hpExp533543, ht := by decide },
  { original := ⟨43989, by norm_num⟩, p := 533543, hp := Block43776.hp533543, r := 433830, t := 279825, hrt := by decide, hc1 := Block43776.hc1533543, hpExp := Block43776.hpExp533543, ht := by decide },
  { original := ⟨43990, by norm_num⟩, p := 533549, hp := Block43776.hp533549, r := 374536, t := 88462, hrt := by decide, hc1 := Block43776.hc1533549, hpExp := Block43776.hpExp533549, ht := by decide },
  { original := ⟨43991, by norm_num⟩, p := 533573, hp := Block43776.hp533573, r := 132720, t := 229600, hrt := by decide, hc1 := Block43776.hc1533573, hpExp := Block43776.hpExp533573, ht := by decide },
  { original := ⟨43992, by norm_num⟩, p := 533573, hp := Block43776.hp533573, r := 180860, t := 81548, hrt := by decide, hc1 := Block43776.hc1533573, hpExp := Block43776.hpExp533573, ht := by decide },
  { original := ⟨43993, by norm_num⟩, p := 533573, hp := Block43776.hp533573, r := 498303, t := 222425, hrt := by decide, hc1 := Block43776.hc1533573, hpExp := Block43776.hpExp533573, ht := by decide },
  { original := ⟨43994, by norm_num⟩, p := 533581, hp := Block43776.hp533581, r := 37631, t := 501904, hrt := by decide, hc1 := Block43776.hc1533581, hpExp := Block43776.hpExp533581, ht := by decide },
  { original := ⟨43995, by norm_num⟩, p := 533593, hp := Block43776.hp533593, r := 205050, t := 446793, hrt := by decide, hc1 := Block43776.hc1533593, hpExp := Block43776.hpExp533593, ht := by decide },
  { original := ⟨43996, by norm_num⟩, p := 533593, hp := Block43776.hp533593, r := 265618, t := 20017, hrt := by decide, hc1 := Block43776.hc1533593, hpExp := Block43776.hpExp533593, ht := by decide },
  { original := ⟨43997, by norm_num⟩, p := 533593, hp := Block43776.hp533593, r := 441293, t := 66783, hrt := by decide, hc1 := Block43776.hc1533593, hpExp := Block43776.hpExp533593, ht := by decide },
  { original := ⟨43998, by norm_num⟩, p := 533633, hp := Block43776.hp533633, r := 74354, t := 75281, hrt := by decide, hc1 := Block43776.hc1533633, hpExp := Block43776.hpExp533633, ht := by decide },
  { original := ⟨43999, by norm_num⟩, p := 533641, hp := Block43776.hp533641, r := 112499, t := 152223, hrt := by decide, hc1 := Block43776.hc1533641, hpExp := Block43776.hpExp533641, ht := by decide },
  { original := ⟨44000, by norm_num⟩, p := 533671, hp := Block43776.hp533671, r := 193944, t := 477991, hrt := by decide, hc1 := Block43776.hc1533671, hpExp := Block43776.hpExp533671, ht := by decide },
  { original := ⟨44001, by norm_num⟩, p := 533671, hp := Block43776.hp533671, r := 256899, t := 24122, hrt := by decide, hc1 := Block43776.hc1533671, hpExp := Block43776.hpExp533671, ht := by decide },
  { original := ⟨44002, by norm_num⟩, p := 533671, hp := Block43776.hp533671, r := 433656, t := 31558, hrt := by decide, hc1 := Block43776.hc1533671, hpExp := Block43776.hpExp533671, ht := by decide },
  { original := ⟨44003, by norm_num⟩, p := 533693, hp := Block43776.hp533693, r := 451167, t := 189191, hrt := by decide, hc1 := Block43776.hc1533693, hpExp := Block43776.hpExp533693, ht := by decide },
  { original := ⟨44004, by norm_num⟩, p := 533711, hp := Block43776.hp533711, r := 188549, t := 182535, hrt := by decide, hc1 := Block43776.hc1533711, hpExp := Block43776.hpExp533711, ht := by decide },
  { original := ⟨44005, by norm_num⟩, p := 533713, hp := Block43776.hp533713, r := 54164, t := 74424, hrt := by decide, hc1 := Block43776.hc1533713, hpExp := Block43776.hpExp533713, ht := by decide },
  { original := ⟨44006, by norm_num⟩, p := 533723, hp := Block43776.hp533723, r := 93805, t := 334716, hrt := by decide, hc1 := Block43776.hc1533723, hpExp := Block43776.hpExp533723, ht := by decide },
  { original := ⟨44007, by norm_num⟩, p := 533747, hp := Block43776.hp533747, r := 231393, t := 108553, hrt := by decide, hc1 := Block43776.hc1533747, hpExp := Block43776.hpExp533747, ht := by decide },
  { original := ⟨44008, by norm_num⟩, p := 533801, hp := Block43776.hp533801, r := 162483, t := 127974, hrt := by decide, hc1 := Block43776.hc1533801, hpExp := Block43776.hpExp533801, ht := by decide },
  { original := ⟨44009, by norm_num⟩, p := 533809, hp := Block43776.hp533809, r := 98830, t := 396964, hrt := by decide, hc1 := Block43776.hc1533809, hpExp := Block43776.hpExp533809, ht := by decide },
  { original := ⟨44010, by norm_num⟩, p := 533821, hp := Block43776.hp533821, r := 516596, t := 247667, hrt := by decide, hc1 := Block43776.hc1533821, hpExp := Block43776.hpExp533821, ht := by decide },
  { original := ⟨44011, by norm_num⟩, p := 533831, hp := Block43776.hp533831, r := 376477, t := 143280, hrt := by decide, hc1 := Block43776.hc1533831, hpExp := Block43776.hpExp533831, ht := by decide },
  { original := ⟨44012, by norm_num⟩, p := 533857, hp := Block43776.hp533857, r := 468958, t := 341416, hrt := by decide, hc1 := Block43776.hc1533857, hpExp := Block43776.hpExp533857, ht := by decide },
  { original := ⟨44013, by norm_num⟩, p := 533879, hp := Block43776.hp533879, r := 444418, t := 262436, hrt := by decide, hc1 := Block43776.hc1533879, hpExp := Block43776.hpExp533879, ht := by decide },
  { original := ⟨44014, by norm_num⟩, p := 533893, hp := Block43776.hp533893, r := 153325, t := 267389, hrt := by decide, hc1 := Block43776.hc1533893, hpExp := Block43776.hpExp533893, ht := by decide },
  { original := ⟨44015, by norm_num⟩, p := 533909, hp := Block43776.hp533909, r := 58086, t := 343019, hrt := by decide, hc1 := Block43776.hc1533909, hpExp := Block43776.hpExp533909, ht := by decide },
  { original := ⟨44016, by norm_num⟩, p := 533921, hp := Block43776.hp533921, r := 114525, t := 135690, hrt := by decide, hc1 := Block43776.hc1533921, hpExp := Block43776.hpExp533921, ht := by decide },
  { original := ⟨44017, by norm_num⟩, p := 533921, hp := Block43776.hp533921, r := 181403, t := 405548, hrt := by decide, hc1 := Block43776.hc1533921, hpExp := Block43776.hpExp533921, ht := by decide },
  { original := ⟨44018, by norm_num⟩, p := 533921, hp := Block43776.hp533921, r := 438507, t := 526604, hrt := by decide, hc1 := Block43776.hc1533921, hpExp := Block43776.hpExp533921, ht := by decide },
  { original := ⟨44019, by norm_num⟩, p := 533959, hp := Block43776.hp533959, r := 194323, t := 367580, hrt := by decide, hc1 := Block43776.hc1533959, hpExp := Block43776.hpExp533959, ht := by decide },
  { original := ⟨44020, by norm_num⟩, p := 533963, hp := Block43776.hp533963, r := 19974, t := 533454, hrt := by decide, hc1 := Block43776.hc1533963, hpExp := Block43776.hpExp533963, ht := by decide },
  { original := ⟨44021, by norm_num⟩, p := 533963, hp := Block43776.hp533963, r := 130121, t := 452572, hrt := by decide, hc1 := Block43776.hc1533963, hpExp := Block43776.hpExp533963, ht := by decide },
  { original := ⟨44022, by norm_num⟩, p := 533963, hp := Block43776.hp533963, r := 284701, t := 81900, hrt := by decide, hc1 := Block43776.hc1533963, hpExp := Block43776.hpExp533963, ht := by decide },
  { original := ⟨44023, by norm_num⟩, p := 533989, hp := Block43776.hp533989, r := 88243, t := 242007, hrt := by decide, hc1 := Block43776.hc1533989, hpExp := Block43776.hpExp533989, ht := by decide },
  { original := ⟨44024, by norm_num⟩, p := 533993, hp := Block43776.hp533993, r := 310520, t := 12726, hrt := by decide, hc1 := Block43776.hc1533993, hpExp := Block43776.hpExp533993, ht := by decide },
  { original := ⟨44025, by norm_num⟩, p := 533993, hp := Block43776.hp533993, r := 350326, t := 379678, hrt := by decide, hc1 := Block43776.hc1533993, hpExp := Block43776.hpExp533993, ht := by decide },
  { original := ⟨44026, by norm_num⟩, p := 533993, hp := Block43776.hp533993, r := 530484, t := 141589, hrt := by decide, hc1 := Block43776.hc1533993, hpExp := Block43776.hpExp533993, ht := by decide },
  { original := ⟨44027, by norm_num⟩, p := 533999, hp := Block43776.hp533999, r := 183835, t := 237115, hrt := by decide, hc1 := Block43776.hc1533999, hpExp := Block43776.hpExp533999, ht := by decide },
  { original := ⟨44028, by norm_num⟩, p := 534007, hp := Block43776.hp534007, r := 100022, t := 251603, hrt := by decide, hc1 := Block43776.hc1534007, hpExp := Block43776.hpExp534007, ht := by decide },
  { original := ⟨44029, by norm_num⟩, p := 534019, hp := Block43776.hp534019, r := 183074, t := 37335, hrt := by decide, hc1 := Block43776.hc1534019, hpExp := Block43776.hpExp534019, ht := by decide },
  { original := ⟨44030, by norm_num⟩, p := 534029, hp := Block43776.hp534029, r := 332453, t := 479818, hrt := by decide, hc1 := Block43776.hc1534029, hpExp := Block43776.hpExp534029, ht := by decide },
  { original := ⟨44031, by norm_num⟩, p := 534043, hp := Block43776.hp534043, r := 95253, t := 45075, hrt := by decide, hc1 := Block43776.hc1534043, hpExp := Block43776.hpExp534043, ht := by decide },
  { original := ⟨44032, by norm_num⟩, p := 534049, hp := Block43776.hp534049, r := 156999, t := 172248, hrt := by decide, hc1 := Block43776.hc1534049, hpExp := Block43776.hpExp534049, ht := by decide },
  { original := ⟨44033, by norm_num⟩, p := 534059, hp := Block43776.hp534059, r := 185994, t := 140996, hrt := by decide, hc1 := Block43776.hc1534059, hpExp := Block43776.hpExp534059, ht := by decide },
  { original := ⟨44034, by norm_num⟩, p := 534073, hp := Block43776.hp534073, r := 45097, t := 481346, hrt := by decide, hc1 := Block43776.hc1534073, hpExp := Block43776.hpExp534073, ht := by decide },
  { original := ⟨44035, by norm_num⟩, p := 534073, hp := Block43776.hp534073, r := 488709, t := 406062, hrt := by decide, hc1 := Block43776.hc1534073, hpExp := Block43776.hpExp534073, ht := by decide },
  { original := ⟨44036, by norm_num⟩, p := 534073, hp := Block43776.hp534073, r := 509500, t := 180738, hrt := by decide, hc1 := Block43776.hc1534073, hpExp := Block43776.hpExp534073, ht := by decide },
  { original := ⟨44037, by norm_num⟩, p := 534101, hp := Block43776.hp534101, r := 94658, t := 487501, hrt := by decide, hc1 := Block43776.hc1534101, hpExp := Block43776.hpExp534101, ht := by decide },
  { original := ⟨44038, by norm_num⟩, p := 534113, hp := Block43776.hp534113, r := 216020, t := 432240, hrt := by decide, hc1 := Block43776.hc1534113, hpExp := Block43776.hpExp534113, ht := by decide },
  { original := ⟨44039, by norm_num⟩, p := 534167, hp := Block43776.hp534167, r := 434833, t := 103744, hrt := by decide, hc1 := Block43776.hc1534167, hpExp := Block43776.hpExp534167, ht := by decide },
  { original := ⟨44040, by norm_num⟩, p := 534173, hp := Block43776.hp534173, r := 131581, t := 241721, hrt := by decide, hc1 := Block43776.hc1534173, hpExp := Block43776.hpExp534173, ht := by decide },
  { original := ⟨44041, by norm_num⟩, p := 534203, hp := Block43776.hp534203, r := 316520, t := 318398, hrt := by decide, hc1 := Block43776.hc1534203, hpExp := Block43776.hpExp534203, ht := by decide },
  { original := ⟨44042, by norm_num⟩, p := 534211, hp := Block43776.hp534211, r := 56737, t := 375179, hrt := by decide, hc1 := Block43776.hc1534211, hpExp := Block43776.hpExp534211, ht := by decide },
  { original := ⟨44043, by norm_num⟩, p := 534253, hp := Block43776.hp534253, r := 459664, t := 240116, hrt := by decide, hc1 := Block43776.hc1534253, hpExp := Block43776.hpExp534253, ht := by decide },
  { original := ⟨44044, by norm_num⟩, p := 534283, hp := Block43776.hp534283, r := 32606, t := 26606, hrt := by decide, hc1 := Block43776.hc1534283, hpExp := Block43776.hpExp534283, ht := by decide },
  { original := ⟨44045, by norm_num⟩, p := 534283, hp := Block43776.hp534283, r := 65113, t := 177555, hrt := by decide, hc1 := Block43776.hc1534283, hpExp := Block43776.hpExp534283, ht := by decide },
  { original := ⟨44046, by norm_num⟩, p := 534283, hp := Block43776.hp534283, r := 403317, t := 330122, hrt := by decide, hc1 := Block43776.hc1534283, hpExp := Block43776.hpExp534283, ht := by decide },
  { original := ⟨44047, by norm_num⟩, p := 534301, hp := Block43776.hp534301, r := 195007, t := 7480, hrt := by decide, hc1 := Block43776.hc1534301, hpExp := Block43776.hpExp534301, ht := by decide },
  { original := ⟨44048, by norm_num⟩, p := 534323, hp := Block43776.hp534323, r := 303213, t := 477202, hrt := by decide, hc1 := Block43776.hc1534323, hpExp := Block43776.hpExp534323, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime43776 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert43776 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert43776_original : CertSeq 43776 cert43776 := by intro i; fin_cases i <;> rfl

theorem cert43776_rawRoot (i : Fin 256) : rawEval (cert43776 i).p (cert43776 i).r = 0 := by
  exact cert_rawRoot (cert43776 i)

@[simp] theorem prime43776_absNorm (i : Fin 256) :
    (prime43776 i).asIdeal.absNorm = (cert43776 i).p := by
  simp [prime43776]

@[simp] theorem prime43776_inertiaDeg (i : Fin 256) :
    (prime43776 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime43776]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert43776_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert43776_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime43776_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime43776_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
