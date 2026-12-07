import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block85248
theorem hp1094059 : Nat.Prime 1094059 := by norm_num
theorem hc11094059 : (K28Cubic.c1 : ZMod 1094059) ≠ 0 := by decide
theorem hpExp1094059 : ¬ 1094059 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1094059 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1094081 : Nat.Prime 1094081 := by norm_num
theorem hc11094081 : (K28Cubic.c1 : ZMod 1094081) ≠ 0 := by decide
theorem hpExp1094081 : ¬ 1094081 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1094081 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1094089 : Nat.Prime 1094089 := by norm_num
theorem hc11094089 : (K28Cubic.c1 : ZMod 1094089) ≠ 0 := by decide
theorem hpExp1094089 : ¬ 1094089 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1094089 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1094101 : Nat.Prime 1094101 := by norm_num
theorem hc11094101 : (K28Cubic.c1 : ZMod 1094101) ≠ 0 := by decide
theorem hpExp1094101 : ¬ 1094101 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1094101 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1094123 : Nat.Prime 1094123 := by norm_num
theorem hc11094123 : (K28Cubic.c1 : ZMod 1094123) ≠ 0 := by decide
theorem hpExp1094123 : ¬ 1094123 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1094123 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1094131 : Nat.Prime 1094131 := by norm_num
theorem hc11094131 : (K28Cubic.c1 : ZMod 1094131) ≠ 0 := by decide
theorem hpExp1094131 : ¬ 1094131 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1094131 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1094143 : Nat.Prime 1094143 := by norm_num
theorem hc11094143 : (K28Cubic.c1 : ZMod 1094143) ≠ 0 := by decide
theorem hpExp1094143 : ¬ 1094143 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1094143 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1094147 : Nat.Prime 1094147 := by norm_num
theorem hc11094147 : (K28Cubic.c1 : ZMod 1094147) ≠ 0 := by decide
theorem hpExp1094147 : ¬ 1094147 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1094147 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1094183 : Nat.Prime 1094183 := by norm_num
theorem hc11094183 : (K28Cubic.c1 : ZMod 1094183) ≠ 0 := by decide
theorem hpExp1094183 : ¬ 1094183 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1094183 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1094209 : Nat.Prime 1094209 := by norm_num
theorem hc11094209 : (K28Cubic.c1 : ZMod 1094209) ≠ 0 := by decide
theorem hpExp1094209 : ¬ 1094209 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1094209 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1094263 : Nat.Prime 1094263 := by norm_num
theorem hc11094263 : (K28Cubic.c1 : ZMod 1094263) ≠ 0 := by decide
theorem hpExp1094263 : ¬ 1094263 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1094263 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1094293 : Nat.Prime 1094293 := by norm_num
theorem hc11094293 : (K28Cubic.c1 : ZMod 1094293) ≠ 0 := by decide
theorem hpExp1094293 : ¬ 1094293 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1094293 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1094321 : Nat.Prime 1094321 := by norm_num
theorem hc11094321 : (K28Cubic.c1 : ZMod 1094321) ≠ 0 := by decide
theorem hpExp1094321 : ¬ 1094321 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1094321 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1094339 : Nat.Prime 1094339 := by norm_num
theorem hc11094339 : (K28Cubic.c1 : ZMod 1094339) ≠ 0 := by decide
theorem hpExp1094339 : ¬ 1094339 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1094339 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1094371 : Nat.Prime 1094371 := by norm_num
theorem hc11094371 : (K28Cubic.c1 : ZMod 1094371) ≠ 0 := by decide
theorem hpExp1094371 : ¬ 1094371 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1094371 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1094377 : Nat.Prime 1094377 := by norm_num
theorem hc11094377 : (K28Cubic.c1 : ZMod 1094377) ≠ 0 := by decide
theorem hpExp1094377 : ¬ 1094377 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1094377 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1094407 : Nat.Prime 1094407 := by norm_num
theorem hc11094407 : (K28Cubic.c1 : ZMod 1094407) ≠ 0 := by decide
theorem hpExp1094407 : ¬ 1094407 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1094407 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1094411 : Nat.Prime 1094411 := by norm_num
theorem hc11094411 : (K28Cubic.c1 : ZMod 1094411) ≠ 0 := by decide
theorem hpExp1094411 : ¬ 1094411 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1094411 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1094417 : Nat.Prime 1094417 := by norm_num
theorem hc11094417 : (K28Cubic.c1 : ZMod 1094417) ≠ 0 := by decide
theorem hpExp1094417 : ¬ 1094417 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1094417 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1094453 : Nat.Prime 1094453 := by norm_num
theorem hc11094453 : (K28Cubic.c1 : ZMod 1094453) ≠ 0 := by decide
theorem hpExp1094453 : ¬ 1094453 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1094453 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1094461 : Nat.Prime 1094461 := by norm_num
theorem hc11094461 : (K28Cubic.c1 : ZMod 1094461) ≠ 0 := by decide
theorem hpExp1094461 : ¬ 1094461 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1094461 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1094473 : Nat.Prime 1094473 := by norm_num
theorem hc11094473 : (K28Cubic.c1 : ZMod 1094473) ≠ 0 := by decide
theorem hpExp1094473 : ¬ 1094473 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1094473 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1094491 : Nat.Prime 1094491 := by norm_num
theorem hc11094491 : (K28Cubic.c1 : ZMod 1094491) ≠ 0 := by decide
theorem hpExp1094491 : ¬ 1094491 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1094491 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1094531 : Nat.Prime 1094531 := by norm_num
theorem hc11094531 : (K28Cubic.c1 : ZMod 1094531) ≠ 0 := by decide
theorem hpExp1094531 : ¬ 1094531 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1094531 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1094543 : Nat.Prime 1094543 := by norm_num
theorem hc11094543 : (K28Cubic.c1 : ZMod 1094543) ≠ 0 := by decide
theorem hpExp1094543 : ¬ 1094543 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1094543 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1094549 : Nat.Prime 1094549 := by norm_num
theorem hc11094549 : (K28Cubic.c1 : ZMod 1094549) ≠ 0 := by decide
theorem hpExp1094549 : ¬ 1094549 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1094549 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1094551 : Nat.Prime 1094551 := by norm_num
theorem hc11094551 : (K28Cubic.c1 : ZMod 1094551) ≠ 0 := by decide
theorem hpExp1094551 : ¬ 1094551 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1094551 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1094557 : Nat.Prime 1094557 := by norm_num
theorem hc11094557 : (K28Cubic.c1 : ZMod 1094557) ≠ 0 := by decide
theorem hpExp1094557 : ¬ 1094557 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1094557 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1094567 : Nat.Prime 1094567 := by norm_num
theorem hc11094567 : (K28Cubic.c1 : ZMod 1094567) ≠ 0 := by decide
theorem hpExp1094567 : ¬ 1094567 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1094567 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1094573 : Nat.Prime 1094573 := by norm_num
theorem hc11094573 : (K28Cubic.c1 : ZMod 1094573) ≠ 0 := by decide
theorem hpExp1094573 : ¬ 1094573 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1094573 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1094603 : Nat.Prime 1094603 := by norm_num
theorem hc11094603 : (K28Cubic.c1 : ZMod 1094603) ≠ 0 := by decide
theorem hpExp1094603 : ¬ 1094603 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1094603 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1094629 : Nat.Prime 1094629 := by norm_num
theorem hc11094629 : (K28Cubic.c1 : ZMod 1094629) ≠ 0 := by decide
theorem hpExp1094629 : ¬ 1094629 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1094629 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1094657 : Nat.Prime 1094657 := by norm_num
theorem hc11094657 : (K28Cubic.c1 : ZMod 1094657) ≠ 0 := by decide
theorem hpExp1094657 : ¬ 1094657 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1094657 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1094669 : Nat.Prime 1094669 := by norm_num
theorem hc11094669 : (K28Cubic.c1 : ZMod 1094669) ≠ 0 := by decide
theorem hpExp1094669 : ¬ 1094669 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1094669 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1094689 : Nat.Prime 1094689 := by norm_num
theorem hc11094689 : (K28Cubic.c1 : ZMod 1094689) ≠ 0 := by decide
theorem hpExp1094689 : ¬ 1094689 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1094689 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1094693 : Nat.Prime 1094693 := by norm_num
theorem hc11094693 : (K28Cubic.c1 : ZMod 1094693) ≠ 0 := by decide
theorem hpExp1094693 : ¬ 1094693 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1094693 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1094701 : Nat.Prime 1094701 := by norm_num
theorem hc11094701 : (K28Cubic.c1 : ZMod 1094701) ≠ 0 := by decide
theorem hpExp1094701 : ¬ 1094701 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1094701 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1094711 : Nat.Prime 1094711 := by norm_num
theorem hc11094711 : (K28Cubic.c1 : ZMod 1094711) ≠ 0 := by decide
theorem hpExp1094711 : ¬ 1094711 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1094711 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1094747 : Nat.Prime 1094747 := by norm_num
theorem hc11094747 : (K28Cubic.c1 : ZMod 1094747) ≠ 0 := by decide
theorem hpExp1094747 : ¬ 1094747 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1094747 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1094759 : Nat.Prime 1094759 := by norm_num
theorem hc11094759 : (K28Cubic.c1 : ZMod 1094759) ≠ 0 := by decide
theorem hpExp1094759 : ¬ 1094759 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1094759 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1094773 : Nat.Prime 1094773 := by norm_num
theorem hc11094773 : (K28Cubic.c1 : ZMod 1094773) ≠ 0 := by decide
theorem hpExp1094773 : ¬ 1094773 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1094773 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1094803 : Nat.Prime 1094803 := by norm_num
theorem hc11094803 : (K28Cubic.c1 : ZMod 1094803) ≠ 0 := by decide
theorem hpExp1094803 : ¬ 1094803 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1094803 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1094809 : Nat.Prime 1094809 := by norm_num
theorem hc11094809 : (K28Cubic.c1 : ZMod 1094809) ≠ 0 := by decide
theorem hpExp1094809 : ¬ 1094809 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1094809 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1094833 : Nat.Prime 1094833 := by norm_num
theorem hc11094833 : (K28Cubic.c1 : ZMod 1094833) ≠ 0 := by decide
theorem hpExp1094833 : ¬ 1094833 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1094833 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1094843 : Nat.Prime 1094843 := by norm_num
theorem hc11094843 : (K28Cubic.c1 : ZMod 1094843) ≠ 0 := by decide
theorem hpExp1094843 : ¬ 1094843 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1094843 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1094881 : Nat.Prime 1094881 := by norm_num
theorem hc11094881 : (K28Cubic.c1 : ZMod 1094881) ≠ 0 := by decide
theorem hpExp1094881 : ¬ 1094881 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1094881 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1094887 : Nat.Prime 1094887 := by norm_num
theorem hc11094887 : (K28Cubic.c1 : ZMod 1094887) ≠ 0 := by decide
theorem hpExp1094887 : ¬ 1094887 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1094887 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1094911 : Nat.Prime 1094911 := by norm_num
theorem hc11094911 : (K28Cubic.c1 : ZMod 1094911) ≠ 0 := by decide
theorem hpExp1094911 : ¬ 1094911 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1094911 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1094939 : Nat.Prime 1094939 := by norm_num
theorem hc11094939 : (K28Cubic.c1 : ZMod 1094939) ≠ 0 := by decide
theorem hpExp1094939 : ¬ 1094939 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1094939 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1094963 : Nat.Prime 1094963 := by norm_num
theorem hc11094963 : (K28Cubic.c1 : ZMod 1094963) ≠ 0 := by decide
theorem hpExp1094963 : ¬ 1094963 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1094963 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1094983 : Nat.Prime 1094983 := by norm_num
theorem hc11094983 : (K28Cubic.c1 : ZMod 1094983) ≠ 0 := by decide
theorem hpExp1094983 : ¬ 1094983 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1094983 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1094999 : Nat.Prime 1094999 := by norm_num
theorem hc11094999 : (K28Cubic.c1 : ZMod 1094999) ≠ 0 := by decide
theorem hpExp1094999 : ¬ 1094999 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1094999 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1095023 : Nat.Prime 1095023 := by norm_num
theorem hc11095023 : (K28Cubic.c1 : ZMod 1095023) ≠ 0 := by decide
theorem hpExp1095023 : ¬ 1095023 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1095023 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1095043 : Nat.Prime 1095043 := by norm_num
theorem hc11095043 : (K28Cubic.c1 : ZMod 1095043) ≠ 0 := by decide
theorem hpExp1095043 : ¬ 1095043 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1095043 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1095049 : Nat.Prime 1095049 := by norm_num
theorem hc11095049 : (K28Cubic.c1 : ZMod 1095049) ≠ 0 := by decide
theorem hpExp1095049 : ¬ 1095049 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1095049 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1095067 : Nat.Prime 1095067 := by norm_num
theorem hc11095067 : (K28Cubic.c1 : ZMod 1095067) ≠ 0 := by decide
theorem hpExp1095067 : ¬ 1095067 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1095067 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1095119 : Nat.Prime 1095119 := by norm_num
theorem hc11095119 : (K28Cubic.c1 : ZMod 1095119) ≠ 0 := by decide
theorem hpExp1095119 : ¬ 1095119 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1095119 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1095169 : Nat.Prime 1095169 := by norm_num
theorem hc11095169 : (K28Cubic.c1 : ZMod 1095169) ≠ 0 := by decide
theorem hpExp1095169 : ¬ 1095169 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1095169 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1095173 : Nat.Prime 1095173 := by norm_num
theorem hc11095173 : (K28Cubic.c1 : ZMod 1095173) ≠ 0 := by decide
theorem hpExp1095173 : ¬ 1095173 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1095173 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1095221 : Nat.Prime 1095221 := by norm_num
theorem hc11095221 : (K28Cubic.c1 : ZMod 1095221) ≠ 0 := by decide
theorem hpExp1095221 : ¬ 1095221 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1095221 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1095251 : Nat.Prime 1095251 := by norm_num
theorem hc11095251 : (K28Cubic.c1 : ZMod 1095251) ≠ 0 := by decide
theorem hpExp1095251 : ¬ 1095251 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1095251 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1095313 : Nat.Prime 1095313 := by norm_num
theorem hc11095313 : (K28Cubic.c1 : ZMod 1095313) ≠ 0 := by decide
theorem hpExp1095313 : ¬ 1095313 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1095313 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1095349 : Nat.Prime 1095349 := by norm_num
theorem hc11095349 : (K28Cubic.c1 : ZMod 1095349) ≠ 0 := by decide
theorem hpExp1095349 : ¬ 1095349 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1095349 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1095401 : Nat.Prime 1095401 := by norm_num
theorem hc11095401 : (K28Cubic.c1 : ZMod 1095401) ≠ 0 := by decide
theorem hpExp1095401 : ¬ 1095401 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1095401 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1095403 : Nat.Prime 1095403 := by norm_num
theorem hc11095403 : (K28Cubic.c1 : ZMod 1095403) ≠ 0 := by decide
theorem hpExp1095403 : ¬ 1095403 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1095403 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1095433 : Nat.Prime 1095433 := by norm_num
theorem hc11095433 : (K28Cubic.c1 : ZMod 1095433) ≠ 0 := by decide
theorem hpExp1095433 : ¬ 1095433 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1095433 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1095439 : Nat.Prime 1095439 := by norm_num
theorem hc11095439 : (K28Cubic.c1 : ZMod 1095439) ≠ 0 := by decide
theorem hpExp1095439 : ¬ 1095439 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1095439 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1095461 : Nat.Prime 1095461 := by norm_num
theorem hc11095461 : (K28Cubic.c1 : ZMod 1095461) ≠ 0 := by decide
theorem hpExp1095461 : ¬ 1095461 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1095461 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1095481 : Nat.Prime 1095481 := by norm_num
theorem hc11095481 : (K28Cubic.c1 : ZMod 1095481) ≠ 0 := by decide
theorem hpExp1095481 : ¬ 1095481 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1095481 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1095491 : Nat.Prime 1095491 := by norm_num
theorem hc11095491 : (K28Cubic.c1 : ZMod 1095491) ≠ 0 := by decide
theorem hpExp1095491 : ¬ 1095491 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1095491 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1095529 : Nat.Prime 1095529 := by norm_num
theorem hc11095529 : (K28Cubic.c1 : ZMod 1095529) ≠ 0 := by decide
theorem hpExp1095529 : ¬ 1095529 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1095529 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1095541 : Nat.Prime 1095541 := by norm_num
theorem hc11095541 : (K28Cubic.c1 : ZMod 1095541) ≠ 0 := by decide
theorem hpExp1095541 : ¬ 1095541 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1095541 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1095551 : Nat.Prime 1095551 := by norm_num
theorem hc11095551 : (K28Cubic.c1 : ZMod 1095551) ≠ 0 := by decide
theorem hpExp1095551 : ¬ 1095551 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1095551 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1095557 : Nat.Prime 1095557 := by norm_num
theorem hc11095557 : (K28Cubic.c1 : ZMod 1095557) ≠ 0 := by decide
theorem hpExp1095557 : ¬ 1095557 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1095557 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1095613 : Nat.Prime 1095613 := by norm_num
theorem hc11095613 : (K28Cubic.c1 : ZMod 1095613) ≠ 0 := by decide
theorem hpExp1095613 : ¬ 1095613 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1095613 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1095691 : Nat.Prime 1095691 := by norm_num
theorem hc11095691 : (K28Cubic.c1 : ZMod 1095691) ≠ 0 := by decide
theorem hpExp1095691 : ¬ 1095691 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1095691 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1095719 : Nat.Prime 1095719 := by norm_num
theorem hc11095719 : (K28Cubic.c1 : ZMod 1095719) ≠ 0 := by decide
theorem hpExp1095719 : ¬ 1095719 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1095719 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1095733 : Nat.Prime 1095733 := by norm_num
theorem hc11095733 : (K28Cubic.c1 : ZMod 1095733) ≠ 0 := by decide
theorem hpExp1095733 : ¬ 1095733 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1095733 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1095739 : Nat.Prime 1095739 := by norm_num
theorem hc11095739 : (K28Cubic.c1 : ZMod 1095739) ≠ 0 := by decide
theorem hpExp1095739 : ¬ 1095739 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1095739 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1095779 : Nat.Prime 1095779 := by norm_num
theorem hc11095779 : (K28Cubic.c1 : ZMod 1095779) ≠ 0 := by decide
theorem hpExp1095779 : ¬ 1095779 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1095779 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1095781 : Nat.Prime 1095781 := by norm_num
theorem hc11095781 : (K28Cubic.c1 : ZMod 1095781) ≠ 0 := by decide
theorem hpExp1095781 : ¬ 1095781 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1095781 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1095791 : Nat.Prime 1095791 := by norm_num
theorem hc11095791 : (K28Cubic.c1 : ZMod 1095791) ≠ 0 := by decide
theorem hpExp1095791 : ¬ 1095791 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1095791 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1095793 : Nat.Prime 1095793 := by norm_num
theorem hc11095793 : (K28Cubic.c1 : ZMod 1095793) ≠ 0 := by decide
theorem hpExp1095793 : ¬ 1095793 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1095793 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1095811 : Nat.Prime 1095811 := by norm_num
theorem hc11095811 : (K28Cubic.c1 : ZMod 1095811) ≠ 0 := by decide
theorem hpExp1095811 : ¬ 1095811 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1095811 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1095839 : Nat.Prime 1095839 := by norm_num
theorem hc11095839 : (K28Cubic.c1 : ZMod 1095839) ≠ 0 := by decide
theorem hpExp1095839 : ¬ 1095839 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1095839 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1095841 : Nat.Prime 1095841 := by norm_num
theorem hc11095841 : (K28Cubic.c1 : ZMod 1095841) ≠ 0 := by decide
theorem hpExp1095841 : ¬ 1095841 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1095841 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1095851 : Nat.Prime 1095851 := by norm_num
theorem hc11095851 : (K28Cubic.c1 : ZMod 1095851) ≠ 0 := by decide
theorem hpExp1095851 : ¬ 1095851 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1095851 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1095859 : Nat.Prime 1095859 := by norm_num
theorem hc11095859 : (K28Cubic.c1 : ZMod 1095859) ≠ 0 := by decide
theorem hpExp1095859 : ¬ 1095859 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1095859 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1095907 : Nat.Prime 1095907 := by norm_num
theorem hc11095907 : (K28Cubic.c1 : ZMod 1095907) ≠ 0 := by decide
theorem hpExp1095907 : ¬ 1095907 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1095907 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1095931 : Nat.Prime 1095931 := by norm_num
theorem hc11095931 : (K28Cubic.c1 : ZMod 1095931) ≠ 0 := by decide
theorem hpExp1095931 : ¬ 1095931 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1095931 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1095947 : Nat.Prime 1095947 := by norm_num
theorem hc11095947 : (K28Cubic.c1 : ZMod 1095947) ≠ 0 := by decide
theorem hpExp1095947 : ¬ 1095947 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1095947 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1095959 : Nat.Prime 1095959 := by norm_num
theorem hc11095959 : (K28Cubic.c1 : ZMod 1095959) ≠ 0 := by decide
theorem hpExp1095959 : ¬ 1095959 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1095959 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1095961 : Nat.Prime 1095961 := by norm_num
theorem hc11095961 : (K28Cubic.c1 : ZMod 1095961) ≠ 0 := by decide
theorem hpExp1095961 : ¬ 1095961 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1095961 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1095979 : Nat.Prime 1095979 := by norm_num
theorem hc11095979 : (K28Cubic.c1 : ZMod 1095979) ≠ 0 := by decide
theorem hpExp1095979 : ¬ 1095979 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1095979 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1096031 : Nat.Prime 1096031 := by norm_num
theorem hc11096031 : (K28Cubic.c1 : ZMod 1096031) ≠ 0 := by decide
theorem hpExp1096031 : ¬ 1096031 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1096031 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1096057 : Nat.Prime 1096057 := by norm_num
theorem hc11096057 : (K28Cubic.c1 : ZMod 1096057) ≠ 0 := by decide
theorem hpExp1096057 : ¬ 1096057 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1096057 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1096061 : Nat.Prime 1096061 := by norm_num
theorem hc11096061 : (K28Cubic.c1 : ZMod 1096061) ≠ 0 := by decide
theorem hpExp1096061 : ¬ 1096061 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1096061 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1096079 : Nat.Prime 1096079 := by norm_num
theorem hc11096079 : (K28Cubic.c1 : ZMod 1096079) ≠ 0 := by decide
theorem hpExp1096079 : ¬ 1096079 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1096079 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1096097 : Nat.Prime 1096097 := by norm_num
theorem hc11096097 : (K28Cubic.c1 : ZMod 1096097) ≠ 0 := by decide
theorem hpExp1096097 : ¬ 1096097 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1096097 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1096099 : Nat.Prime 1096099 := by norm_num
theorem hc11096099 : (K28Cubic.c1 : ZMod 1096099) ≠ 0 := by decide
theorem hpExp1096099 : ¬ 1096099 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1096099 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1096127 : Nat.Prime 1096127 := by norm_num
theorem hc11096127 : (K28Cubic.c1 : ZMod 1096127) ≠ 0 := by decide
theorem hpExp1096127 : ¬ 1096127 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1096127 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1096133 : Nat.Prime 1096133 := by norm_num
theorem hc11096133 : (K28Cubic.c1 : ZMod 1096133) ≠ 0 := by decide
theorem hpExp1096133 : ¬ 1096133 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1096133 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1096159 : Nat.Prime 1096159 := by norm_num
theorem hc11096159 : (K28Cubic.c1 : ZMod 1096159) ≠ 0 := by decide
theorem hpExp1096159 : ¬ 1096159 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1096159 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1096163 : Nat.Prime 1096163 := by norm_num
theorem hc11096163 : (K28Cubic.c1 : ZMod 1096163) ≠ 0 := by decide
theorem hpExp1096163 : ¬ 1096163 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1096163 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1096189 : Nat.Prime 1096189 := by norm_num
theorem hc11096189 : (K28Cubic.c1 : ZMod 1096189) ≠ 0 := by decide
theorem hpExp1096189 : ¬ 1096189 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1096189 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1096201 : Nat.Prime 1096201 := by norm_num
theorem hc11096201 : (K28Cubic.c1 : ZMod 1096201) ≠ 0 := by decide
theorem hpExp1096201 : ¬ 1096201 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1096201 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1096219 : Nat.Prime 1096219 := by norm_num
theorem hc11096219 : (K28Cubic.c1 : ZMod 1096219) ≠ 0 := by decide
theorem hpExp1096219 : ¬ 1096219 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1096219 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1096267 : Nat.Prime 1096267 := by norm_num
theorem hc11096267 : (K28Cubic.c1 : ZMod 1096267) ≠ 0 := by decide
theorem hpExp1096267 : ¬ 1096267 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1096267 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1096289 : Nat.Prime 1096289 := by norm_num
theorem hc11096289 : (K28Cubic.c1 : ZMod 1096289) ≠ 0 := by decide
theorem hpExp1096289 : ¬ 1096289 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1096289 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1096307 : Nat.Prime 1096307 := by norm_num
theorem hc11096307 : (K28Cubic.c1 : ZMod 1096307) ≠ 0 := by decide
theorem hpExp1096307 : ¬ 1096307 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1096307 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1096327 : Nat.Prime 1096327 := by norm_num
theorem hc11096327 : (K28Cubic.c1 : ZMod 1096327) ≠ 0 := by decide
theorem hpExp1096327 : ¬ 1096327 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1096327 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1096351 : Nat.Prime 1096351 := by norm_num
theorem hc11096351 : (K28Cubic.c1 : ZMod 1096351) ≠ 0 := by decide
theorem hpExp1096351 : ¬ 1096351 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1096351 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1096373 : Nat.Prime 1096373 := by norm_num
theorem hc11096373 : (K28Cubic.c1 : ZMod 1096373) ≠ 0 := by decide
theorem hpExp1096373 : ¬ 1096373 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1096373 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1096393 : Nat.Prime 1096393 := by norm_num
theorem hc11096393 : (K28Cubic.c1 : ZMod 1096393) ≠ 0 := by decide
theorem hpExp1096393 : ¬ 1096393 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1096393 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1096399 : Nat.Prime 1096399 := by norm_num
theorem hc11096399 : (K28Cubic.c1 : ZMod 1096399) ≠ 0 := by decide
theorem hpExp1096399 : ¬ 1096399 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1096399 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1096423 : Nat.Prime 1096423 := by norm_num
theorem hc11096423 : (K28Cubic.c1 : ZMod 1096423) ≠ 0 := by decide
theorem hpExp1096423 : ¬ 1096423 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1096423 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1096477 : Nat.Prime 1096477 := by norm_num
theorem hc11096477 : (K28Cubic.c1 : ZMod 1096477) ≠ 0 := by decide
theorem hpExp1096477 : ¬ 1096477 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1096477 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1096489 : Nat.Prime 1096489 := by norm_num
theorem hc11096489 : (K28Cubic.c1 : ZMod 1096489) ≠ 0 := by decide
theorem hpExp1096489 : ¬ 1096489 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1096489 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1096499 : Nat.Prime 1096499 := by norm_num
theorem hc11096499 : (K28Cubic.c1 : ZMod 1096499) ≠ 0 := by decide
theorem hpExp1096499 : ¬ 1096499 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1096499 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1096507 : Nat.Prime 1096507 := by norm_num
theorem hc11096507 : (K28Cubic.c1 : ZMod 1096507) ≠ 0 := by decide
theorem hpExp1096507 : ¬ 1096507 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1096507 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1096549 : Nat.Prime 1096549 := by norm_num
theorem hc11096549 : (K28Cubic.c1 : ZMod 1096549) ≠ 0 := by decide
theorem hpExp1096549 : ¬ 1096549 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1096549 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1096553 : Nat.Prime 1096553 := by norm_num
theorem hc11096553 : (K28Cubic.c1 : ZMod 1096553) ≠ 0 := by decide
theorem hpExp1096553 : ¬ 1096553 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1096553 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1096559 : Nat.Prime 1096559 := by norm_num
theorem hc11096559 : (K28Cubic.c1 : ZMod 1096559) ≠ 0 := by decide
theorem hpExp1096559 : ¬ 1096559 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1096559 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1096561 : Nat.Prime 1096561 := by norm_num
theorem hc11096561 : (K28Cubic.c1 : ZMod 1096561) ≠ 0 := by decide
theorem hpExp1096561 : ¬ 1096561 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1096561 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1096583 : Nat.Prime 1096583 := by norm_num
theorem hc11096583 : (K28Cubic.c1 : ZMod 1096583) ≠ 0 := by decide
theorem hpExp1096583 : ¬ 1096583 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1096583 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1096621 : Nat.Prime 1096621 := by norm_num
theorem hc11096621 : (K28Cubic.c1 : ZMod 1096621) ≠ 0 := by decide
theorem hpExp1096621 : ¬ 1096621 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1096621 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1096631 : Nat.Prime 1096631 := by norm_num
theorem hc11096631 : (K28Cubic.c1 : ZMod 1096631) ≠ 0 := by decide
theorem hpExp1096631 : ¬ 1096631 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1096631 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1096727 : Nat.Prime 1096727 := by norm_num
theorem hc11096727 : (K28Cubic.c1 : ZMod 1096727) ≠ 0 := by decide
theorem hpExp1096727 : ¬ 1096727 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1096727 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1096829 : Nat.Prime 1096829 := by norm_num
theorem hc11096829 : (K28Cubic.c1 : ZMod 1096829) ≠ 0 := by decide
theorem hpExp1096829 : ¬ 1096829 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1096829 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1096831 : Nat.Prime 1096831 := by norm_num
theorem hc11096831 : (K28Cubic.c1 : ZMod 1096831) ≠ 0 := by decide
theorem hpExp1096831 : ¬ 1096831 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1096831 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1096853 : Nat.Prime 1096853 := by norm_num
theorem hc11096853 : (K28Cubic.c1 : ZMod 1096853) ≠ 0 := by decide
theorem hpExp1096853 : ¬ 1096853 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1096853 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1096859 : Nat.Prime 1096859 := by norm_num
theorem hc11096859 : (K28Cubic.c1 : ZMod 1096859) ≠ 0 := by decide
theorem hpExp1096859 : ¬ 1096859 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1096859 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1096861 : Nat.Prime 1096861 := by norm_num
theorem hc11096861 : (K28Cubic.c1 : ZMod 1096861) ≠ 0 := by decide
theorem hpExp1096861 : ¬ 1096861 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1096861 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1096883 : Nat.Prime 1096883 := by norm_num
theorem hc11096883 : (K28Cubic.c1 : ZMod 1096883) ≠ 0 := by decide
theorem hpExp1096883 : ¬ 1096883 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1096883 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1096951 : Nat.Prime 1096951 := by norm_num
theorem hc11096951 : (K28Cubic.c1 : ZMod 1096951) ≠ 0 := by decide
theorem hpExp1096951 : ¬ 1096951 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1096951 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1096967 : Nat.Prime 1096967 := by norm_num
theorem hc11096967 : (K28Cubic.c1 : ZMod 1096967) ≠ 0 := by decide
theorem hpExp1096967 : ¬ 1096967 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1096967 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1096969 : Nat.Prime 1096969 := by norm_num
theorem hc11096969 : (K28Cubic.c1 : ZMod 1096969) ≠ 0 := by decide
theorem hpExp1096969 : ¬ 1096969 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1096969 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1096981 : Nat.Prime 1096981 := by norm_num
theorem hc11096981 : (K28Cubic.c1 : ZMod 1096981) ≠ 0 := by decide
theorem hpExp1096981 : ¬ 1096981 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1096981 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1096999 : Nat.Prime 1096999 := by norm_num
theorem hc11096999 : (K28Cubic.c1 : ZMod 1096999) ≠ 0 := by decide
theorem hpExp1096999 : ¬ 1096999 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1096999 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1097029 : Nat.Prime 1097029 := by norm_num
theorem hc11097029 : (K28Cubic.c1 : ZMod 1097029) ≠ 0 := by decide
theorem hpExp1097029 : ¬ 1097029 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1097029 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1097051 : Nat.Prime 1097051 := by norm_num
theorem hc11097051 : (K28Cubic.c1 : ZMod 1097051) ≠ 0 := by decide
theorem hpExp1097051 : ¬ 1097051 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1097051 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1097081 : Nat.Prime 1097081 := by norm_num
theorem hc11097081 : (K28Cubic.c1 : ZMod 1097081) ≠ 0 := by decide
theorem hpExp1097081 : ¬ 1097081 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1097081 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1097101 : Nat.Prime 1097101 := by norm_num
theorem hc11097101 : (K28Cubic.c1 : ZMod 1097101) ≠ 0 := by decide
theorem hpExp1097101 : ¬ 1097101 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1097101 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1097111 : Nat.Prime 1097111 := by norm_num
theorem hc11097111 : (K28Cubic.c1 : ZMod 1097111) ≠ 0 := by decide
theorem hpExp1097111 : ¬ 1097111 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1097111 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1097113 : Nat.Prime 1097113 := by norm_num
theorem hc11097113 : (K28Cubic.c1 : ZMod 1097113) ≠ 0 := by decide
theorem hpExp1097113 : ¬ 1097113 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1097113 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1097143 : Nat.Prime 1097143 := by norm_num
theorem hc11097143 : (K28Cubic.c1 : ZMod 1097143) ≠ 0 := by decide
theorem hpExp1097143 : ¬ 1097143 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1097143 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1097179 : Nat.Prime 1097179 := by norm_num
theorem hc11097179 : (K28Cubic.c1 : ZMod 1097179) ≠ 0 := by decide
theorem hpExp1097179 : ¬ 1097179 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1097179 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1097189 : Nat.Prime 1097189 := by norm_num
theorem hc11097189 : (K28Cubic.c1 : ZMod 1097189) ≠ 0 := by decide
theorem hpExp1097189 : ¬ 1097189 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1097189 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1097203 : Nat.Prime 1097203 := by norm_num
theorem hc11097203 : (K28Cubic.c1 : ZMod 1097203) ≠ 0 := by decide
theorem hpExp1097203 : ¬ 1097203 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1097203 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1097209 : Nat.Prime 1097209 := by norm_num
theorem hc11097209 : (K28Cubic.c1 : ZMod 1097209) ≠ 0 := by decide
theorem hpExp1097209 : ¬ 1097209 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1097209 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1097237 : Nat.Prime 1097237 := by norm_num
theorem hc11097237 : (K28Cubic.c1 : ZMod 1097237) ≠ 0 := by decide
theorem hpExp1097237 : ¬ 1097237 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1097237 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1097267 : Nat.Prime 1097267 := by norm_num
theorem hc11097267 : (K28Cubic.c1 : ZMod 1097267) ≠ 0 := by decide
theorem hpExp1097267 : ¬ 1097267 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1097267 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1097293 : Nat.Prime 1097293 := by norm_num
theorem hc11097293 : (K28Cubic.c1 : ZMod 1097293) ≠ 0 := by decide
theorem hpExp1097293 : ¬ 1097293 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1097293 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1097297 : Nat.Prime 1097297 := by norm_num
theorem hc11097297 : (K28Cubic.c1 : ZMod 1097297) ≠ 0 := by decide
theorem hpExp1097297 : ¬ 1097297 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1097297 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1097321 : Nat.Prime 1097321 := by norm_num
theorem hc11097321 : (K28Cubic.c1 : ZMod 1097321) ≠ 0 := by decide
theorem hpExp1097321 : ¬ 1097321 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1097321 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1097323 : Nat.Prime 1097323 := by norm_num
theorem hc11097323 : (K28Cubic.c1 : ZMod 1097323) ≠ 0 := by decide
theorem hpExp1097323 : ¬ 1097323 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1097323 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1097351 : Nat.Prime 1097351 := by norm_num
theorem hc11097351 : (K28Cubic.c1 : ZMod 1097351) ≠ 0 := by decide
theorem hpExp1097351 : ¬ 1097351 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1097351 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1097377 : Nat.Prime 1097377 := by norm_num
theorem hc11097377 : (K28Cubic.c1 : ZMod 1097377) ≠ 0 := by decide
theorem hpExp1097377 : ¬ 1097377 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1097377 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1097381 : Nat.Prime 1097381 := by norm_num
theorem hc11097381 : (K28Cubic.c1 : ZMod 1097381) ≠ 0 := by decide
theorem hpExp1097381 : ¬ 1097381 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1097381 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1097413 : Nat.Prime 1097413 := by norm_num
theorem hc11097413 : (K28Cubic.c1 : ZMod 1097413) ≠ 0 := by decide
theorem hpExp1097413 : ¬ 1097413 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1097413 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1097419 : Nat.Prime 1097419 := by norm_num
theorem hc11097419 : (K28Cubic.c1 : ZMod 1097419) ≠ 0 := by decide
theorem hpExp1097419 : ¬ 1097419 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1097419 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1097423 : Nat.Prime 1097423 := by norm_num
theorem hc11097423 : (K28Cubic.c1 : ZMod 1097423) ≠ 0 := by decide
theorem hpExp1097423 : ¬ 1097423 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1097423 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1097443 : Nat.Prime 1097443 := by norm_num
theorem hc11097443 : (K28Cubic.c1 : ZMod 1097443) ≠ 0 := by decide
theorem hpExp1097443 : ¬ 1097443 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1097443 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1097461 : Nat.Prime 1097461 := by norm_num
theorem hc11097461 : (K28Cubic.c1 : ZMod 1097461) ≠ 0 := by decide
theorem hpExp1097461 : ¬ 1097461 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1097461 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block85248

/-- Raw-root certificates 85248 through 85503; original columns are stored explicitly. -/
def cert85248 : Fin 256 → RootCert := ![
  { original := ⟨85265, by norm_num⟩, p := 1094059, hp := Block85248.hp1094059, r := 529015, t := 49345, hrt := by decide, hc1 := Block85248.hc11094059, hpExp := Block85248.hpExp1094059, ht := by decide },
  { original := ⟨85266, by norm_num⟩, p := 1094081, hp := Block85248.hp1094081, r := 729850, t := 1079407, hrt := by decide, hc1 := Block85248.hc11094081, hpExp := Block85248.hpExp1094081, ht := by decide },
  { original := ⟨85267, by norm_num⟩, p := 1094089, hp := Block85248.hp1094089, r := 409947, t := 425597, hrt := by decide, hc1 := Block85248.hc11094089, hpExp := Block85248.hpExp1094089, ht := by decide },
  { original := ⟨85268, by norm_num⟩, p := 1094089, hp := Block85248.hp1094089, r := 828444, t := 79544, hrt := by decide, hc1 := Block85248.hc11094089, hpExp := Block85248.hpExp1094089, ht := by decide },
  { original := ⟨85269, by norm_num⟩, p := 1094089, hp := Block85248.hp1094089, r := 1015967, t := 588948, hrt := by decide, hc1 := Block85248.hc11094089, hpExp := Block85248.hpExp1094089, ht := by decide },
  { original := ⟨85270, by norm_num⟩, p := 1094101, hp := Block85248.hp1094101, r := 29405, t := 487458, hrt := by decide, hc1 := Block85248.hc11094101, hpExp := Block85248.hpExp1094101, ht := by decide },
  { original := ⟨85271, by norm_num⟩, p := 1094101, hp := Block85248.hp1094101, r := 166275, t := 622837, hrt := by decide, hc1 := Block85248.hc11094101, hpExp := Block85248.hpExp1094101, ht := by decide },
  { original := ⟨85272, by norm_num⟩, p := 1094101, hp := Block85248.hp1094101, r := 873869, t := 1077907, hrt := by decide, hc1 := Block85248.hc11094101, hpExp := Block85248.hpExp1094101, ht := by decide },
  { original := ⟨85273, by norm_num⟩, p := 1094123, hp := Block85248.hp1094123, r := 41576, t := 1011151, hrt := by decide, hc1 := Block85248.hc11094123, hpExp := Block85248.hpExp1094123, ht := by decide },
  { original := ⟨85274, by norm_num⟩, p := 1094131, hp := Block85248.hp1094131, r := 832703, t := 323699, hrt := by decide, hc1 := Block85248.hc11094131, hpExp := Block85248.hpExp1094131, ht := by decide },
  { original := ⟨85275, by norm_num⟩, p := 1094143, hp := Block85248.hp1094143, r := 616175, t := 388612, hrt := by decide, hc1 := Block85248.hc11094143, hpExp := Block85248.hpExp1094143, ht := by decide },
  { original := ⟨85276, by norm_num⟩, p := 1094147, hp := Block85248.hp1094147, r := 226551, t := 476895, hrt := by decide, hc1 := Block85248.hc11094147, hpExp := Block85248.hpExp1094147, ht := by decide },
  { original := ⟨85277, by norm_num⟩, p := 1094183, hp := Block85248.hp1094183, r := 54930, t := 919286, hrt := by decide, hc1 := Block85248.hc11094183, hpExp := Block85248.hpExp1094183, ht := by decide },
  { original := ⟨85278, by norm_num⟩, p := 1094209, hp := Block85248.hp1094209, r := 446770, t := 492440, hrt := by decide, hc1 := Block85248.hc11094209, hpExp := Block85248.hpExp1094209, ht := by decide },
  { original := ⟨85279, by norm_num⟩, p := 1094263, hp := Block85248.hp1094263, r := 838219, t := 439231, hrt := by decide, hc1 := Block85248.hc11094263, hpExp := Block85248.hpExp1094263, ht := by decide },
  { original := ⟨85280, by norm_num⟩, p := 1094293, hp := Block85248.hp1094293, r := 114046, t := 877665, hrt := by decide, hc1 := Block85248.hc11094293, hpExp := Block85248.hpExp1094293, ht := by decide },
  { original := ⟨85281, by norm_num⟩, p := 1094293, hp := Block85248.hp1094293, r := 949905, t := 989026, hrt := by decide, hc1 := Block85248.hc11094293, hpExp := Block85248.hpExp1094293, ht := by decide },
  { original := ⟨85282, by norm_num⟩, p := 1094293, hp := Block85248.hp1094293, r := 1068739, t := 321895, hrt := by decide, hc1 := Block85248.hc11094293, hpExp := Block85248.hpExp1094293, ht := by decide },
  { original := ⟨85283, by norm_num⟩, p := 1094321, hp := Block85248.hp1094321, r := 294465, t := 312634, hrt := by decide, hc1 := Block85248.hc11094321, hpExp := Block85248.hpExp1094321, ht := by decide },
  { original := ⟨85284, by norm_num⟩, p := 1094339, hp := Block85248.hp1094339, r := 56543, t := 627881, hrt := by decide, hc1 := Block85248.hc11094339, hpExp := Block85248.hpExp1094339, ht := by decide },
  { original := ⟨85285, by norm_num⟩, p := 1094371, hp := Block85248.hp1094371, r := 255783, t := 307169, hrt := by decide, hc1 := Block85248.hc11094371, hpExp := Block85248.hpExp1094371, ht := by decide },
  { original := ⟨85286, by norm_num⟩, p := 1094371, hp := Block85248.hp1094371, r := 375741, t := 974156, hrt := by decide, hc1 := Block85248.hc11094371, hpExp := Block85248.hpExp1094371, ht := by decide },
  { original := ⟨85287, by norm_num⟩, p := 1094371, hp := Block85248.hp1094371, r := 612398, t := 907417, hrt := by decide, hc1 := Block85248.hc11094371, hpExp := Block85248.hpExp1094371, ht := by decide },
  { original := ⟨85288, by norm_num⟩, p := 1094377, hp := Block85248.hp1094377, r := 177662, t := 762135, hrt := by decide, hc1 := Block85248.hc11094377, hpExp := Block85248.hpExp1094377, ht := by decide },
  { original := ⟨85289, by norm_num⟩, p := 1094407, hp := Block85248.hp1094407, r := 554229, t := 1048245, hrt := by decide, hc1 := Block85248.hc11094407, hpExp := Block85248.hpExp1094407, ht := by decide },
  { original := ⟨85290, by norm_num⟩, p := 1094407, hp := Block85248.hp1094407, r := 664860, t := 635159, hrt := by decide, hc1 := Block85248.hc11094407, hpExp := Block85248.hpExp1094407, ht := by decide },
  { original := ⟨85291, by norm_num⟩, p := 1094407, hp := Block85248.hp1094407, r := 1036518, t := 505410, hrt := by decide, hc1 := Block85248.hc11094407, hpExp := Block85248.hpExp1094407, ht := by decide },
  { original := ⟨85292, by norm_num⟩, p := 1094411, hp := Block85248.hp1094411, r := 573939, t := 727948, hrt := by decide, hc1 := Block85248.hc11094411, hpExp := Block85248.hpExp1094411, ht := by decide },
  { original := ⟨85293, by norm_num⟩, p := 1094417, hp := Block85248.hp1094417, r := 1077768, t := 131881, hrt := by decide, hc1 := Block85248.hc11094417, hpExp := Block85248.hpExp1094417, ht := by decide },
  { original := ⟨85294, by norm_num⟩, p := 1094453, hp := Block85248.hp1094453, r := 423076, t := 658650, hrt := by decide, hc1 := Block85248.hc11094453, hpExp := Block85248.hpExp1094453, ht := by decide },
  { original := ⟨85295, by norm_num⟩, p := 1094453, hp := Block85248.hp1094453, r := 684310, t := 323022, hrt := by decide, hc1 := Block85248.hc11094453, hpExp := Block85248.hpExp1094453, ht := by decide },
  { original := ⟨85296, by norm_num⟩, p := 1094453, hp := Block85248.hp1094453, r := 898370, t := 112781, hrt := by decide, hc1 := Block85248.hc11094453, hpExp := Block85248.hpExp1094453, ht := by decide },
  { original := ⟨85297, by norm_num⟩, p := 1094461, hp := Block85248.hp1094461, r := 66918, t := 32010, hrt := by decide, hc1 := Block85248.hc11094461, hpExp := Block85248.hpExp1094461, ht := by decide },
  { original := ⟨85298, by norm_num⟩, p := 1094473, hp := Block85248.hp1094473, r := 200230, t := 1072754, hrt := by decide, hc1 := Block85248.hc11094473, hpExp := Block85248.hpExp1094473, ht := by decide },
  { original := ⟨85299, by norm_num⟩, p := 1094491, hp := Block85248.hp1094491, r := 407754, t := 371789, hrt := by decide, hc1 := Block85248.hc11094491, hpExp := Block85248.hpExp1094491, ht := by decide },
  { original := ⟨85300, by norm_num⟩, p := 1094531, hp := Block85248.hp1094531, r := 366914, t := 209776, hrt := by decide, hc1 := Block85248.hc11094531, hpExp := Block85248.hpExp1094531, ht := by decide },
  { original := ⟨85301, by norm_num⟩, p := 1094531, hp := Block85248.hp1094531, r := 443955, t := 908754, hrt := by decide, hc1 := Block85248.hc11094531, hpExp := Block85248.hpExp1094531, ht := by decide },
  { original := ⟨85302, by norm_num⟩, p := 1094531, hp := Block85248.hp1094531, r := 1064793, t := 1070532, hrt := by decide, hc1 := Block85248.hc11094531, hpExp := Block85248.hpExp1094531, ht := by decide },
  { original := ⟨85303, by norm_num⟩, p := 1094543, hp := Block85248.hp1094543, r := 957415, t := 529437, hrt := by decide, hc1 := Block85248.hc11094543, hpExp := Block85248.hpExp1094543, ht := by decide },
  { original := ⟨85304, by norm_num⟩, p := 1094549, hp := Block85248.hp1094549, r := 397792, t := 465708, hrt := by decide, hc1 := Block85248.hc11094549, hpExp := Block85248.hpExp1094549, ht := by decide },
  { original := ⟨85305, by norm_num⟩, p := 1094549, hp := Block85248.hp1094549, r := 633988, t := 553038, hrt := by decide, hc1 := Block85248.hc11094549, hpExp := Block85248.hpExp1094549, ht := by decide },
  { original := ⟨85306, by norm_num⟩, p := 1094549, hp := Block85248.hp1094549, r := 919075, t := 75803, hrt := by decide, hc1 := Block85248.hc11094549, hpExp := Block85248.hpExp1094549, ht := by decide },
  { original := ⟨85307, by norm_num⟩, p := 1094551, hp := Block85248.hp1094551, r := 328058, t := 516304, hrt := by decide, hc1 := Block85248.hc11094551, hpExp := Block85248.hpExp1094551, ht := by decide },
  { original := ⟨85308, by norm_num⟩, p := 1094557, hp := Block85248.hp1094557, r := 732131, t := 176832, hrt := by decide, hc1 := Block85248.hc11094557, hpExp := Block85248.hpExp1094557, ht := by decide },
  { original := ⟨85309, by norm_num⟩, p := 1094567, hp := Block85248.hp1094567, r := 112225, t := 440280, hrt := by decide, hc1 := Block85248.hc11094567, hpExp := Block85248.hpExp1094567, ht := by decide },
  { original := ⟨85310, by norm_num⟩, p := 1094573, hp := Block85248.hp1094573, r := 27333, t := 335630, hrt := by decide, hc1 := Block85248.hc11094573, hpExp := Block85248.hpExp1094573, ht := by decide },
  { original := ⟨85311, by norm_num⟩, p := 1094573, hp := Block85248.hp1094573, r := 676926, t := 42134, hrt := by decide, hc1 := Block85248.hc11094573, hpExp := Block85248.hpExp1094573, ht := by decide },
  { original := ⟨85312, by norm_num⟩, p := 1094573, hp := Block85248.hp1094573, r := 1031586, t := 716809, hrt := by decide, hc1 := Block85248.hc11094573, hpExp := Block85248.hpExp1094573, ht := by decide },
  { original := ⟨85313, by norm_num⟩, p := 1094603, hp := Block85248.hp1094603, r := 201766, t := 400720, hrt := by decide, hc1 := Block85248.hc11094603, hpExp := Block85248.hpExp1094603, ht := by decide },
  { original := ⟨85314, by norm_num⟩, p := 1094629, hp := Block85248.hp1094629, r := 378757, t := 1090635, hrt := by decide, hc1 := Block85248.hc11094629, hpExp := Block85248.hpExp1094629, ht := by decide },
  { original := ⟨85315, by norm_num⟩, p := 1094629, hp := Block85248.hp1094629, r := 598650, t := 634953, hrt := by decide, hc1 := Block85248.hc11094629, hpExp := Block85248.hpExp1094629, ht := by decide },
  { original := ⟨85316, by norm_num⟩, p := 1094629, hp := Block85248.hp1094629, r := 714860, t := 463670, hrt := by decide, hc1 := Block85248.hc11094629, hpExp := Block85248.hpExp1094629, ht := by decide },
  { original := ⟨85317, by norm_num⟩, p := 1094657, hp := Block85248.hp1094657, r := 1067960, t := 93637, hrt := by decide, hc1 := Block85248.hc11094657, hpExp := Block85248.hpExp1094657, ht := by decide },
  { original := ⟨85318, by norm_num⟩, p := 1094669, hp := Block85248.hp1094669, r := 520404, t := 1051814, hrt := by decide, hc1 := Block85248.hc11094669, hpExp := Block85248.hpExp1094669, ht := by decide },
  { original := ⟨85319, by norm_num⟩, p := 1094669, hp := Block85248.hp1094669, r := 972734, t := 719329, hrt := by decide, hc1 := Block85248.hc11094669, hpExp := Block85248.hpExp1094669, ht := by decide },
  { original := ⟨85320, by norm_num⟩, p := 1094669, hp := Block85248.hp1094669, r := 1069323, t := 418195, hrt := by decide, hc1 := Block85248.hc11094669, hpExp := Block85248.hpExp1094669, ht := by decide },
  { original := ⟨85321, by norm_num⟩, p := 1094689, hp := Block85248.hp1094689, r := 894234, t := 618179, hrt := by decide, hc1 := Block85248.hc11094689, hpExp := Block85248.hpExp1094689, ht := by decide },
  { original := ⟨85322, by norm_num⟩, p := 1094693, hp := Block85248.hp1094693, r := 677410, t := 72610, hrt := by decide, hc1 := Block85248.hc11094693, hpExp := Block85248.hpExp1094693, ht := by decide },
  { original := ⟨85323, by norm_num⟩, p := 1094701, hp := Block85248.hp1094701, r := 705140, t := 756173, hrt := by decide, hc1 := Block85248.hc11094701, hpExp := Block85248.hpExp1094701, ht := by decide },
  { original := ⟨85324, by norm_num⟩, p := 1094711, hp := Block85248.hp1094711, r := 267918, t := 916708, hrt := by decide, hc1 := Block85248.hc11094711, hpExp := Block85248.hpExp1094711, ht := by decide },
  { original := ⟨85325, by norm_num⟩, p := 1094747, hp := Block85248.hp1094747, r := 991619, t := 362058, hrt := by decide, hc1 := Block85248.hc11094747, hpExp := Block85248.hpExp1094747, ht := by decide },
  { original := ⟨85326, by norm_num⟩, p := 1094759, hp := Block85248.hp1094759, r := 273804, t := 681353, hrt := by decide, hc1 := Block85248.hc11094759, hpExp := Block85248.hpExp1094759, ht := by decide },
  { original := ⟨85327, by norm_num⟩, p := 1094773, hp := Block85248.hp1094773, r := 285315, t := 115300, hrt := by decide, hc1 := Block85248.hc11094773, hpExp := Block85248.hpExp1094773, ht := by decide },
  { original := ⟨85328, by norm_num⟩, p := 1094773, hp := Block85248.hp1094773, r := 413390, t := 193244, hrt := by decide, hc1 := Block85248.hc11094773, hpExp := Block85248.hpExp1094773, ht := by decide },
  { original := ⟨85329, by norm_num⟩, p := 1094773, hp := Block85248.hp1094773, r := 900450, t := 786229, hrt := by decide, hc1 := Block85248.hc11094773, hpExp := Block85248.hpExp1094773, ht := by decide },
  { original := ⟨85330, by norm_num⟩, p := 1094803, hp := Block85248.hp1094803, r := 104259, t := 1069054, hrt := by decide, hc1 := Block85248.hc11094803, hpExp := Block85248.hpExp1094803, ht := by decide },
  { original := ⟨85331, by norm_num⟩, p := 1094809, hp := Block85248.hp1094809, r := 53346, t := 78914, hrt := by decide, hc1 := Block85248.hc11094809, hpExp := Block85248.hpExp1094809, ht := by decide },
  { original := ⟨85332, by norm_num⟩, p := 1094833, hp := Block85248.hp1094833, r := 666335, t := 919101, hrt := by decide, hc1 := Block85248.hc11094833, hpExp := Block85248.hpExp1094833, ht := by decide },
  { original := ⟨85333, by norm_num⟩, p := 1094843, hp := Block85248.hp1094843, r := 156646, t := 341973, hrt := by decide, hc1 := Block85248.hc11094843, hpExp := Block85248.hpExp1094843, ht := by decide },
  { original := ⟨85334, by norm_num⟩, p := 1094843, hp := Block85248.hp1094843, r := 437789, t := 313447, hrt := by decide, hc1 := Block85248.hc11094843, hpExp := Block85248.hpExp1094843, ht := by decide },
  { original := ⟨85335, by norm_num⟩, p := 1094843, hp := Block85248.hp1094843, r := 831221, t := 439423, hrt := by decide, hc1 := Block85248.hc11094843, hpExp := Block85248.hpExp1094843, ht := by decide },
  { original := ⟨85336, by norm_num⟩, p := 1094881, hp := Block85248.hp1094881, r := 609686, t := 100999, hrt := by decide, hc1 := Block85248.hc11094881, hpExp := Block85248.hpExp1094881, ht := by decide },
  { original := ⟨85337, by norm_num⟩, p := 1094887, hp := Block85248.hp1094887, r := 272813, t := 1036588, hrt := by decide, hc1 := Block85248.hc11094887, hpExp := Block85248.hpExp1094887, ht := by decide },
  { original := ⟨85338, by norm_num⟩, p := 1094911, hp := Block85248.hp1094911, r := 894841, t := 249181, hrt := by decide, hc1 := Block85248.hc11094911, hpExp := Block85248.hpExp1094911, ht := by decide },
  { original := ⟨85339, by norm_num⟩, p := 1094939, hp := Block85248.hp1094939, r := 943368, t := 925140, hrt := by decide, hc1 := Block85248.hc11094939, hpExp := Block85248.hpExp1094939, ht := by decide },
  { original := ⟨85340, by norm_num⟩, p := 1094963, hp := Block85248.hp1094963, r := 725092, t := 733300, hrt := by decide, hc1 := Block85248.hc11094963, hpExp := Block85248.hpExp1094963, ht := by decide },
  { original := ⟨85341, by norm_num⟩, p := 1094983, hp := Block85248.hp1094983, r := 62930, t := 130396, hrt := by decide, hc1 := Block85248.hc11094983, hpExp := Block85248.hpExp1094983, ht := by decide },
  { original := ⟨85342, by norm_num⟩, p := 1094983, hp := Block85248.hp1094983, r := 623940, t := 130498, hrt := by decide, hc1 := Block85248.hc11094983, hpExp := Block85248.hpExp1094983, ht := by decide },
  { original := ⟨85343, by norm_num⟩, p := 1094983, hp := Block85248.hp1094983, r := 730557, t := 834089, hrt := by decide, hc1 := Block85248.hc11094983, hpExp := Block85248.hpExp1094983, ht := by decide },
  { original := ⟨85344, by norm_num⟩, p := 1094999, hp := Block85248.hp1094999, r := 90085, t := 642349, hrt := by decide, hc1 := Block85248.hc11094999, hpExp := Block85248.hpExp1094999, ht := by decide },
  { original := ⟨85345, by norm_num⟩, p := 1094999, hp := Block85248.hp1094999, r := 328859, t := 527145, hrt := by decide, hc1 := Block85248.hc11094999, hpExp := Block85248.hpExp1094999, ht := by decide },
  { original := ⟨85346, by norm_num⟩, p := 1094999, hp := Block85248.hp1094999, r := 339322, t := 1020504, hrt := by decide, hc1 := Block85248.hc11094999, hpExp := Block85248.hpExp1094999, ht := by decide },
  { original := ⟨85347, by norm_num⟩, p := 1095023, hp := Block85248.hp1095023, r := 878241, t := 348512, hrt := by decide, hc1 := Block85248.hc11095023, hpExp := Block85248.hpExp1095023, ht := by decide },
  { original := ⟨85348, by norm_num⟩, p := 1095043, hp := Block85248.hp1095043, r := 95943, t := 490904, hrt := by decide, hc1 := Block85248.hc11095043, hpExp := Block85248.hpExp1095043, ht := by decide },
  { original := ⟨85349, by norm_num⟩, p := 1095043, hp := Block85248.hp1095043, r := 317370, t := 674390, hrt := by decide, hc1 := Block85248.hc11095043, hpExp := Block85248.hpExp1095043, ht := by decide },
  { original := ⟨85350, by norm_num⟩, p := 1095043, hp := Block85248.hp1095043, r := 985727, t := 1024792, hrt := by decide, hc1 := Block85248.hc11095043, hpExp := Block85248.hpExp1095043, ht := by decide },
  { original := ⟨85351, by norm_num⟩, p := 1095049, hp := Block85248.hp1095049, r := 119737, t := 590079, hrt := by decide, hc1 := Block85248.hc11095049, hpExp := Block85248.hpExp1095049, ht := by decide },
  { original := ⟨85352, by norm_num⟩, p := 1095049, hp := Block85248.hp1095049, r := 785893, t := 234971, hrt := by decide, hc1 := Block85248.hc11095049, hpExp := Block85248.hpExp1095049, ht := by decide },
  { original := ⟨85353, by norm_num⟩, p := 1095049, hp := Block85248.hp1095049, r := 845949, t := 269999, hrt := by decide, hc1 := Block85248.hc11095049, hpExp := Block85248.hpExp1095049, ht := by decide },
  { original := ⟨85354, by norm_num⟩, p := 1095067, hp := Block85248.hp1095067, r := 453768, t := 118433, hrt := by decide, hc1 := Block85248.hc11095067, hpExp := Block85248.hpExp1095067, ht := by decide },
  { original := ⟨85355, by norm_num⟩, p := 1095067, hp := Block85248.hp1095067, r := 714665, t := 650420, hrt := by decide, hc1 := Block85248.hc11095067, hpExp := Block85248.hpExp1095067, ht := by decide },
  { original := ⟨85356, by norm_num⟩, p := 1095067, hp := Block85248.hp1095067, r := 751101, t := 326214, hrt := by decide, hc1 := Block85248.hc11095067, hpExp := Block85248.hpExp1095067, ht := by decide },
  { original := ⟨85357, by norm_num⟩, p := 1095119, hp := Block85248.hp1095119, r := 1017418, t := 105328, hrt := by decide, hc1 := Block85248.hc11095119, hpExp := Block85248.hpExp1095119, ht := by decide },
  { original := ⟨85358, by norm_num⟩, p := 1095169, hp := Block85248.hp1095169, r := 34664, t := 1049223, hrt := by decide, hc1 := Block85248.hc11095169, hpExp := Block85248.hpExp1095169, ht := by decide },
  { original := ⟨85359, by norm_num⟩, p := 1095169, hp := Block85248.hp1095169, r := 407493, t := 28425, hrt := by decide, hc1 := Block85248.hc11095169, hpExp := Block85248.hpExp1095169, ht := by decide },
  { original := ⟨85360, by norm_num⟩, p := 1095169, hp := Block85248.hp1095169, r := 746803, t := 17521, hrt := by decide, hc1 := Block85248.hc11095169, hpExp := Block85248.hpExp1095169, ht := by decide },
  { original := ⟨85361, by norm_num⟩, p := 1095173, hp := Block85248.hp1095173, r := 335093, t := 285595, hrt := by decide, hc1 := Block85248.hc11095173, hpExp := Block85248.hpExp1095173, ht := by decide },
  { original := ⟨85362, by norm_num⟩, p := 1095221, hp := Block85248.hp1095221, r := 1066278, t := 618387, hrt := by decide, hc1 := Block85248.hc11095221, hpExp := Block85248.hpExp1095221, ht := by decide },
  { original := ⟨85363, by norm_num⟩, p := 1095251, hp := Block85248.hp1095251, r := 1032929, t := 998301, hrt := by decide, hc1 := Block85248.hc11095251, hpExp := Block85248.hpExp1095251, ht := by decide },
  { original := ⟨85364, by norm_num⟩, p := 1095313, hp := Block85248.hp1095313, r := 473106, t := 385132, hrt := by decide, hc1 := Block85248.hc11095313, hpExp := Block85248.hpExp1095313, ht := by decide },
  { original := ⟨85365, by norm_num⟩, p := 1095349, hp := Block85248.hp1095349, r := 1018708, t := 1089725, hrt := by decide, hc1 := Block85248.hc11095349, hpExp := Block85248.hpExp1095349, ht := by decide },
  { original := ⟨85366, by norm_num⟩, p := 1095401, hp := Block85248.hp1095401, r := 663670, t := 307024, hrt := by decide, hc1 := Block85248.hc11095401, hpExp := Block85248.hpExp1095401, ht := by decide },
  { original := ⟨85367, by norm_num⟩, p := 1095403, hp := Block85248.hp1095403, r := 184505, t := 354852, hrt := by decide, hc1 := Block85248.hc11095403, hpExp := Block85248.hpExp1095403, ht := by decide },
  { original := ⟨85368, by norm_num⟩, p := 1095433, hp := Block85248.hp1095433, r := 503583, t := 909791, hrt := by decide, hc1 := Block85248.hc11095433, hpExp := Block85248.hpExp1095433, ht := by decide },
  { original := ⟨85369, by norm_num⟩, p := 1095433, hp := Block85248.hp1095433, r := 807974, t := 720934, hrt := by decide, hc1 := Block85248.hc11095433, hpExp := Block85248.hpExp1095433, ht := by decide },
  { original := ⟨85370, by norm_num⟩, p := 1095433, hp := Block85248.hp1095433, r := 987442, t := 560141, hrt := by decide, hc1 := Block85248.hc11095433, hpExp := Block85248.hpExp1095433, ht := by decide },
  { original := ⟨85371, by norm_num⟩, p := 1095439, hp := Block85248.hp1095439, r := 810859, t := 349077, hrt := by decide, hc1 := Block85248.hc11095439, hpExp := Block85248.hpExp1095439, ht := by decide },
  { original := ⟨85372, by norm_num⟩, p := 1095461, hp := Block85248.hp1095461, r := 780414, t := 719970, hrt := by decide, hc1 := Block85248.hc11095461, hpExp := Block85248.hpExp1095461, ht := by decide },
  { original := ⟨85373, by norm_num⟩, p := 1095481, hp := Block85248.hp1095481, r := 47653, t := 160136, hrt := by decide, hc1 := Block85248.hc11095481, hpExp := Block85248.hpExp1095481, ht := by decide },
  { original := ⟨85374, by norm_num⟩, p := 1095491, hp := Block85248.hp1095491, r := 221172, t := 508314, hrt := by decide, hc1 := Block85248.hc11095491, hpExp := Block85248.hpExp1095491, ht := by decide },
  { original := ⟨85375, by norm_num⟩, p := 1095529, hp := Block85248.hp1095529, r := 502766, t := 1060011, hrt := by decide, hc1 := Block85248.hc11095529, hpExp := Block85248.hpExp1095529, ht := by decide },
  { original := ⟨85376, by norm_num⟩, p := 1095541, hp := Block85248.hp1095541, r := 123179, t := 653655, hrt := by decide, hc1 := Block85248.hc11095541, hpExp := Block85248.hpExp1095541, ht := by decide },
  { original := ⟨85377, by norm_num⟩, p := 1095541, hp := Block85248.hp1095541, r := 369557, t := 236460, hrt := by decide, hc1 := Block85248.hc11095541, hpExp := Block85248.hpExp1095541, ht := by decide },
  { original := ⟨85378, by norm_num⟩, p := 1095541, hp := Block85248.hp1095541, r := 760596, t := 205426, hrt := by decide, hc1 := Block85248.hc11095541, hpExp := Block85248.hpExp1095541, ht := by decide },
  { original := ⟨85379, by norm_num⟩, p := 1095551, hp := Block85248.hp1095551, r := 273491, t := 800955, hrt := by decide, hc1 := Block85248.hc11095551, hpExp := Block85248.hpExp1095551, ht := by decide },
  { original := ⟨85380, by norm_num⟩, p := 1095551, hp := Block85248.hp1095551, r := 390350, t := 813061, hrt := by decide, hc1 := Block85248.hc11095551, hpExp := Block85248.hpExp1095551, ht := by decide },
  { original := ⟨85381, by norm_num⟩, p := 1095551, hp := Block85248.hp1095551, r := 696797, t := 577086, hrt := by decide, hc1 := Block85248.hc11095551, hpExp := Block85248.hpExp1095551, ht := by decide },
  { original := ⟨85382, by norm_num⟩, p := 1095557, hp := Block85248.hp1095557, r := 84944, t := 882855, hrt := by decide, hc1 := Block85248.hc11095557, hpExp := Block85248.hpExp1095557, ht := by decide },
  { original := ⟨85383, by norm_num⟩, p := 1095613, hp := Block85248.hp1095613, r := 650053, t := 350652, hrt := by decide, hc1 := Block85248.hc11095613, hpExp := Block85248.hpExp1095613, ht := by decide },
  { original := ⟨85384, by norm_num⟩, p := 1095691, hp := Block85248.hp1095691, r := 129959, t := 993866, hrt := by decide, hc1 := Block85248.hc11095691, hpExp := Block85248.hpExp1095691, ht := by decide },
  { original := ⟨85385, by norm_num⟩, p := 1095691, hp := Block85248.hp1095691, r := 456319, t := 1037308, hrt := by decide, hc1 := Block85248.hc11095691, hpExp := Block85248.hpExp1095691, ht := by decide },
  { original := ⟨85386, by norm_num⟩, p := 1095691, hp := Block85248.hp1095691, r := 987821, t := 160208, hrt := by decide, hc1 := Block85248.hc11095691, hpExp := Block85248.hpExp1095691, ht := by decide },
  { original := ⟨85387, by norm_num⟩, p := 1095719, hp := Block85248.hp1095719, r := 37202, t := 495143, hrt := by decide, hc1 := Block85248.hc11095719, hpExp := Block85248.hpExp1095719, ht := by decide },
  { original := ⟨85388, by norm_num⟩, p := 1095719, hp := Block85248.hp1095719, r := 334205, t := 923434, hrt := by decide, hc1 := Block85248.hc11095719, hpExp := Block85248.hpExp1095719, ht := by decide },
  { original := ⟨85389, by norm_num⟩, p := 1095719, hp := Block85248.hp1095719, r := 775838, t := 772861, hrt := by decide, hc1 := Block85248.hc11095719, hpExp := Block85248.hpExp1095719, ht := by decide },
  { original := ⟨85390, by norm_num⟩, p := 1095733, hp := Block85248.hp1095733, r := 628536, t := 296843, hrt := by decide, hc1 := Block85248.hc11095733, hpExp := Block85248.hpExp1095733, ht := by decide },
  { original := ⟨85391, by norm_num⟩, p := 1095739, hp := Block85248.hp1095739, r := 184933, t := 798880, hrt := by decide, hc1 := Block85248.hc11095739, hpExp := Block85248.hpExp1095739, ht := by decide },
  { original := ⟨85392, by norm_num⟩, p := 1095779, hp := Block85248.hp1095779, r := 801892, t := 446296, hrt := by decide, hc1 := Block85248.hc11095779, hpExp := Block85248.hpExp1095779, ht := by decide },
  { original := ⟨85393, by norm_num⟩, p := 1095781, hp := Block85248.hp1095781, r := 96913, t := 476307, hrt := by decide, hc1 := Block85248.hc11095781, hpExp := Block85248.hpExp1095781, ht := by decide },
  { original := ⟨85394, by norm_num⟩, p := 1095791, hp := Block85248.hp1095791, r := 26797, t := 1005575, hrt := by decide, hc1 := Block85248.hc11095791, hpExp := Block85248.hpExp1095791, ht := by decide },
  { original := ⟨85395, by norm_num⟩, p := 1095791, hp := Block85248.hp1095791, r := 411313, t := 503372, hrt := by decide, hc1 := Block85248.hc11095791, hpExp := Block85248.hpExp1095791, ht := by decide },
  { original := ⟨85396, by norm_num⟩, p := 1095791, hp := Block85248.hp1095791, r := 927903, t := 682635, hrt := by decide, hc1 := Block85248.hc11095791, hpExp := Block85248.hpExp1095791, ht := by decide },
  { original := ⟨85397, by norm_num⟩, p := 1095793, hp := Block85248.hp1095793, r := 154479, t := 160384, hrt := by decide, hc1 := Block85248.hc11095793, hpExp := Block85248.hpExp1095793, ht := by decide },
  { original := ⟨85398, by norm_num⟩, p := 1095793, hp := Block85248.hp1095793, r := 598651, t := 688211, hrt := by decide, hc1 := Block85248.hc11095793, hpExp := Block85248.hpExp1095793, ht := by decide },
  { original := ⟨85399, by norm_num⟩, p := 1095793, hp := Block85248.hp1095793, r := 784838, t := 247198, hrt := by decide, hc1 := Block85248.hc11095793, hpExp := Block85248.hpExp1095793, ht := by decide },
  { original := ⟨85400, by norm_num⟩, p := 1095811, hp := Block85248.hp1095811, r := 659605, t := 407025, hrt := by decide, hc1 := Block85248.hc11095811, hpExp := Block85248.hpExp1095811, ht := by decide },
  { original := ⟨85401, by norm_num⟩, p := 1095839, hp := Block85248.hp1095839, r := 261518, t := 902704, hrt := by decide, hc1 := Block85248.hc11095839, hpExp := Block85248.hpExp1095839, ht := by decide },
  { original := ⟨85402, by norm_num⟩, p := 1095841, hp := Block85248.hp1095841, r := 339840, t := 898790, hrt := by decide, hc1 := Block85248.hc11095841, hpExp := Block85248.hpExp1095841, ht := by decide },
  { original := ⟨85403, by norm_num⟩, p := 1095851, hp := Block85248.hp1095851, r := 1058264, t := 752591, hrt := by decide, hc1 := Block85248.hc11095851, hpExp := Block85248.hpExp1095851, ht := by decide },
  { original := ⟨85404, by norm_num⟩, p := 1095859, hp := Block85248.hp1095859, r := 135583, t := 913041, hrt := by decide, hc1 := Block85248.hc11095859, hpExp := Block85248.hpExp1095859, ht := by decide },
  { original := ⟨85405, by norm_num⟩, p := 1095859, hp := Block85248.hp1095859, r := 963118, t := 365066, hrt := by decide, hc1 := Block85248.hc11095859, hpExp := Block85248.hpExp1095859, ht := by decide },
  { original := ⟨85406, by norm_num⟩, p := 1095859, hp := Block85248.hp1095859, r := 1052396, t := 913611, hrt := by decide, hc1 := Block85248.hc11095859, hpExp := Block85248.hpExp1095859, ht := by decide },
  { original := ⟨85407, by norm_num⟩, p := 1095907, hp := Block85248.hp1095907, r := 239643, t := 681907, hrt := by decide, hc1 := Block85248.hc11095907, hpExp := Block85248.hpExp1095907, ht := by decide },
  { original := ⟨85408, by norm_num⟩, p := 1095931, hp := Block85248.hp1095931, r := 571315, t := 38169, hrt := by decide, hc1 := Block85248.hc11095931, hpExp := Block85248.hpExp1095931, ht := by decide },
  { original := ⟨85409, by norm_num⟩, p := 1095947, hp := Block85248.hp1095947, r := 449589, t := 365632, hrt := by decide, hc1 := Block85248.hc11095947, hpExp := Block85248.hpExp1095947, ht := by decide },
  { original := ⟨85410, by norm_num⟩, p := 1095947, hp := Block85248.hp1095947, r := 502245, t := 193476, hrt := by decide, hc1 := Block85248.hc11095947, hpExp := Block85248.hpExp1095947, ht := by decide },
  { original := ⟨85411, by norm_num⟩, p := 1095947, hp := Block85248.hp1095947, r := 568087, t := 536839, hrt := by decide, hc1 := Block85248.hc11095947, hpExp := Block85248.hpExp1095947, ht := by decide },
  { original := ⟨85412, by norm_num⟩, p := 1095959, hp := Block85248.hp1095959, r := 798850, t := 33682, hrt := by decide, hc1 := Block85248.hc11095959, hpExp := Block85248.hpExp1095959, ht := by decide },
  { original := ⟨85413, by norm_num⟩, p := 1095961, hp := Block85248.hp1095961, r := 922723, t := 35940, hrt := by decide, hc1 := Block85248.hc11095961, hpExp := Block85248.hpExp1095961, ht := by decide },
  { original := ⟨85414, by norm_num⟩, p := 1095979, hp := Block85248.hp1095979, r := 1000622, t := 617221, hrt := by decide, hc1 := Block85248.hc11095979, hpExp := Block85248.hpExp1095979, ht := by decide },
  { original := ⟨85415, by norm_num⟩, p := 1096031, hp := Block85248.hp1096031, r := 1062234, t := 893947, hrt := by decide, hc1 := Block85248.hc11096031, hpExp := Block85248.hpExp1096031, ht := by decide },
  { original := ⟨85416, by norm_num⟩, p := 1096057, hp := Block85248.hp1096057, r := 102396, t := 173070, hrt := by decide, hc1 := Block85248.hc11096057, hpExp := Block85248.hpExp1096057, ht := by decide },
  { original := ⟨85417, by norm_num⟩, p := 1096057, hp := Block85248.hp1096057, r := 417504, t := 260460, hrt := by decide, hc1 := Block85248.hc11096057, hpExp := Block85248.hpExp1096057, ht := by decide },
  { original := ⟨85418, by norm_num⟩, p := 1096057, hp := Block85248.hp1096057, r := 723572, t := 662527, hrt := by decide, hc1 := Block85248.hc11096057, hpExp := Block85248.hpExp1096057, ht := by decide },
  { original := ⟨85419, by norm_num⟩, p := 1096061, hp := Block85248.hp1096061, r := 57321, t := 143628, hrt := by decide, hc1 := Block85248.hc11096061, hpExp := Block85248.hpExp1096061, ht := by decide },
  { original := ⟨85420, by norm_num⟩, p := 1096061, hp := Block85248.hp1096061, r := 167783, t := 408567, hrt := by decide, hc1 := Block85248.hc11096061, hpExp := Block85248.hpExp1096061, ht := by decide },
  { original := ⟨85421, by norm_num⟩, p := 1096061, hp := Block85248.hp1096061, r := 204005, t := 543866, hrt := by decide, hc1 := Block85248.hc11096061, hpExp := Block85248.hpExp1096061, ht := by decide },
  { original := ⟨85422, by norm_num⟩, p := 1096079, hp := Block85248.hp1096079, r := 976984, t := 128654, hrt := by decide, hc1 := Block85248.hc11096079, hpExp := Block85248.hpExp1096079, ht := by decide },
  { original := ⟨85423, by norm_num⟩, p := 1096097, hp := Block85248.hp1096097, r := 6413, t := 25466, hrt := by decide, hc1 := Block85248.hc11096097, hpExp := Block85248.hpExp1096097, ht := by decide },
  { original := ⟨85424, by norm_num⟩, p := 1096097, hp := Block85248.hp1096097, r := 110951, t := 48188, hrt := by decide, hc1 := Block85248.hc11096097, hpExp := Block85248.hpExp1096097, ht := by decide },
  { original := ⟨85425, by norm_num⟩, p := 1096097, hp := Block85248.hp1096097, r := 656615, t := 1022443, hrt := by decide, hc1 := Block85248.hc11096097, hpExp := Block85248.hpExp1096097, ht := by decide },
  { original := ⟨85426, by norm_num⟩, p := 1096099, hp := Block85248.hp1096099, r := 908553, t := 194367, hrt := by decide, hc1 := Block85248.hc11096099, hpExp := Block85248.hpExp1096099, ht := by decide },
  { original := ⟨85427, by norm_num⟩, p := 1096127, hp := Block85248.hp1096127, r := 12515, t := 889187, hrt := by decide, hc1 := Block85248.hc11096127, hpExp := Block85248.hpExp1096127, ht := by decide },
  { original := ⟨85428, by norm_num⟩, p := 1096133, hp := Block85248.hp1096133, r := 1009043, t := 1092501, hrt := by decide, hc1 := Block85248.hc11096133, hpExp := Block85248.hpExp1096133, ht := by decide },
  { original := ⟨85429, by norm_num⟩, p := 1096159, hp := Block85248.hp1096159, r := 537603, t := 946422, hrt := by decide, hc1 := Block85248.hc11096159, hpExp := Block85248.hpExp1096159, ht := by decide },
  { original := ⟨85430, by norm_num⟩, p := 1096163, hp := Block85248.hp1096163, r := 558617, t := 231802, hrt := by decide, hc1 := Block85248.hc11096163, hpExp := Block85248.hpExp1096163, ht := by decide },
  { original := ⟨85431, by norm_num⟩, p := 1096163, hp := Block85248.hp1096163, r := 646613, t := 847787, hrt := by decide, hc1 := Block85248.hc11096163, hpExp := Block85248.hpExp1096163, ht := by decide },
  { original := ⟨85432, by norm_num⟩, p := 1096163, hp := Block85248.hp1096163, r := 966909, t := 16574, hrt := by decide, hc1 := Block85248.hc11096163, hpExp := Block85248.hpExp1096163, ht := by decide },
  { original := ⟨85433, by norm_num⟩, p := 1096189, hp := Block85248.hp1096189, r := 1085962, t := 323475, hrt := by decide, hc1 := Block85248.hc11096189, hpExp := Block85248.hpExp1096189, ht := by decide },
  { original := ⟨85434, by norm_num⟩, p := 1096201, hp := Block85248.hp1096201, r := 519841, t := 322158, hrt := by decide, hc1 := Block85248.hc11096201, hpExp := Block85248.hpExp1096201, ht := by decide },
  { original := ⟨85435, by norm_num⟩, p := 1096219, hp := Block85248.hp1096219, r := 623990, t := 35508, hrt := by decide, hc1 := Block85248.hc11096219, hpExp := Block85248.hpExp1096219, ht := by decide },
  { original := ⟨85436, by norm_num⟩, p := 1096267, hp := Block85248.hp1096267, r := 126673, t := 446280, hrt := by decide, hc1 := Block85248.hc11096267, hpExp := Block85248.hpExp1096267, ht := by decide },
  { original := ⟨85437, by norm_num⟩, p := 1096267, hp := Block85248.hp1096267, r := 550645, t := 623360, hrt := by decide, hc1 := Block85248.hc11096267, hpExp := Block85248.hpExp1096267, ht := by decide },
  { original := ⟨85438, by norm_num⟩, p := 1096267, hp := Block85248.hp1096267, r := 1014748, t := 26627, hrt := by decide, hc1 := Block85248.hc11096267, hpExp := Block85248.hpExp1096267, ht := by decide },
  { original := ⟨85439, by norm_num⟩, p := 1096289, hp := Block85248.hp1096289, r := 196261, t := 942246, hrt := by decide, hc1 := Block85248.hc11096289, hpExp := Block85248.hpExp1096289, ht := by decide },
  { original := ⟨85440, by norm_num⟩, p := 1096307, hp := Block85248.hp1096307, r := 1077410, t := 373135, hrt := by decide, hc1 := Block85248.hc11096307, hpExp := Block85248.hpExp1096307, ht := by decide },
  { original := ⟨85441, by norm_num⟩, p := 1096327, hp := Block85248.hp1096327, r := 668094, t := 150456, hrt := by decide, hc1 := Block85248.hc11096327, hpExp := Block85248.hpExp1096327, ht := by decide },
  { original := ⟨85442, by norm_num⟩, p := 1096351, hp := Block85248.hp1096351, r := 229249, t := 1057075, hrt := by decide, hc1 := Block85248.hc11096351, hpExp := Block85248.hpExp1096351, ht := by decide },
  { original := ⟨85443, by norm_num⟩, p := 1096351, hp := Block85248.hp1096351, r := 399526, t := 484655, hrt := by decide, hc1 := Block85248.hc11096351, hpExp := Block85248.hpExp1096351, ht := by decide },
  { original := ⟨85444, by norm_num⟩, p := 1096351, hp := Block85248.hp1096351, r := 454012, t := 650972, hrt := by decide, hc1 := Block85248.hc11096351, hpExp := Block85248.hpExp1096351, ht := by decide },
  { original := ⟨85445, by norm_num⟩, p := 1096373, hp := Block85248.hp1096373, r := 76497, t := 786214, hrt := by decide, hc1 := Block85248.hc11096373, hpExp := Block85248.hpExp1096373, ht := by decide },
  { original := ⟨85446, by norm_num⟩, p := 1096373, hp := Block85248.hp1096373, r := 271300, t := 767630, hrt := by decide, hc1 := Block85248.hc11096373, hpExp := Block85248.hpExp1096373, ht := by decide },
  { original := ⟨85447, by norm_num⟩, p := 1096373, hp := Block85248.hp1096373, r := 683816, t := 638902, hrt := by decide, hc1 := Block85248.hc11096373, hpExp := Block85248.hpExp1096373, ht := by decide },
  { original := ⟨85448, by norm_num⟩, p := 1096393, hp := Block85248.hp1096393, r := 813948, t := 175217, hrt := by decide, hc1 := Block85248.hc11096393, hpExp := Block85248.hpExp1096393, ht := by decide },
  { original := ⟨85449, by norm_num⟩, p := 1096399, hp := Block85248.hp1096399, r := 843245, t := 723401, hrt := by decide, hc1 := Block85248.hc11096399, hpExp := Block85248.hpExp1096399, ht := by decide },
  { original := ⟨85450, by norm_num⟩, p := 1096423, hp := Block85248.hp1096423, r := 353089, t := 469138, hrt := by decide, hc1 := Block85248.hc11096423, hpExp := Block85248.hpExp1096423, ht := by decide },
  { original := ⟨85451, by norm_num⟩, p := 1096423, hp := Block85248.hp1096423, r := 560016, t := 670321, hrt := by decide, hc1 := Block85248.hc11096423, hpExp := Block85248.hpExp1096423, ht := by decide },
  { original := ⟨85452, by norm_num⟩, p := 1096423, hp := Block85248.hp1096423, r := 668696, t := 1053387, hrt := by decide, hc1 := Block85248.hc11096423, hpExp := Block85248.hpExp1096423, ht := by decide },
  { original := ⟨85453, by norm_num⟩, p := 1096477, hp := Block85248.hp1096477, r := 17951, t := 629649, hrt := by decide, hc1 := Block85248.hc11096477, hpExp := Block85248.hpExp1096477, ht := by decide },
  { original := ⟨85454, by norm_num⟩, p := 1096477, hp := Block85248.hp1096477, r := 75725, t := 666628, hrt := by decide, hc1 := Block85248.hc11096477, hpExp := Block85248.hpExp1096477, ht := by decide },
  { original := ⟨85455, by norm_num⟩, p := 1096477, hp := Block85248.hp1096477, r := 91067, t := 896677, hrt := by decide, hc1 := Block85248.hc11096477, hpExp := Block85248.hpExp1096477, ht := by decide },
  { original := ⟨85456, by norm_num⟩, p := 1096489, hp := Block85248.hp1096489, r := 1046383, t := 974144, hrt := by decide, hc1 := Block85248.hc11096489, hpExp := Block85248.hpExp1096489, ht := by decide },
  { original := ⟨85457, by norm_num⟩, p := 1096499, hp := Block85248.hp1096499, r := 1038919, t := 783109, hrt := by decide, hc1 := Block85248.hc11096499, hpExp := Block85248.hpExp1096499, ht := by decide },
  { original := ⟨85458, by norm_num⟩, p := 1096507, hp := Block85248.hp1096507, r := 647803, t := 857619, hrt := by decide, hc1 := Block85248.hc11096507, hpExp := Block85248.hpExp1096507, ht := by decide },
  { original := ⟨85459, by norm_num⟩, p := 1096507, hp := Block85248.hp1096507, r := 942025, t := 378601, hrt := by decide, hc1 := Block85248.hc11096507, hpExp := Block85248.hpExp1096507, ht := by decide },
  { original := ⟨85460, by norm_num⟩, p := 1096507, hp := Block85248.hp1096507, r := 1018465, t := 956794, hrt := by decide, hc1 := Block85248.hc11096507, hpExp := Block85248.hpExp1096507, ht := by decide },
  { original := ⟨85461, by norm_num⟩, p := 1096549, hp := Block85248.hp1096549, r := 995850, t := 1077033, hrt := by decide, hc1 := Block85248.hc11096549, hpExp := Block85248.hpExp1096549, ht := by decide },
  { original := ⟨85462, by norm_num⟩, p := 1096553, hp := Block85248.hp1096553, r := 228670, t := 857989, hrt := by decide, hc1 := Block85248.hc11096553, hpExp := Block85248.hpExp1096553, ht := by decide },
  { original := ⟨85463, by norm_num⟩, p := 1096559, hp := Block85248.hp1096559, r := 45669, t := 644023, hrt := by decide, hc1 := Block85248.hc11096559, hpExp := Block85248.hpExp1096559, ht := by decide },
  { original := ⟨85464, by norm_num⟩, p := 1096561, hp := Block85248.hp1096561, r := 782127, t := 148924, hrt := by decide, hc1 := Block85248.hc11096561, hpExp := Block85248.hpExp1096561, ht := by decide },
  { original := ⟨85465, by norm_num⟩, p := 1096583, hp := Block85248.hp1096583, r := 250008, t := 430072, hrt := by decide, hc1 := Block85248.hc11096583, hpExp := Block85248.hpExp1096583, ht := by decide },
  { original := ⟨85466, by norm_num⟩, p := 1096621, hp := Block85248.hp1096621, r := 110676, t := 644563, hrt := by decide, hc1 := Block85248.hc11096621, hpExp := Block85248.hpExp1096621, ht := by decide },
  { original := ⟨85467, by norm_num⟩, p := 1096631, hp := Block85248.hp1096631, r := 387729, t := 175166, hrt := by decide, hc1 := Block85248.hc11096631, hpExp := Block85248.hpExp1096631, ht := by decide },
  { original := ⟨85468, by norm_num⟩, p := 1096727, hp := Block85248.hp1096727, r := 164128, t := 545201, hrt := by decide, hc1 := Block85248.hc11096727, hpExp := Block85248.hpExp1096727, ht := by decide },
  { original := ⟨85469, by norm_num⟩, p := 1096829, hp := Block85248.hp1096829, r := 576874, t := 699273, hrt := by decide, hc1 := Block85248.hc11096829, hpExp := Block85248.hpExp1096829, ht := by decide },
  { original := ⟨85470, by norm_num⟩, p := 1096831, hp := Block85248.hp1096831, r := 33940, t := 379618, hrt := by decide, hc1 := Block85248.hc11096831, hpExp := Block85248.hpExp1096831, ht := by decide },
  { original := ⟨85471, by norm_num⟩, p := 1096831, hp := Block85248.hp1096831, r := 250490, t := 824842, hrt := by decide, hc1 := Block85248.hc11096831, hpExp := Block85248.hpExp1096831, ht := by decide },
  { original := ⟨85472, by norm_num⟩, p := 1096831, hp := Block85248.hp1096831, r := 530965, t := 989202, hrt := by decide, hc1 := Block85248.hc11096831, hpExp := Block85248.hpExp1096831, ht := by decide },
  { original := ⟨85473, by norm_num⟩, p := 1096853, hp := Block85248.hp1096853, r := 1073324, t := 351606, hrt := by decide, hc1 := Block85248.hc11096853, hpExp := Block85248.hpExp1096853, ht := by decide },
  { original := ⟨85474, by norm_num⟩, p := 1096859, hp := Block85248.hp1096859, r := 725314, t := 872972, hrt := by decide, hc1 := Block85248.hc11096859, hpExp := Block85248.hpExp1096859, ht := by decide },
  { original := ⟨85475, by norm_num⟩, p := 1096861, hp := Block85248.hp1096861, r := 93141, t := 347415, hrt := by decide, hc1 := Block85248.hc11096861, hpExp := Block85248.hpExp1096861, ht := by decide },
  { original := ⟨85476, by norm_num⟩, p := 1096861, hp := Block85248.hp1096861, r := 360053, t := 987201, hrt := by decide, hc1 := Block85248.hc11096861, hpExp := Block85248.hpExp1096861, ht := by decide },
  { original := ⟨85477, by norm_num⟩, p := 1096861, hp := Block85248.hp1096861, r := 766043, t := 859106, hrt := by decide, hc1 := Block85248.hc11096861, hpExp := Block85248.hpExp1096861, ht := by decide },
  { original := ⟨85478, by norm_num⟩, p := 1096883, hp := Block85248.hp1096883, r := 154185, t := 756343, hrt := by decide, hc1 := Block85248.hc11096883, hpExp := Block85248.hpExp1096883, ht := by decide },
  { original := ⟨85479, by norm_num⟩, p := 1096883, hp := Block85248.hp1096883, r := 260756, t := 499542, hrt := by decide, hc1 := Block85248.hc11096883, hpExp := Block85248.hpExp1096883, ht := by decide },
  { original := ⟨85480, by norm_num⟩, p := 1096883, hp := Block85248.hp1096883, r := 1005659, t := 937881, hrt := by decide, hc1 := Block85248.hc11096883, hpExp := Block85248.hpExp1096883, ht := by decide },
  { original := ⟨85481, by norm_num⟩, p := 1096951, hp := Block85248.hp1096951, r := 208308, t := 536253, hrt := by decide, hc1 := Block85248.hc11096951, hpExp := Block85248.hpExp1096951, ht := by decide },
  { original := ⟨85482, by norm_num⟩, p := 1096967, hp := Block85248.hp1096967, r := 349617, t := 1059328, hrt := by decide, hc1 := Block85248.hc11096967, hpExp := Block85248.hpExp1096967, ht := by decide },
  { original := ⟨85483, by norm_num⟩, p := 1096969, hp := Block85248.hp1096969, r := 319040, t := 298930, hrt := by decide, hc1 := Block85248.hc11096969, hpExp := Block85248.hpExp1096969, ht := by decide },
  { original := ⟨85484, by norm_num⟩, p := 1096981, hp := Block85248.hp1096981, r := 224092, t := 367651, hrt := by decide, hc1 := Block85248.hc11096981, hpExp := Block85248.hpExp1096981, ht := by decide },
  { original := ⟨85485, by norm_num⟩, p := 1096999, hp := Block85248.hp1096999, r := 60409, t := 235830, hrt := by decide, hc1 := Block85248.hc11096999, hpExp := Block85248.hpExp1096999, ht := by decide },
  { original := ⟨85486, by norm_num⟩, p := 1097029, hp := Block85248.hp1097029, r := 746182, t := 462462, hrt := by decide, hc1 := Block85248.hc11097029, hpExp := Block85248.hpExp1097029, ht := by decide },
  { original := ⟨85487, by norm_num⟩, p := 1097051, hp := Block85248.hp1097051, r := 281461, t := 117691, hrt := by decide, hc1 := Block85248.hc11097051, hpExp := Block85248.hpExp1097051, ht := by decide },
  { original := ⟨85488, by norm_num⟩, p := 1097081, hp := Block85248.hp1097081, r := 63878, t := 145665, hrt := by decide, hc1 := Block85248.hc11097081, hpExp := Block85248.hpExp1097081, ht := by decide },
  { original := ⟨85489, by norm_num⟩, p := 1097101, hp := Block85248.hp1097101, r := 166447, t := 879049, hrt := by decide, hc1 := Block85248.hc11097101, hpExp := Block85248.hpExp1097101, ht := by decide },
  { original := ⟨85490, by norm_num⟩, p := 1097111, hp := Block85248.hp1097111, r := 955621, t := 184985, hrt := by decide, hc1 := Block85248.hc11097111, hpExp := Block85248.hpExp1097111, ht := by decide },
  { original := ⟨85491, by norm_num⟩, p := 1097113, hp := Block85248.hp1097113, r := 1045858, t := 75809, hrt := by decide, hc1 := Block85248.hc11097113, hpExp := Block85248.hpExp1097113, ht := by decide },
  { original := ⟨85492, by norm_num⟩, p := 1097143, hp := Block85248.hp1097143, r := 29425, t := 76138, hrt := by decide, hc1 := Block85248.hc11097143, hpExp := Block85248.hpExp1097143, ht := by decide },
  { original := ⟨85493, by norm_num⟩, p := 1097143, hp := Block85248.hp1097143, r := 142659, t := 66528, hrt := by decide, hc1 := Block85248.hc11097143, hpExp := Block85248.hpExp1097143, ht := by decide },
  { original := ⟨85494, by norm_num⟩, p := 1097143, hp := Block85248.hp1097143, r := 532939, t := 954477, hrt := by decide, hc1 := Block85248.hc11097143, hpExp := Block85248.hpExp1097143, ht := by decide },
  { original := ⟨85495, by norm_num⟩, p := 1097179, hp := Block85248.hp1097179, r := 316672, t := 471795, hrt := by decide, hc1 := Block85248.hc11097179, hpExp := Block85248.hpExp1097179, ht := by decide },
  { original := ⟨85496, by norm_num⟩, p := 1097189, hp := Block85248.hp1097189, r := 908913, t := 1065126, hrt := by decide, hc1 := Block85248.hc11097189, hpExp := Block85248.hpExp1097189, ht := by decide },
  { original := ⟨85497, by norm_num⟩, p := 1097203, hp := Block85248.hp1097203, r := 621724, t := 218694, hrt := by decide, hc1 := Block85248.hc11097203, hpExp := Block85248.hpExp1097203, ht := by decide },
  { original := ⟨85498, by norm_num⟩, p := 1097209, hp := Block85248.hp1097209, r := 874597, t := 537091, hrt := by decide, hc1 := Block85248.hc11097209, hpExp := Block85248.hpExp1097209, ht := by decide },
  { original := ⟨85499, by norm_num⟩, p := 1097237, hp := Block85248.hp1097237, r := 108911, t := 845753, hrt := by decide, hc1 := Block85248.hc11097237, hpExp := Block85248.hpExp1097237, ht := by decide },
  { original := ⟨85500, by norm_num⟩, p := 1097267, hp := Block85248.hp1097267, r := 615635, t := 82817, hrt := by decide, hc1 := Block85248.hc11097267, hpExp := Block85248.hpExp1097267, ht := by decide },
  { original := ⟨85501, by norm_num⟩, p := 1097293, hp := Block85248.hp1097293, r := 387671, t := 668795, hrt := by decide, hc1 := Block85248.hc11097293, hpExp := Block85248.hpExp1097293, ht := by decide },
  { original := ⟨85502, by norm_num⟩, p := 1097293, hp := Block85248.hp1097293, r := 497250, t := 398538, hrt := by decide, hc1 := Block85248.hc11097293, hpExp := Block85248.hpExp1097293, ht := by decide },
  { original := ⟨85503, by norm_num⟩, p := 1097293, hp := Block85248.hp1097293, r := 724382, t := 29960, hrt := by decide, hc1 := Block85248.hc11097293, hpExp := Block85248.hpExp1097293, ht := by decide },
  { original := ⟨85504, by norm_num⟩, p := 1097297, hp := Block85248.hp1097297, r := 327622, t := 906453, hrt := by decide, hc1 := Block85248.hc11097297, hpExp := Block85248.hpExp1097297, ht := by decide },
  { original := ⟨85505, by norm_num⟩, p := 1097297, hp := Block85248.hp1097297, r := 435841, t := 1469, hrt := by decide, hc1 := Block85248.hc11097297, hpExp := Block85248.hpExp1097297, ht := by decide },
  { original := ⟨85506, by norm_num⟩, p := 1097297, hp := Block85248.hp1097297, r := 817084, t := 189375, hrt := by decide, hc1 := Block85248.hc11097297, hpExp := Block85248.hpExp1097297, ht := by decide },
  { original := ⟨85507, by norm_num⟩, p := 1097321, hp := Block85248.hp1097321, r := 179689, t := 402573, hrt := by decide, hc1 := Block85248.hc11097321, hpExp := Block85248.hpExp1097321, ht := by decide },
  { original := ⟨85508, by norm_num⟩, p := 1097321, hp := Block85248.hp1097321, r := 338289, t := 822985, hrt := by decide, hc1 := Block85248.hc11097321, hpExp := Block85248.hpExp1097321, ht := by decide },
  { original := ⟨85509, by norm_num⟩, p := 1097321, hp := Block85248.hp1097321, r := 802273, t := 969084, hrt := by decide, hc1 := Block85248.hc11097321, hpExp := Block85248.hpExp1097321, ht := by decide },
  { original := ⟨85510, by norm_num⟩, p := 1097323, hp := Block85248.hp1097323, r := 350190, t := 260660, hrt := by decide, hc1 := Block85248.hc11097323, hpExp := Block85248.hpExp1097323, ht := by decide },
  { original := ⟨85511, by norm_num⟩, p := 1097351, hp := Block85248.hp1097351, r := 457604, t := 993114, hrt := by decide, hc1 := Block85248.hc11097351, hpExp := Block85248.hpExp1097351, ht := by decide },
  { original := ⟨85512, by norm_num⟩, p := 1097351, hp := Block85248.hp1097351, r := 937423, t := 960716, hrt := by decide, hc1 := Block85248.hc11097351, hpExp := Block85248.hpExp1097351, ht := by decide },
  { original := ⟨85513, by norm_num⟩, p := 1097351, hp := Block85248.hp1097351, r := 972218, t := 240872, hrt := by decide, hc1 := Block85248.hc11097351, hpExp := Block85248.hpExp1097351, ht := by decide },
  { original := ⟨85514, by norm_num⟩, p := 1097377, hp := Block85248.hp1097377, r := 106013, t := 827224, hrt := by decide, hc1 := Block85248.hc11097377, hpExp := Block85248.hpExp1097377, ht := by decide },
  { original := ⟨85515, by norm_num⟩, p := 1097381, hp := Block85248.hp1097381, r := 1078523, t := 58515, hrt := by decide, hc1 := Block85248.hc11097381, hpExp := Block85248.hpExp1097381, ht := by decide },
  { original := ⟨85516, by norm_num⟩, p := 1097413, hp := Block85248.hp1097413, r := 451654, t := 68524, hrt := by decide, hc1 := Block85248.hc11097413, hpExp := Block85248.hpExp1097413, ht := by decide },
  { original := ⟨85517, by norm_num⟩, p := 1097419, hp := Block85248.hp1097419, r := 37557, t := 410601, hrt := by decide, hc1 := Block85248.hc11097419, hpExp := Block85248.hpExp1097419, ht := by decide },
  { original := ⟨85518, by norm_num⟩, p := 1097423, hp := Block85248.hp1097423, r := 785269, t := 815442, hrt := by decide, hc1 := Block85248.hc11097423, hpExp := Block85248.hpExp1097423, ht := by decide },
  { original := ⟨85519, by norm_num⟩, p := 1097443, hp := Block85248.hp1097443, r := 562163, t := 306821, hrt := by decide, hc1 := Block85248.hc11097443, hpExp := Block85248.hpExp1097443, ht := by decide },
  { original := ⟨85520, by norm_num⟩, p := 1097461, hp := Block85248.hp1097461, r := 219258, t := 679896, hrt := by decide, hc1 := Block85248.hc11097461, hpExp := Block85248.hpExp1097461, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime85248 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert85248 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert85248_original : CertSeq 85248 cert85248 := by intro i; fin_cases i <;> rfl

theorem cert85248_rawRoot (i : Fin 256) : rawEval (cert85248 i).p (cert85248 i).r = 0 := by
  exact cert_rawRoot (cert85248 i)

@[simp] theorem prime85248_absNorm (i : Fin 256) :
    (prime85248 i).asIdeal.absNorm = (cert85248 i).p := by
  simp [prime85248]

@[simp] theorem prime85248_inertiaDeg (i : Fin 256) :
    (prime85248 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime85248]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert85248_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert85248_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime85248_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime85248_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
