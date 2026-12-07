import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block25344
theorem hp291367 : Nat.Prime 291367 := by norm_num
theorem hc1291367 : (K28Cubic.c1 : ZMod 291367) ≠ 0 := by decide
theorem hpExp291367 : ¬ 291367 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 291367 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp291371 : Nat.Prime 291371 := by norm_num
theorem hc1291371 : (K28Cubic.c1 : ZMod 291371) ≠ 0 := by decide
theorem hpExp291371 : ¬ 291371 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 291371 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp291373 : Nat.Prime 291373 := by norm_num
theorem hc1291373 : (K28Cubic.c1 : ZMod 291373) ≠ 0 := by decide
theorem hpExp291373 : ¬ 291373 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 291373 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp291439 : Nat.Prime 291439 := by norm_num
theorem hc1291439 : (K28Cubic.c1 : ZMod 291439) ≠ 0 := by decide
theorem hpExp291439 : ¬ 291439 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 291439 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp291457 : Nat.Prime 291457 := by norm_num
theorem hc1291457 : (K28Cubic.c1 : ZMod 291457) ≠ 0 := by decide
theorem hpExp291457 : ¬ 291457 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 291457 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp291481 : Nat.Prime 291481 := by norm_num
theorem hc1291481 : (K28Cubic.c1 : ZMod 291481) ≠ 0 := by decide
theorem hpExp291481 : ¬ 291481 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 291481 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp291491 : Nat.Prime 291491 := by norm_num
theorem hc1291491 : (K28Cubic.c1 : ZMod 291491) ≠ 0 := by decide
theorem hpExp291491 : ¬ 291491 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 291491 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp291521 : Nat.Prime 291521 := by norm_num
theorem hc1291521 : (K28Cubic.c1 : ZMod 291521) ≠ 0 := by decide
theorem hpExp291521 : ¬ 291521 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 291521 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp291539 : Nat.Prime 291539 := by norm_num
theorem hc1291539 : (K28Cubic.c1 : ZMod 291539) ≠ 0 := by decide
theorem hpExp291539 : ¬ 291539 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 291539 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp291547 : Nat.Prime 291547 := by norm_num
theorem hc1291547 : (K28Cubic.c1 : ZMod 291547) ≠ 0 := by decide
theorem hpExp291547 : ¬ 291547 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 291547 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp291559 : Nat.Prime 291559 := by norm_num
theorem hc1291559 : (K28Cubic.c1 : ZMod 291559) ≠ 0 := by decide
theorem hpExp291559 : ¬ 291559 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 291559 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp291569 : Nat.Prime 291569 := by norm_num
theorem hc1291569 : (K28Cubic.c1 : ZMod 291569) ≠ 0 := by decide
theorem hpExp291569 : ¬ 291569 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 291569 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp291619 : Nat.Prime 291619 := by norm_num
theorem hc1291619 : (K28Cubic.c1 : ZMod 291619) ≠ 0 := by decide
theorem hpExp291619 : ¬ 291619 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 291619 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp291649 : Nat.Prime 291649 := by norm_num
theorem hc1291649 : (K28Cubic.c1 : ZMod 291649) ≠ 0 := by decide
theorem hpExp291649 : ¬ 291649 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 291649 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp291677 : Nat.Prime 291677 := by norm_num
theorem hc1291677 : (K28Cubic.c1 : ZMod 291677) ≠ 0 := by decide
theorem hpExp291677 : ¬ 291677 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 291677 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp291689 : Nat.Prime 291689 := by norm_num
theorem hc1291689 : (K28Cubic.c1 : ZMod 291689) ≠ 0 := by decide
theorem hpExp291689 : ¬ 291689 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 291689 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp291691 : Nat.Prime 291691 := by norm_num
theorem hc1291691 : (K28Cubic.c1 : ZMod 291691) ≠ 0 := by decide
theorem hpExp291691 : ¬ 291691 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 291691 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp291701 : Nat.Prime 291701 := by norm_num
theorem hc1291701 : (K28Cubic.c1 : ZMod 291701) ≠ 0 := by decide
theorem hpExp291701 : ¬ 291701 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 291701 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp291721 : Nat.Prime 291721 := by norm_num
theorem hc1291721 : (K28Cubic.c1 : ZMod 291721) ≠ 0 := by decide
theorem hpExp291721 : ¬ 291721 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 291721 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp291727 : Nat.Prime 291727 := by norm_num
theorem hc1291727 : (K28Cubic.c1 : ZMod 291727) ≠ 0 := by decide
theorem hpExp291727 : ¬ 291727 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 291727 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp291751 : Nat.Prime 291751 := by norm_num
theorem hc1291751 : (K28Cubic.c1 : ZMod 291751) ≠ 0 := by decide
theorem hpExp291751 : ¬ 291751 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 291751 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp291779 : Nat.Prime 291779 := by norm_num
theorem hc1291779 : (K28Cubic.c1 : ZMod 291779) ≠ 0 := by decide
theorem hpExp291779 : ¬ 291779 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 291779 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp291791 : Nat.Prime 291791 := by norm_num
theorem hc1291791 : (K28Cubic.c1 : ZMod 291791) ≠ 0 := by decide
theorem hpExp291791 : ¬ 291791 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 291791 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp291829 : Nat.Prime 291829 := by norm_num
theorem hc1291829 : (K28Cubic.c1 : ZMod 291829) ≠ 0 := by decide
theorem hpExp291829 : ¬ 291829 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 291829 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp291833 : Nat.Prime 291833 := by norm_num
theorem hc1291833 : (K28Cubic.c1 : ZMod 291833) ≠ 0 := by decide
theorem hpExp291833 : ¬ 291833 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 291833 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp291853 : Nat.Prime 291853 := by norm_num
theorem hc1291853 : (K28Cubic.c1 : ZMod 291853) ≠ 0 := by decide
theorem hpExp291853 : ¬ 291853 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 291853 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp291857 : Nat.Prime 291857 := by norm_num
theorem hc1291857 : (K28Cubic.c1 : ZMod 291857) ≠ 0 := by decide
theorem hpExp291857 : ¬ 291857 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 291857 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp291869 : Nat.Prime 291869 := by norm_num
theorem hc1291869 : (K28Cubic.c1 : ZMod 291869) ≠ 0 := by decide
theorem hpExp291869 : ¬ 291869 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 291869 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp291877 : Nat.Prime 291877 := by norm_num
theorem hc1291877 : (K28Cubic.c1 : ZMod 291877) ≠ 0 := by decide
theorem hpExp291877 : ¬ 291877 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 291877 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp291901 : Nat.Prime 291901 := by norm_num
theorem hc1291901 : (K28Cubic.c1 : ZMod 291901) ≠ 0 := by decide
theorem hpExp291901 : ¬ 291901 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 291901 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp291971 : Nat.Prime 291971 := by norm_num
theorem hc1291971 : (K28Cubic.c1 : ZMod 291971) ≠ 0 := by decide
theorem hpExp291971 : ¬ 291971 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 291971 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp291983 : Nat.Prime 291983 := by norm_num
theorem hc1291983 : (K28Cubic.c1 : ZMod 291983) ≠ 0 := by decide
theorem hpExp291983 : ¬ 291983 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 291983 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp291997 : Nat.Prime 291997 := by norm_num
theorem hc1291997 : (K28Cubic.c1 : ZMod 291997) ≠ 0 := by decide
theorem hpExp291997 : ¬ 291997 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 291997 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp292021 : Nat.Prime 292021 := by norm_num
theorem hc1292021 : (K28Cubic.c1 : ZMod 292021) ≠ 0 := by decide
theorem hpExp292021 : ¬ 292021 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 292021 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp292027 : Nat.Prime 292027 := by norm_num
theorem hc1292027 : (K28Cubic.c1 : ZMod 292027) ≠ 0 := by decide
theorem hpExp292027 : ¬ 292027 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 292027 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp292069 : Nat.Prime 292069 := by norm_num
theorem hc1292069 : (K28Cubic.c1 : ZMod 292069) ≠ 0 := by decide
theorem hpExp292069 : ¬ 292069 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 292069 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp292079 : Nat.Prime 292079 := by norm_num
theorem hc1292079 : (K28Cubic.c1 : ZMod 292079) ≠ 0 := by decide
theorem hpExp292079 : ¬ 292079 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 292079 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp292091 : Nat.Prime 292091 := by norm_num
theorem hc1292091 : (K28Cubic.c1 : ZMod 292091) ≠ 0 := by decide
theorem hpExp292091 : ¬ 292091 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 292091 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp292093 : Nat.Prime 292093 := by norm_num
theorem hc1292093 : (K28Cubic.c1 : ZMod 292093) ≠ 0 := by decide
theorem hpExp292093 : ¬ 292093 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 292093 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp292133 : Nat.Prime 292133 := by norm_num
theorem hc1292133 : (K28Cubic.c1 : ZMod 292133) ≠ 0 := by decide
theorem hpExp292133 : ¬ 292133 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 292133 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp292141 : Nat.Prime 292141 := by norm_num
theorem hc1292141 : (K28Cubic.c1 : ZMod 292141) ≠ 0 := by decide
theorem hpExp292141 : ¬ 292141 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 292141 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp292157 : Nat.Prime 292157 := by norm_num
theorem hc1292157 : (K28Cubic.c1 : ZMod 292157) ≠ 0 := by decide
theorem hpExp292157 : ¬ 292157 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 292157 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp292181 : Nat.Prime 292181 := by norm_num
theorem hc1292181 : (K28Cubic.c1 : ZMod 292181) ≠ 0 := by decide
theorem hpExp292181 : ¬ 292181 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 292181 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp292183 : Nat.Prime 292183 := by norm_num
theorem hc1292183 : (K28Cubic.c1 : ZMod 292183) ≠ 0 := by decide
theorem hpExp292183 : ¬ 292183 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 292183 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp292223 : Nat.Prime 292223 := by norm_num
theorem hc1292223 : (K28Cubic.c1 : ZMod 292223) ≠ 0 := by decide
theorem hpExp292223 : ¬ 292223 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 292223 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp292231 : Nat.Prime 292231 := by norm_num
theorem hc1292231 : (K28Cubic.c1 : ZMod 292231) ≠ 0 := by decide
theorem hpExp292231 : ¬ 292231 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 292231 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp292241 : Nat.Prime 292241 := by norm_num
theorem hc1292241 : (K28Cubic.c1 : ZMod 292241) ≠ 0 := by decide
theorem hpExp292241 : ¬ 292241 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 292241 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp292283 : Nat.Prime 292283 := by norm_num
theorem hc1292283 : (K28Cubic.c1 : ZMod 292283) ≠ 0 := by decide
theorem hpExp292283 : ¬ 292283 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 292283 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp292363 : Nat.Prime 292363 := by norm_num
theorem hc1292363 : (K28Cubic.c1 : ZMod 292363) ≠ 0 := by decide
theorem hpExp292363 : ¬ 292363 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 292363 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp292367 : Nat.Prime 292367 := by norm_num
theorem hc1292367 : (K28Cubic.c1 : ZMod 292367) ≠ 0 := by decide
theorem hpExp292367 : ¬ 292367 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 292367 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp292469 : Nat.Prime 292469 := by norm_num
theorem hc1292469 : (K28Cubic.c1 : ZMod 292469) ≠ 0 := by decide
theorem hpExp292469 : ¬ 292469 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 292469 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp292471 : Nat.Prime 292471 := by norm_num
theorem hc1292471 : (K28Cubic.c1 : ZMod 292471) ≠ 0 := by decide
theorem hpExp292471 : ¬ 292471 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 292471 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp292477 : Nat.Prime 292477 := by norm_num
theorem hc1292477 : (K28Cubic.c1 : ZMod 292477) ≠ 0 := by decide
theorem hpExp292477 : ¬ 292477 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 292477 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp292483 : Nat.Prime 292483 := by norm_num
theorem hc1292483 : (K28Cubic.c1 : ZMod 292483) ≠ 0 := by decide
theorem hpExp292483 : ¬ 292483 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 292483 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp292517 : Nat.Prime 292517 := by norm_num
theorem hc1292517 : (K28Cubic.c1 : ZMod 292517) ≠ 0 := by decide
theorem hpExp292517 : ¬ 292517 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 292517 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp292531 : Nat.Prime 292531 := by norm_num
theorem hc1292531 : (K28Cubic.c1 : ZMod 292531) ≠ 0 := by decide
theorem hpExp292531 : ¬ 292531 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 292531 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp292541 : Nat.Prime 292541 := by norm_num
theorem hc1292541 : (K28Cubic.c1 : ZMod 292541) ≠ 0 := by decide
theorem hpExp292541 : ¬ 292541 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 292541 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp292549 : Nat.Prime 292549 := by norm_num
theorem hc1292549 : (K28Cubic.c1 : ZMod 292549) ≠ 0 := by decide
theorem hpExp292549 : ¬ 292549 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 292549 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp292561 : Nat.Prime 292561 := by norm_num
theorem hc1292561 : (K28Cubic.c1 : ZMod 292561) ≠ 0 := by decide
theorem hpExp292561 : ¬ 292561 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 292561 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp292573 : Nat.Prime 292573 := by norm_num
theorem hc1292573 : (K28Cubic.c1 : ZMod 292573) ≠ 0 := by decide
theorem hpExp292573 : ¬ 292573 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 292573 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp292601 : Nat.Prime 292601 := by norm_num
theorem hc1292601 : (K28Cubic.c1 : ZMod 292601) ≠ 0 := by decide
theorem hpExp292601 : ¬ 292601 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 292601 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp292631 : Nat.Prime 292631 := by norm_num
theorem hc1292631 : (K28Cubic.c1 : ZMod 292631) ≠ 0 := by decide
theorem hpExp292631 : ¬ 292631 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 292631 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp292661 : Nat.Prime 292661 := by norm_num
theorem hc1292661 : (K28Cubic.c1 : ZMod 292661) ≠ 0 := by decide
theorem hpExp292661 : ¬ 292661 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 292661 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp292667 : Nat.Prime 292667 := by norm_num
theorem hc1292667 : (K28Cubic.c1 : ZMod 292667) ≠ 0 := by decide
theorem hpExp292667 : ¬ 292667 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 292667 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp292679 : Nat.Prime 292679 := by norm_num
theorem hc1292679 : (K28Cubic.c1 : ZMod 292679) ≠ 0 := by decide
theorem hpExp292679 : ¬ 292679 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 292679 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp292693 : Nat.Prime 292693 := by norm_num
theorem hc1292693 : (K28Cubic.c1 : ZMod 292693) ≠ 0 := by decide
theorem hpExp292693 : ¬ 292693 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 292693 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp292703 : Nat.Prime 292703 := by norm_num
theorem hc1292703 : (K28Cubic.c1 : ZMod 292703) ≠ 0 := by decide
theorem hpExp292703 : ¬ 292703 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 292703 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp292717 : Nat.Prime 292717 := by norm_num
theorem hc1292717 : (K28Cubic.c1 : ZMod 292717) ≠ 0 := by decide
theorem hpExp292717 : ¬ 292717 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 292717 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp292727 : Nat.Prime 292727 := by norm_num
theorem hc1292727 : (K28Cubic.c1 : ZMod 292727) ≠ 0 := by decide
theorem hpExp292727 : ¬ 292727 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 292727 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp292777 : Nat.Prime 292777 := by norm_num
theorem hc1292777 : (K28Cubic.c1 : ZMod 292777) ≠ 0 := by decide
theorem hpExp292777 : ¬ 292777 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 292777 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp292801 : Nat.Prime 292801 := by norm_num
theorem hc1292801 : (K28Cubic.c1 : ZMod 292801) ≠ 0 := by decide
theorem hpExp292801 : ¬ 292801 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 292801 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp292807 : Nat.Prime 292807 := by norm_num
theorem hc1292807 : (K28Cubic.c1 : ZMod 292807) ≠ 0 := by decide
theorem hpExp292807 : ¬ 292807 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 292807 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp292819 : Nat.Prime 292819 := by norm_num
theorem hc1292819 : (K28Cubic.c1 : ZMod 292819) ≠ 0 := by decide
theorem hpExp292819 : ¬ 292819 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 292819 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp292837 : Nat.Prime 292837 := by norm_num
theorem hc1292837 : (K28Cubic.c1 : ZMod 292837) ≠ 0 := by decide
theorem hpExp292837 : ¬ 292837 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 292837 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp292841 : Nat.Prime 292841 := by norm_num
theorem hc1292841 : (K28Cubic.c1 : ZMod 292841) ≠ 0 := by decide
theorem hpExp292841 : ¬ 292841 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 292841 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp292867 : Nat.Prime 292867 := by norm_num
theorem hc1292867 : (K28Cubic.c1 : ZMod 292867) ≠ 0 := by decide
theorem hpExp292867 : ¬ 292867 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 292867 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp292879 : Nat.Prime 292879 := by norm_num
theorem hc1292879 : (K28Cubic.c1 : ZMod 292879) ≠ 0 := by decide
theorem hpExp292879 : ¬ 292879 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 292879 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp292969 : Nat.Prime 292969 := by norm_num
theorem hc1292969 : (K28Cubic.c1 : ZMod 292969) ≠ 0 := by decide
theorem hpExp292969 : ¬ 292969 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 292969 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp292973 : Nat.Prime 292973 := by norm_num
theorem hc1292973 : (K28Cubic.c1 : ZMod 292973) ≠ 0 := by decide
theorem hpExp292973 : ¬ 292973 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 292973 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp292979 : Nat.Prime 292979 := by norm_num
theorem hc1292979 : (K28Cubic.c1 : ZMod 292979) ≠ 0 := by decide
theorem hpExp292979 : ¬ 292979 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 292979 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp292993 : Nat.Prime 292993 := by norm_num
theorem hc1292993 : (K28Cubic.c1 : ZMod 292993) ≠ 0 := by decide
theorem hpExp292993 : ¬ 292993 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 292993 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp293021 : Nat.Prime 293021 := by norm_num
theorem hc1293021 : (K28Cubic.c1 : ZMod 293021) ≠ 0 := by decide
theorem hpExp293021 : ¬ 293021 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 293021 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp293071 : Nat.Prime 293071 := by norm_num
theorem hc1293071 : (K28Cubic.c1 : ZMod 293071) ≠ 0 := by decide
theorem hpExp293071 : ¬ 293071 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 293071 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp293081 : Nat.Prime 293081 := by norm_num
theorem hc1293081 : (K28Cubic.c1 : ZMod 293081) ≠ 0 := by decide
theorem hpExp293081 : ¬ 293081 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 293081 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp293087 : Nat.Prime 293087 := by norm_num
theorem hc1293087 : (K28Cubic.c1 : ZMod 293087) ≠ 0 := by decide
theorem hpExp293087 : ¬ 293087 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 293087 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp293093 : Nat.Prime 293093 := by norm_num
theorem hc1293093 : (K28Cubic.c1 : ZMod 293093) ≠ 0 := by decide
theorem hpExp293093 : ¬ 293093 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 293093 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp293099 : Nat.Prime 293099 := by norm_num
theorem hc1293099 : (K28Cubic.c1 : ZMod 293099) ≠ 0 := by decide
theorem hpExp293099 : ¬ 293099 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 293099 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp293123 : Nat.Prime 293123 := by norm_num
theorem hc1293123 : (K28Cubic.c1 : ZMod 293123) ≠ 0 := by decide
theorem hpExp293123 : ¬ 293123 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 293123 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp293129 : Nat.Prime 293129 := by norm_num
theorem hc1293129 : (K28Cubic.c1 : ZMod 293129) ≠ 0 := by decide
theorem hpExp293129 : ¬ 293129 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 293129 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp293147 : Nat.Prime 293147 := by norm_num
theorem hc1293147 : (K28Cubic.c1 : ZMod 293147) ≠ 0 := by decide
theorem hpExp293147 : ¬ 293147 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 293147 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp293149 : Nat.Prime 293149 := by norm_num
theorem hc1293149 : (K28Cubic.c1 : ZMod 293149) ≠ 0 := by decide
theorem hpExp293149 : ¬ 293149 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 293149 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp293173 : Nat.Prime 293173 := by norm_num
theorem hc1293173 : (K28Cubic.c1 : ZMod 293173) ≠ 0 := by decide
theorem hpExp293173 : ¬ 293173 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 293173 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp293179 : Nat.Prime 293179 := by norm_num
theorem hc1293179 : (K28Cubic.c1 : ZMod 293179) ≠ 0 := by decide
theorem hpExp293179 : ¬ 293179 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 293179 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp293201 : Nat.Prime 293201 := by norm_num
theorem hc1293201 : (K28Cubic.c1 : ZMod 293201) ≠ 0 := by decide
theorem hpExp293201 : ¬ 293201 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 293201 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp293207 : Nat.Prime 293207 := by norm_num
theorem hc1293207 : (K28Cubic.c1 : ZMod 293207) ≠ 0 := by decide
theorem hpExp293207 : ¬ 293207 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 293207 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp293213 : Nat.Prime 293213 := by norm_num
theorem hc1293213 : (K28Cubic.c1 : ZMod 293213) ≠ 0 := by decide
theorem hpExp293213 : ¬ 293213 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 293213 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp293221 : Nat.Prime 293221 := by norm_num
theorem hc1293221 : (K28Cubic.c1 : ZMod 293221) ≠ 0 := by decide
theorem hpExp293221 : ¬ 293221 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 293221 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp293257 : Nat.Prime 293257 := by norm_num
theorem hc1293257 : (K28Cubic.c1 : ZMod 293257) ≠ 0 := by decide
theorem hpExp293257 : ¬ 293257 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 293257 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp293261 : Nat.Prime 293261 := by norm_num
theorem hc1293261 : (K28Cubic.c1 : ZMod 293261) ≠ 0 := by decide
theorem hpExp293261 : ¬ 293261 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 293261 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp293263 : Nat.Prime 293263 := by norm_num
theorem hc1293263 : (K28Cubic.c1 : ZMod 293263) ≠ 0 := by decide
theorem hpExp293263 : ¬ 293263 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 293263 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp293269 : Nat.Prime 293269 := by norm_num
theorem hc1293269 : (K28Cubic.c1 : ZMod 293269) ≠ 0 := by decide
theorem hpExp293269 : ¬ 293269 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 293269 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp293311 : Nat.Prime 293311 := by norm_num
theorem hc1293311 : (K28Cubic.c1 : ZMod 293311) ≠ 0 := by decide
theorem hpExp293311 : ¬ 293311 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 293311 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp293329 : Nat.Prime 293329 := by norm_num
theorem hc1293329 : (K28Cubic.c1 : ZMod 293329) ≠ 0 := by decide
theorem hpExp293329 : ¬ 293329 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 293329 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp293339 : Nat.Prime 293339 := by norm_num
theorem hc1293339 : (K28Cubic.c1 : ZMod 293339) ≠ 0 := by decide
theorem hpExp293339 : ¬ 293339 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 293339 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp293351 : Nat.Prime 293351 := by norm_num
theorem hc1293351 : (K28Cubic.c1 : ZMod 293351) ≠ 0 := by decide
theorem hpExp293351 : ¬ 293351 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 293351 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp293357 : Nat.Prime 293357 := by norm_num
theorem hc1293357 : (K28Cubic.c1 : ZMod 293357) ≠ 0 := by decide
theorem hpExp293357 : ¬ 293357 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 293357 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp293399 : Nat.Prime 293399 := by norm_num
theorem hc1293399 : (K28Cubic.c1 : ZMod 293399) ≠ 0 := by decide
theorem hpExp293399 : ¬ 293399 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 293399 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp293413 : Nat.Prime 293413 := by norm_num
theorem hc1293413 : (K28Cubic.c1 : ZMod 293413) ≠ 0 := by decide
theorem hpExp293413 : ¬ 293413 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 293413 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp293431 : Nat.Prime 293431 := by norm_num
theorem hc1293431 : (K28Cubic.c1 : ZMod 293431) ≠ 0 := by decide
theorem hpExp293431 : ¬ 293431 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 293431 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp293441 : Nat.Prime 293441 := by norm_num
theorem hc1293441 : (K28Cubic.c1 : ZMod 293441) ≠ 0 := by decide
theorem hpExp293441 : ¬ 293441 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 293441 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp293467 : Nat.Prime 293467 := by norm_num
theorem hc1293467 : (K28Cubic.c1 : ZMod 293467) ≠ 0 := by decide
theorem hpExp293467 : ¬ 293467 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 293467 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp293473 : Nat.Prime 293473 := by norm_num
theorem hc1293473 : (K28Cubic.c1 : ZMod 293473) ≠ 0 := by decide
theorem hpExp293473 : ¬ 293473 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 293473 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp293507 : Nat.Prime 293507 := by norm_num
theorem hc1293507 : (K28Cubic.c1 : ZMod 293507) ≠ 0 := by decide
theorem hpExp293507 : ¬ 293507 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 293507 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp293677 : Nat.Prime 293677 := by norm_num
theorem hc1293677 : (K28Cubic.c1 : ZMod 293677) ≠ 0 := by decide
theorem hpExp293677 : ¬ 293677 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 293677 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp293681 : Nat.Prime 293681 := by norm_num
theorem hc1293681 : (K28Cubic.c1 : ZMod 293681) ≠ 0 := by decide
theorem hpExp293681 : ¬ 293681 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 293681 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp293701 : Nat.Prime 293701 := by norm_num
theorem hc1293701 : (K28Cubic.c1 : ZMod 293701) ≠ 0 := by decide
theorem hpExp293701 : ¬ 293701 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 293701 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp293717 : Nat.Prime 293717 := by norm_num
theorem hc1293717 : (K28Cubic.c1 : ZMod 293717) ≠ 0 := by decide
theorem hpExp293717 : ¬ 293717 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 293717 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp293767 : Nat.Prime 293767 := by norm_num
theorem hc1293767 : (K28Cubic.c1 : ZMod 293767) ≠ 0 := by decide
theorem hpExp293767 : ¬ 293767 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 293767 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp293773 : Nat.Prime 293773 := by norm_num
theorem hc1293773 : (K28Cubic.c1 : ZMod 293773) ≠ 0 := by decide
theorem hpExp293773 : ¬ 293773 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 293773 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp293803 : Nat.Prime 293803 := by norm_num
theorem hc1293803 : (K28Cubic.c1 : ZMod 293803) ≠ 0 := by decide
theorem hpExp293803 : ¬ 293803 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 293803 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp293827 : Nat.Prime 293827 := by norm_num
theorem hc1293827 : (K28Cubic.c1 : ZMod 293827) ≠ 0 := by decide
theorem hpExp293827 : ¬ 293827 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 293827 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp293831 : Nat.Prime 293831 := by norm_num
theorem hc1293831 : (K28Cubic.c1 : ZMod 293831) ≠ 0 := by decide
theorem hpExp293831 : ¬ 293831 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 293831 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp293861 : Nat.Prime 293861 := by norm_num
theorem hc1293861 : (K28Cubic.c1 : ZMod 293861) ≠ 0 := by decide
theorem hpExp293861 : ¬ 293861 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 293861 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp293863 : Nat.Prime 293863 := by norm_num
theorem hc1293863 : (K28Cubic.c1 : ZMod 293863) ≠ 0 := by decide
theorem hpExp293863 : ¬ 293863 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 293863 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp293957 : Nat.Prime 293957 := by norm_num
theorem hc1293957 : (K28Cubic.c1 : ZMod 293957) ≠ 0 := by decide
theorem hpExp293957 : ¬ 293957 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 293957 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp293989 : Nat.Prime 293989 := by norm_num
theorem hc1293989 : (K28Cubic.c1 : ZMod 293989) ≠ 0 := by decide
theorem hpExp293989 : ¬ 293989 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 293989 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp293999 : Nat.Prime 293999 := by norm_num
theorem hc1293999 : (K28Cubic.c1 : ZMod 293999) ≠ 0 := by decide
theorem hpExp293999 : ¬ 293999 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 293999 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp294001 : Nat.Prime 294001 := by norm_num
theorem hc1294001 : (K28Cubic.c1 : ZMod 294001) ≠ 0 := by decide
theorem hpExp294001 : ¬ 294001 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 294001 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp294013 : Nat.Prime 294013 := by norm_num
theorem hc1294013 : (K28Cubic.c1 : ZMod 294013) ≠ 0 := by decide
theorem hpExp294013 : ¬ 294013 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 294013 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp294023 : Nat.Prime 294023 := by norm_num
theorem hc1294023 : (K28Cubic.c1 : ZMod 294023) ≠ 0 := by decide
theorem hpExp294023 : ¬ 294023 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 294023 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp294029 : Nat.Prime 294029 := by norm_num
theorem hc1294029 : (K28Cubic.c1 : ZMod 294029) ≠ 0 := by decide
theorem hpExp294029 : ¬ 294029 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 294029 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp294053 : Nat.Prime 294053 := by norm_num
theorem hc1294053 : (K28Cubic.c1 : ZMod 294053) ≠ 0 := by decide
theorem hpExp294053 : ¬ 294053 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 294053 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp294059 : Nat.Prime 294059 := by norm_num
theorem hc1294059 : (K28Cubic.c1 : ZMod 294059) ≠ 0 := by decide
theorem hpExp294059 : ¬ 294059 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 294059 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp294103 : Nat.Prime 294103 := by norm_num
theorem hc1294103 : (K28Cubic.c1 : ZMod 294103) ≠ 0 := by decide
theorem hpExp294103 : ¬ 294103 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 294103 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp294167 : Nat.Prime 294167 := by norm_num
theorem hc1294167 : (K28Cubic.c1 : ZMod 294167) ≠ 0 := by decide
theorem hpExp294167 : ¬ 294167 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 294167 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp294211 : Nat.Prime 294211 := by norm_num
theorem hc1294211 : (K28Cubic.c1 : ZMod 294211) ≠ 0 := by decide
theorem hpExp294211 : ¬ 294211 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 294211 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp294227 : Nat.Prime 294227 := by norm_num
theorem hc1294227 : (K28Cubic.c1 : ZMod 294227) ≠ 0 := by decide
theorem hpExp294227 : ¬ 294227 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 294227 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp294241 : Nat.Prime 294241 := by norm_num
theorem hc1294241 : (K28Cubic.c1 : ZMod 294241) ≠ 0 := by decide
theorem hpExp294241 : ¬ 294241 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 294241 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp294251 : Nat.Prime 294251 := by norm_num
theorem hc1294251 : (K28Cubic.c1 : ZMod 294251) ≠ 0 := by decide
theorem hpExp294251 : ¬ 294251 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 294251 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp294277 : Nat.Prime 294277 := by norm_num
theorem hc1294277 : (K28Cubic.c1 : ZMod 294277) ≠ 0 := by decide
theorem hpExp294277 : ¬ 294277 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 294277 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp294289 : Nat.Prime 294289 := by norm_num
theorem hc1294289 : (K28Cubic.c1 : ZMod 294289) ≠ 0 := by decide
theorem hpExp294289 : ¬ 294289 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 294289 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp294317 : Nat.Prime 294317 := by norm_num
theorem hc1294317 : (K28Cubic.c1 : ZMod 294317) ≠ 0 := by decide
theorem hpExp294317 : ¬ 294317 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 294317 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp294319 : Nat.Prime 294319 := by norm_num
theorem hc1294319 : (K28Cubic.c1 : ZMod 294319) ≠ 0 := by decide
theorem hpExp294319 : ¬ 294319 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 294319 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp294337 : Nat.Prime 294337 := by norm_num
theorem hc1294337 : (K28Cubic.c1 : ZMod 294337) ≠ 0 := by decide
theorem hpExp294337 : ¬ 294337 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 294337 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp294341 : Nat.Prime 294341 := by norm_num
theorem hc1294341 : (K28Cubic.c1 : ZMod 294341) ≠ 0 := by decide
theorem hpExp294341 : ¬ 294341 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 294341 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp294347 : Nat.Prime 294347 := by norm_num
theorem hc1294347 : (K28Cubic.c1 : ZMod 294347) ≠ 0 := by decide
theorem hpExp294347 : ¬ 294347 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 294347 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp294353 : Nat.Prime 294353 := by norm_num
theorem hc1294353 : (K28Cubic.c1 : ZMod 294353) ≠ 0 := by decide
theorem hpExp294353 : ¬ 294353 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 294353 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp294383 : Nat.Prime 294383 := by norm_num
theorem hc1294383 : (K28Cubic.c1 : ZMod 294383) ≠ 0 := by decide
theorem hpExp294383 : ¬ 294383 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 294383 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp294391 : Nat.Prime 294391 := by norm_num
theorem hc1294391 : (K28Cubic.c1 : ZMod 294391) ≠ 0 := by decide
theorem hpExp294391 : ¬ 294391 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 294391 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp294439 : Nat.Prime 294439 := by norm_num
theorem hc1294439 : (K28Cubic.c1 : ZMod 294439) ≠ 0 := by decide
theorem hpExp294439 : ¬ 294439 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 294439 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp294461 : Nat.Prime 294461 := by norm_num
theorem hc1294461 : (K28Cubic.c1 : ZMod 294461) ≠ 0 := by decide
theorem hpExp294461 : ¬ 294461 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 294461 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp294509 : Nat.Prime 294509 := by norm_num
theorem hc1294509 : (K28Cubic.c1 : ZMod 294509) ≠ 0 := by decide
theorem hpExp294509 : ¬ 294509 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 294509 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp294523 : Nat.Prime 294523 := by norm_num
theorem hc1294523 : (K28Cubic.c1 : ZMod 294523) ≠ 0 := by decide
theorem hpExp294523 : ¬ 294523 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 294523 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp294529 : Nat.Prime 294529 := by norm_num
theorem hc1294529 : (K28Cubic.c1 : ZMod 294529) ≠ 0 := by decide
theorem hpExp294529 : ¬ 294529 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 294529 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp294551 : Nat.Prime 294551 := by norm_num
theorem hc1294551 : (K28Cubic.c1 : ZMod 294551) ≠ 0 := by decide
theorem hpExp294551 : ¬ 294551 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 294551 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp294641 : Nat.Prime 294641 := by norm_num
theorem hc1294641 : (K28Cubic.c1 : ZMod 294641) ≠ 0 := by decide
theorem hpExp294641 : ¬ 294641 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 294641 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp294647 : Nat.Prime 294647 := by norm_num
theorem hc1294647 : (K28Cubic.c1 : ZMod 294647) ≠ 0 := by decide
theorem hpExp294647 : ¬ 294647 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 294647 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp294673 : Nat.Prime 294673 := by norm_num
theorem hc1294673 : (K28Cubic.c1 : ZMod 294673) ≠ 0 := by decide
theorem hpExp294673 : ¬ 294673 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 294673 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp294731 : Nat.Prime 294731 := by norm_num
theorem hc1294731 : (K28Cubic.c1 : ZMod 294731) ≠ 0 := by decide
theorem hpExp294731 : ¬ 294731 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 294731 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp294751 : Nat.Prime 294751 := by norm_num
theorem hc1294751 : (K28Cubic.c1 : ZMod 294751) ≠ 0 := by decide
theorem hpExp294751 : ¬ 294751 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 294751 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp294761 : Nat.Prime 294761 := by norm_num
theorem hc1294761 : (K28Cubic.c1 : ZMod 294761) ≠ 0 := by decide
theorem hpExp294761 : ¬ 294761 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 294761 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp294773 : Nat.Prime 294773 := by norm_num
theorem hc1294773 : (K28Cubic.c1 : ZMod 294773) ≠ 0 := by decide
theorem hpExp294773 : ¬ 294773 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 294773 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp294781 : Nat.Prime 294781 := by norm_num
theorem hc1294781 : (K28Cubic.c1 : ZMod 294781) ≠ 0 := by decide
theorem hpExp294781 : ¬ 294781 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 294781 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp294793 : Nat.Prime 294793 := by norm_num
theorem hc1294793 : (K28Cubic.c1 : ZMod 294793) ≠ 0 := by decide
theorem hpExp294793 : ¬ 294793 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 294793 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp294799 : Nat.Prime 294799 := by norm_num
theorem hc1294799 : (K28Cubic.c1 : ZMod 294799) ≠ 0 := by decide
theorem hpExp294799 : ¬ 294799 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 294799 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp294809 : Nat.Prime 294809 := by norm_num
theorem hc1294809 : (K28Cubic.c1 : ZMod 294809) ≠ 0 := by decide
theorem hpExp294809 : ¬ 294809 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 294809 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp294821 : Nat.Prime 294821 := by norm_num
theorem hc1294821 : (K28Cubic.c1 : ZMod 294821) ≠ 0 := by decide
theorem hpExp294821 : ¬ 294821 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 294821 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp294859 : Nat.Prime 294859 := by norm_num
theorem hc1294859 : (K28Cubic.c1 : ZMod 294859) ≠ 0 := by decide
theorem hpExp294859 : ¬ 294859 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 294859 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp294887 : Nat.Prime 294887 := by norm_num
theorem hc1294887 : (K28Cubic.c1 : ZMod 294887) ≠ 0 := by decide
theorem hpExp294887 : ¬ 294887 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 294887 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp294893 : Nat.Prime 294893 := by norm_num
theorem hc1294893 : (K28Cubic.c1 : ZMod 294893) ≠ 0 := by decide
theorem hpExp294893 : ¬ 294893 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 294893 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp294911 : Nat.Prime 294911 := by norm_num
theorem hc1294911 : (K28Cubic.c1 : ZMod 294911) ≠ 0 := by decide
theorem hpExp294911 : ¬ 294911 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 294911 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp294923 : Nat.Prime 294923 := by norm_num
theorem hc1294923 : (K28Cubic.c1 : ZMod 294923) ≠ 0 := by decide
theorem hpExp294923 : ¬ 294923 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 294923 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp294947 : Nat.Prime 294947 := by norm_num
theorem hc1294947 : (K28Cubic.c1 : ZMod 294947) ≠ 0 := by decide
theorem hpExp294947 : ¬ 294947 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 294947 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp294949 : Nat.Prime 294949 := by norm_num
theorem hc1294949 : (K28Cubic.c1 : ZMod 294949) ≠ 0 := by decide
theorem hpExp294949 : ¬ 294949 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 294949 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp294953 : Nat.Prime 294953 := by norm_num
theorem hc1294953 : (K28Cubic.c1 : ZMod 294953) ≠ 0 := by decide
theorem hpExp294953 : ¬ 294953 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 294953 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp294979 : Nat.Prime 294979 := by norm_num
theorem hc1294979 : (K28Cubic.c1 : ZMod 294979) ≠ 0 := by decide
theorem hpExp294979 : ¬ 294979 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 294979 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp294989 : Nat.Prime 294989 := by norm_num
theorem hc1294989 : (K28Cubic.c1 : ZMod 294989) ≠ 0 := by decide
theorem hpExp294989 : ¬ 294989 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 294989 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block25344

/-- Raw-root certificates 25344 through 25599; original columns are stored explicitly. -/
def cert25344 : Fin 256 → RootCert := ![
  { original := ⟨25361, by norm_num⟩, p := 291367, hp := Block25344.hp291367, r := 113253, t := 173530, hrt := by decide, hc1 := Block25344.hc1291367, hpExp := Block25344.hpExp291367, ht := by decide },
  { original := ⟨25362, by norm_num⟩, p := 291367, hp := Block25344.hp291367, r := 120546, t := 109744, hrt := by decide, hc1 := Block25344.hc1291367, hpExp := Block25344.hpExp291367, ht := by decide },
  { original := ⟨25363, by norm_num⟩, p := 291371, hp := Block25344.hp291371, r := 103919, t := 58617, hrt := by decide, hc1 := Block25344.hc1291371, hpExp := Block25344.hpExp291371, ht := by decide },
  { original := ⟨25364, by norm_num⟩, p := 291373, hp := Block25344.hp291373, r := 10534, t := 160877, hrt := by decide, hc1 := Block25344.hc1291373, hpExp := Block25344.hpExp291373, ht := by decide },
  { original := ⟨25365, by norm_num⟩, p := 291373, hp := Block25344.hp291373, r := 111765, t := 12423, hrt := by decide, hc1 := Block25344.hc1291373, hpExp := Block25344.hpExp291373, ht := by decide },
  { original := ⟨25366, by norm_num⟩, p := 291373, hp := Block25344.hp291373, r := 138800, t := 118073, hrt := by decide, hc1 := Block25344.hc1291373, hpExp := Block25344.hpExp291373, ht := by decide },
  { original := ⟨25367, by norm_num⟩, p := 291439, hp := Block25344.hp291439, r := 20900, t := 156244, hrt := by decide, hc1 := Block25344.hc1291439, hpExp := Block25344.hpExp291439, ht := by decide },
  { original := ⟨25368, by norm_num⟩, p := 291457, hp := Block25344.hp291457, r := 106424, t := 88173, hrt := by decide, hc1 := Block25344.hc1291457, hpExp := Block25344.hpExp291457, ht := by decide },
  { original := ⟨25369, by norm_num⟩, p := 291481, hp := Block25344.hp291481, r := 125783, t := 118923, hrt := by decide, hc1 := Block25344.hc1291481, hpExp := Block25344.hpExp291481, ht := by decide },
  { original := ⟨25370, by norm_num⟩, p := 291491, hp := Block25344.hp291491, r := 60074, t := 252154, hrt := by decide, hc1 := Block25344.hc1291491, hpExp := Block25344.hpExp291491, ht := by decide },
  { original := ⟨25371, by norm_num⟩, p := 291491, hp := Block25344.hp291491, r := 66968, t := 239257, hrt := by decide, hc1 := Block25344.hc1291491, hpExp := Block25344.hpExp291491, ht := by decide },
  { original := ⟨25372, by norm_num⟩, p := 291491, hp := Block25344.hp291491, r := 131877, t := 91571, hrt := by decide, hc1 := Block25344.hc1291491, hpExp := Block25344.hpExp291491, ht := by decide },
  { original := ⟨25373, by norm_num⟩, p := 291521, hp := Block25344.hp291521, r := 272853, t := 218676, hrt := by decide, hc1 := Block25344.hc1291521, hpExp := Block25344.hpExp291521, ht := by decide },
  { original := ⟨25374, by norm_num⟩, p := 291539, hp := Block25344.hp291539, r := 143571, t := 261104, hrt := by decide, hc1 := Block25344.hc1291539, hpExp := Block25344.hpExp291539, ht := by decide },
  { original := ⟨25375, by norm_num⟩, p := 291547, hp := Block25344.hp291547, r := 41163, t := 66307, hrt := by decide, hc1 := Block25344.hc1291547, hpExp := Block25344.hpExp291547, ht := by decide },
  { original := ⟨25376, by norm_num⟩, p := 291559, hp := Block25344.hp291559, r := 245114, t := 110553, hrt := by decide, hc1 := Block25344.hc1291559, hpExp := Block25344.hpExp291559, ht := by decide },
  { original := ⟨25377, by norm_num⟩, p := 291569, hp := Block25344.hp291569, r := 290242, t := 217866, hrt := by decide, hc1 := Block25344.hc1291569, hpExp := Block25344.hpExp291569, ht := by decide },
  { original := ⟨25378, by norm_num⟩, p := 291619, hp := Block25344.hp291619, r := 133345, t := 128511, hrt := by decide, hc1 := Block25344.hc1291619, hpExp := Block25344.hpExp291619, ht := by decide },
  { original := ⟨25379, by norm_num⟩, p := 291649, hp := Block25344.hp291649, r := 65875, t := 34639, hrt := by decide, hc1 := Block25344.hc1291649, hpExp := Block25344.hpExp291649, ht := by decide },
  { original := ⟨25380, by norm_num⟩, p := 291649, hp := Block25344.hp291649, r := 103747, t := 239452, hrt := by decide, hc1 := Block25344.hc1291649, hpExp := Block25344.hpExp291649, ht := by decide },
  { original := ⟨25381, by norm_num⟩, p := 291649, hp := Block25344.hp291649, r := 267090, t := 17558, hrt := by decide, hc1 := Block25344.hc1291649, hpExp := Block25344.hpExp291649, ht := by decide },
  { original := ⟨25382, by norm_num⟩, p := 291677, hp := Block25344.hp291677, r := 189695, t := 57449, hrt := by decide, hc1 := Block25344.hc1291677, hpExp := Block25344.hpExp291677, ht := by decide },
  { original := ⟨25383, by norm_num⟩, p := 291689, hp := Block25344.hp291689, r := 276270, t := 278065, hrt := by decide, hc1 := Block25344.hc1291689, hpExp := Block25344.hpExp291689, ht := by decide },
  { original := ⟨25384, by norm_num⟩, p := 291691, hp := Block25344.hp291691, r := 49292, t := 62927, hrt := by decide, hc1 := Block25344.hc1291691, hpExp := Block25344.hpExp291691, ht := by decide },
  { original := ⟨25385, by norm_num⟩, p := 291701, hp := Block25344.hp291701, r := 78652, t := 8362, hrt := by decide, hc1 := Block25344.hc1291701, hpExp := Block25344.hpExp291701, ht := by decide },
  { original := ⟨25386, by norm_num⟩, p := 291701, hp := Block25344.hp291701, r := 186505, t := 110713, hrt := by decide, hc1 := Block25344.hc1291701, hpExp := Block25344.hpExp291701, ht := by decide },
  { original := ⟨25387, by norm_num⟩, p := 291701, hp := Block25344.hp291701, r := 203678, t := 172626, hrt := by decide, hc1 := Block25344.hc1291701, hpExp := Block25344.hpExp291701, ht := by decide },
  { original := ⟨25388, by norm_num⟩, p := 291721, hp := Block25344.hp291721, r := 62502, t := 206062, hrt := by decide, hc1 := Block25344.hc1291721, hpExp := Block25344.hpExp291721, ht := by decide },
  { original := ⟨25389, by norm_num⟩, p := 291727, hp := Block25344.hp291727, r := 174802, t := 114452, hrt := by decide, hc1 := Block25344.hc1291727, hpExp := Block25344.hpExp291727, ht := by decide },
  { original := ⟨25390, by norm_num⟩, p := 291751, hp := Block25344.hp291751, r := 181223, t := 14490, hrt := by decide, hc1 := Block25344.hc1291751, hpExp := Block25344.hpExp291751, ht := by decide },
  { original := ⟨25391, by norm_num⟩, p := 291751, hp := Block25344.hp291751, r := 198040, t := 67467, hrt := by decide, hc1 := Block25344.hc1291751, hpExp := Block25344.hpExp291751, ht := by decide },
  { original := ⟨25392, by norm_num⟩, p := 291751, hp := Block25344.hp291751, r := 221401, t := 209794, hrt := by decide, hc1 := Block25344.hc1291751, hpExp := Block25344.hpExp291751, ht := by decide },
  { original := ⟨25393, by norm_num⟩, p := 291779, hp := Block25344.hp291779, r := 140996, t := 190581, hrt := by decide, hc1 := Block25344.hc1291779, hpExp := Block25344.hpExp291779, ht := by decide },
  { original := ⟨25394, by norm_num⟩, p := 291791, hp := Block25344.hp291791, r := 29317, t := 80707, hrt := by decide, hc1 := Block25344.hc1291791, hpExp := Block25344.hpExp291791, ht := by decide },
  { original := ⟨25395, by norm_num⟩, p := 291829, hp := Block25344.hp291829, r := 237662, t := 179520, hrt := by decide, hc1 := Block25344.hc1291829, hpExp := Block25344.hpExp291829, ht := by decide },
  { original := ⟨25396, by norm_num⟩, p := 291833, hp := Block25344.hp291833, r := 12696, t := 209723, hrt := by decide, hc1 := Block25344.hc1291833, hpExp := Block25344.hpExp291833, ht := by decide },
  { original := ⟨25397, by norm_num⟩, p := 291833, hp := Block25344.hp291833, r := 38513, t := 49912, hrt := by decide, hc1 := Block25344.hc1291833, hpExp := Block25344.hpExp291833, ht := by decide },
  { original := ⟨25398, by norm_num⟩, p := 291833, hp := Block25344.hp291833, r := 252477, t := 32198, hrt := by decide, hc1 := Block25344.hc1291833, hpExp := Block25344.hpExp291833, ht := by decide },
  { original := ⟨25399, by norm_num⟩, p := 291853, hp := Block25344.hp291853, r := 108941, t := 246440, hrt := by decide, hc1 := Block25344.hc1291853, hpExp := Block25344.hpExp291853, ht := by decide },
  { original := ⟨25400, by norm_num⟩, p := 291857, hp := Block25344.hp291857, r := 112736, t := 121106, hrt := by decide, hc1 := Block25344.hc1291857, hpExp := Block25344.hpExp291857, ht := by decide },
  { original := ⟨25401, by norm_num⟩, p := 291857, hp := Block25344.hp291857, r := 173527, t := 107789, hrt := by decide, hc1 := Block25344.hc1291857, hpExp := Block25344.hpExp291857, ht := by decide },
  { original := ⟨25402, by norm_num⟩, p := 291857, hp := Block25344.hp291857, r := 231978, t := 62962, hrt := by decide, hc1 := Block25344.hc1291857, hpExp := Block25344.hpExp291857, ht := by decide },
  { original := ⟨25403, by norm_num⟩, p := 291869, hp := Block25344.hp291869, r := 972, t := 180034, hrt := by decide, hc1 := Block25344.hc1291869, hpExp := Block25344.hpExp291869, ht := by decide },
  { original := ⟨25404, by norm_num⟩, p := 291877, hp := Block25344.hp291877, r := 243447, t := 113178, hrt := by decide, hc1 := Block25344.hc1291877, hpExp := Block25344.hpExp291877, ht := by decide },
  { original := ⟨25405, by norm_num⟩, p := 291901, hp := Block25344.hp291901, r := 118956, t := 11233, hrt := by decide, hc1 := Block25344.hc1291901, hpExp := Block25344.hpExp291901, ht := by decide },
  { original := ⟨25406, by norm_num⟩, p := 291971, hp := Block25344.hp291971, r := 120391, t := 151503, hrt := by decide, hc1 := Block25344.hc1291971, hpExp := Block25344.hpExp291971, ht := by decide },
  { original := ⟨25407, by norm_num⟩, p := 291971, hp := Block25344.hp291971, r := 185650, t := 86487, hrt := by decide, hc1 := Block25344.hc1291971, hpExp := Block25344.hpExp291971, ht := by decide },
  { original := ⟨25408, by norm_num⟩, p := 291971, hp := Block25344.hp291971, r := 220460, t := 53981, hrt := by decide, hc1 := Block25344.hc1291971, hpExp := Block25344.hpExp291971, ht := by decide },
  { original := ⟨25409, by norm_num⟩, p := 291983, hp := Block25344.hp291983, r := 49887, t := 165997, hrt := by decide, hc1 := Block25344.hc1291983, hpExp := Block25344.hpExp291983, ht := by decide },
  { original := ⟨25410, by norm_num⟩, p := 291997, hp := Block25344.hp291997, r := 31644, t := 11782, hrt := by decide, hc1 := Block25344.hc1291997, hpExp := Block25344.hpExp291997, ht := by decide },
  { original := ⟨25411, by norm_num⟩, p := 291997, hp := Block25344.hp291997, r := 44018, t := 173136, hrt := by decide, hc1 := Block25344.hc1291997, hpExp := Block25344.hpExp291997, ht := by decide },
  { original := ⟨25412, by norm_num⟩, p := 291997, hp := Block25344.hp291997, r := 81150, t := 107079, hrt := by decide, hc1 := Block25344.hc1291997, hpExp := Block25344.hpExp291997, ht := by decide },
  { original := ⟨25413, by norm_num⟩, p := 292021, hp := Block25344.hp292021, r := 117622, t := 196253, hrt := by decide, hc1 := Block25344.hc1292021, hpExp := Block25344.hpExp292021, ht := by decide },
  { original := ⟨25414, by norm_num⟩, p := 292027, hp := Block25344.hp292027, r := 231272, t := 238352, hrt := by decide, hc1 := Block25344.hc1292027, hpExp := Block25344.hpExp292027, ht := by decide },
  { original := ⟨25415, by norm_num⟩, p := 292027, hp := Block25344.hp292027, r := 233667, t := 37922, hrt := by decide, hc1 := Block25344.hc1292027, hpExp := Block25344.hpExp292027, ht := by decide },
  { original := ⟨25416, by norm_num⟩, p := 292027, hp := Block25344.hp292027, r := 240350, t := 15753, hrt := by decide, hc1 := Block25344.hc1292027, hpExp := Block25344.hpExp292027, ht := by decide },
  { original := ⟨25417, by norm_num⟩, p := 292069, hp := Block25344.hp292069, r := 230242, t := 186131, hrt := by decide, hc1 := Block25344.hc1292069, hpExp := Block25344.hpExp292069, ht := by decide },
  { original := ⟨25418, by norm_num⟩, p := 292079, hp := Block25344.hp292079, r := 183540, t := 185502, hrt := by decide, hc1 := Block25344.hc1292079, hpExp := Block25344.hpExp292079, ht := by decide },
  { original := ⟨25419, by norm_num⟩, p := 292091, hp := Block25344.hp292091, r := 62685, t := 221784, hrt := by decide, hc1 := Block25344.hc1292091, hpExp := Block25344.hpExp292091, ht := by decide },
  { original := ⟨25420, by norm_num⟩, p := 292093, hp := Block25344.hp292093, r := 111014, t := 167276, hrt := by decide, hc1 := Block25344.hc1292093, hpExp := Block25344.hpExp292093, ht := by decide },
  { original := ⟨25421, by norm_num⟩, p := 292133, hp := Block25344.hp292133, r := 274997, t := 270815, hrt := by decide, hc1 := Block25344.hc1292133, hpExp := Block25344.hpExp292133, ht := by decide },
  { original := ⟨25422, by norm_num⟩, p := 292141, hp := Block25344.hp292141, r := 206504, t := 50181, hrt := by decide, hc1 := Block25344.hc1292141, hpExp := Block25344.hpExp292141, ht := by decide },
  { original := ⟨25423, by norm_num⟩, p := 292157, hp := Block25344.hp292157, r := 99828, t := 39837, hrt := by decide, hc1 := Block25344.hc1292157, hpExp := Block25344.hpExp292157, ht := by decide },
  { original := ⟨25424, by norm_num⟩, p := 292181, hp := Block25344.hp292181, r := 48418, t := 241076, hrt := by decide, hc1 := Block25344.hc1292181, hpExp := Block25344.hpExp292181, ht := by decide },
  { original := ⟨25425, by norm_num⟩, p := 292181, hp := Block25344.hp292181, r := 64724, t := 60131, hrt := by decide, hc1 := Block25344.hc1292181, hpExp := Block25344.hpExp292181, ht := by decide },
  { original := ⟨25426, by norm_num⟩, p := 292181, hp := Block25344.hp292181, r := 249512, t := 283155, hrt := by decide, hc1 := Block25344.hc1292181, hpExp := Block25344.hpExp292181, ht := by decide },
  { original := ⟨25427, by norm_num⟩, p := 292183, hp := Block25344.hp292183, r := 89150, t := 27537, hrt := by decide, hc1 := Block25344.hc1292183, hpExp := Block25344.hpExp292183, ht := by decide },
  { original := ⟨25428, by norm_num⟩, p := 292223, hp := Block25344.hp292223, r := 75472, t := 173801, hrt := by decide, hc1 := Block25344.hc1292223, hpExp := Block25344.hpExp292223, ht := by decide },
  { original := ⟨25429, by norm_num⟩, p := 292231, hp := Block25344.hp292231, r := 85901, t := 271461, hrt := by decide, hc1 := Block25344.hc1292231, hpExp := Block25344.hpExp292231, ht := by decide },
  { original := ⟨25430, by norm_num⟩, p := 292241, hp := Block25344.hp292241, r := 209003, t := 182469, hrt := by decide, hc1 := Block25344.hc1292241, hpExp := Block25344.hpExp292241, ht := by decide },
  { original := ⟨25431, by norm_num⟩, p := 292283, hp := Block25344.hp292283, r := 87522, t := 14635, hrt := by decide, hc1 := Block25344.hc1292283, hpExp := Block25344.hpExp292283, ht := by decide },
  { original := ⟨25432, by norm_num⟩, p := 292363, hp := Block25344.hp292363, r := 124792, t := 227206, hrt := by decide, hc1 := Block25344.hc1292363, hpExp := Block25344.hpExp292363, ht := by decide },
  { original := ⟨25433, by norm_num⟩, p := 292367, hp := Block25344.hp292367, r := 23184, t := 64099, hrt := by decide, hc1 := Block25344.hc1292367, hpExp := Block25344.hpExp292367, ht := by decide },
  { original := ⟨25434, by norm_num⟩, p := 292469, hp := Block25344.hp292469, r := 274112, t := 109333, hrt := by decide, hc1 := Block25344.hc1292469, hpExp := Block25344.hpExp292469, ht := by decide },
  { original := ⟨25435, by norm_num⟩, p := 292471, hp := Block25344.hp292471, r := 131762, t := 120261, hrt := by decide, hc1 := Block25344.hc1292471, hpExp := Block25344.hpExp292471, ht := by decide },
  { original := ⟨25436, by norm_num⟩, p := 292477, hp := Block25344.hp292477, r := 9079, t := 263629, hrt := by decide, hc1 := Block25344.hc1292477, hpExp := Block25344.hpExp292477, ht := by decide },
  { original := ⟨25437, by norm_num⟩, p := 292483, hp := Block25344.hp292483, r := 202974, t := 137742, hrt := by decide, hc1 := Block25344.hc1292483, hpExp := Block25344.hpExp292483, ht := by decide },
  { original := ⟨25438, by norm_num⟩, p := 292517, hp := Block25344.hp292517, r := 267587, t := 131989, hrt := by decide, hc1 := Block25344.hc1292517, hpExp := Block25344.hpExp292517, ht := by decide },
  { original := ⟨25439, by norm_num⟩, p := 292531, hp := Block25344.hp292531, r := 263133, t := 54086, hrt := by decide, hc1 := Block25344.hc1292531, hpExp := Block25344.hpExp292531, ht := by decide },
  { original := ⟨25440, by norm_num⟩, p := 292541, hp := Block25344.hp292541, r := 205577, t := 170851, hrt := by decide, hc1 := Block25344.hc1292541, hpExp := Block25344.hpExp292541, ht := by decide },
  { original := ⟨25441, by norm_num⟩, p := 292549, hp := Block25344.hp292549, r := 85854, t := 235922, hrt := by decide, hc1 := Block25344.hc1292549, hpExp := Block25344.hpExp292549, ht := by decide },
  { original := ⟨25442, by norm_num⟩, p := 292561, hp := Block25344.hp292561, r := 254458, t := 96432, hrt := by decide, hc1 := Block25344.hc1292561, hpExp := Block25344.hpExp292561, ht := by decide },
  { original := ⟨25443, by norm_num⟩, p := 292573, hp := Block25344.hp292573, r := 70487, t := 271038, hrt := by decide, hc1 := Block25344.hc1292573, hpExp := Block25344.hpExp292573, ht := by decide },
  { original := ⟨25444, by norm_num⟩, p := 292601, hp := Block25344.hp292601, r := 109892, t := 128290, hrt := by decide, hc1 := Block25344.hc1292601, hpExp := Block25344.hpExp292601, ht := by decide },
  { original := ⟨25445, by norm_num⟩, p := 292631, hp := Block25344.hp292631, r := 252407, t := 58959, hrt := by decide, hc1 := Block25344.hc1292631, hpExp := Block25344.hpExp292631, ht := by decide },
  { original := ⟨25446, by norm_num⟩, p := 292661, hp := Block25344.hp292661, r := 249014, t := 16560, hrt := by decide, hc1 := Block25344.hc1292661, hpExp := Block25344.hpExp292661, ht := by decide },
  { original := ⟨25447, by norm_num⟩, p := 292667, hp := Block25344.hp292667, r := 23649, t := 93102, hrt := by decide, hc1 := Block25344.hc1292667, hpExp := Block25344.hpExp292667, ht := by decide },
  { original := ⟨25448, by norm_num⟩, p := 292667, hp := Block25344.hp292667, r := 124350, t := 234608, hrt := by decide, hc1 := Block25344.hc1292667, hpExp := Block25344.hpExp292667, ht := by decide },
  { original := ⟨25449, by norm_num⟩, p := 292667, hp := Block25344.hp292667, r := 173374, t := 257624, hrt := by decide, hc1 := Block25344.hc1292667, hpExp := Block25344.hpExp292667, ht := by decide },
  { original := ⟨25450, by norm_num⟩, p := 292679, hp := Block25344.hp292679, r := 169194, t := 261491, hrt := by decide, hc1 := Block25344.hc1292679, hpExp := Block25344.hpExp292679, ht := by decide },
  { original := ⟨25451, by norm_num⟩, p := 292693, hp := Block25344.hp292693, r := 193960, t := 83397, hrt := by decide, hc1 := Block25344.hc1292693, hpExp := Block25344.hpExp292693, ht := by decide },
  { original := ⟨25452, by norm_num⟩, p := 292703, hp := Block25344.hp292703, r := 155198, t := 56617, hrt := by decide, hc1 := Block25344.hc1292703, hpExp := Block25344.hpExp292703, ht := by decide },
  { original := ⟨25453, by norm_num⟩, p := 292703, hp := Block25344.hp292703, r := 186602, t := 64921, hrt := by decide, hc1 := Block25344.hc1292703, hpExp := Block25344.hpExp292703, ht := by decide },
  { original := ⟨25454, by norm_num⟩, p := 292703, hp := Block25344.hp292703, r := 288924, t := 171165, hrt := by decide, hc1 := Block25344.hc1292703, hpExp := Block25344.hpExp292703, ht := by decide },
  { original := ⟨25455, by norm_num⟩, p := 292717, hp := Block25344.hp292717, r := 61153, t := 54005, hrt := by decide, hc1 := Block25344.hc1292717, hpExp := Block25344.hpExp292717, ht := by decide },
  { original := ⟨25456, by norm_num⟩, p := 292717, hp := Block25344.hp292717, r := 76477, t := 173685, hrt := by decide, hc1 := Block25344.hc1292717, hpExp := Block25344.hpExp292717, ht := by decide },
  { original := ⟨25457, by norm_num⟩, p := 292717, hp := Block25344.hp292717, r := 272847, t := 65027, hrt := by decide, hc1 := Block25344.hc1292717, hpExp := Block25344.hpExp292717, ht := by decide },
  { original := ⟨25458, by norm_num⟩, p := 292727, hp := Block25344.hp292727, r := 126009, t := 127701, hrt := by decide, hc1 := Block25344.hc1292727, hpExp := Block25344.hpExp292727, ht := by decide },
  { original := ⟨25459, by norm_num⟩, p := 292777, hp := Block25344.hp292777, r := 28972, t := 88932, hrt := by decide, hc1 := Block25344.hc1292777, hpExp := Block25344.hpExp292777, ht := by decide },
  { original := ⟨25460, by norm_num⟩, p := 292801, hp := Block25344.hp292801, r := 72090, t := 154489, hrt := by decide, hc1 := Block25344.hc1292801, hpExp := Block25344.hpExp292801, ht := by decide },
  { original := ⟨25461, by norm_num⟩, p := 292801, hp := Block25344.hp292801, r := 77739, t := 59494, hrt := by decide, hc1 := Block25344.hc1292801, hpExp := Block25344.hpExp292801, ht := by decide },
  { original := ⟨25462, by norm_num⟩, p := 292801, hp := Block25344.hp292801, r := 244161, t := 78818, hrt := by decide, hc1 := Block25344.hc1292801, hpExp := Block25344.hpExp292801, ht := by decide },
  { original := ⟨25463, by norm_num⟩, p := 292807, hp := Block25344.hp292807, r := 24997, t := 199052, hrt := by decide, hc1 := Block25344.hc1292807, hpExp := Block25344.hpExp292807, ht := by decide },
  { original := ⟨25464, by norm_num⟩, p := 292807, hp := Block25344.hp292807, r := 160228, t := 131924, hrt := by decide, hc1 := Block25344.hc1292807, hpExp := Block25344.hpExp292807, ht := by decide },
  { original := ⟨25465, by norm_num⟩, p := 292807, hp := Block25344.hp292807, r := 194283, t := 254638, hrt := by decide, hc1 := Block25344.hc1292807, hpExp := Block25344.hpExp292807, ht := by decide },
  { original := ⟨25466, by norm_num⟩, p := 292819, hp := Block25344.hp292819, r := 211914, t := 29240, hrt := by decide, hc1 := Block25344.hc1292819, hpExp := Block25344.hpExp292819, ht := by decide },
  { original := ⟨25467, by norm_num⟩, p := 292837, hp := Block25344.hp292837, r := 208981, t := 191328, hrt := by decide, hc1 := Block25344.hc1292837, hpExp := Block25344.hpExp292837, ht := by decide },
  { original := ⟨25468, by norm_num⟩, p := 292841, hp := Block25344.hp292841, r := 43190, t := 235650, hrt := by decide, hc1 := Block25344.hc1292841, hpExp := Block25344.hpExp292841, ht := by decide },
  { original := ⟨25469, by norm_num⟩, p := 292867, hp := Block25344.hp292867, r := 40821, t := 144340, hrt := by decide, hc1 := Block25344.hc1292867, hpExp := Block25344.hpExp292867, ht := by decide },
  { original := ⟨25470, by norm_num⟩, p := 292879, hp := Block25344.hp292879, r := 49787, t := 196414, hrt := by decide, hc1 := Block25344.hc1292879, hpExp := Block25344.hpExp292879, ht := by decide },
  { original := ⟨25471, by norm_num⟩, p := 292969, hp := Block25344.hp292969, r := 9026, t := 74388, hrt := by decide, hc1 := Block25344.hc1292969, hpExp := Block25344.hpExp292969, ht := by decide },
  { original := ⟨25472, by norm_num⟩, p := 292969, hp := Block25344.hp292969, r := 201472, t := 182191, hrt := by decide, hc1 := Block25344.hc1292969, hpExp := Block25344.hpExp292969, ht := by decide },
  { original := ⟨25473, by norm_num⟩, p := 292969, hp := Block25344.hp292969, r := 263453, t := 36390, hrt := by decide, hc1 := Block25344.hc1292969, hpExp := Block25344.hpExp292969, ht := by decide },
  { original := ⟨25474, by norm_num⟩, p := 292973, hp := Block25344.hp292973, r := 258439, t := 264162, hrt := by decide, hc1 := Block25344.hc1292973, hpExp := Block25344.hpExp292973, ht := by decide },
  { original := ⟨25475, by norm_num⟩, p := 292979, hp := Block25344.hp292979, r := 50034, t := 118613, hrt := by decide, hc1 := Block25344.hc1292979, hpExp := Block25344.hpExp292979, ht := by decide },
  { original := ⟨25476, by norm_num⟩, p := 292993, hp := Block25344.hp292993, r := 51147, t := 146300, hrt := by decide, hc1 := Block25344.hc1292993, hpExp := Block25344.hpExp292993, ht := by decide },
  { original := ⟨25477, by norm_num⟩, p := 293021, hp := Block25344.hp293021, r := 113921, t := 276208, hrt := by decide, hc1 := Block25344.hc1293021, hpExp := Block25344.hpExp293021, ht := by decide },
  { original := ⟨25478, by norm_num⟩, p := 293071, hp := Block25344.hp293071, r := 152932, t := 230945, hrt := by decide, hc1 := Block25344.hc1293071, hpExp := Block25344.hpExp293071, ht := by decide },
  { original := ⟨25479, by norm_num⟩, p := 293081, hp := Block25344.hp293081, r := 136882, t := 168895, hrt := by decide, hc1 := Block25344.hc1293081, hpExp := Block25344.hpExp293081, ht := by decide },
  { original := ⟨25480, by norm_num⟩, p := 293087, hp := Block25344.hp293087, r := 282118, t := 106785, hrt := by decide, hc1 := Block25344.hc1293087, hpExp := Block25344.hpExp293087, ht := by decide },
  { original := ⟨25481, by norm_num⟩, p := 293093, hp := Block25344.hp293093, r := 262083, t := 54776, hrt := by decide, hc1 := Block25344.hc1293093, hpExp := Block25344.hpExp293093, ht := by decide },
  { original := ⟨25482, by norm_num⟩, p := 293099, hp := Block25344.hp293099, r := 65718, t := 59411, hrt := by decide, hc1 := Block25344.hc1293099, hpExp := Block25344.hpExp293099, ht := by decide },
  { original := ⟨25483, by norm_num⟩, p := 293123, hp := Block25344.hp293123, r := 150706, t := 287657, hrt := by decide, hc1 := Block25344.hc1293123, hpExp := Block25344.hpExp293123, ht := by decide },
  { original := ⟨25484, by norm_num⟩, p := 293129, hp := Block25344.hp293129, r := 73093, t := 271983, hrt := by decide, hc1 := Block25344.hc1293129, hpExp := Block25344.hpExp293129, ht := by decide },
  { original := ⟨25485, by norm_num⟩, p := 293129, hp := Block25344.hp293129, r := 157811, t := 141829, hrt := by decide, hc1 := Block25344.hc1293129, hpExp := Block25344.hpExp293129, ht := by decide },
  { original := ⟨25486, by norm_num⟩, p := 293129, hp := Block25344.hp293129, r := 199916, t := 172446, hrt := by decide, hc1 := Block25344.hc1293129, hpExp := Block25344.hpExp293129, ht := by decide },
  { original := ⟨25487, by norm_num⟩, p := 293147, hp := Block25344.hp293147, r := 12455, t := 249683, hrt := by decide, hc1 := Block25344.hc1293147, hpExp := Block25344.hpExp293147, ht := by decide },
  { original := ⟨25488, by norm_num⟩, p := 293147, hp := Block25344.hp293147, r := 116362, t := 288171, hrt := by decide, hc1 := Block25344.hc1293147, hpExp := Block25344.hpExp293147, ht := by decide },
  { original := ⟨25489, by norm_num⟩, p := 293147, hp := Block25344.hp293147, r := 118963, t := 48440, hrt := by decide, hc1 := Block25344.hc1293147, hpExp := Block25344.hpExp293147, ht := by decide },
  { original := ⟨25490, by norm_num⟩, p := 293149, hp := Block25344.hp293149, r := 38647, t := 56, hrt := by decide, hc1 := Block25344.hc1293149, hpExp := Block25344.hpExp293149, ht := by decide },
  { original := ⟨25491, by norm_num⟩, p := 293173, hp := Block25344.hp293173, r := 172323, t := 178738, hrt := by decide, hc1 := Block25344.hc1293173, hpExp := Block25344.hpExp293173, ht := by decide },
  { original := ⟨25492, by norm_num⟩, p := 293179, hp := Block25344.hp293179, r := 47971, t := 240010, hrt := by decide, hc1 := Block25344.hc1293179, hpExp := Block25344.hpExp293179, ht := by decide },
  { original := ⟨25493, by norm_num⟩, p := 293201, hp := Block25344.hp293201, r := 66548, t := 266621, hrt := by decide, hc1 := Block25344.hc1293201, hpExp := Block25344.hpExp293201, ht := by decide },
  { original := ⟨25494, by norm_num⟩, p := 293207, hp := Block25344.hp293207, r := 19489, t := 202693, hrt := by decide, hc1 := Block25344.hc1293207, hpExp := Block25344.hpExp293207, ht := by decide },
  { original := ⟨25495, by norm_num⟩, p := 293213, hp := Block25344.hp293213, r := 224590, t := 204869, hrt := by decide, hc1 := Block25344.hc1293213, hpExp := Block25344.hpExp293213, ht := by decide },
  { original := ⟨25496, by norm_num⟩, p := 293221, hp := Block25344.hp293221, r := 180388, t := 81752, hrt := by decide, hc1 := Block25344.hc1293221, hpExp := Block25344.hpExp293221, ht := by decide },
  { original := ⟨25497, by norm_num⟩, p := 293257, hp := Block25344.hp293257, r := 164885, t := 6995, hrt := by decide, hc1 := Block25344.hc1293257, hpExp := Block25344.hpExp293257, ht := by decide },
  { original := ⟨25498, by norm_num⟩, p := 293261, hp := Block25344.hp293261, r := 229659, t := 103719, hrt := by decide, hc1 := Block25344.hc1293261, hpExp := Block25344.hpExp293261, ht := by decide },
  { original := ⟨25499, by norm_num⟩, p := 293263, hp := Block25344.hp293263, r := 11810, t := 6738, hrt := by decide, hc1 := Block25344.hc1293263, hpExp := Block25344.hpExp293263, ht := by decide },
  { original := ⟨25500, by norm_num⟩, p := 293263, hp := Block25344.hp293263, r := 185937, t := 21129, hrt := by decide, hc1 := Block25344.hc1293263, hpExp := Block25344.hpExp293263, ht := by decide },
  { original := ⟨25501, by norm_num⟩, p := 293263, hp := Block25344.hp293263, r := 254821, t := 265396, hrt := by decide, hc1 := Block25344.hc1293263, hpExp := Block25344.hpExp293263, ht := by decide },
  { original := ⟨25502, by norm_num⟩, p := 293269, hp := Block25344.hp293269, r := 235184, t := 106856, hrt := by decide, hc1 := Block25344.hc1293269, hpExp := Block25344.hpExp293269, ht := by decide },
  { original := ⟨25503, by norm_num⟩, p := 293311, hp := Block25344.hp293311, r := 151465, t := 138360, hrt := by decide, hc1 := Block25344.hc1293311, hpExp := Block25344.hpExp293311, ht := by decide },
  { original := ⟨25504, by norm_num⟩, p := 293329, hp := Block25344.hp293329, r := 223257, t := 165299, hrt := by decide, hc1 := Block25344.hc1293329, hpExp := Block25344.hpExp293329, ht := by decide },
  { original := ⟨25505, by norm_num⟩, p := 293339, hp := Block25344.hp293339, r := 277647, t := 233535, hrt := by decide, hc1 := Block25344.hc1293339, hpExp := Block25344.hpExp293339, ht := by decide },
  { original := ⟨25506, by norm_num⟩, p := 293351, hp := Block25344.hp293351, r := 264555, t := 214815, hrt := by decide, hc1 := Block25344.hc1293351, hpExp := Block25344.hpExp293351, ht := by decide },
  { original := ⟨25507, by norm_num⟩, p := 293357, hp := Block25344.hp293357, r := 9795, t := 100444, hrt := by decide, hc1 := Block25344.hc1293357, hpExp := Block25344.hpExp293357, ht := by decide },
  { original := ⟨25508, by norm_num⟩, p := 293357, hp := Block25344.hp293357, r := 94114, t := 204333, hrt := by decide, hc1 := Block25344.hc1293357, hpExp := Block25344.hpExp293357, ht := by decide },
  { original := ⟨25509, by norm_num⟩, p := 293357, hp := Block25344.hp293357, r := 103129, t := 281937, hrt := by decide, hc1 := Block25344.hc1293357, hpExp := Block25344.hpExp293357, ht := by decide },
  { original := ⟨25510, by norm_num⟩, p := 293399, hp := Block25344.hp293399, r := 268354, t := 209646, hrt := by decide, hc1 := Block25344.hc1293399, hpExp := Block25344.hpExp293399, ht := by decide },
  { original := ⟨25511, by norm_num⟩, p := 293413, hp := Block25344.hp293413, r := 272629, t := 277915, hrt := by decide, hc1 := Block25344.hc1293413, hpExp := Block25344.hpExp293413, ht := by decide },
  { original := ⟨25512, by norm_num⟩, p := 293431, hp := Block25344.hp293431, r := 142441, t := 52201, hrt := by decide, hc1 := Block25344.hc1293431, hpExp := Block25344.hpExp293431, ht := by decide },
  { original := ⟨25513, by norm_num⟩, p := 293441, hp := Block25344.hp293441, r := 40300, t := 31390, hrt := by decide, hc1 := Block25344.hc1293441, hpExp := Block25344.hpExp293441, ht := by decide },
  { original := ⟨25514, by norm_num⟩, p := 293441, hp := Block25344.hp293441, r := 102827, t := 202960, hrt := by decide, hc1 := Block25344.hc1293441, hpExp := Block25344.hpExp293441, ht := by decide },
  { original := ⟨25515, by norm_num⟩, p := 293441, hp := Block25344.hp293441, r := 164086, t := 59091, hrt := by decide, hc1 := Block25344.hc1293441, hpExp := Block25344.hpExp293441, ht := by decide },
  { original := ⟨25516, by norm_num⟩, p := 293467, hp := Block25344.hp293467, r := 105034, t := 275679, hrt := by decide, hc1 := Block25344.hc1293467, hpExp := Block25344.hpExp293467, ht := by decide },
  { original := ⟨25517, by norm_num⟩, p := 293473, hp := Block25344.hp293473, r := 197725, t := 69676, hrt := by decide, hc1 := Block25344.hc1293473, hpExp := Block25344.hpExp293473, ht := by decide },
  { original := ⟨25518, by norm_num⟩, p := 293507, hp := Block25344.hp293507, r := 151351, t := 281431, hrt := by decide, hc1 := Block25344.hc1293507, hpExp := Block25344.hpExp293507, ht := by decide },
  { original := ⟨25519, by norm_num⟩, p := 293677, hp := Block25344.hp293677, r := 23865, t := 285315, hrt := by decide, hc1 := Block25344.hc1293677, hpExp := Block25344.hpExp293677, ht := by decide },
  { original := ⟨25520, by norm_num⟩, p := 293677, hp := Block25344.hp293677, r := 73967, t := 219173, hrt := by decide, hc1 := Block25344.hc1293677, hpExp := Block25344.hpExp293677, ht := by decide },
  { original := ⟨25521, by norm_num⟩, p := 293677, hp := Block25344.hp293677, r := 278648, t := 82866, hrt := by decide, hc1 := Block25344.hc1293677, hpExp := Block25344.hpExp293677, ht := by decide },
  { original := ⟨25522, by norm_num⟩, p := 293681, hp := Block25344.hp293681, r := 246030, t := 156102, hrt := by decide, hc1 := Block25344.hc1293681, hpExp := Block25344.hpExp293681, ht := by decide },
  { original := ⟨25523, by norm_num⟩, p := 293681, hp := Block25344.hp293681, r := 269054, t := 173208, hrt := by decide, hc1 := Block25344.hc1293681, hpExp := Block25344.hpExp293681, ht := by decide },
  { original := ⟨25524, by norm_num⟩, p := 293681, hp := Block25344.hp293681, r := 278318, t := 258052, hrt := by decide, hc1 := Block25344.hc1293681, hpExp := Block25344.hpExp293681, ht := by decide },
  { original := ⟨25525, by norm_num⟩, p := 293701, hp := Block25344.hp293701, r := 61179, t := 135227, hrt := by decide, hc1 := Block25344.hc1293701, hpExp := Block25344.hpExp293701, ht := by decide },
  { original := ⟨25526, by norm_num⟩, p := 293717, hp := Block25344.hp293717, r := 8612, t := 224203, hrt := by decide, hc1 := Block25344.hc1293717, hpExp := Block25344.hpExp293717, ht := by decide },
  { original := ⟨25527, by norm_num⟩, p := 293717, hp := Block25344.hp293717, r := 34835, t := 222584, hrt := by decide, hc1 := Block25344.hc1293717, hpExp := Block25344.hpExp293717, ht := by decide },
  { original := ⟨25528, by norm_num⟩, p := 293717, hp := Block25344.hp293717, r := 153541, t := 140647, hrt := by decide, hc1 := Block25344.hc1293717, hpExp := Block25344.hpExp293717, ht := by decide },
  { original := ⟨25529, by norm_num⟩, p := 293767, hp := Block25344.hp293767, r := 239966, t := 199133, hrt := by decide, hc1 := Block25344.hc1293767, hpExp := Block25344.hpExp293767, ht := by decide },
  { original := ⟨25530, by norm_num⟩, p := 293773, hp := Block25344.hp293773, r := 100942, t := 86073, hrt := by decide, hc1 := Block25344.hc1293773, hpExp := Block25344.hpExp293773, ht := by decide },
  { original := ⟨25531, by norm_num⟩, p := 293803, hp := Block25344.hp293803, r := 191573, t := 42108, hrt := by decide, hc1 := Block25344.hc1293803, hpExp := Block25344.hpExp293803, ht := by decide },
  { original := ⟨25532, by norm_num⟩, p := 293827, hp := Block25344.hp293827, r := 5670, t := 110018, hrt := by decide, hc1 := Block25344.hc1293827, hpExp := Block25344.hpExp293827, ht := by decide },
  { original := ⟨25533, by norm_num⟩, p := 293831, hp := Block25344.hp293831, r := 267086, t := 282270, hrt := by decide, hc1 := Block25344.hc1293831, hpExp := Block25344.hpExp293831, ht := by decide },
  { original := ⟨25534, by norm_num⟩, p := 293861, hp := Block25344.hp293861, r := 222698, t := 264623, hrt := by decide, hc1 := Block25344.hc1293861, hpExp := Block25344.hpExp293861, ht := by decide },
  { original := ⟨25535, by norm_num⟩, p := 293863, hp := Block25344.hp293863, r := 144046, t := 272027, hrt := by decide, hc1 := Block25344.hc1293863, hpExp := Block25344.hpExp293863, ht := by decide },
  { original := ⟨25536, by norm_num⟩, p := 293863, hp := Block25344.hp293863, r := 165386, t := 138879, hrt := by decide, hc1 := Block25344.hc1293863, hpExp := Block25344.hpExp293863, ht := by decide },
  { original := ⟨25537, by norm_num⟩, p := 293863, hp := Block25344.hp293863, r := 194450, t := 176820, hrt := by decide, hc1 := Block25344.hc1293863, hpExp := Block25344.hpExp293863, ht := by decide },
  { original := ⟨25538, by norm_num⟩, p := 293957, hp := Block25344.hp293957, r := 270189, t := 250656, hrt := by decide, hc1 := Block25344.hc1293957, hpExp := Block25344.hpExp293957, ht := by decide },
  { original := ⟨25539, by norm_num⟩, p := 293989, hp := Block25344.hp293989, r := 202561, t := 163326, hrt := by decide, hc1 := Block25344.hc1293989, hpExp := Block25344.hpExp293989, ht := by decide },
  { original := ⟨25540, by norm_num⟩, p := 293999, hp := Block25344.hp293999, r := 35893, t := 220382, hrt := by decide, hc1 := Block25344.hc1293999, hpExp := Block25344.hpExp293999, ht := by decide },
  { original := ⟨25541, by norm_num⟩, p := 294001, hp := Block25344.hp294001, r := 290477, t := 10132, hrt := by decide, hc1 := Block25344.hc1294001, hpExp := Block25344.hpExp294001, ht := by decide },
  { original := ⟨25542, by norm_num⟩, p := 294013, hp := Block25344.hp294013, r := 193842, t := 74489, hrt := by decide, hc1 := Block25344.hc1294013, hpExp := Block25344.hpExp294013, ht := by decide },
  { original := ⟨25543, by norm_num⟩, p := 294023, hp := Block25344.hp294023, r := 119326, t := 113401, hrt := by decide, hc1 := Block25344.hc1294023, hpExp := Block25344.hpExp294023, ht := by decide },
  { original := ⟨25544, by norm_num⟩, p := 294029, hp := Block25344.hp294029, r := 32920, t := 16999, hrt := by decide, hc1 := Block25344.hc1294029, hpExp := Block25344.hpExp294029, ht := by decide },
  { original := ⟨25545, by norm_num⟩, p := 294053, hp := Block25344.hp294053, r := 210362, t := 108514, hrt := by decide, hc1 := Block25344.hc1294053, hpExp := Block25344.hpExp294053, ht := by decide },
  { original := ⟨25546, by norm_num⟩, p := 294059, hp := Block25344.hp294059, r := 232581, t := 117420, hrt := by decide, hc1 := Block25344.hc1294059, hpExp := Block25344.hpExp294059, ht := by decide },
  { original := ⟨25547, by norm_num⟩, p := 294103, hp := Block25344.hp294103, r := 103281, t := 246203, hrt := by decide, hc1 := Block25344.hc1294103, hpExp := Block25344.hpExp294103, ht := by decide },
  { original := ⟨25548, by norm_num⟩, p := 294103, hp := Block25344.hp294103, r := 121987, t := 189243, hrt := by decide, hc1 := Block25344.hc1294103, hpExp := Block25344.hpExp294103, ht := by decide },
  { original := ⟨25549, by norm_num⟩, p := 294103, hp := Block25344.hp294103, r := 209012, t := 152760, hrt := by decide, hc1 := Block25344.hc1294103, hpExp := Block25344.hpExp294103, ht := by decide },
  { original := ⟨25550, by norm_num⟩, p := 294167, hp := Block25344.hp294167, r := 213038, t := 235332, hrt := by decide, hc1 := Block25344.hc1294167, hpExp := Block25344.hpExp294167, ht := by decide },
  { original := ⟨25551, by norm_num⟩, p := 294211, hp := Block25344.hp294211, r := 20868, t := 39899, hrt := by decide, hc1 := Block25344.hc1294211, hpExp := Block25344.hpExp294211, ht := by decide },
  { original := ⟨25552, by norm_num⟩, p := 294211, hp := Block25344.hp294211, r := 38243, t := 98800, hrt := by decide, hc1 := Block25344.hc1294211, hpExp := Block25344.hpExp294211, ht := by decide },
  { original := ⟨25553, by norm_num⟩, p := 294211, hp := Block25344.hp294211, r := 218364, t := 155512, hrt := by decide, hc1 := Block25344.hc1294211, hpExp := Block25344.hpExp294211, ht := by decide },
  { original := ⟨25554, by norm_num⟩, p := 294227, hp := Block25344.hp294227, r := 214598, t := 217472, hrt := by decide, hc1 := Block25344.hc1294227, hpExp := Block25344.hpExp294227, ht := by decide },
  { original := ⟨25555, by norm_num⟩, p := 294241, hp := Block25344.hp294241, r := 164053, t := 33932, hrt := by decide, hc1 := Block25344.hc1294241, hpExp := Block25344.hpExp294241, ht := by decide },
  { original := ⟨25556, by norm_num⟩, p := 294251, hp := Block25344.hp294251, r := 66488, t := 290870, hrt := by decide, hc1 := Block25344.hc1294251, hpExp := Block25344.hpExp294251, ht := by decide },
  { original := ⟨25557, by norm_num⟩, p := 294277, hp := Block25344.hp294277, r := 111834, t := 262261, hrt := by decide, hc1 := Block25344.hc1294277, hpExp := Block25344.hpExp294277, ht := by decide },
  { original := ⟨25558, by norm_num⟩, p := 294289, hp := Block25344.hp294289, r := 141418, t := 64372, hrt := by decide, hc1 := Block25344.hc1294289, hpExp := Block25344.hpExp294289, ht := by decide },
  { original := ⟨25559, by norm_num⟩, p := 294317, hp := Block25344.hp294317, r := 16571, t := 81594, hrt := by decide, hc1 := Block25344.hc1294317, hpExp := Block25344.hpExp294317, ht := by decide },
  { original := ⟨25560, by norm_num⟩, p := 294319, hp := Block25344.hp294319, r := 123175, t := 131656, hrt := by decide, hc1 := Block25344.hc1294319, hpExp := Block25344.hpExp294319, ht := by decide },
  { original := ⟨25561, by norm_num⟩, p := 294319, hp := Block25344.hp294319, r := 147352, t := 14619, hrt := by decide, hc1 := Block25344.hc1294319, hpExp := Block25344.hpExp294319, ht := by decide },
  { original := ⟨25562, by norm_num⟩, p := 294319, hp := Block25344.hp294319, r := 261428, t := 148044, hrt := by decide, hc1 := Block25344.hc1294319, hpExp := Block25344.hpExp294319, ht := by decide },
  { original := ⟨25563, by norm_num⟩, p := 294337, hp := Block25344.hp294337, r := 31201, t := 4195, hrt := by decide, hc1 := Block25344.hc1294337, hpExp := Block25344.hpExp294337, ht := by decide },
  { original := ⟨25564, by norm_num⟩, p := 294341, hp := Block25344.hp294341, r := 175912, t := 287971, hrt := by decide, hc1 := Block25344.hc1294341, hpExp := Block25344.hpExp294341, ht := by decide },
  { original := ⟨25565, by norm_num⟩, p := 294347, hp := Block25344.hp294347, r := 192059, t := 25561, hrt := by decide, hc1 := Block25344.hc1294347, hpExp := Block25344.hpExp294347, ht := by decide },
  { original := ⟨25566, by norm_num⟩, p := 294353, hp := Block25344.hp294353, r := 115977, t := 187996, hrt := by decide, hc1 := Block25344.hc1294353, hpExp := Block25344.hpExp294353, ht := by decide },
  { original := ⟨25567, by norm_num⟩, p := 294383, hp := Block25344.hp294383, r := 49895, t := 48634, hrt := by decide, hc1 := Block25344.hc1294383, hpExp := Block25344.hpExp294383, ht := by decide },
  { original := ⟨25568, by norm_num⟩, p := 294383, hp := Block25344.hp294383, r := 107970, t := 126803, hrt := by decide, hc1 := Block25344.hc1294383, hpExp := Block25344.hpExp294383, ht := by decide },
  { original := ⟨25569, by norm_num⟩, p := 294383, hp := Block25344.hp294383, r := 194870, t := 118946, hrt := by decide, hc1 := Block25344.hc1294383, hpExp := Block25344.hpExp294383, ht := by decide },
  { original := ⟨25570, by norm_num⟩, p := 294391, hp := Block25344.hp294391, r := 17257, t := 117474, hrt := by decide, hc1 := Block25344.hc1294391, hpExp := Block25344.hpExp294391, ht := by decide },
  { original := ⟨25571, by norm_num⟩, p := 294439, hp := Block25344.hp294439, r := 285370, t := 13142, hrt := by decide, hc1 := Block25344.hc1294439, hpExp := Block25344.hpExp294439, ht := by decide },
  { original := ⟨25572, by norm_num⟩, p := 294461, hp := Block25344.hp294461, r := 40158, t := 165693, hrt := by decide, hc1 := Block25344.hc1294461, hpExp := Block25344.hpExp294461, ht := by decide },
  { original := ⟨25573, by norm_num⟩, p := 294509, hp := Block25344.hp294509, r := 55912, t := 131306, hrt := by decide, hc1 := Block25344.hc1294509, hpExp := Block25344.hpExp294509, ht := by decide },
  { original := ⟨25574, by norm_num⟩, p := 294509, hp := Block25344.hp294509, r := 162285, t := 206401, hrt := by decide, hc1 := Block25344.hc1294509, hpExp := Block25344.hpExp294509, ht := by decide },
  { original := ⟨25575, by norm_num⟩, p := 294509, hp := Block25344.hp294509, r := 268217, t := 251311, hrt := by decide, hc1 := Block25344.hc1294509, hpExp := Block25344.hpExp294509, ht := by decide },
  { original := ⟨25576, by norm_num⟩, p := 294523, hp := Block25344.hp294523, r := 104659, t := 179800, hrt := by decide, hc1 := Block25344.hc1294523, hpExp := Block25344.hpExp294523, ht := by decide },
  { original := ⟨25577, by norm_num⟩, p := 294529, hp := Block25344.hp294529, r := 61782, t := 30370, hrt := by decide, hc1 := Block25344.hc1294529, hpExp := Block25344.hpExp294529, ht := by decide },
  { original := ⟨25578, by norm_num⟩, p := 294529, hp := Block25344.hp294529, r := 226572, t := 254693, hrt := by decide, hc1 := Block25344.hc1294529, hpExp := Block25344.hpExp294529, ht := by decide },
  { original := ⟨25579, by norm_num⟩, p := 294529, hp := Block25344.hp294529, r := 268018, t := 9466, hrt := by decide, hc1 := Block25344.hc1294529, hpExp := Block25344.hpExp294529, ht := by decide },
  { original := ⟨25580, by norm_num⟩, p := 294551, hp := Block25344.hp294551, r := 235507, t := 284921, hrt := by decide, hc1 := Block25344.hc1294551, hpExp := Block25344.hpExp294551, ht := by decide },
  { original := ⟨25581, by norm_num⟩, p := 294641, hp := Block25344.hp294641, r := 109018, t := 30235, hrt := by decide, hc1 := Block25344.hc1294641, hpExp := Block25344.hpExp294641, ht := by decide },
  { original := ⟨25582, by norm_num⟩, p := 294647, hp := Block25344.hp294647, r := 179882, t := 49357, hrt := by decide, hc1 := Block25344.hc1294647, hpExp := Block25344.hpExp294647, ht := by decide },
  { original := ⟨25583, by norm_num⟩, p := 294673, hp := Block25344.hp294673, r := 266806, t := 83244, hrt := by decide, hc1 := Block25344.hc1294673, hpExp := Block25344.hpExp294673, ht := by decide },
  { original := ⟨25584, by norm_num⟩, p := 294731, hp := Block25344.hp294731, r := 651, t := 190161, hrt := by decide, hc1 := Block25344.hc1294731, hpExp := Block25344.hpExp294731, ht := by decide },
  { original := ⟨25585, by norm_num⟩, p := 294751, hp := Block25344.hp294751, r := 291615, t := 183813, hrt := by decide, hc1 := Block25344.hc1294751, hpExp := Block25344.hpExp294751, ht := by decide },
  { original := ⟨25586, by norm_num⟩, p := 294761, hp := Block25344.hp294761, r := 28297, t := 110968, hrt := by decide, hc1 := Block25344.hc1294761, hpExp := Block25344.hpExp294761, ht := by decide },
  { original := ⟨25587, by norm_num⟩, p := 294761, hp := Block25344.hp294761, r := 64337, t := 89730, hrt := by decide, hc1 := Block25344.hc1294761, hpExp := Block25344.hpExp294761, ht := by decide },
  { original := ⟨25588, by norm_num⟩, p := 294761, hp := Block25344.hp294761, r := 225641, t := 94063, hrt := by decide, hc1 := Block25344.hc1294761, hpExp := Block25344.hpExp294761, ht := by decide },
  { original := ⟨25589, by norm_num⟩, p := 294773, hp := Block25344.hp294773, r := 197490, t := 174387, hrt := by decide, hc1 := Block25344.hc1294773, hpExp := Block25344.hpExp294773, ht := by decide },
  { original := ⟨25590, by norm_num⟩, p := 294781, hp := Block25344.hp294781, r := 56928, t := 232028, hrt := by decide, hc1 := Block25344.hc1294781, hpExp := Block25344.hpExp294781, ht := by decide },
  { original := ⟨25591, by norm_num⟩, p := 294793, hp := Block25344.hp294793, r := 91777, t := 267854, hrt := by decide, hc1 := Block25344.hc1294793, hpExp := Block25344.hpExp294793, ht := by decide },
  { original := ⟨25592, by norm_num⟩, p := 294799, hp := Block25344.hp294799, r := 106687, t := 276473, hrt := by decide, hc1 := Block25344.hc1294799, hpExp := Block25344.hpExp294799, ht := by decide },
  { original := ⟨25593, by norm_num⟩, p := 294809, hp := Block25344.hp294809, r := 80131, t := 24014, hrt := by decide, hc1 := Block25344.hc1294809, hpExp := Block25344.hpExp294809, ht := by decide },
  { original := ⟨25594, by norm_num⟩, p := 294821, hp := Block25344.hp294821, r := 22291, t := 165496, hrt := by decide, hc1 := Block25344.hc1294821, hpExp := Block25344.hpExp294821, ht := by decide },
  { original := ⟨25595, by norm_num⟩, p := 294821, hp := Block25344.hp294821, r := 66438, t := 62782, hrt := by decide, hc1 := Block25344.hc1294821, hpExp := Block25344.hpExp294821, ht := by decide },
  { original := ⟨25596, by norm_num⟩, p := 294821, hp := Block25344.hp294821, r := 179034, t := 66543, hrt := by decide, hc1 := Block25344.hc1294821, hpExp := Block25344.hpExp294821, ht := by decide },
  { original := ⟨25597, by norm_num⟩, p := 294859, hp := Block25344.hp294859, r := 237250, t := 241179, hrt := by decide, hc1 := Block25344.hc1294859, hpExp := Block25344.hpExp294859, ht := by decide },
  { original := ⟨25598, by norm_num⟩, p := 294887, hp := Block25344.hp294887, r := 24795, t := 221869, hrt := by decide, hc1 := Block25344.hc1294887, hpExp := Block25344.hpExp294887, ht := by decide },
  { original := ⟨25599, by norm_num⟩, p := 294887, hp := Block25344.hp294887, r := 98963, t := 171721, hrt := by decide, hc1 := Block25344.hc1294887, hpExp := Block25344.hpExp294887, ht := by decide },
  { original := ⟨25600, by norm_num⟩, p := 294887, hp := Block25344.hp294887, r := 200406, t := 196184, hrt := by decide, hc1 := Block25344.hc1294887, hpExp := Block25344.hpExp294887, ht := by decide },
  { original := ⟨25601, by norm_num⟩, p := 294893, hp := Block25344.hp294893, r := 8562, t := 278987, hrt := by decide, hc1 := Block25344.hc1294893, hpExp := Block25344.hpExp294893, ht := by decide },
  { original := ⟨25602, by norm_num⟩, p := 294893, hp := Block25344.hp294893, r := 235999, t := 246068, hrt := by decide, hc1 := Block25344.hc1294893, hpExp := Block25344.hpExp294893, ht := by decide },
  { original := ⟨25603, by norm_num⟩, p := 294893, hp := Block25344.hp294893, r := 249424, t := 64731, hrt := by decide, hc1 := Block25344.hc1294893, hpExp := Block25344.hpExp294893, ht := by decide },
  { original := ⟨25604, by norm_num⟩, p := 294911, hp := Block25344.hp294911, r := 262432, t := 30686, hrt := by decide, hc1 := Block25344.hc1294911, hpExp := Block25344.hpExp294911, ht := by decide },
  { original := ⟨25605, by norm_num⟩, p := 294923, hp := Block25344.hp294923, r := 259529, t := 129416, hrt := by decide, hc1 := Block25344.hc1294923, hpExp := Block25344.hpExp294923, ht := by decide },
  { original := ⟨25606, by norm_num⟩, p := 294947, hp := Block25344.hp294947, r := 162644, t := 139163, hrt := by decide, hc1 := Block25344.hc1294947, hpExp := Block25344.hpExp294947, ht := by decide },
  { original := ⟨25607, by norm_num⟩, p := 294949, hp := Block25344.hp294949, r := 32241, t := 77913, hrt := by decide, hc1 := Block25344.hc1294949, hpExp := Block25344.hpExp294949, ht := by decide },
  { original := ⟨25608, by norm_num⟩, p := 294949, hp := Block25344.hp294949, r := 173145, t := 12661, hrt := by decide, hc1 := Block25344.hc1294949, hpExp := Block25344.hpExp294949, ht := by decide },
  { original := ⟨25609, by norm_num⟩, p := 294949, hp := Block25344.hp294949, r := 195591, t := 204375, hrt := by decide, hc1 := Block25344.hc1294949, hpExp := Block25344.hpExp294949, ht := by decide },
  { original := ⟨25610, by norm_num⟩, p := 294953, hp := Block25344.hp294953, r := 144430, t := 254403, hrt := by decide, hc1 := Block25344.hc1294953, hpExp := Block25344.hpExp294953, ht := by decide },
  { original := ⟨25611, by norm_num⟩, p := 294953, hp := Block25344.hp294953, r := 261249, t := 67568, hrt := by decide, hc1 := Block25344.hc1294953, hpExp := Block25344.hpExp294953, ht := by decide },
  { original := ⟨25612, by norm_num⟩, p := 294953, hp := Block25344.hp294953, r := 282867, t := 267935, hrt := by decide, hc1 := Block25344.hc1294953, hpExp := Block25344.hpExp294953, ht := by decide },
  { original := ⟨25613, by norm_num⟩, p := 294979, hp := Block25344.hp294979, r := 20276, t := 198094, hrt := by decide, hc1 := Block25344.hc1294979, hpExp := Block25344.hpExp294979, ht := by decide },
  { original := ⟨25614, by norm_num⟩, p := 294979, hp := Block25344.hp294979, r := 206640, t := 227097, hrt := by decide, hc1 := Block25344.hc1294979, hpExp := Block25344.hpExp294979, ht := by decide },
  { original := ⟨25615, by norm_num⟩, p := 294979, hp := Block25344.hp294979, r := 263684, t := 164767, hrt := by decide, hc1 := Block25344.hc1294979, hpExp := Block25344.hpExp294979, ht := by decide },
  { original := ⟨25616, by norm_num⟩, p := 294989, hp := Block25344.hp294989, r := 124443, t := 211757, hrt := by decide, hc1 := Block25344.hc1294989, hpExp := Block25344.hpExp294989, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime25344 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert25344 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert25344_original : CertSeq 25344 cert25344 := by intro i; fin_cases i <;> rfl

theorem cert25344_rawRoot (i : Fin 256) : rawEval (cert25344 i).p (cert25344 i).r = 0 := by
  exact cert_rawRoot (cert25344 i)

@[simp] theorem prime25344_absNorm (i : Fin 256) :
    (prime25344 i).asIdeal.absNorm = (cert25344 i).p := by
  simp [prime25344]

@[simp] theorem prime25344_inertiaDeg (i : Fin 256) :
    (prime25344 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime25344]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert25344_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert25344_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime25344_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime25344_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
