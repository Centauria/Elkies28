import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block48896
theorem hp598229 : Nat.Prime 598229 := by norm_num
theorem hc1598229 : (K28Cubic.c1 : ZMod 598229) ≠ 0 := by decide
theorem hpExp598229 : ¬ 598229 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 598229 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp598261 : Nat.Prime 598261 := by norm_num
theorem hc1598261 : (K28Cubic.c1 : ZMod 598261) ≠ 0 := by decide
theorem hpExp598261 : ¬ 598261 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 598261 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp598303 : Nat.Prime 598303 := by norm_num
theorem hc1598303 : (K28Cubic.c1 : ZMod 598303) ≠ 0 := by decide
theorem hpExp598303 : ¬ 598303 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 598303 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp598333 : Nat.Prime 598333 := by norm_num
theorem hc1598333 : (K28Cubic.c1 : ZMod 598333) ≠ 0 := by decide
theorem hpExp598333 : ¬ 598333 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 598333 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp598369 : Nat.Prime 598369 := by norm_num
theorem hc1598369 : (K28Cubic.c1 : ZMod 598369) ≠ 0 := by decide
theorem hpExp598369 : ¬ 598369 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 598369 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp598379 : Nat.Prime 598379 := by norm_num
theorem hc1598379 : (K28Cubic.c1 : ZMod 598379) ≠ 0 := by decide
theorem hpExp598379 : ¬ 598379 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 598379 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp598427 : Nat.Prime 598427 := by norm_num
theorem hc1598427 : (K28Cubic.c1 : ZMod 598427) ≠ 0 := by decide
theorem hpExp598427 : ¬ 598427 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 598427 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp598439 : Nat.Prime 598439 := by norm_num
theorem hc1598439 : (K28Cubic.c1 : ZMod 598439) ≠ 0 := by decide
theorem hpExp598439 : ¬ 598439 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 598439 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp598457 : Nat.Prime 598457 := by norm_num
theorem hc1598457 : (K28Cubic.c1 : ZMod 598457) ≠ 0 := by decide
theorem hpExp598457 : ¬ 598457 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 598457 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp598463 : Nat.Prime 598463 := by norm_num
theorem hc1598463 : (K28Cubic.c1 : ZMod 598463) ≠ 0 := by decide
theorem hpExp598463 : ¬ 598463 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 598463 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp598487 : Nat.Prime 598487 := by norm_num
theorem hc1598487 : (K28Cubic.c1 : ZMod 598487) ≠ 0 := by decide
theorem hpExp598487 : ¬ 598487 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 598487 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp598489 : Nat.Prime 598489 := by norm_num
theorem hc1598489 : (K28Cubic.c1 : ZMod 598489) ≠ 0 := by decide
theorem hpExp598489 : ¬ 598489 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 598489 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp598541 : Nat.Prime 598541 := by norm_num
theorem hc1598541 : (K28Cubic.c1 : ZMod 598541) ≠ 0 := by decide
theorem hpExp598541 : ¬ 598541 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 598541 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp598571 : Nat.Prime 598571 := by norm_num
theorem hc1598571 : (K28Cubic.c1 : ZMod 598571) ≠ 0 := by decide
theorem hpExp598571 : ¬ 598571 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 598571 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp598643 : Nat.Prime 598643 := by norm_num
theorem hc1598643 : (K28Cubic.c1 : ZMod 598643) ≠ 0 := by decide
theorem hpExp598643 : ¬ 598643 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 598643 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp598649 : Nat.Prime 598649 := by norm_num
theorem hc1598649 : (K28Cubic.c1 : ZMod 598649) ≠ 0 := by decide
theorem hpExp598649 : ¬ 598649 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 598649 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp598651 : Nat.Prime 598651 := by norm_num
theorem hc1598651 : (K28Cubic.c1 : ZMod 598651) ≠ 0 := by decide
theorem hpExp598651 : ¬ 598651 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 598651 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp598681 : Nat.Prime 598681 := by norm_num
theorem hc1598681 : (K28Cubic.c1 : ZMod 598681) ≠ 0 := by decide
theorem hpExp598681 : ¬ 598681 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 598681 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp598711 : Nat.Prime 598711 := by norm_num
theorem hc1598711 : (K28Cubic.c1 : ZMod 598711) ≠ 0 := by decide
theorem hpExp598711 : ¬ 598711 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 598711 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp598721 : Nat.Prime 598721 := by norm_num
theorem hc1598721 : (K28Cubic.c1 : ZMod 598721) ≠ 0 := by decide
theorem hpExp598721 : ¬ 598721 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 598721 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp598727 : Nat.Prime 598727 := by norm_num
theorem hc1598727 : (K28Cubic.c1 : ZMod 598727) ≠ 0 := by decide
theorem hpExp598727 : ¬ 598727 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 598727 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp598777 : Nat.Prime 598777 := by norm_num
theorem hc1598777 : (K28Cubic.c1 : ZMod 598777) ≠ 0 := by decide
theorem hpExp598777 : ¬ 598777 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 598777 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp598783 : Nat.Prime 598783 := by norm_num
theorem hc1598783 : (K28Cubic.c1 : ZMod 598783) ≠ 0 := by decide
theorem hpExp598783 : ¬ 598783 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 598783 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp598789 : Nat.Prime 598789 := by norm_num
theorem hc1598789 : (K28Cubic.c1 : ZMod 598789) ≠ 0 := by decide
theorem hpExp598789 : ¬ 598789 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 598789 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp598817 : Nat.Prime 598817 := by norm_num
theorem hc1598817 : (K28Cubic.c1 : ZMod 598817) ≠ 0 := by decide
theorem hpExp598817 : ¬ 598817 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 598817 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp598841 : Nat.Prime 598841 := by norm_num
theorem hc1598841 : (K28Cubic.c1 : ZMod 598841) ≠ 0 := by decide
theorem hpExp598841 : ¬ 598841 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 598841 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp598853 : Nat.Prime 598853 := by norm_num
theorem hc1598853 : (K28Cubic.c1 : ZMod 598853) ≠ 0 := by decide
theorem hpExp598853 : ¬ 598853 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 598853 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp598891 : Nat.Prime 598891 := by norm_num
theorem hc1598891 : (K28Cubic.c1 : ZMod 598891) ≠ 0 := by decide
theorem hpExp598891 : ¬ 598891 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 598891 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp598903 : Nat.Prime 598903 := by norm_num
theorem hc1598903 : (K28Cubic.c1 : ZMod 598903) ≠ 0 := by decide
theorem hpExp598903 : ¬ 598903 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 598903 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp598931 : Nat.Prime 598931 := by norm_num
theorem hc1598931 : (K28Cubic.c1 : ZMod 598931) ≠ 0 := by decide
theorem hpExp598931 : ¬ 598931 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 598931 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp598963 : Nat.Prime 598963 := by norm_num
theorem hc1598963 : (K28Cubic.c1 : ZMod 598963) ≠ 0 := by decide
theorem hpExp598963 : ¬ 598963 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 598963 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp598973 : Nat.Prime 598973 := by norm_num
theorem hc1598973 : (K28Cubic.c1 : ZMod 598973) ≠ 0 := by decide
theorem hpExp598973 : ¬ 598973 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 598973 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp598981 : Nat.Prime 598981 := by norm_num
theorem hc1598981 : (K28Cubic.c1 : ZMod 598981) ≠ 0 := by decide
theorem hpExp598981 : ¬ 598981 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 598981 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp599003 : Nat.Prime 599003 := by norm_num
theorem hc1599003 : (K28Cubic.c1 : ZMod 599003) ≠ 0 := by decide
theorem hpExp599003 : ¬ 599003 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 599003 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp599021 : Nat.Prime 599021 := by norm_num
theorem hc1599021 : (K28Cubic.c1 : ZMod 599021) ≠ 0 := by decide
theorem hpExp599021 : ¬ 599021 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 599021 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp599023 : Nat.Prime 599023 := by norm_num
theorem hc1599023 : (K28Cubic.c1 : ZMod 599023) ≠ 0 := by decide
theorem hpExp599023 : ¬ 599023 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 599023 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp599069 : Nat.Prime 599069 := by norm_num
theorem hc1599069 : (K28Cubic.c1 : ZMod 599069) ≠ 0 := by decide
theorem hpExp599069 : ¬ 599069 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 599069 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp599087 : Nat.Prime 599087 := by norm_num
theorem hc1599087 : (K28Cubic.c1 : ZMod 599087) ≠ 0 := by decide
theorem hpExp599087 : ¬ 599087 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 599087 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp599117 : Nat.Prime 599117 := by norm_num
theorem hc1599117 : (K28Cubic.c1 : ZMod 599117) ≠ 0 := by decide
theorem hpExp599117 : ¬ 599117 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 599117 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp599149 : Nat.Prime 599149 := by norm_num
theorem hc1599149 : (K28Cubic.c1 : ZMod 599149) ≠ 0 := by decide
theorem hpExp599149 : ¬ 599149 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 599149 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp599191 : Nat.Prime 599191 := by norm_num
theorem hc1599191 : (K28Cubic.c1 : ZMod 599191) ≠ 0 := by decide
theorem hpExp599191 : ¬ 599191 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 599191 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp599213 : Nat.Prime 599213 := by norm_num
theorem hc1599213 : (K28Cubic.c1 : ZMod 599213) ≠ 0 := by decide
theorem hpExp599213 : ¬ 599213 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 599213 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp599231 : Nat.Prime 599231 := by norm_num
theorem hc1599231 : (K28Cubic.c1 : ZMod 599231) ≠ 0 := by decide
theorem hpExp599231 : ¬ 599231 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 599231 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp599251 : Nat.Prime 599251 := by norm_num
theorem hc1599251 : (K28Cubic.c1 : ZMod 599251) ≠ 0 := by decide
theorem hpExp599251 : ¬ 599251 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 599251 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp599281 : Nat.Prime 599281 := by norm_num
theorem hc1599281 : (K28Cubic.c1 : ZMod 599281) ≠ 0 := by decide
theorem hpExp599281 : ¬ 599281 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 599281 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp599303 : Nat.Prime 599303 := by norm_num
theorem hc1599303 : (K28Cubic.c1 : ZMod 599303) ≠ 0 := by decide
theorem hpExp599303 : ¬ 599303 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 599303 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp599309 : Nat.Prime 599309 := by norm_num
theorem hc1599309 : (K28Cubic.c1 : ZMod 599309) ≠ 0 := by decide
theorem hpExp599309 : ¬ 599309 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 599309 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp599341 : Nat.Prime 599341 := by norm_num
theorem hc1599341 : (K28Cubic.c1 : ZMod 599341) ≠ 0 := by decide
theorem hpExp599341 : ¬ 599341 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 599341 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp599353 : Nat.Prime 599353 := by norm_num
theorem hc1599353 : (K28Cubic.c1 : ZMod 599353) ≠ 0 := by decide
theorem hpExp599353 : ¬ 599353 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 599353 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp599359 : Nat.Prime 599359 := by norm_num
theorem hc1599359 : (K28Cubic.c1 : ZMod 599359) ≠ 0 := by decide
theorem hpExp599359 : ¬ 599359 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 599359 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp599371 : Nat.Prime 599371 := by norm_num
theorem hc1599371 : (K28Cubic.c1 : ZMod 599371) ≠ 0 := by decide
theorem hpExp599371 : ¬ 599371 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 599371 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp599383 : Nat.Prime 599383 := by norm_num
theorem hc1599383 : (K28Cubic.c1 : ZMod 599383) ≠ 0 := by decide
theorem hpExp599383 : ¬ 599383 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 599383 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp599413 : Nat.Prime 599413 := by norm_num
theorem hc1599413 : (K28Cubic.c1 : ZMod 599413) ≠ 0 := by decide
theorem hpExp599413 : ¬ 599413 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 599413 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp599477 : Nat.Prime 599477 := by norm_num
theorem hc1599477 : (K28Cubic.c1 : ZMod 599477) ≠ 0 := by decide
theorem hpExp599477 : ¬ 599477 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 599477 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp599519 : Nat.Prime 599519 := by norm_num
theorem hc1599519 : (K28Cubic.c1 : ZMod 599519) ≠ 0 := by decide
theorem hpExp599519 : ¬ 599519 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 599519 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp599537 : Nat.Prime 599537 := by norm_num
theorem hc1599537 : (K28Cubic.c1 : ZMod 599537) ≠ 0 := by decide
theorem hpExp599537 : ¬ 599537 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 599537 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp599551 : Nat.Prime 599551 := by norm_num
theorem hc1599551 : (K28Cubic.c1 : ZMod 599551) ≠ 0 := by decide
theorem hpExp599551 : ¬ 599551 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 599551 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp599561 : Nat.Prime 599561 := by norm_num
theorem hc1599561 : (K28Cubic.c1 : ZMod 599561) ≠ 0 := by decide
theorem hpExp599561 : ¬ 599561 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 599561 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp599591 : Nat.Prime 599591 := by norm_num
theorem hc1599591 : (K28Cubic.c1 : ZMod 599591) ≠ 0 := by decide
theorem hpExp599591 : ¬ 599591 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 599591 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp599597 : Nat.Prime 599597 := by norm_num
theorem hc1599597 : (K28Cubic.c1 : ZMod 599597) ≠ 0 := by decide
theorem hpExp599597 : ¬ 599597 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 599597 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp599603 : Nat.Prime 599603 := by norm_num
theorem hc1599603 : (K28Cubic.c1 : ZMod 599603) ≠ 0 := by decide
theorem hpExp599603 : ¬ 599603 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 599603 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp599611 : Nat.Prime 599611 := by norm_num
theorem hc1599611 : (K28Cubic.c1 : ZMod 599611) ≠ 0 := by decide
theorem hpExp599611 : ¬ 599611 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 599611 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp599623 : Nat.Prime 599623 := by norm_num
theorem hc1599623 : (K28Cubic.c1 : ZMod 599623) ≠ 0 := by decide
theorem hpExp599623 : ¬ 599623 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 599623 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp599629 : Nat.Prime 599629 := by norm_num
theorem hc1599629 : (K28Cubic.c1 : ZMod 599629) ≠ 0 := by decide
theorem hpExp599629 : ¬ 599629 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 599629 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp599663 : Nat.Prime 599663 := by norm_num
theorem hc1599663 : (K28Cubic.c1 : ZMod 599663) ≠ 0 := by decide
theorem hpExp599663 : ¬ 599663 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 599663 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp599699 : Nat.Prime 599699 := by norm_num
theorem hc1599699 : (K28Cubic.c1 : ZMod 599699) ≠ 0 := by decide
theorem hpExp599699 : ¬ 599699 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 599699 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp599713 : Nat.Prime 599713 := by norm_num
theorem hc1599713 : (K28Cubic.c1 : ZMod 599713) ≠ 0 := by decide
theorem hpExp599713 : ¬ 599713 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 599713 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp599719 : Nat.Prime 599719 := by norm_num
theorem hc1599719 : (K28Cubic.c1 : ZMod 599719) ≠ 0 := by decide
theorem hpExp599719 : ¬ 599719 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 599719 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp599741 : Nat.Prime 599741 := by norm_num
theorem hc1599741 : (K28Cubic.c1 : ZMod 599741) ≠ 0 := by decide
theorem hpExp599741 : ¬ 599741 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 599741 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp599779 : Nat.Prime 599779 := by norm_num
theorem hc1599779 : (K28Cubic.c1 : ZMod 599779) ≠ 0 := by decide
theorem hpExp599779 : ¬ 599779 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 599779 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp599783 : Nat.Prime 599783 := by norm_num
theorem hc1599783 : (K28Cubic.c1 : ZMod 599783) ≠ 0 := by decide
theorem hpExp599783 : ¬ 599783 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 599783 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp599803 : Nat.Prime 599803 := by norm_num
theorem hc1599803 : (K28Cubic.c1 : ZMod 599803) ≠ 0 := by decide
theorem hpExp599803 : ¬ 599803 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 599803 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp599831 : Nat.Prime 599831 := by norm_num
theorem hc1599831 : (K28Cubic.c1 : ZMod 599831) ≠ 0 := by decide
theorem hpExp599831 : ¬ 599831 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 599831 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp599869 : Nat.Prime 599869 := by norm_num
theorem hc1599869 : (K28Cubic.c1 : ZMod 599869) ≠ 0 := by decide
theorem hpExp599869 : ¬ 599869 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 599869 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp599899 : Nat.Prime 599899 := by norm_num
theorem hc1599899 : (K28Cubic.c1 : ZMod 599899) ≠ 0 := by decide
theorem hpExp599899 : ¬ 599899 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 599899 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp599939 : Nat.Prime 599939 := by norm_num
theorem hc1599939 : (K28Cubic.c1 : ZMod 599939) ≠ 0 := by decide
theorem hpExp599939 : ¬ 599939 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 599939 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp599959 : Nat.Prime 599959 := by norm_num
theorem hc1599959 : (K28Cubic.c1 : ZMod 599959) ≠ 0 := by decide
theorem hpExp599959 : ¬ 599959 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 599959 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp599983 : Nat.Prime 599983 := by norm_num
theorem hc1599983 : (K28Cubic.c1 : ZMod 599983) ≠ 0 := by decide
theorem hpExp599983 : ¬ 599983 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 599983 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp599993 : Nat.Prime 599993 := by norm_num
theorem hc1599993 : (K28Cubic.c1 : ZMod 599993) ≠ 0 := by decide
theorem hpExp599993 : ¬ 599993 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 599993 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp599999 : Nat.Prime 599999 := by norm_num
theorem hc1599999 : (K28Cubic.c1 : ZMod 599999) ≠ 0 := by decide
theorem hpExp599999 : ¬ 599999 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 599999 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp600043 : Nat.Prime 600043 := by norm_num
theorem hc1600043 : (K28Cubic.c1 : ZMod 600043) ≠ 0 := by decide
theorem hpExp600043 : ¬ 600043 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 600043 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp600053 : Nat.Prime 600053 := by norm_num
theorem hc1600053 : (K28Cubic.c1 : ZMod 600053) ≠ 0 := by decide
theorem hpExp600053 : ¬ 600053 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 600053 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp600071 : Nat.Prime 600071 := by norm_num
theorem hc1600071 : (K28Cubic.c1 : ZMod 600071) ≠ 0 := by decide
theorem hpExp600071 : ¬ 600071 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 600071 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp600073 : Nat.Prime 600073 := by norm_num
theorem hc1600073 : (K28Cubic.c1 : ZMod 600073) ≠ 0 := by decide
theorem hpExp600073 : ¬ 600073 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 600073 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp600101 : Nat.Prime 600101 := by norm_num
theorem hc1600101 : (K28Cubic.c1 : ZMod 600101) ≠ 0 := by decide
theorem hpExp600101 : ¬ 600101 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 600101 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp600167 : Nat.Prime 600167 := by norm_num
theorem hc1600167 : (K28Cubic.c1 : ZMod 600167) ≠ 0 := by decide
theorem hpExp600167 : ¬ 600167 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 600167 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp600169 : Nat.Prime 600169 := by norm_num
theorem hc1600169 : (K28Cubic.c1 : ZMod 600169) ≠ 0 := by decide
theorem hpExp600169 : ¬ 600169 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 600169 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp600217 : Nat.Prime 600217 := by norm_num
theorem hc1600217 : (K28Cubic.c1 : ZMod 600217) ≠ 0 := by decide
theorem hpExp600217 : ¬ 600217 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 600217 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp600221 : Nat.Prime 600221 := by norm_num
theorem hc1600221 : (K28Cubic.c1 : ZMod 600221) ≠ 0 := by decide
theorem hpExp600221 : ¬ 600221 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 600221 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp600233 : Nat.Prime 600233 := by norm_num
theorem hc1600233 : (K28Cubic.c1 : ZMod 600233) ≠ 0 := by decide
theorem hpExp600233 : ¬ 600233 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 600233 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp600239 : Nat.Prime 600239 := by norm_num
theorem hc1600239 : (K28Cubic.c1 : ZMod 600239) ≠ 0 := by decide
theorem hpExp600239 : ¬ 600239 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 600239 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp600241 : Nat.Prime 600241 := by norm_num
theorem hc1600241 : (K28Cubic.c1 : ZMod 600241) ≠ 0 := by decide
theorem hpExp600241 : ¬ 600241 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 600241 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp600247 : Nat.Prime 600247 := by norm_num
theorem hc1600247 : (K28Cubic.c1 : ZMod 600247) ≠ 0 := by decide
theorem hpExp600247 : ¬ 600247 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 600247 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp600269 : Nat.Prime 600269 := by norm_num
theorem hc1600269 : (K28Cubic.c1 : ZMod 600269) ≠ 0 := by decide
theorem hpExp600269 : ¬ 600269 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 600269 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp600289 : Nat.Prime 600289 := by norm_num
theorem hc1600289 : (K28Cubic.c1 : ZMod 600289) ≠ 0 := by decide
theorem hpExp600289 : ¬ 600289 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 600289 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp600293 : Nat.Prime 600293 := by norm_num
theorem hc1600293 : (K28Cubic.c1 : ZMod 600293) ≠ 0 := by decide
theorem hpExp600293 : ¬ 600293 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 600293 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp600307 : Nat.Prime 600307 := by norm_num
theorem hc1600307 : (K28Cubic.c1 : ZMod 600307) ≠ 0 := by decide
theorem hpExp600307 : ¬ 600307 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 600307 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp600317 : Nat.Prime 600317 := by norm_num
theorem hc1600317 : (K28Cubic.c1 : ZMod 600317) ≠ 0 := by decide
theorem hpExp600317 : ¬ 600317 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 600317 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp600371 : Nat.Prime 600371 := by norm_num
theorem hc1600371 : (K28Cubic.c1 : ZMod 600371) ≠ 0 := by decide
theorem hpExp600371 : ¬ 600371 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 600371 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp600407 : Nat.Prime 600407 := by norm_num
theorem hc1600407 : (K28Cubic.c1 : ZMod 600407) ≠ 0 := by decide
theorem hpExp600407 : ¬ 600407 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 600407 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp600421 : Nat.Prime 600421 := by norm_num
theorem hc1600421 : (K28Cubic.c1 : ZMod 600421) ≠ 0 := by decide
theorem hpExp600421 : ¬ 600421 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 600421 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp600433 : Nat.Prime 600433 := by norm_num
theorem hc1600433 : (K28Cubic.c1 : ZMod 600433) ≠ 0 := by decide
theorem hpExp600433 : ¬ 600433 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 600433 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp600449 : Nat.Prime 600449 := by norm_num
theorem hc1600449 : (K28Cubic.c1 : ZMod 600449) ≠ 0 := by decide
theorem hpExp600449 : ¬ 600449 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 600449 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp600451 : Nat.Prime 600451 := by norm_num
theorem hc1600451 : (K28Cubic.c1 : ZMod 600451) ≠ 0 := by decide
theorem hpExp600451 : ¬ 600451 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 600451 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp600463 : Nat.Prime 600463 := by norm_num
theorem hc1600463 : (K28Cubic.c1 : ZMod 600463) ≠ 0 := by decide
theorem hpExp600463 : ¬ 600463 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 600463 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp600487 : Nat.Prime 600487 := by norm_num
theorem hc1600487 : (K28Cubic.c1 : ZMod 600487) ≠ 0 := by decide
theorem hpExp600487 : ¬ 600487 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 600487 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp600529 : Nat.Prime 600529 := by norm_num
theorem hc1600529 : (K28Cubic.c1 : ZMod 600529) ≠ 0 := by decide
theorem hpExp600529 : ¬ 600529 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 600529 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp600557 : Nat.Prime 600557 := by norm_num
theorem hc1600557 : (K28Cubic.c1 : ZMod 600557) ≠ 0 := by decide
theorem hpExp600557 : ¬ 600557 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 600557 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp600569 : Nat.Prime 600569 := by norm_num
theorem hc1600569 : (K28Cubic.c1 : ZMod 600569) ≠ 0 := by decide
theorem hpExp600569 : ¬ 600569 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 600569 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp600577 : Nat.Prime 600577 := by norm_num
theorem hc1600577 : (K28Cubic.c1 : ZMod 600577) ≠ 0 := by decide
theorem hpExp600577 : ¬ 600577 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 600577 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp600601 : Nat.Prime 600601 := by norm_num
theorem hc1600601 : (K28Cubic.c1 : ZMod 600601) ≠ 0 := by decide
theorem hpExp600601 : ¬ 600601 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 600601 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp600631 : Nat.Prime 600631 := by norm_num
theorem hc1600631 : (K28Cubic.c1 : ZMod 600631) ≠ 0 := by decide
theorem hpExp600631 : ¬ 600631 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 600631 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp600659 : Nat.Prime 600659 := by norm_num
theorem hc1600659 : (K28Cubic.c1 : ZMod 600659) ≠ 0 := by decide
theorem hpExp600659 : ¬ 600659 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 600659 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp600673 : Nat.Prime 600673 := by norm_num
theorem hc1600673 : (K28Cubic.c1 : ZMod 600673) ≠ 0 := by decide
theorem hpExp600673 : ¬ 600673 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 600673 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp600701 : Nat.Prime 600701 := by norm_num
theorem hc1600701 : (K28Cubic.c1 : ZMod 600701) ≠ 0 := by decide
theorem hpExp600701 : ¬ 600701 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 600701 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp600703 : Nat.Prime 600703 := by norm_num
theorem hc1600703 : (K28Cubic.c1 : ZMod 600703) ≠ 0 := by decide
theorem hpExp600703 : ¬ 600703 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 600703 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp600727 : Nat.Prime 600727 := by norm_num
theorem hc1600727 : (K28Cubic.c1 : ZMod 600727) ≠ 0 := by decide
theorem hpExp600727 : ¬ 600727 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 600727 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp600857 : Nat.Prime 600857 := by norm_num
theorem hc1600857 : (K28Cubic.c1 : ZMod 600857) ≠ 0 := by decide
theorem hpExp600857 : ¬ 600857 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 600857 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp600877 : Nat.Prime 600877 := by norm_num
theorem hc1600877 : (K28Cubic.c1 : ZMod 600877) ≠ 0 := by decide
theorem hpExp600877 : ¬ 600877 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 600877 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp600881 : Nat.Prime 600881 := by norm_num
theorem hc1600881 : (K28Cubic.c1 : ZMod 600881) ≠ 0 := by decide
theorem hpExp600881 : ¬ 600881 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 600881 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp600931 : Nat.Prime 600931 := by norm_num
theorem hc1600931 : (K28Cubic.c1 : ZMod 600931) ≠ 0 := by decide
theorem hpExp600931 : ¬ 600931 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 600931 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp600947 : Nat.Prime 600947 := by norm_num
theorem hc1600947 : (K28Cubic.c1 : ZMod 600947) ≠ 0 := by decide
theorem hpExp600947 : ¬ 600947 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 600947 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp600949 : Nat.Prime 600949 := by norm_num
theorem hc1600949 : (K28Cubic.c1 : ZMod 600949) ≠ 0 := by decide
theorem hpExp600949 : ¬ 600949 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 600949 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp600959 : Nat.Prime 600959 := by norm_num
theorem hc1600959 : (K28Cubic.c1 : ZMod 600959) ≠ 0 := by decide
theorem hpExp600959 : ¬ 600959 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 600959 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp600961 : Nat.Prime 600961 := by norm_num
theorem hc1600961 : (K28Cubic.c1 : ZMod 600961) ≠ 0 := by decide
theorem hpExp600961 : ¬ 600961 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 600961 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp600973 : Nat.Prime 600973 := by norm_num
theorem hc1600973 : (K28Cubic.c1 : ZMod 600973) ≠ 0 := by decide
theorem hpExp600973 : ¬ 600973 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 600973 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp600979 : Nat.Prime 600979 := by norm_num
theorem hc1600979 : (K28Cubic.c1 : ZMod 600979) ≠ 0 := by decide
theorem hpExp600979 : ¬ 600979 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 600979 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp600983 : Nat.Prime 600983 := by norm_num
theorem hc1600983 : (K28Cubic.c1 : ZMod 600983) ≠ 0 := by decide
theorem hpExp600983 : ¬ 600983 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 600983 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp601039 : Nat.Prime 601039 := by norm_num
theorem hc1601039 : (K28Cubic.c1 : ZMod 601039) ≠ 0 := by decide
theorem hpExp601039 : ¬ 601039 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 601039 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp601061 : Nat.Prime 601061 := by norm_num
theorem hc1601061 : (K28Cubic.c1 : ZMod 601061) ≠ 0 := by decide
theorem hpExp601061 : ¬ 601061 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 601061 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp601079 : Nat.Prime 601079 := by norm_num
theorem hc1601079 : (K28Cubic.c1 : ZMod 601079) ≠ 0 := by decide
theorem hpExp601079 : ¬ 601079 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 601079 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp601127 : Nat.Prime 601127 := by norm_num
theorem hc1601127 : (K28Cubic.c1 : ZMod 601127) ≠ 0 := by decide
theorem hpExp601127 : ¬ 601127 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 601127 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp601147 : Nat.Prime 601147 := by norm_num
theorem hc1601147 : (K28Cubic.c1 : ZMod 601147) ≠ 0 := by decide
theorem hpExp601147 : ¬ 601147 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 601147 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp601187 : Nat.Prime 601187 := by norm_num
theorem hc1601187 : (K28Cubic.c1 : ZMod 601187) ≠ 0 := by decide
theorem hpExp601187 : ¬ 601187 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 601187 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp601189 : Nat.Prime 601189 := by norm_num
theorem hc1601189 : (K28Cubic.c1 : ZMod 601189) ≠ 0 := by decide
theorem hpExp601189 : ¬ 601189 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 601189 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp601207 : Nat.Prime 601207 := by norm_num
theorem hc1601207 : (K28Cubic.c1 : ZMod 601207) ≠ 0 := by decide
theorem hpExp601207 : ¬ 601207 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 601207 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp601219 : Nat.Prime 601219 := by norm_num
theorem hc1601219 : (K28Cubic.c1 : ZMod 601219) ≠ 0 := by decide
theorem hpExp601219 : ¬ 601219 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 601219 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp601231 : Nat.Prime 601231 := by norm_num
theorem hc1601231 : (K28Cubic.c1 : ZMod 601231) ≠ 0 := by decide
theorem hpExp601231 : ¬ 601231 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 601231 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp601241 : Nat.Prime 601241 := by norm_num
theorem hc1601241 : (K28Cubic.c1 : ZMod 601241) ≠ 0 := by decide
theorem hpExp601241 : ¬ 601241 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 601241 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp601247 : Nat.Prime 601247 := by norm_num
theorem hc1601247 : (K28Cubic.c1 : ZMod 601247) ≠ 0 := by decide
theorem hpExp601247 : ¬ 601247 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 601247 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp601283 : Nat.Prime 601283 := by norm_num
theorem hc1601283 : (K28Cubic.c1 : ZMod 601283) ≠ 0 := by decide
theorem hpExp601283 : ¬ 601283 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 601283 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp601319 : Nat.Prime 601319 := by norm_num
theorem hc1601319 : (K28Cubic.c1 : ZMod 601319) ≠ 0 := by decide
theorem hpExp601319 : ¬ 601319 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 601319 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp601333 : Nat.Prime 601333 := by norm_num
theorem hc1601333 : (K28Cubic.c1 : ZMod 601333) ≠ 0 := by decide
theorem hpExp601333 : ¬ 601333 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 601333 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp601357 : Nat.Prime 601357 := by norm_num
theorem hc1601357 : (K28Cubic.c1 : ZMod 601357) ≠ 0 := by decide
theorem hpExp601357 : ¬ 601357 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 601357 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp601379 : Nat.Prime 601379 := by norm_num
theorem hc1601379 : (K28Cubic.c1 : ZMod 601379) ≠ 0 := by decide
theorem hpExp601379 : ¬ 601379 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 601379 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp601411 : Nat.Prime 601411 := by norm_num
theorem hc1601411 : (K28Cubic.c1 : ZMod 601411) ≠ 0 := by decide
theorem hpExp601411 : ¬ 601411 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 601411 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp601451 : Nat.Prime 601451 := by norm_num
theorem hc1601451 : (K28Cubic.c1 : ZMod 601451) ≠ 0 := by decide
theorem hpExp601451 : ¬ 601451 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 601451 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp601589 : Nat.Prime 601589 := by norm_num
theorem hc1601589 : (K28Cubic.c1 : ZMod 601589) ≠ 0 := by decide
theorem hpExp601589 : ¬ 601589 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 601589 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp601591 : Nat.Prime 601591 := by norm_num
theorem hc1601591 : (K28Cubic.c1 : ZMod 601591) ≠ 0 := by decide
theorem hpExp601591 : ¬ 601591 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 601591 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp601607 : Nat.Prime 601607 := by norm_num
theorem hc1601607 : (K28Cubic.c1 : ZMod 601607) ≠ 0 := by decide
theorem hpExp601607 : ¬ 601607 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 601607 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp601631 : Nat.Prime 601631 := by norm_num
theorem hc1601631 : (K28Cubic.c1 : ZMod 601631) ≠ 0 := by decide
theorem hpExp601631 : ¬ 601631 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 601631 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp601651 : Nat.Prime 601651 := by norm_num
theorem hc1601651 : (K28Cubic.c1 : ZMod 601651) ≠ 0 := by decide
theorem hpExp601651 : ¬ 601651 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 601651 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp601669 : Nat.Prime 601669 := by norm_num
theorem hc1601669 : (K28Cubic.c1 : ZMod 601669) ≠ 0 := by decide
theorem hpExp601669 : ¬ 601669 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 601669 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp601687 : Nat.Prime 601687 := by norm_num
theorem hc1601687 : (K28Cubic.c1 : ZMod 601687) ≠ 0 := by decide
theorem hpExp601687 : ¬ 601687 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 601687 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp601717 : Nat.Prime 601717 := by norm_num
theorem hc1601717 : (K28Cubic.c1 : ZMod 601717) ≠ 0 := by decide
theorem hpExp601717 : ¬ 601717 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 601717 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp601747 : Nat.Prime 601747 := by norm_num
theorem hc1601747 : (K28Cubic.c1 : ZMod 601747) ≠ 0 := by decide
theorem hpExp601747 : ¬ 601747 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 601747 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp601751 : Nat.Prime 601751 := by norm_num
theorem hc1601751 : (K28Cubic.c1 : ZMod 601751) ≠ 0 := by decide
theorem hpExp601751 : ¬ 601751 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 601751 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp601759 : Nat.Prime 601759 := by norm_num
theorem hc1601759 : (K28Cubic.c1 : ZMod 601759) ≠ 0 := by decide
theorem hpExp601759 : ¬ 601759 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 601759 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp601763 : Nat.Prime 601763 := by norm_num
theorem hc1601763 : (K28Cubic.c1 : ZMod 601763) ≠ 0 := by decide
theorem hpExp601763 : ¬ 601763 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 601763 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp601771 : Nat.Prime 601771 := by norm_num
theorem hc1601771 : (K28Cubic.c1 : ZMod 601771) ≠ 0 := by decide
theorem hpExp601771 : ¬ 601771 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 601771 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp601823 : Nat.Prime 601823 := by norm_num
theorem hc1601823 : (K28Cubic.c1 : ZMod 601823) ≠ 0 := by decide
theorem hpExp601823 : ¬ 601823 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 601823 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp601831 : Nat.Prime 601831 := by norm_num
theorem hc1601831 : (K28Cubic.c1 : ZMod 601831) ≠ 0 := by decide
theorem hpExp601831 : ¬ 601831 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 601831 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp601883 : Nat.Prime 601883 := by norm_num
theorem hc1601883 : (K28Cubic.c1 : ZMod 601883) ≠ 0 := by decide
theorem hpExp601883 : ¬ 601883 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 601883 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp601889 : Nat.Prime 601889 := by norm_num
theorem hc1601889 : (K28Cubic.c1 : ZMod 601889) ≠ 0 := by decide
theorem hpExp601889 : ¬ 601889 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 601889 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp601897 : Nat.Prime 601897 := by norm_num
theorem hc1601897 : (K28Cubic.c1 : ZMod 601897) ≠ 0 := by decide
theorem hpExp601897 : ¬ 601897 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 601897 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp601943 : Nat.Prime 601943 := by norm_num
theorem hc1601943 : (K28Cubic.c1 : ZMod 601943) ≠ 0 := by decide
theorem hpExp601943 : ¬ 601943 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 601943 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp601961 : Nat.Prime 601961 := by norm_num
theorem hc1601961 : (K28Cubic.c1 : ZMod 601961) ≠ 0 := by decide
theorem hpExp601961 : ¬ 601961 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 601961 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp601969 : Nat.Prime 601969 := by norm_num
theorem hc1601969 : (K28Cubic.c1 : ZMod 601969) ≠ 0 := by decide
theorem hpExp601969 : ¬ 601969 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 601969 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp601981 : Nat.Prime 601981 := by norm_num
theorem hc1601981 : (K28Cubic.c1 : ZMod 601981) ≠ 0 := by decide
theorem hpExp601981 : ¬ 601981 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 601981 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp602029 : Nat.Prime 602029 := by norm_num
theorem hc1602029 : (K28Cubic.c1 : ZMod 602029) ≠ 0 := by decide
theorem hpExp602029 : ¬ 602029 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 602029 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp602033 : Nat.Prime 602033 := by norm_num
theorem hc1602033 : (K28Cubic.c1 : ZMod 602033) ≠ 0 := by decide
theorem hpExp602033 : ¬ 602033 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 602033 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp602039 : Nat.Prime 602039 := by norm_num
theorem hc1602039 : (K28Cubic.c1 : ZMod 602039) ≠ 0 := by decide
theorem hpExp602039 : ¬ 602039 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 602039 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block48896

/-- Raw-root certificates 48896 through 49151; original columns are stored explicitly. -/
def cert48896 : Fin 256 → RootCert := ![
  { original := ⟨48913, by norm_num⟩, p := 598229, hp := Block48896.hp598229, r := 520951, t := 100838, hrt := by decide, hc1 := Block48896.hc1598229, hpExp := Block48896.hpExp598229, ht := by decide },
  { original := ⟨48914, by norm_num⟩, p := 598261, hp := Block48896.hp598261, r := 534153, t := 439227, hrt := by decide, hc1 := Block48896.hc1598261, hpExp := Block48896.hpExp598261, ht := by decide },
  { original := ⟨48915, by norm_num⟩, p := 598303, hp := Block48896.hp598303, r := 455245, t := 12978, hrt := by decide, hc1 := Block48896.hc1598303, hpExp := Block48896.hpExp598303, ht := by decide },
  { original := ⟨48916, by norm_num⟩, p := 598333, hp := Block48896.hp598333, r := 77083, t := 152299, hrt := by decide, hc1 := Block48896.hc1598333, hpExp := Block48896.hpExp598333, ht := by decide },
  { original := ⟨48917, by norm_num⟩, p := 598369, hp := Block48896.hp598369, r := 211583, t := 169284, hrt := by decide, hc1 := Block48896.hc1598369, hpExp := Block48896.hpExp598369, ht := by decide },
  { original := ⟨48918, by norm_num⟩, p := 598379, hp := Block48896.hp598379, r := 459365, t := 430991, hrt := by decide, hc1 := Block48896.hc1598379, hpExp := Block48896.hpExp598379, ht := by decide },
  { original := ⟨48919, by norm_num⟩, p := 598427, hp := Block48896.hp598427, r := 121112, t := 17956, hrt := by decide, hc1 := Block48896.hc1598427, hpExp := Block48896.hpExp598427, ht := by decide },
  { original := ⟨48920, by norm_num⟩, p := 598427, hp := Block48896.hp598427, r := 265601, t := 548523, hrt := by decide, hc1 := Block48896.hc1598427, hpExp := Block48896.hpExp598427, ht := by decide },
  { original := ⟨48921, by norm_num⟩, p := 598427, hp := Block48896.hp598427, r := 486250, t := 31948, hrt := by decide, hc1 := Block48896.hc1598427, hpExp := Block48896.hpExp598427, ht := by decide },
  { original := ⟨48922, by norm_num⟩, p := 598439, hp := Block48896.hp598439, r := 26553, t := 521494, hrt := by decide, hc1 := Block48896.hc1598439, hpExp := Block48896.hpExp598439, ht := by decide },
  { original := ⟨48923, by norm_num⟩, p := 598457, hp := Block48896.hp598457, r := 522775, t := 409499, hrt := by decide, hc1 := Block48896.hc1598457, hpExp := Block48896.hpExp598457, ht := by decide },
  { original := ⟨48924, by norm_num⟩, p := 598463, hp := Block48896.hp598463, r := 530383, t := 345501, hrt := by decide, hc1 := Block48896.hc1598463, hpExp := Block48896.hpExp598463, ht := by decide },
  { original := ⟨48925, by norm_num⟩, p := 598487, hp := Block48896.hp598487, r := 129237, t := 555739, hrt := by decide, hc1 := Block48896.hc1598487, hpExp := Block48896.hpExp598487, ht := by decide },
  { original := ⟨48926, by norm_num⟩, p := 598487, hp := Block48896.hp598487, r := 214699, t := 414167, hrt := by decide, hc1 := Block48896.hc1598487, hpExp := Block48896.hpExp598487, ht := by decide },
  { original := ⟨48927, by norm_num⟩, p := 598487, hp := Block48896.hp598487, r := 594759, t := 227068, hrt := by decide, hc1 := Block48896.hc1598487, hpExp := Block48896.hpExp598487, ht := by decide },
  { original := ⟨48928, by norm_num⟩, p := 598489, hp := Block48896.hp598489, r := 240065, t := 166297, hrt := by decide, hc1 := Block48896.hc1598489, hpExp := Block48896.hpExp598489, ht := by decide },
  { original := ⟨48929, by norm_num⟩, p := 598489, hp := Block48896.hp598489, r := 367401, t := 253630, hrt := by decide, hc1 := Block48896.hc1598489, hpExp := Block48896.hpExp598489, ht := by decide },
  { original := ⟨48930, by norm_num⟩, p := 598489, hp := Block48896.hp598489, r := 484397, t := 178562, hrt := by decide, hc1 := Block48896.hc1598489, hpExp := Block48896.hpExp598489, ht := by decide },
  { original := ⟨48931, by norm_num⟩, p := 598541, hp := Block48896.hp598541, r := 43380, t := 204451, hrt := by decide, hc1 := Block48896.hc1598541, hpExp := Block48896.hpExp598541, ht := by decide },
  { original := ⟨48932, by norm_num⟩, p := 598571, hp := Block48896.hp598571, r := 525130, t := 248566, hrt := by decide, hc1 := Block48896.hc1598571, hpExp := Block48896.hpExp598571, ht := by decide },
  { original := ⟨48933, by norm_num⟩, p := 598643, hp := Block48896.hp598643, r := 263113, t := 564088, hrt := by decide, hc1 := Block48896.hc1598643, hpExp := Block48896.hpExp598643, ht := by decide },
  { original := ⟨48934, by norm_num⟩, p := 598649, hp := Block48896.hp598649, r := 173232, t := 589043, hrt := by decide, hc1 := Block48896.hc1598649, hpExp := Block48896.hpExp598649, ht := by decide },
  { original := ⟨48935, by norm_num⟩, p := 598649, hp := Block48896.hp598649, r := 258259, t := 19303, hrt := by decide, hc1 := Block48896.hc1598649, hpExp := Block48896.hpExp598649, ht := by decide },
  { original := ⟨48936, by norm_num⟩, p := 598649, hp := Block48896.hp598649, r := 523738, t := 588952, hrt := by decide, hc1 := Block48896.hc1598649, hpExp := Block48896.hpExp598649, ht := by decide },
  { original := ⟨48937, by norm_num⟩, p := 598651, hp := Block48896.hp598651, r := 292747, t := 23290, hrt := by decide, hc1 := Block48896.hc1598651, hpExp := Block48896.hpExp598651, ht := by decide },
  { original := ⟨48938, by norm_num⟩, p := 598681, hp := Block48896.hp598681, r := 187243, t := 8747, hrt := by decide, hc1 := Block48896.hc1598681, hpExp := Block48896.hpExp598681, ht := by decide },
  { original := ⟨48939, by norm_num⟩, p := 598711, hp := Block48896.hp598711, r := 43836, t := 435127, hrt := by decide, hc1 := Block48896.hc1598711, hpExp := Block48896.hpExp598711, ht := by decide },
  { original := ⟨48940, by norm_num⟩, p := 598721, hp := Block48896.hp598721, r := 67681, t := 597043, hrt := by decide, hc1 := Block48896.hc1598721, hpExp := Block48896.hpExp598721, ht := by decide },
  { original := ⟨48941, by norm_num⟩, p := 598721, hp := Block48896.hp598721, r := 358240, t := 24392, hrt := by decide, hc1 := Block48896.hc1598721, hpExp := Block48896.hpExp598721, ht := by decide },
  { original := ⟨48942, by norm_num⟩, p := 598721, hp := Block48896.hp598721, r := 546870, t := 576007, hrt := by decide, hc1 := Block48896.hc1598721, hpExp := Block48896.hpExp598721, ht := by decide },
  { original := ⟨48943, by norm_num⟩, p := 598727, hp := Block48896.hp598727, r := 449434, t := 199776, hrt := by decide, hc1 := Block48896.hc1598727, hpExp := Block48896.hpExp598727, ht := by decide },
  { original := ⟨48944, by norm_num⟩, p := 598777, hp := Block48896.hp598777, r := 563805, t := 329244, hrt := by decide, hc1 := Block48896.hc1598777, hpExp := Block48896.hpExp598777, ht := by decide },
  { original := ⟨48945, by norm_num⟩, p := 598783, hp := Block48896.hp598783, r := 397020, t := 466622, hrt := by decide, hc1 := Block48896.hc1598783, hpExp := Block48896.hpExp598783, ht := by decide },
  { original := ⟨48946, by norm_num⟩, p := 598789, hp := Block48896.hp598789, r := 152950, t := 38368, hrt := by decide, hc1 := Block48896.hc1598789, hpExp := Block48896.hpExp598789, ht := by decide },
  { original := ⟨48947, by norm_num⟩, p := 598789, hp := Block48896.hp598789, r := 160878, t := 494960, hrt := by decide, hc1 := Block48896.hc1598789, hpExp := Block48896.hpExp598789, ht := by decide },
  { original := ⟨48948, by norm_num⟩, p := 598789, hp := Block48896.hp598789, r := 193823, t := 65461, hrt := by decide, hc1 := Block48896.hc1598789, hpExp := Block48896.hpExp598789, ht := by decide },
  { original := ⟨48949, by norm_num⟩, p := 598817, hp := Block48896.hp598817, r := 34797, t := 441413, hrt := by decide, hc1 := Block48896.hc1598817, hpExp := Block48896.hpExp598817, ht := by decide },
  { original := ⟨48950, by norm_num⟩, p := 598817, hp := Block48896.hp598817, r := 130042, t := 345263, hrt := by decide, hc1 := Block48896.hc1598817, hpExp := Block48896.hpExp598817, ht := by decide },
  { original := ⟨48951, by norm_num⟩, p := 598817, hp := Block48896.hp598817, r := 392711, t := 410958, hrt := by decide, hc1 := Block48896.hc1598817, hpExp := Block48896.hpExp598817, ht := by decide },
  { original := ⟨48952, by norm_num⟩, p := 598841, hp := Block48896.hp598841, r := 194368, t := 319791, hrt := by decide, hc1 := Block48896.hc1598841, hpExp := Block48896.hpExp598841, ht := by decide },
  { original := ⟨48953, by norm_num⟩, p := 598841, hp := Block48896.hp598841, r := 542809, t := 288087, hrt := by decide, hc1 := Block48896.hc1598841, hpExp := Block48896.hpExp598841, ht := by decide },
  { original := ⟨48954, by norm_num⟩, p := 598841, hp := Block48896.hp598841, r := 555507, t := 589804, hrt := by decide, hc1 := Block48896.hc1598841, hpExp := Block48896.hpExp598841, ht := by decide },
  { original := ⟨48955, by norm_num⟩, p := 598853, hp := Block48896.hp598853, r := 35194, t := 544795, hrt := by decide, hc1 := Block48896.hc1598853, hpExp := Block48896.hpExp598853, ht := by decide },
  { original := ⟨48956, by norm_num⟩, p := 598853, hp := Block48896.hp598853, r := 575647, t := 185173, hrt := by decide, hc1 := Block48896.hc1598853, hpExp := Block48896.hpExp598853, ht := by decide },
  { original := ⟨48957, by norm_num⟩, p := 598853, hp := Block48896.hp598853, r := 581961, t := 467738, hrt := by decide, hc1 := Block48896.hc1598853, hpExp := Block48896.hpExp598853, ht := by decide },
  { original := ⟨48958, by norm_num⟩, p := 598891, hp := Block48896.hp598891, r := 137468, t := 79468, hrt := by decide, hc1 := Block48896.hc1598891, hpExp := Block48896.hpExp598891, ht := by decide },
  { original := ⟨48959, by norm_num⟩, p := 598891, hp := Block48896.hp598891, r := 518607, t := 455352, hrt := by decide, hc1 := Block48896.hc1598891, hpExp := Block48896.hpExp598891, ht := by decide },
  { original := ⟨48960, by norm_num⟩, p := 598891, hp := Block48896.hp598891, r := 521562, t := 64071, hrt := by decide, hc1 := Block48896.hc1598891, hpExp := Block48896.hpExp598891, ht := by decide },
  { original := ⟨48961, by norm_num⟩, p := 598903, hp := Block48896.hp598903, r := 230908, t := 100618, hrt := by decide, hc1 := Block48896.hc1598903, hpExp := Block48896.hpExp598903, ht := by decide },
  { original := ⟨48962, by norm_num⟩, p := 598931, hp := Block48896.hp598931, r := 193819, t := 204569, hrt := by decide, hc1 := Block48896.hc1598931, hpExp := Block48896.hpExp598931, ht := by decide },
  { original := ⟨48963, by norm_num⟩, p := 598963, hp := Block48896.hp598963, r := 129964, t := 583293, hrt := by decide, hc1 := Block48896.hc1598963, hpExp := Block48896.hpExp598963, ht := by decide },
  { original := ⟨48964, by norm_num⟩, p := 598973, hp := Block48896.hp598973, r := 169494, t := 416994, hrt := by decide, hc1 := Block48896.hc1598973, hpExp := Block48896.hpExp598973, ht := by decide },
  { original := ⟨48965, by norm_num⟩, p := 598981, hp := Block48896.hp598981, r := 17097, t := 185948, hrt := by decide, hc1 := Block48896.hc1598981, hpExp := Block48896.hpExp598981, ht := by decide },
  { original := ⟨48966, by norm_num⟩, p := 599003, hp := Block48896.hp599003, r := 38099, t := 378232, hrt := by decide, hc1 := Block48896.hc1599003, hpExp := Block48896.hpExp599003, ht := by decide },
  { original := ⟨48967, by norm_num⟩, p := 599021, hp := Block48896.hp599021, r := 34450, t := 70325, hrt := by decide, hc1 := Block48896.hc1599021, hpExp := Block48896.hpExp599021, ht := by decide },
  { original := ⟨48968, by norm_num⟩, p := 599023, hp := Block48896.hp599023, r := 577493, t := 227008, hrt := by decide, hc1 := Block48896.hc1599023, hpExp := Block48896.hpExp599023, ht := by decide },
  { original := ⟨48969, by norm_num⟩, p := 599069, hp := Block48896.hp599069, r := 378268, t := 160938, hrt := by decide, hc1 := Block48896.hc1599069, hpExp := Block48896.hpExp599069, ht := by decide },
  { original := ⟨48970, by norm_num⟩, p := 599087, hp := Block48896.hp599087, r := 410361, t := 280798, hrt := by decide, hc1 := Block48896.hc1599087, hpExp := Block48896.hpExp599087, ht := by decide },
  { original := ⟨48971, by norm_num⟩, p := 599117, hp := Block48896.hp599117, r := 457552, t := 415991, hrt := by decide, hc1 := Block48896.hc1599117, hpExp := Block48896.hpExp599117, ht := by decide },
  { original := ⟨48972, by norm_num⟩, p := 599149, hp := Block48896.hp599149, r := 222252, t := 541111, hrt := by decide, hc1 := Block48896.hc1599149, hpExp := Block48896.hpExp599149, ht := by decide },
  { original := ⟨48973, by norm_num⟩, p := 599149, hp := Block48896.hp599149, r := 396462, t := 412360, hrt := by decide, hc1 := Block48896.hc1599149, hpExp := Block48896.hpExp599149, ht := by decide },
  { original := ⟨48974, by norm_num⟩, p := 599149, hp := Block48896.hp599149, r := 488357, t := 244827, hrt := by decide, hc1 := Block48896.hc1599149, hpExp := Block48896.hpExp599149, ht := by decide },
  { original := ⟨48975, by norm_num⟩, p := 599191, hp := Block48896.hp599191, r := 389491, t := 324964, hrt := by decide, hc1 := Block48896.hc1599191, hpExp := Block48896.hpExp599191, ht := by decide },
  { original := ⟨48976, by norm_num⟩, p := 599213, hp := Block48896.hp599213, r := 98694, t := 262209, hrt := by decide, hc1 := Block48896.hc1599213, hpExp := Block48896.hpExp599213, ht := by decide },
  { original := ⟨48977, by norm_num⟩, p := 599213, hp := Block48896.hp599213, r := 158744, t := 505748, hrt := by decide, hc1 := Block48896.hc1599213, hpExp := Block48896.hpExp599213, ht := by decide },
  { original := ⟨48978, by norm_num⟩, p := 599213, hp := Block48896.hp599213, r := 324575, t := 430469, hrt := by decide, hc1 := Block48896.hc1599213, hpExp := Block48896.hpExp599213, ht := by decide },
  { original := ⟨48979, by norm_num⟩, p := 599231, hp := Block48896.hp599231, r := 167403, t := 397474, hrt := by decide, hc1 := Block48896.hc1599231, hpExp := Block48896.hpExp599231, ht := by decide },
  { original := ⟨48980, by norm_num⟩, p := 599231, hp := Block48896.hp599231, r := 198111, t := 126493, hrt := by decide, hc1 := Block48896.hc1599231, hpExp := Block48896.hpExp599231, ht := by decide },
  { original := ⟨48981, by norm_num⟩, p := 599231, hp := Block48896.hp599231, r := 380567, t := 75264, hrt := by decide, hc1 := Block48896.hc1599231, hpExp := Block48896.hpExp599231, ht := by decide },
  { original := ⟨48982, by norm_num⟩, p := 599251, hp := Block48896.hp599251, r := 375164, t := 62782, hrt := by decide, hc1 := Block48896.hc1599251, hpExp := Block48896.hpExp599251, ht := by decide },
  { original := ⟨48983, by norm_num⟩, p := 599281, hp := Block48896.hp599281, r := 116193, t := 594942, hrt := by decide, hc1 := Block48896.hc1599281, hpExp := Block48896.hpExp599281, ht := by decide },
  { original := ⟨48984, by norm_num⟩, p := 599281, hp := Block48896.hp599281, r := 348237, t := 412606, hrt := by decide, hc1 := Block48896.hc1599281, hpExp := Block48896.hpExp599281, ht := by decide },
  { original := ⟨48985, by norm_num⟩, p := 599281, hp := Block48896.hp599281, r := 542629, t := 191014, hrt := by decide, hc1 := Block48896.hc1599281, hpExp := Block48896.hpExp599281, ht := by decide },
  { original := ⟨48986, by norm_num⟩, p := 599303, hp := Block48896.hp599303, r := 532591, t := 563912, hrt := by decide, hc1 := Block48896.hc1599303, hpExp := Block48896.hpExp599303, ht := by decide },
  { original := ⟨48987, by norm_num⟩, p := 599309, hp := Block48896.hp599309, r := 342882, t := 557825, hrt := by decide, hc1 := Block48896.hc1599309, hpExp := Block48896.hpExp599309, ht := by decide },
  { original := ⟨48988, by norm_num⟩, p := 599341, hp := Block48896.hp599341, r := 241863, t := 42679, hrt := by decide, hc1 := Block48896.hc1599341, hpExp := Block48896.hpExp599341, ht := by decide },
  { original := ⟨48989, by norm_num⟩, p := 599341, hp := Block48896.hp599341, r := 268606, t := 121838, hrt := by decide, hc1 := Block48896.hc1599341, hpExp := Block48896.hpExp599341, ht := by decide },
  { original := ⟨48990, by norm_num⟩, p := 599341, hp := Block48896.hp599341, r := 347565, t := 434824, hrt := by decide, hc1 := Block48896.hc1599341, hpExp := Block48896.hpExp599341, ht := by decide },
  { original := ⟨48991, by norm_num⟩, p := 599353, hp := Block48896.hp599353, r := 193339, t := 496346, hrt := by decide, hc1 := Block48896.hc1599353, hpExp := Block48896.hpExp599353, ht := by decide },
  { original := ⟨48992, by norm_num⟩, p := 599359, hp := Block48896.hp599359, r := 354814, t := 66025, hrt := by decide, hc1 := Block48896.hc1599359, hpExp := Block48896.hpExp599359, ht := by decide },
  { original := ⟨48993, by norm_num⟩, p := 599371, hp := Block48896.hp599371, r := 238820, t := 183131, hrt := by decide, hc1 := Block48896.hc1599371, hpExp := Block48896.hpExp599371, ht := by decide },
  { original := ⟨48994, by norm_num⟩, p := 599371, hp := Block48896.hp599371, r := 263132, t := 504346, hrt := by decide, hc1 := Block48896.hc1599371, hpExp := Block48896.hpExp599371, ht := by decide },
  { original := ⟨48995, by norm_num⟩, p := 599371, hp := Block48896.hp599371, r := 463372, t := 511265, hrt := by decide, hc1 := Block48896.hc1599371, hpExp := Block48896.hpExp599371, ht := by decide },
  { original := ⟨48996, by norm_num⟩, p := 599383, hp := Block48896.hp599383, r := 71456, t := 146620, hrt := by decide, hc1 := Block48896.hc1599383, hpExp := Block48896.hpExp599383, ht := by decide },
  { original := ⟨48997, by norm_num⟩, p := 599413, hp := Block48896.hp599413, r := 472620, t := 460372, hrt := by decide, hc1 := Block48896.hc1599413, hpExp := Block48896.hpExp599413, ht := by decide },
  { original := ⟨48998, by norm_num⟩, p := 599477, hp := Block48896.hp599477, r := 19171, t := 143566, hrt := by decide, hc1 := Block48896.hc1599477, hpExp := Block48896.hpExp599477, ht := by decide },
  { original := ⟨48999, by norm_num⟩, p := 599519, hp := Block48896.hp599519, r := 199843, t := 19166, hrt := by decide, hc1 := Block48896.hc1599519, hpExp := Block48896.hpExp599519, ht := by decide },
  { original := ⟨49000, by norm_num⟩, p := 599537, hp := Block48896.hp599537, r := 457198, t := 380507, hrt := by decide, hc1 := Block48896.hc1599537, hpExp := Block48896.hpExp599537, ht := by decide },
  { original := ⟨49001, by norm_num⟩, p := 599551, hp := Block48896.hp599551, r := 158, t := 143219, hrt := by decide, hc1 := Block48896.hc1599551, hpExp := Block48896.hpExp599551, ht := by decide },
  { original := ⟨49002, by norm_num⟩, p := 599561, hp := Block48896.hp599561, r := 424884, t := 78918, hrt := by decide, hc1 := Block48896.hc1599561, hpExp := Block48896.hpExp599561, ht := by decide },
  { original := ⟨49003, by norm_num⟩, p := 599591, hp := Block48896.hp599591, r := 157898, t := 445402, hrt := by decide, hc1 := Block48896.hc1599591, hpExp := Block48896.hpExp599591, ht := by decide },
  { original := ⟨49004, by norm_num⟩, p := 599591, hp := Block48896.hp599591, r := 223883, t := 152190, hrt := by decide, hc1 := Block48896.hc1599591, hpExp := Block48896.hpExp599591, ht := by decide },
  { original := ⟨49005, by norm_num⟩, p := 599591, hp := Block48896.hp599591, r := 315821, t := 1999, hrt := by decide, hc1 := Block48896.hc1599591, hpExp := Block48896.hpExp599591, ht := by decide },
  { original := ⟨49006, by norm_num⟩, p := 599597, hp := Block48896.hp599597, r := 339531, t := 86053, hrt := by decide, hc1 := Block48896.hc1599597, hpExp := Block48896.hpExp599597, ht := by decide },
  { original := ⟨49007, by norm_num⟩, p := 599603, hp := Block48896.hp599603, r := 590168, t := 564264, hrt := by decide, hc1 := Block48896.hc1599603, hpExp := Block48896.hpExp599603, ht := by decide },
  { original := ⟨49008, by norm_num⟩, p := 599611, hp := Block48896.hp599611, r := 274015, t := 419831, hrt := by decide, hc1 := Block48896.hc1599611, hpExp := Block48896.hpExp599611, ht := by decide },
  { original := ⟨49009, by norm_num⟩, p := 599623, hp := Block48896.hp599623, r := 588685, t := 472895, hrt := by decide, hc1 := Block48896.hc1599623, hpExp := Block48896.hpExp599623, ht := by decide },
  { original := ⟨49010, by norm_num⟩, p := 599629, hp := Block48896.hp599629, r := 65176, t := 229209, hrt := by decide, hc1 := Block48896.hc1599629, hpExp := Block48896.hpExp599629, ht := by decide },
  { original := ⟨49011, by norm_num⟩, p := 599629, hp := Block48896.hp599629, r := 85995, t := 300570, hrt := by decide, hc1 := Block48896.hc1599629, hpExp := Block48896.hpExp599629, ht := by decide },
  { original := ⟨49012, by norm_num⟩, p := 599629, hp := Block48896.hp599629, r := 150784, t := 69850, hrt := by decide, hc1 := Block48896.hc1599629, hpExp := Block48896.hpExp599629, ht := by decide },
  { original := ⟨49013, by norm_num⟩, p := 599663, hp := Block48896.hp599663, r := 8170, t := 321698, hrt := by decide, hc1 := Block48896.hc1599663, hpExp := Block48896.hpExp599663, ht := by decide },
  { original := ⟨49014, by norm_num⟩, p := 599663, hp := Block48896.hp599663, r := 435275, t := 113714, hrt := by decide, hc1 := Block48896.hc1599663, hpExp := Block48896.hpExp599663, ht := by decide },
  { original := ⟨49015, by norm_num⟩, p := 599663, hp := Block48896.hp599663, r := 526236, t := 164251, hrt := by decide, hc1 := Block48896.hc1599663, hpExp := Block48896.hpExp599663, ht := by decide },
  { original := ⟨49016, by norm_num⟩, p := 599699, hp := Block48896.hp599699, r := 365333, t := 363373, hrt := by decide, hc1 := Block48896.hc1599699, hpExp := Block48896.hpExp599699, ht := by decide },
  { original := ⟨49017, by norm_num⟩, p := 599713, hp := Block48896.hp599713, r := 476135, t := 63041, hrt := by decide, hc1 := Block48896.hc1599713, hpExp := Block48896.hpExp599713, ht := by decide },
  { original := ⟨49018, by norm_num⟩, p := 599719, hp := Block48896.hp599719, r := 45072, t := 132648, hrt := by decide, hc1 := Block48896.hc1599719, hpExp := Block48896.hpExp599719, ht := by decide },
  { original := ⟨49019, by norm_num⟩, p := 599719, hp := Block48896.hp599719, r := 467754, t := 373907, hrt := by decide, hc1 := Block48896.hc1599719, hpExp := Block48896.hpExp599719, ht := by decide },
  { original := ⟨49020, by norm_num⟩, p := 599719, hp := Block48896.hp599719, r := 493341, t := 93164, hrt := by decide, hc1 := Block48896.hc1599719, hpExp := Block48896.hpExp599719, ht := by decide },
  { original := ⟨49021, by norm_num⟩, p := 599741, hp := Block48896.hp599741, r := 163921, t := 524774, hrt := by decide, hc1 := Block48896.hc1599741, hpExp := Block48896.hpExp599741, ht := by decide },
  { original := ⟨49022, by norm_num⟩, p := 599779, hp := Block48896.hp599779, r := 444228, t := 575354, hrt := by decide, hc1 := Block48896.hc1599779, hpExp := Block48896.hpExp599779, ht := by decide },
  { original := ⟨49023, by norm_num⟩, p := 599783, hp := Block48896.hp599783, r := 40483, t := 48936, hrt := by decide, hc1 := Block48896.hc1599783, hpExp := Block48896.hpExp599783, ht := by decide },
  { original := ⟨49024, by norm_num⟩, p := 599803, hp := Block48896.hp599803, r := 55264, t := 193524, hrt := by decide, hc1 := Block48896.hc1599803, hpExp := Block48896.hpExp599803, ht := by decide },
  { original := ⟨49025, by norm_num⟩, p := 599831, hp := Block48896.hp599831, r := 152553, t := 319371, hrt := by decide, hc1 := Block48896.hc1599831, hpExp := Block48896.hpExp599831, ht := by decide },
  { original := ⟨49026, by norm_num⟩, p := 599869, hp := Block48896.hp599869, r := 304863, t := 62131, hrt := by decide, hc1 := Block48896.hc1599869, hpExp := Block48896.hpExp599869, ht := by decide },
  { original := ⟨49027, by norm_num⟩, p := 599899, hp := Block48896.hp599899, r := 84755, t := 562350, hrt := by decide, hc1 := Block48896.hc1599899, hpExp := Block48896.hpExp599899, ht := by decide },
  { original := ⟨49028, by norm_num⟩, p := 599899, hp := Block48896.hp599899, r := 85211, t := 113832, hrt := by decide, hc1 := Block48896.hc1599899, hpExp := Block48896.hpExp599899, ht := by decide },
  { original := ⟨49029, by norm_num⟩, p := 599899, hp := Block48896.hp599899, r := 89152, t := 523616, hrt := by decide, hc1 := Block48896.hc1599899, hpExp := Block48896.hpExp599899, ht := by decide },
  { original := ⟨49030, by norm_num⟩, p := 599939, hp := Block48896.hp599939, r := 510074, t := 407233, hrt := by decide, hc1 := Block48896.hc1599939, hpExp := Block48896.hpExp599939, ht := by decide },
  { original := ⟨49031, by norm_num⟩, p := 599959, hp := Block48896.hp599959, r := 8431, t := 447107, hrt := by decide, hc1 := Block48896.hc1599959, hpExp := Block48896.hpExp599959, ht := by decide },
  { original := ⟨49032, by norm_num⟩, p := 599959, hp := Block48896.hp599959, r := 114944, t := 323228, hrt := by decide, hc1 := Block48896.hc1599959, hpExp := Block48896.hpExp599959, ht := by decide },
  { original := ⟨49033, by norm_num⟩, p := 599959, hp := Block48896.hp599959, r := 485642, t := 429583, hrt := by decide, hc1 := Block48896.hc1599959, hpExp := Block48896.hpExp599959, ht := by decide },
  { original := ⟨49034, by norm_num⟩, p := 599983, hp := Block48896.hp599983, r := 475473, t := 507551, hrt := by decide, hc1 := Block48896.hc1599983, hpExp := Block48896.hpExp599983, ht := by decide },
  { original := ⟨49035, by norm_num⟩, p := 599993, hp := Block48896.hp599993, r := 271519, t := 548404, hrt := by decide, hc1 := Block48896.hc1599993, hpExp := Block48896.hpExp599993, ht := by decide },
  { original := ⟨49036, by norm_num⟩, p := 599999, hp := Block48896.hp599999, r := 106296, t := 569386, hrt := by decide, hc1 := Block48896.hc1599999, hpExp := Block48896.hpExp599999, ht := by decide },
  { original := ⟨49037, by norm_num⟩, p := 600043, hp := Block48896.hp600043, r := 384455, t := 536648, hrt := by decide, hc1 := Block48896.hc1600043, hpExp := Block48896.hpExp600043, ht := by decide },
  { original := ⟨49038, by norm_num⟩, p := 600053, hp := Block48896.hp600053, r := 131370, t := 437637, hrt := by decide, hc1 := Block48896.hc1600053, hpExp := Block48896.hpExp600053, ht := by decide },
  { original := ⟨49039, by norm_num⟩, p := 600071, hp := Block48896.hp600071, r := 272162, t := 226821, hrt := by decide, hc1 := Block48896.hc1600071, hpExp := Block48896.hpExp600071, ht := by decide },
  { original := ⟨49040, by norm_num⟩, p := 600073, hp := Block48896.hp600073, r := 13348, t := 160971, hrt := by decide, hc1 := Block48896.hc1600073, hpExp := Block48896.hpExp600073, ht := by decide },
  { original := ⟨49041, by norm_num⟩, p := 600101, hp := Block48896.hp600101, r := 32697, t := 543658, hrt := by decide, hc1 := Block48896.hc1600101, hpExp := Block48896.hpExp600101, ht := by decide },
  { original := ⟨49042, by norm_num⟩, p := 600167, hp := Block48896.hp600167, r := 384116, t := 500957, hrt := by decide, hc1 := Block48896.hc1600167, hpExp := Block48896.hpExp600167, ht := by decide },
  { original := ⟨49043, by norm_num⟩, p := 600169, hp := Block48896.hp600169, r := 512241, t := 85531, hrt := by decide, hc1 := Block48896.hc1600169, hpExp := Block48896.hpExp600169, ht := by decide },
  { original := ⟨49044, by norm_num⟩, p := 600217, hp := Block48896.hp600217, r := 103557, t := 451846, hrt := by decide, hc1 := Block48896.hc1600217, hpExp := Block48896.hpExp600217, ht := by decide },
  { original := ⟨49045, by norm_num⟩, p := 600221, hp := Block48896.hp600221, r := 452349, t := 444866, hrt := by decide, hc1 := Block48896.hc1600221, hpExp := Block48896.hpExp600221, ht := by decide },
  { original := ⟨49046, by norm_num⟩, p := 600233, hp := Block48896.hp600233, r := 539066, t := 534380, hrt := by decide, hc1 := Block48896.hc1600233, hpExp := Block48896.hpExp600233, ht := by decide },
  { original := ⟨49047, by norm_num⟩, p := 600239, hp := Block48896.hp600239, r := 205842, t := 580565, hrt := by decide, hc1 := Block48896.hc1600239, hpExp := Block48896.hpExp600239, ht := by decide },
  { original := ⟨49048, by norm_num⟩, p := 600241, hp := Block48896.hp600241, r := 364386, t := 403345, hrt := by decide, hc1 := Block48896.hc1600241, hpExp := Block48896.hpExp600241, ht := by decide },
  { original := ⟨49049, by norm_num⟩, p := 600247, hp := Block48896.hp600247, r := 505437, t := 263254, hrt := by decide, hc1 := Block48896.hc1600247, hpExp := Block48896.hpExp600247, ht := by decide },
  { original := ⟨49050, by norm_num⟩, p := 600269, hp := Block48896.hp600269, r := 22767, t := 239743, hrt := by decide, hc1 := Block48896.hc1600269, hpExp := Block48896.hpExp600269, ht := by decide },
  { original := ⟨49051, by norm_num⟩, p := 600269, hp := Block48896.hp600269, r := 145775, t := 572757, hrt := by decide, hc1 := Block48896.hc1600269, hpExp := Block48896.hpExp600269, ht := by decide },
  { original := ⟨49052, by norm_num⟩, p := 600269, hp := Block48896.hp600269, r := 155590, t := 388038, hrt := by decide, hc1 := Block48896.hc1600269, hpExp := Block48896.hpExp600269, ht := by decide },
  { original := ⟨49053, by norm_num⟩, p := 600289, hp := Block48896.hp600289, r := 370134, t := 37201, hrt := by decide, hc1 := Block48896.hc1600289, hpExp := Block48896.hpExp600289, ht := by decide },
  { original := ⟨49054, by norm_num⟩, p := 600293, hp := Block48896.hp600293, r := 468040, t := 462825, hrt := by decide, hc1 := Block48896.hc1600293, hpExp := Block48896.hpExp600293, ht := by decide },
  { original := ⟨49055, by norm_num⟩, p := 600307, hp := Block48896.hp600307, r := 20749, t := 13904, hrt := by decide, hc1 := Block48896.hc1600307, hpExp := Block48896.hpExp600307, ht := by decide },
  { original := ⟨49056, by norm_num⟩, p := 600307, hp := Block48896.hp600307, r := 324493, t := 456765, hrt := by decide, hc1 := Block48896.hc1600307, hpExp := Block48896.hpExp600307, ht := by decide },
  { original := ⟨49057, by norm_num⟩, p := 600307, hp := Block48896.hp600307, r := 548151, t := 129638, hrt := by decide, hc1 := Block48896.hc1600307, hpExp := Block48896.hpExp600307, ht := by decide },
  { original := ⟨49058, by norm_num⟩, p := 600317, hp := Block48896.hp600317, r := 176573, t := 60879, hrt := by decide, hc1 := Block48896.hc1600317, hpExp := Block48896.hpExp600317, ht := by decide },
  { original := ⟨49059, by norm_num⟩, p := 600317, hp := Block48896.hp600317, r := 187813, t := 80961, hrt := by decide, hc1 := Block48896.hc1600317, hpExp := Block48896.hpExp600317, ht := by decide },
  { original := ⟨49060, by norm_num⟩, p := 600317, hp := Block48896.hp600317, r := 297892, t := 458477, hrt := by decide, hc1 := Block48896.hc1600317, hpExp := Block48896.hpExp600317, ht := by decide },
  { original := ⟨49061, by norm_num⟩, p := 600371, hp := Block48896.hp600371, r := 62280, t := 310981, hrt := by decide, hc1 := Block48896.hc1600371, hpExp := Block48896.hpExp600371, ht := by decide },
  { original := ⟨49062, by norm_num⟩, p := 600407, hp := Block48896.hp600407, r := 358677, t := 328210, hrt := by decide, hc1 := Block48896.hc1600407, hpExp := Block48896.hpExp600407, ht := by decide },
  { original := ⟨49063, by norm_num⟩, p := 600407, hp := Block48896.hp600407, r := 386190, t := 588244, hrt := by decide, hc1 := Block48896.hc1600407, hpExp := Block48896.hpExp600407, ht := by decide },
  { original := ⟨49064, by norm_num⟩, p := 600407, hp := Block48896.hp600407, r := 586323, t := 284360, hrt := by decide, hc1 := Block48896.hc1600407, hpExp := Block48896.hpExp600407, ht := by decide },
  { original := ⟨49065, by norm_num⟩, p := 600421, hp := Block48896.hp600421, r := 36449, t := 487412, hrt := by decide, hc1 := Block48896.hc1600421, hpExp := Block48896.hpExp600421, ht := by decide },
  { original := ⟨49066, by norm_num⟩, p := 600421, hp := Block48896.hp600421, r := 52017, t := 375964, hrt := by decide, hc1 := Block48896.hc1600421, hpExp := Block48896.hpExp600421, ht := by decide },
  { original := ⟨49067, by norm_num⟩, p := 600421, hp := Block48896.hp600421, r := 554980, t := 337466, hrt := by decide, hc1 := Block48896.hc1600421, hpExp := Block48896.hpExp600421, ht := by decide },
  { original := ⟨49068, by norm_num⟩, p := 600433, hp := Block48896.hp600433, r := 571566, t := 326290, hrt := by decide, hc1 := Block48896.hc1600433, hpExp := Block48896.hpExp600433, ht := by decide },
  { original := ⟨49069, by norm_num⟩, p := 600449, hp := Block48896.hp600449, r := 417355, t := 33761, hrt := by decide, hc1 := Block48896.hc1600449, hpExp := Block48896.hpExp600449, ht := by decide },
  { original := ⟨49070, by norm_num⟩, p := 600451, hp := Block48896.hp600451, r := 85891, t := 545342, hrt := by decide, hc1 := Block48896.hc1600451, hpExp := Block48896.hpExp600451, ht := by decide },
  { original := ⟨49071, by norm_num⟩, p := 600451, hp := Block48896.hp600451, r := 303875, t := 206728, hrt := by decide, hc1 := Block48896.hc1600451, hpExp := Block48896.hpExp600451, ht := by decide },
  { original := ⟨49072, by norm_num⟩, p := 600451, hp := Block48896.hp600451, r := 445431, t := 448832, hrt := by decide, hc1 := Block48896.hc1600451, hpExp := Block48896.hpExp600451, ht := by decide },
  { original := ⟨49073, by norm_num⟩, p := 600463, hp := Block48896.hp600463, r := 154683, t := 587827, hrt := by decide, hc1 := Block48896.hc1600463, hpExp := Block48896.hpExp600463, ht := by decide },
  { original := ⟨49074, by norm_num⟩, p := 600487, hp := Block48896.hp600487, r := 517270, t := 155287, hrt := by decide, hc1 := Block48896.hc1600487, hpExp := Block48896.hpExp600487, ht := by decide },
  { original := ⟨49075, by norm_num⟩, p := 600529, hp := Block48896.hp600529, r := 306925, t := 246048, hrt := by decide, hc1 := Block48896.hc1600529, hpExp := Block48896.hpExp600529, ht := by decide },
  { original := ⟨49076, by norm_num⟩, p := 600557, hp := Block48896.hp600557, r := 347049, t := 289732, hrt := by decide, hc1 := Block48896.hc1600557, hpExp := Block48896.hpExp600557, ht := by decide },
  { original := ⟨49077, by norm_num⟩, p := 600569, hp := Block48896.hp600569, r := 510123, t := 537990, hrt := by decide, hc1 := Block48896.hc1600569, hpExp := Block48896.hpExp600569, ht := by decide },
  { original := ⟨49078, by norm_num⟩, p := 600577, hp := Block48896.hp600577, r := 227568, t := 415548, hrt := by decide, hc1 := Block48896.hc1600577, hpExp := Block48896.hpExp600577, ht := by decide },
  { original := ⟨49079, by norm_num⟩, p := 600577, hp := Block48896.hp600577, r := 418833, t := 528294, hrt := by decide, hc1 := Block48896.hc1600577, hpExp := Block48896.hpExp600577, ht := by decide },
  { original := ⟨49080, by norm_num⟩, p := 600577, hp := Block48896.hp600577, r := 555363, t := 257312, hrt := by decide, hc1 := Block48896.hc1600577, hpExp := Block48896.hpExp600577, ht := by decide },
  { original := ⟨49081, by norm_num⟩, p := 600601, hp := Block48896.hp600601, r := 260174, t := 347915, hrt := by decide, hc1 := Block48896.hc1600601, hpExp := Block48896.hpExp600601, ht := by decide },
  { original := ⟨49082, by norm_num⟩, p := 600631, hp := Block48896.hp600631, r := 264579, t := 73025, hrt := by decide, hc1 := Block48896.hc1600631, hpExp := Block48896.hpExp600631, ht := by decide },
  { original := ⟨49083, by norm_num⟩, p := 600659, hp := Block48896.hp600659, r := 217738, t := 555487, hrt := by decide, hc1 := Block48896.hc1600659, hpExp := Block48896.hpExp600659, ht := by decide },
  { original := ⟨49084, by norm_num⟩, p := 600659, hp := Block48896.hp600659, r := 458466, t := 273247, hrt := by decide, hc1 := Block48896.hc1600659, hpExp := Block48896.hpExp600659, ht := by decide },
  { original := ⟨49085, by norm_num⟩, p := 600659, hp := Block48896.hp600659, r := 502333, t := 372584, hrt := by decide, hc1 := Block48896.hc1600659, hpExp := Block48896.hpExp600659, ht := by decide },
  { original := ⟨49086, by norm_num⟩, p := 600673, hp := Block48896.hp600673, r := 539942, t := 300852, hrt := by decide, hc1 := Block48896.hc1600673, hpExp := Block48896.hpExp600673, ht := by decide },
  { original := ⟨49087, by norm_num⟩, p := 600701, hp := Block48896.hp600701, r := 557554, t := 302027, hrt := by decide, hc1 := Block48896.hc1600701, hpExp := Block48896.hpExp600701, ht := by decide },
  { original := ⟨49088, by norm_num⟩, p := 600703, hp := Block48896.hp600703, r := 514368, t := 406509, hrt := by decide, hc1 := Block48896.hc1600703, hpExp := Block48896.hpExp600703, ht := by decide },
  { original := ⟨49089, by norm_num⟩, p := 600727, hp := Block48896.hp600727, r := 168593, t := 398941, hrt := by decide, hc1 := Block48896.hc1600727, hpExp := Block48896.hpExp600727, ht := by decide },
  { original := ⟨49090, by norm_num⟩, p := 600857, hp := Block48896.hp600857, r := 424311, t := 496531, hrt := by decide, hc1 := Block48896.hc1600857, hpExp := Block48896.hpExp600857, ht := by decide },
  { original := ⟨49091, by norm_num⟩, p := 600877, hp := Block48896.hp600877, r := 36656, t := 492689, hrt := by decide, hc1 := Block48896.hc1600877, hpExp := Block48896.hpExp600877, ht := by decide },
  { original := ⟨49092, by norm_num⟩, p := 600877, hp := Block48896.hp600877, r := 163601, t := 256517, hrt := by decide, hc1 := Block48896.hc1600877, hpExp := Block48896.hpExp600877, ht := by decide },
  { original := ⟨49093, by norm_num⟩, p := 600877, hp := Block48896.hp600877, r := 257026, t := 452548, hrt := by decide, hc1 := Block48896.hc1600877, hpExp := Block48896.hpExp600877, ht := by decide },
  { original := ⟨49094, by norm_num⟩, p := 600881, hp := Block48896.hp600881, r := 17967, t := 396841, hrt := by decide, hc1 := Block48896.hc1600881, hpExp := Block48896.hpExp600881, ht := by decide },
  { original := ⟨49095, by norm_num⟩, p := 600881, hp := Block48896.hp600881, r := 209546, t := 456621, hrt := by decide, hc1 := Block48896.hc1600881, hpExp := Block48896.hpExp600881, ht := by decide },
  { original := ⟨49096, by norm_num⟩, p := 600881, hp := Block48896.hp600881, r := 457045, t := 348300, hrt := by decide, hc1 := Block48896.hc1600881, hpExp := Block48896.hpExp600881, ht := by decide },
  { original := ⟨49097, by norm_num⟩, p := 600931, hp := Block48896.hp600931, r := 512337, t := 126005, hrt := by decide, hc1 := Block48896.hc1600931, hpExp := Block48896.hpExp600931, ht := by decide },
  { original := ⟨49098, by norm_num⟩, p := 600947, hp := Block48896.hp600947, r := 175907, t := 530448, hrt := by decide, hc1 := Block48896.hc1600947, hpExp := Block48896.hpExp600947, ht := by decide },
  { original := ⟨49099, by norm_num⟩, p := 600949, hp := Block48896.hp600949, r := 460106, t := 204608, hrt := by decide, hc1 := Block48896.hc1600949, hpExp := Block48896.hpExp600949, ht := by decide },
  { original := ⟨49100, by norm_num⟩, p := 600959, hp := Block48896.hp600959, r := 262353, t := 213431, hrt := by decide, hc1 := Block48896.hc1600959, hpExp := Block48896.hpExp600959, ht := by decide },
  { original := ⟨49101, by norm_num⟩, p := 600959, hp := Block48896.hp600959, r := 394705, t := 310213, hrt := by decide, hc1 := Block48896.hc1600959, hpExp := Block48896.hpExp600959, ht := by decide },
  { original := ⟨49102, by norm_num⟩, p := 600959, hp := Block48896.hp600959, r := 511987, t := 77315, hrt := by decide, hc1 := Block48896.hc1600959, hpExp := Block48896.hpExp600959, ht := by decide },
  { original := ⟨49103, by norm_num⟩, p := 600961, hp := Block48896.hp600961, r := 89575, t := 112900, hrt := by decide, hc1 := Block48896.hc1600961, hpExp := Block48896.hpExp600961, ht := by decide },
  { original := ⟨49104, by norm_num⟩, p := 600973, hp := Block48896.hp600973, r := 75806, t := 243286, hrt := by decide, hc1 := Block48896.hc1600973, hpExp := Block48896.hpExp600973, ht := by decide },
  { original := ⟨49105, by norm_num⟩, p := 600973, hp := Block48896.hp600973, r := 336456, t := 580990, hrt := by decide, hc1 := Block48896.hc1600973, hpExp := Block48896.hpExp600973, ht := by decide },
  { original := ⟨49106, by norm_num⟩, p := 600973, hp := Block48896.hp600973, r := 510687, t := 377670, hrt := by decide, hc1 := Block48896.hc1600973, hpExp := Block48896.hpExp600973, ht := by decide },
  { original := ⟨49107, by norm_num⟩, p := 600979, hp := Block48896.hp600979, r := 331546, t := 450576, hrt := by decide, hc1 := Block48896.hc1600979, hpExp := Block48896.hpExp600979, ht := by decide },
  { original := ⟨49108, by norm_num⟩, p := 600983, hp := Block48896.hp600983, r := 498016, t := 356865, hrt := by decide, hc1 := Block48896.hc1600983, hpExp := Block48896.hpExp600983, ht := by decide },
  { original := ⟨49109, by norm_num⟩, p := 601039, hp := Block48896.hp601039, r := 305915, t := 331580, hrt := by decide, hc1 := Block48896.hc1601039, hpExp := Block48896.hpExp601039, ht := by decide },
  { original := ⟨49110, by norm_num⟩, p := 601061, hp := Block48896.hp601061, r := 277202, t := 380680, hrt := by decide, hc1 := Block48896.hc1601061, hpExp := Block48896.hpExp601061, ht := by decide },
  { original := ⟨49111, by norm_num⟩, p := 601079, hp := Block48896.hp601079, r := 211978, t := 420319, hrt := by decide, hc1 := Block48896.hc1601079, hpExp := Block48896.hpExp601079, ht := by decide },
  { original := ⟨49112, by norm_num⟩, p := 601127, hp := Block48896.hp601127, r := 228496, t := 304224, hrt := by decide, hc1 := Block48896.hc1601127, hpExp := Block48896.hpExp601127, ht := by decide },
  { original := ⟨49113, by norm_num⟩, p := 601147, hp := Block48896.hp601147, r := 245344, t := 190149, hrt := by decide, hc1 := Block48896.hc1601147, hpExp := Block48896.hpExp601147, ht := by decide },
  { original := ⟨49114, by norm_num⟩, p := 601187, hp := Block48896.hp601187, r := 390548, t := 100043, hrt := by decide, hc1 := Block48896.hc1601187, hpExp := Block48896.hpExp601187, ht := by decide },
  { original := ⟨49115, by norm_num⟩, p := 601189, hp := Block48896.hp601189, r := 599571, t := 251233, hrt := by decide, hc1 := Block48896.hc1601189, hpExp := Block48896.hpExp601189, ht := by decide },
  { original := ⟨49116, by norm_num⟩, p := 601207, hp := Block48896.hp601207, r := 123807, t := 97315, hrt := by decide, hc1 := Block48896.hc1601207, hpExp := Block48896.hpExp601207, ht := by decide },
  { original := ⟨49117, by norm_num⟩, p := 601219, hp := Block48896.hp601219, r := 318934, t := 32123, hrt := by decide, hc1 := Block48896.hc1601219, hpExp := Block48896.hpExp601219, ht := by decide },
  { original := ⟨49118, by norm_num⟩, p := 601219, hp := Block48896.hp601219, r := 459295, t := 297183, hrt := by decide, hc1 := Block48896.hc1601219, hpExp := Block48896.hpExp601219, ht := by decide },
  { original := ⟨49119, by norm_num⟩, p := 601219, hp := Block48896.hp601219, r := 594052, t := 271913, hrt := by decide, hc1 := Block48896.hc1601219, hpExp := Block48896.hpExp601219, ht := by decide },
  { original := ⟨49120, by norm_num⟩, p := 601231, hp := Block48896.hp601231, r := 95739, t := 401305, hrt := by decide, hc1 := Block48896.hc1601231, hpExp := Block48896.hpExp601231, ht := by decide },
  { original := ⟨49121, by norm_num⟩, p := 601241, hp := Block48896.hp601241, r := 74344, t := 152102, hrt := by decide, hc1 := Block48896.hc1601241, hpExp := Block48896.hpExp601241, ht := by decide },
  { original := ⟨49122, by norm_num⟩, p := 601247, hp := Block48896.hp601247, r := 492693, t := 231233, hrt := by decide, hc1 := Block48896.hc1601247, hpExp := Block48896.hpExp601247, ht := by decide },
  { original := ⟨49123, by norm_num⟩, p := 601283, hp := Block48896.hp601283, r := 249669, t := 490666, hrt := by decide, hc1 := Block48896.hc1601283, hpExp := Block48896.hpExp601283, ht := by decide },
  { original := ⟨49124, by norm_num⟩, p := 601319, hp := Block48896.hp601319, r := 507549, t := 524581, hrt := by decide, hc1 := Block48896.hc1601319, hpExp := Block48896.hpExp601319, ht := by decide },
  { original := ⟨49125, by norm_num⟩, p := 601333, hp := Block48896.hp601333, r := 248018, t := 28985, hrt := by decide, hc1 := Block48896.hc1601333, hpExp := Block48896.hpExp601333, ht := by decide },
  { original := ⟨49126, by norm_num⟩, p := 601357, hp := Block48896.hp601357, r := 249404, t := 539615, hrt := by decide, hc1 := Block48896.hc1601357, hpExp := Block48896.hpExp601357, ht := by decide },
  { original := ⟨49127, by norm_num⟩, p := 601357, hp := Block48896.hp601357, r := 524226, t := 238697, hrt := by decide, hc1 := Block48896.hc1601357, hpExp := Block48896.hpExp601357, ht := by decide },
  { original := ⟨49128, by norm_num⟩, p := 601357, hp := Block48896.hp601357, r := 538647, t := 424402, hrt := by decide, hc1 := Block48896.hc1601357, hpExp := Block48896.hpExp601357, ht := by decide },
  { original := ⟨49129, by norm_num⟩, p := 601379, hp := Block48896.hp601379, r := 37301, t := 589789, hrt := by decide, hc1 := Block48896.hc1601379, hpExp := Block48896.hpExp601379, ht := by decide },
  { original := ⟨49130, by norm_num⟩, p := 601411, hp := Block48896.hp601411, r := 47030, t := 213887, hrt := by decide, hc1 := Block48896.hc1601411, hpExp := Block48896.hpExp601411, ht := by decide },
  { original := ⟨49131, by norm_num⟩, p := 601451, hp := Block48896.hp601451, r := 153415, t := 93154, hrt := by decide, hc1 := Block48896.hc1601451, hpExp := Block48896.hpExp601451, ht := by decide },
  { original := ⟨49132, by norm_num⟩, p := 601451, hp := Block48896.hp601451, r := 316637, t := 198301, hrt := by decide, hc1 := Block48896.hc1601451, hpExp := Block48896.hpExp601451, ht := by decide },
  { original := ⟨49133, by norm_num⟩, p := 601451, hp := Block48896.hp601451, r := 539491, t := 309996, hrt := by decide, hc1 := Block48896.hc1601451, hpExp := Block48896.hpExp601451, ht := by decide },
  { original := ⟨49134, by norm_num⟩, p := 601589, hp := Block48896.hp601589, r := 555518, t := 578193, hrt := by decide, hc1 := Block48896.hc1601589, hpExp := Block48896.hpExp601589, ht := by decide },
  { original := ⟨49135, by norm_num⟩, p := 601591, hp := Block48896.hp601591, r := 425782, t := 12197, hrt := by decide, hc1 := Block48896.hc1601591, hpExp := Block48896.hpExp601591, ht := by decide },
  { original := ⟨49136, by norm_num⟩, p := 601607, hp := Block48896.hp601607, r := 259222, t := 416477, hrt := by decide, hc1 := Block48896.hc1601607, hpExp := Block48896.hpExp601607, ht := by decide },
  { original := ⟨49137, by norm_num⟩, p := 601631, hp := Block48896.hp601631, r := 180011, t := 534847, hrt := by decide, hc1 := Block48896.hc1601631, hpExp := Block48896.hpExp601631, ht := by decide },
  { original := ⟨49138, by norm_num⟩, p := 601651, hp := Block48896.hp601651, r := 400718, t := 428079, hrt := by decide, hc1 := Block48896.hc1601651, hpExp := Block48896.hpExp601651, ht := by decide },
  { original := ⟨49139, by norm_num⟩, p := 601669, hp := Block48896.hp601669, r := 58077, t := 202849, hrt := by decide, hc1 := Block48896.hc1601669, hpExp := Block48896.hpExp601669, ht := by decide },
  { original := ⟨49140, by norm_num⟩, p := 601669, hp := Block48896.hp601669, r := 433273, t := 59679, hrt := by decide, hc1 := Block48896.hc1601669, hpExp := Block48896.hpExp601669, ht := by decide },
  { original := ⟨49141, by norm_num⟩, p := 601669, hp := Block48896.hp601669, r := 571525, t := 339141, hrt := by decide, hc1 := Block48896.hc1601669, hpExp := Block48896.hpExp601669, ht := by decide },
  { original := ⟨49142, by norm_num⟩, p := 601687, hp := Block48896.hp601687, r := 43568, t := 362623, hrt := by decide, hc1 := Block48896.hc1601687, hpExp := Block48896.hpExp601687, ht := by decide },
  { original := ⟨49143, by norm_num⟩, p := 601717, hp := Block48896.hp601717, r := 346908, t := 141021, hrt := by decide, hc1 := Block48896.hc1601717, hpExp := Block48896.hpExp601717, ht := by decide },
  { original := ⟨49144, by norm_num⟩, p := 601747, hp := Block48896.hp601747, r := 597765, t := 194096, hrt := by decide, hc1 := Block48896.hc1601747, hpExp := Block48896.hpExp601747, ht := by decide },
  { original := ⟨49145, by norm_num⟩, p := 601751, hp := Block48896.hp601751, r := 593111, t := 81326, hrt := by decide, hc1 := Block48896.hc1601751, hpExp := Block48896.hpExp601751, ht := by decide },
  { original := ⟨49146, by norm_num⟩, p := 601759, hp := Block48896.hp601759, r := 289596, t := 571642, hrt := by decide, hc1 := Block48896.hc1601759, hpExp := Block48896.hpExp601759, ht := by decide },
  { original := ⟨49147, by norm_num⟩, p := 601763, hp := Block48896.hp601763, r := 128145, t := 346894, hrt := by decide, hc1 := Block48896.hc1601763, hpExp := Block48896.hpExp601763, ht := by decide },
  { original := ⟨49148, by norm_num⟩, p := 601771, hp := Block48896.hp601771, r := 243123, t := 492935, hrt := by decide, hc1 := Block48896.hc1601771, hpExp := Block48896.hpExp601771, ht := by decide },
  { original := ⟨49149, by norm_num⟩, p := 601771, hp := Block48896.hp601771, r := 534432, t := 540527, hrt := by decide, hc1 := Block48896.hc1601771, hpExp := Block48896.hpExp601771, ht := by decide },
  { original := ⟨49150, by norm_num⟩, p := 601771, hp := Block48896.hp601771, r := 582490, t := 170080, hrt := by decide, hc1 := Block48896.hc1601771, hpExp := Block48896.hpExp601771, ht := by decide },
  { original := ⟨49151, by norm_num⟩, p := 601823, hp := Block48896.hp601823, r := 387590, t := 214570, hrt := by decide, hc1 := Block48896.hc1601823, hpExp := Block48896.hpExp601823, ht := by decide },
  { original := ⟨49152, by norm_num⟩, p := 601831, hp := Block48896.hp601831, r := 23418, t := 521275, hrt := by decide, hc1 := Block48896.hc1601831, hpExp := Block48896.hpExp601831, ht := by decide },
  { original := ⟨49153, by norm_num⟩, p := 601883, hp := Block48896.hp601883, r := 262078, t := 509155, hrt := by decide, hc1 := Block48896.hc1601883, hpExp := Block48896.hpExp601883, ht := by decide },
  { original := ⟨49154, by norm_num⟩, p := 601883, hp := Block48896.hp601883, r := 275246, t := 342198, hrt := by decide, hc1 := Block48896.hc1601883, hpExp := Block48896.hpExp601883, ht := by decide },
  { original := ⟨49155, by norm_num⟩, p := 601883, hp := Block48896.hp601883, r := 504664, t := 352413, hrt := by decide, hc1 := Block48896.hc1601883, hpExp := Block48896.hpExp601883, ht := by decide },
  { original := ⟨49156, by norm_num⟩, p := 601889, hp := Block48896.hp601889, r := 175212, t := 561642, hrt := by decide, hc1 := Block48896.hc1601889, hpExp := Block48896.hpExp601889, ht := by decide },
  { original := ⟨49157, by norm_num⟩, p := 601897, hp := Block48896.hp601897, r := 585196, t := 409183, hrt := by decide, hc1 := Block48896.hc1601897, hpExp := Block48896.hpExp601897, ht := by decide },
  { original := ⟨49158, by norm_num⟩, p := 601943, hp := Block48896.hp601943, r := 101486, t := 450990, hrt := by decide, hc1 := Block48896.hc1601943, hpExp := Block48896.hpExp601943, ht := by decide },
  { original := ⟨49159, by norm_num⟩, p := 601961, hp := Block48896.hp601961, r := 302895, t := 453959, hrt := by decide, hc1 := Block48896.hc1601961, hpExp := Block48896.hpExp601961, ht := by decide },
  { original := ⟨49160, by norm_num⟩, p := 601969, hp := Block48896.hp601969, r := 593503, t := 51601, hrt := by decide, hc1 := Block48896.hc1601969, hpExp := Block48896.hpExp601969, ht := by decide },
  { original := ⟨49161, by norm_num⟩, p := 601981, hp := Block48896.hp601981, r := 566680, t := 115113, hrt := by decide, hc1 := Block48896.hc1601981, hpExp := Block48896.hpExp601981, ht := by decide },
  { original := ⟨49162, by norm_num⟩, p := 602029, hp := Block48896.hp602029, r := 434142, t := 12807, hrt := by decide, hc1 := Block48896.hc1602029, hpExp := Block48896.hpExp602029, ht := by decide },
  { original := ⟨49163, by norm_num⟩, p := 602033, hp := Block48896.hp602033, r := 8528, t := 401467, hrt := by decide, hc1 := Block48896.hc1602033, hpExp := Block48896.hpExp602033, ht := by decide },
  { original := ⟨49164, by norm_num⟩, p := 602033, hp := Block48896.hp602033, r := 44205, t := 598281, hrt := by decide, hc1 := Block48896.hc1602033, hpExp := Block48896.hpExp602033, ht := by decide },
  { original := ⟨49165, by norm_num⟩, p := 602033, hp := Block48896.hp602033, r := 438779, t := 204318, hrt := by decide, hc1 := Block48896.hc1602033, hpExp := Block48896.hpExp602033, ht := by decide },
  { original := ⟨49166, by norm_num⟩, p := 602039, hp := Block48896.hp602039, r := 114005, t := 67004, hrt := by decide, hc1 := Block48896.hc1602039, hpExp := Block48896.hpExp602039, ht := by decide },
  { original := ⟨49167, by norm_num⟩, p := 602039, hp := Block48896.hp602039, r := 207513, t := 37798, hrt := by decide, hc1 := Block48896.hc1602039, hpExp := Block48896.hpExp602039, ht := by decide },
  { original := ⟨49168, by norm_num⟩, p := 602039, hp := Block48896.hp602039, r := 395683, t := 497237, hrt := by decide, hc1 := Block48896.hc1602039, hpExp := Block48896.hpExp602039, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime48896 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert48896 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert48896_original : CertSeq 48896 cert48896 := by intro i; fin_cases i <;> rfl

theorem cert48896_rawRoot (i : Fin 256) : rawEval (cert48896 i).p (cert48896 i).r = 0 := by
  exact cert_rawRoot (cert48896 i)

@[simp] theorem prime48896_absNorm (i : Fin 256) :
    (prime48896 i).asIdeal.absNorm = (cert48896 i).p := by
  simp [prime48896]

@[simp] theorem prime48896_inertiaDeg (i : Fin 256) :
    (prime48896 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime48896]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert48896_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert48896_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime48896_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime48896_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
