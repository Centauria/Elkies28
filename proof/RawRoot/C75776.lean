import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block75776
theorem hp963341 : Nat.Prime 963341 := by norm_num
theorem hc1963341 : (K28Cubic.c1 : ZMod 963341) ≠ 0 := by decide
theorem hpExp963341 : ¬ 963341 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 963341 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp963343 : Nat.Prime 963343 := by norm_num
theorem hc1963343 : (K28Cubic.c1 : ZMod 963343) ≠ 0 := by decide
theorem hpExp963343 : ¬ 963343 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 963343 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp963349 : Nat.Prime 963349 := by norm_num
theorem hc1963349 : (K28Cubic.c1 : ZMod 963349) ≠ 0 := by decide
theorem hpExp963349 : ¬ 963349 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 963349 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp963367 : Nat.Prime 963367 := by norm_num
theorem hc1963367 : (K28Cubic.c1 : ZMod 963367) ≠ 0 := by decide
theorem hpExp963367 : ¬ 963367 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 963367 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp963397 : Nat.Prime 963397 := by norm_num
theorem hc1963397 : (K28Cubic.c1 : ZMod 963397) ≠ 0 := by decide
theorem hpExp963397 : ¬ 963397 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 963397 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp963419 : Nat.Prime 963419 := by norm_num
theorem hc1963419 : (K28Cubic.c1 : ZMod 963419) ≠ 0 := by decide
theorem hpExp963419 : ¬ 963419 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 963419 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp963427 : Nat.Prime 963427 := by norm_num
theorem hc1963427 : (K28Cubic.c1 : ZMod 963427) ≠ 0 := by decide
theorem hpExp963427 : ¬ 963427 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 963427 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp963461 : Nat.Prime 963461 := by norm_num
theorem hc1963461 : (K28Cubic.c1 : ZMod 963461) ≠ 0 := by decide
theorem hpExp963461 : ¬ 963461 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 963461 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp963481 : Nat.Prime 963481 := by norm_num
theorem hc1963481 : (K28Cubic.c1 : ZMod 963481) ≠ 0 := by decide
theorem hpExp963481 : ¬ 963481 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 963481 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp963497 : Nat.Prime 963497 := by norm_num
theorem hc1963497 : (K28Cubic.c1 : ZMod 963497) ≠ 0 := by decide
theorem hpExp963497 : ¬ 963497 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 963497 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp963559 : Nat.Prime 963559 := by norm_num
theorem hc1963559 : (K28Cubic.c1 : ZMod 963559) ≠ 0 := by decide
theorem hpExp963559 : ¬ 963559 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 963559 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp963581 : Nat.Prime 963581 := by norm_num
theorem hc1963581 : (K28Cubic.c1 : ZMod 963581) ≠ 0 := by decide
theorem hpExp963581 : ¬ 963581 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 963581 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp963607 : Nat.Prime 963607 := by norm_num
theorem hc1963607 : (K28Cubic.c1 : ZMod 963607) ≠ 0 := by decide
theorem hpExp963607 : ¬ 963607 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 963607 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp963629 : Nat.Prime 963629 := by norm_num
theorem hc1963629 : (K28Cubic.c1 : ZMod 963629) ≠ 0 := by decide
theorem hpExp963629 : ¬ 963629 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 963629 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp963643 : Nat.Prime 963643 := by norm_num
theorem hc1963643 : (K28Cubic.c1 : ZMod 963643) ≠ 0 := by decide
theorem hpExp963643 : ¬ 963643 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 963643 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp963653 : Nat.Prime 963653 := by norm_num
theorem hc1963653 : (K28Cubic.c1 : ZMod 963653) ≠ 0 := by decide
theorem hpExp963653 : ¬ 963653 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 963653 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp963667 : Nat.Prime 963667 := by norm_num
theorem hc1963667 : (K28Cubic.c1 : ZMod 963667) ≠ 0 := by decide
theorem hpExp963667 : ¬ 963667 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 963667 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp963689 : Nat.Prime 963689 := by norm_num
theorem hc1963689 : (K28Cubic.c1 : ZMod 963689) ≠ 0 := by decide
theorem hpExp963689 : ¬ 963689 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 963689 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp963691 : Nat.Prime 963691 := by norm_num
theorem hc1963691 : (K28Cubic.c1 : ZMod 963691) ≠ 0 := by decide
theorem hpExp963691 : ¬ 963691 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 963691 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp963701 : Nat.Prime 963701 := by norm_num
theorem hc1963701 : (K28Cubic.c1 : ZMod 963701) ≠ 0 := by decide
theorem hpExp963701 : ¬ 963701 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 963701 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp963707 : Nat.Prime 963707 := by norm_num
theorem hc1963707 : (K28Cubic.c1 : ZMod 963707) ≠ 0 := by decide
theorem hpExp963707 : ¬ 963707 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 963707 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp963719 : Nat.Prime 963719 := by norm_num
theorem hc1963719 : (K28Cubic.c1 : ZMod 963719) ≠ 0 := by decide
theorem hpExp963719 : ¬ 963719 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 963719 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp963731 : Nat.Prime 963731 := by norm_num
theorem hc1963731 : (K28Cubic.c1 : ZMod 963731) ≠ 0 := by decide
theorem hpExp963731 : ¬ 963731 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 963731 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp963763 : Nat.Prime 963763 := by norm_num
theorem hc1963763 : (K28Cubic.c1 : ZMod 963763) ≠ 0 := by decide
theorem hpExp963763 : ¬ 963763 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 963763 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp963779 : Nat.Prime 963779 := by norm_num
theorem hc1963779 : (K28Cubic.c1 : ZMod 963779) ≠ 0 := by decide
theorem hpExp963779 : ¬ 963779 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 963779 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp963799 : Nat.Prime 963799 := by norm_num
theorem hc1963799 : (K28Cubic.c1 : ZMod 963799) ≠ 0 := by decide
theorem hpExp963799 : ¬ 963799 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 963799 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp963811 : Nat.Prime 963811 := by norm_num
theorem hc1963811 : (K28Cubic.c1 : ZMod 963811) ≠ 0 := by decide
theorem hpExp963811 : ¬ 963811 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 963811 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp963871 : Nat.Prime 963871 := by norm_num
theorem hc1963871 : (K28Cubic.c1 : ZMod 963871) ≠ 0 := by decide
theorem hpExp963871 : ¬ 963871 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 963871 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp963877 : Nat.Prime 963877 := by norm_num
theorem hc1963877 : (K28Cubic.c1 : ZMod 963877) ≠ 0 := by decide
theorem hpExp963877 : ¬ 963877 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 963877 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp963899 : Nat.Prime 963899 := by norm_num
theorem hc1963899 : (K28Cubic.c1 : ZMod 963899) ≠ 0 := by decide
theorem hpExp963899 : ¬ 963899 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 963899 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp963901 : Nat.Prime 963901 := by norm_num
theorem hc1963901 : (K28Cubic.c1 : ZMod 963901) ≠ 0 := by decide
theorem hpExp963901 : ¬ 963901 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 963901 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp963943 : Nat.Prime 963943 := by norm_num
theorem hc1963943 : (K28Cubic.c1 : ZMod 963943) ≠ 0 := by decide
theorem hpExp963943 : ¬ 963943 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 963943 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp963973 : Nat.Prime 963973 := by norm_num
theorem hc1963973 : (K28Cubic.c1 : ZMod 963973) ≠ 0 := by decide
theorem hpExp963973 : ¬ 963973 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 963973 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp964027 : Nat.Prime 964027 := by norm_num
theorem hc1964027 : (K28Cubic.c1 : ZMod 964027) ≠ 0 := by decide
theorem hpExp964027 : ¬ 964027 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 964027 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp964039 : Nat.Prime 964039 := by norm_num
theorem hc1964039 : (K28Cubic.c1 : ZMod 964039) ≠ 0 := by decide
theorem hpExp964039 : ¬ 964039 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 964039 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp964049 : Nat.Prime 964049 := by norm_num
theorem hc1964049 : (K28Cubic.c1 : ZMod 964049) ≠ 0 := by decide
theorem hpExp964049 : ¬ 964049 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 964049 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp964081 : Nat.Prime 964081 := by norm_num
theorem hc1964081 : (K28Cubic.c1 : ZMod 964081) ≠ 0 := by decide
theorem hpExp964081 : ¬ 964081 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 964081 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp964133 : Nat.Prime 964133 := by norm_num
theorem hc1964133 : (K28Cubic.c1 : ZMod 964133) ≠ 0 := by decide
theorem hpExp964133 : ¬ 964133 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 964133 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp964219 : Nat.Prime 964219 := by norm_num
theorem hc1964219 : (K28Cubic.c1 : ZMod 964219) ≠ 0 := by decide
theorem hpExp964219 : ¬ 964219 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 964219 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp964253 : Nat.Prime 964253 := by norm_num
theorem hc1964253 : (K28Cubic.c1 : ZMod 964253) ≠ 0 := by decide
theorem hpExp964253 : ¬ 964253 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 964253 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp964259 : Nat.Prime 964259 := by norm_num
theorem hc1964259 : (K28Cubic.c1 : ZMod 964259) ≠ 0 := by decide
theorem hpExp964259 : ¬ 964259 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 964259 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp964283 : Nat.Prime 964283 := by norm_num
theorem hc1964283 : (K28Cubic.c1 : ZMod 964283) ≠ 0 := by decide
theorem hpExp964283 : ¬ 964283 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 964283 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp964289 : Nat.Prime 964289 := by norm_num
theorem hc1964289 : (K28Cubic.c1 : ZMod 964289) ≠ 0 := by decide
theorem hpExp964289 : ¬ 964289 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 964289 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp964303 : Nat.Prime 964303 := by norm_num
theorem hc1964303 : (K28Cubic.c1 : ZMod 964303) ≠ 0 := by decide
theorem hpExp964303 : ¬ 964303 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 964303 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp964333 : Nat.Prime 964333 := by norm_num
theorem hc1964333 : (K28Cubic.c1 : ZMod 964333) ≠ 0 := by decide
theorem hpExp964333 : ¬ 964333 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 964333 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp964339 : Nat.Prime 964339 := by norm_num
theorem hc1964339 : (K28Cubic.c1 : ZMod 964339) ≠ 0 := by decide
theorem hpExp964339 : ¬ 964339 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 964339 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp964351 : Nat.Prime 964351 := by norm_num
theorem hc1964351 : (K28Cubic.c1 : ZMod 964351) ≠ 0 := by decide
theorem hpExp964351 : ¬ 964351 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 964351 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp964357 : Nat.Prime 964357 := by norm_num
theorem hc1964357 : (K28Cubic.c1 : ZMod 964357) ≠ 0 := by decide
theorem hpExp964357 : ¬ 964357 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 964357 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp964373 : Nat.Prime 964373 := by norm_num
theorem hc1964373 : (K28Cubic.c1 : ZMod 964373) ≠ 0 := by decide
theorem hpExp964373 : ¬ 964373 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 964373 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp964433 : Nat.Prime 964433 := by norm_num
theorem hc1964433 : (K28Cubic.c1 : ZMod 964433) ≠ 0 := by decide
theorem hpExp964433 : ¬ 964433 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 964433 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp964499 : Nat.Prime 964499 := by norm_num
theorem hc1964499 : (K28Cubic.c1 : ZMod 964499) ≠ 0 := by decide
theorem hpExp964499 : ¬ 964499 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 964499 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp964501 : Nat.Prime 964501 := by norm_num
theorem hc1964501 : (K28Cubic.c1 : ZMod 964501) ≠ 0 := by decide
theorem hpExp964501 : ¬ 964501 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 964501 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp964507 : Nat.Prime 964507 := by norm_num
theorem hc1964507 : (K28Cubic.c1 : ZMod 964507) ≠ 0 := by decide
theorem hpExp964507 : ¬ 964507 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 964507 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp964517 : Nat.Prime 964517 := by norm_num
theorem hc1964517 : (K28Cubic.c1 : ZMod 964517) ≠ 0 := by decide
theorem hpExp964517 : ¬ 964517 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 964517 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp964519 : Nat.Prime 964519 := by norm_num
theorem hc1964519 : (K28Cubic.c1 : ZMod 964519) ≠ 0 := by decide
theorem hpExp964519 : ¬ 964519 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 964519 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp964531 : Nat.Prime 964531 := by norm_num
theorem hc1964531 : (K28Cubic.c1 : ZMod 964531) ≠ 0 := by decide
theorem hpExp964531 : ¬ 964531 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 964531 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp964559 : Nat.Prime 964559 := by norm_num
theorem hc1964559 : (K28Cubic.c1 : ZMod 964559) ≠ 0 := by decide
theorem hpExp964559 : ¬ 964559 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 964559 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp964571 : Nat.Prime 964571 := by norm_num
theorem hc1964571 : (K28Cubic.c1 : ZMod 964571) ≠ 0 := by decide
theorem hpExp964571 : ¬ 964571 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 964571 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp964577 : Nat.Prime 964577 := by norm_num
theorem hc1964577 : (K28Cubic.c1 : ZMod 964577) ≠ 0 := by decide
theorem hpExp964577 : ¬ 964577 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 964577 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp964583 : Nat.Prime 964583 := by norm_num
theorem hc1964583 : (K28Cubic.c1 : ZMod 964583) ≠ 0 := by decide
theorem hpExp964583 : ¬ 964583 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 964583 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp964589 : Nat.Prime 964589 := by norm_num
theorem hc1964589 : (K28Cubic.c1 : ZMod 964589) ≠ 0 := by decide
theorem hpExp964589 : ¬ 964589 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 964589 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp964637 : Nat.Prime 964637 := by norm_num
theorem hc1964637 : (K28Cubic.c1 : ZMod 964637) ≠ 0 := by decide
theorem hpExp964637 : ¬ 964637 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 964637 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp964661 : Nat.Prime 964661 := by norm_num
theorem hc1964661 : (K28Cubic.c1 : ZMod 964661) ≠ 0 := by decide
theorem hpExp964661 : ¬ 964661 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 964661 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp964693 : Nat.Prime 964693 := by norm_num
theorem hc1964693 : (K28Cubic.c1 : ZMod 964693) ≠ 0 := by decide
theorem hpExp964693 : ¬ 964693 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 964693 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp964697 : Nat.Prime 964697 := by norm_num
theorem hc1964697 : (K28Cubic.c1 : ZMod 964697) ≠ 0 := by decide
theorem hpExp964697 : ¬ 964697 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 964697 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp964703 : Nat.Prime 964703 := by norm_num
theorem hc1964703 : (K28Cubic.c1 : ZMod 964703) ≠ 0 := by decide
theorem hpExp964703 : ¬ 964703 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 964703 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp964721 : Nat.Prime 964721 := by norm_num
theorem hc1964721 : (K28Cubic.c1 : ZMod 964721) ≠ 0 := by decide
theorem hpExp964721 : ¬ 964721 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 964721 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp964753 : Nat.Prime 964753 := by norm_num
theorem hc1964753 : (K28Cubic.c1 : ZMod 964753) ≠ 0 := by decide
theorem hpExp964753 : ¬ 964753 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 964753 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp964757 : Nat.Prime 964757 := by norm_num
theorem hc1964757 : (K28Cubic.c1 : ZMod 964757) ≠ 0 := by decide
theorem hpExp964757 : ¬ 964757 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 964757 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp964783 : Nat.Prime 964783 := by norm_num
theorem hc1964783 : (K28Cubic.c1 : ZMod 964783) ≠ 0 := by decide
theorem hpExp964783 : ¬ 964783 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 964783 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp964823 : Nat.Prime 964823 := by norm_num
theorem hc1964823 : (K28Cubic.c1 : ZMod 964823) ≠ 0 := by decide
theorem hpExp964823 : ¬ 964823 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 964823 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp964829 : Nat.Prime 964829 := by norm_num
theorem hc1964829 : (K28Cubic.c1 : ZMod 964829) ≠ 0 := by decide
theorem hpExp964829 : ¬ 964829 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 964829 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp964861 : Nat.Prime 964861 := by norm_num
theorem hc1964861 : (K28Cubic.c1 : ZMod 964861) ≠ 0 := by decide
theorem hpExp964861 : ¬ 964861 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 964861 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp964879 : Nat.Prime 964879 := by norm_num
theorem hc1964879 : (K28Cubic.c1 : ZMod 964879) ≠ 0 := by decide
theorem hpExp964879 : ¬ 964879 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 964879 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp964883 : Nat.Prime 964883 := by norm_num
theorem hc1964883 : (K28Cubic.c1 : ZMod 964883) ≠ 0 := by decide
theorem hpExp964883 : ¬ 964883 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 964883 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp964889 : Nat.Prime 964889 := by norm_num
theorem hc1964889 : (K28Cubic.c1 : ZMod 964889) ≠ 0 := by decide
theorem hpExp964889 : ¬ 964889 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 964889 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp964897 : Nat.Prime 964897 := by norm_num
theorem hc1964897 : (K28Cubic.c1 : ZMod 964897) ≠ 0 := by decide
theorem hpExp964897 : ¬ 964897 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 964897 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp964927 : Nat.Prime 964927 := by norm_num
theorem hc1964927 : (K28Cubic.c1 : ZMod 964927) ≠ 0 := by decide
theorem hpExp964927 : ¬ 964927 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 964927 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp964969 : Nat.Prime 964969 := by norm_num
theorem hc1964969 : (K28Cubic.c1 : ZMod 964969) ≠ 0 := by decide
theorem hpExp964969 : ¬ 964969 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 964969 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp964973 : Nat.Prime 964973 := by norm_num
theorem hc1964973 : (K28Cubic.c1 : ZMod 964973) ≠ 0 := by decide
theorem hpExp964973 : ¬ 964973 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 964973 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp965023 : Nat.Prime 965023 := by norm_num
theorem hc1965023 : (K28Cubic.c1 : ZMod 965023) ≠ 0 := by decide
theorem hpExp965023 : ¬ 965023 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 965023 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp965047 : Nat.Prime 965047 := by norm_num
theorem hc1965047 : (K28Cubic.c1 : ZMod 965047) ≠ 0 := by decide
theorem hpExp965047 : ¬ 965047 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 965047 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp965087 : Nat.Prime 965087 := by norm_num
theorem hc1965087 : (K28Cubic.c1 : ZMod 965087) ≠ 0 := by decide
theorem hpExp965087 : ¬ 965087 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 965087 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp965113 : Nat.Prime 965113 := by norm_num
theorem hc1965113 : (K28Cubic.c1 : ZMod 965113) ≠ 0 := by decide
theorem hpExp965113 : ¬ 965113 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 965113 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp965117 : Nat.Prime 965117 := by norm_num
theorem hc1965117 : (K28Cubic.c1 : ZMod 965117) ≠ 0 := by decide
theorem hpExp965117 : ¬ 965117 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 965117 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp965131 : Nat.Prime 965131 := by norm_num
theorem hc1965131 : (K28Cubic.c1 : ZMod 965131) ≠ 0 := by decide
theorem hpExp965131 : ¬ 965131 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 965131 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp965147 : Nat.Prime 965147 := by norm_num
theorem hc1965147 : (K28Cubic.c1 : ZMod 965147) ≠ 0 := by decide
theorem hpExp965147 : ¬ 965147 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 965147 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp965161 : Nat.Prime 965161 := by norm_num
theorem hc1965161 : (K28Cubic.c1 : ZMod 965161) ≠ 0 := by decide
theorem hpExp965161 : ¬ 965161 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 965161 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp965189 : Nat.Prime 965189 := by norm_num
theorem hc1965189 : (K28Cubic.c1 : ZMod 965189) ≠ 0 := by decide
theorem hpExp965189 : ¬ 965189 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 965189 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp965197 : Nat.Prime 965197 := by norm_num
theorem hc1965197 : (K28Cubic.c1 : ZMod 965197) ≠ 0 := by decide
theorem hpExp965197 : ¬ 965197 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 965197 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp965201 : Nat.Prime 965201 := by norm_num
theorem hc1965201 : (K28Cubic.c1 : ZMod 965201) ≠ 0 := by decide
theorem hpExp965201 : ¬ 965201 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 965201 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp965233 : Nat.Prime 965233 := by norm_num
theorem hc1965233 : (K28Cubic.c1 : ZMod 965233) ≠ 0 := by decide
theorem hpExp965233 : ¬ 965233 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 965233 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp965267 : Nat.Prime 965267 := by norm_num
theorem hc1965267 : (K28Cubic.c1 : ZMod 965267) ≠ 0 := by decide
theorem hpExp965267 : ¬ 965267 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 965267 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp965303 : Nat.Prime 965303 := by norm_num
theorem hc1965303 : (K28Cubic.c1 : ZMod 965303) ≠ 0 := by decide
theorem hpExp965303 : ¬ 965303 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 965303 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp965329 : Nat.Prime 965329 := by norm_num
theorem hc1965329 : (K28Cubic.c1 : ZMod 965329) ≠ 0 := by decide
theorem hpExp965329 : ¬ 965329 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 965329 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp965357 : Nat.Prime 965357 := by norm_num
theorem hc1965357 : (K28Cubic.c1 : ZMod 965357) ≠ 0 := by decide
theorem hpExp965357 : ¬ 965357 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 965357 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp965399 : Nat.Prime 965399 := by norm_num
theorem hc1965399 : (K28Cubic.c1 : ZMod 965399) ≠ 0 := by decide
theorem hpExp965399 : ¬ 965399 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 965399 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp965407 : Nat.Prime 965407 := by norm_num
theorem hc1965407 : (K28Cubic.c1 : ZMod 965407) ≠ 0 := by decide
theorem hpExp965407 : ¬ 965407 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 965407 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp965411 : Nat.Prime 965411 := by norm_num
theorem hc1965411 : (K28Cubic.c1 : ZMod 965411) ≠ 0 := by decide
theorem hpExp965411 : ¬ 965411 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 965411 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp965423 : Nat.Prime 965423 := by norm_num
theorem hc1965423 : (K28Cubic.c1 : ZMod 965423) ≠ 0 := by decide
theorem hpExp965423 : ¬ 965423 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 965423 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp965429 : Nat.Prime 965429 := by norm_num
theorem hc1965429 : (K28Cubic.c1 : ZMod 965429) ≠ 0 := by decide
theorem hpExp965429 : ¬ 965429 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 965429 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp965453 : Nat.Prime 965453 := by norm_num
theorem hc1965453 : (K28Cubic.c1 : ZMod 965453) ≠ 0 := by decide
theorem hpExp965453 : ¬ 965453 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 965453 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp965467 : Nat.Prime 965467 := by norm_num
theorem hc1965467 : (K28Cubic.c1 : ZMod 965467) ≠ 0 := by decide
theorem hpExp965467 : ¬ 965467 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 965467 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp965491 : Nat.Prime 965491 := by norm_num
theorem hc1965491 : (K28Cubic.c1 : ZMod 965491) ≠ 0 := by decide
theorem hpExp965491 : ¬ 965491 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 965491 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp965519 : Nat.Prime 965519 := by norm_num
theorem hc1965519 : (K28Cubic.c1 : ZMod 965519) ≠ 0 := by decide
theorem hpExp965519 : ¬ 965519 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 965519 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp965603 : Nat.Prime 965603 := by norm_num
theorem hc1965603 : (K28Cubic.c1 : ZMod 965603) ≠ 0 := by decide
theorem hpExp965603 : ¬ 965603 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 965603 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp965611 : Nat.Prime 965611 := by norm_num
theorem hc1965611 : (K28Cubic.c1 : ZMod 965611) ≠ 0 := by decide
theorem hpExp965611 : ¬ 965611 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 965611 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp965621 : Nat.Prime 965621 := by norm_num
theorem hc1965621 : (K28Cubic.c1 : ZMod 965621) ≠ 0 := by decide
theorem hpExp965621 : ¬ 965621 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 965621 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp965623 : Nat.Prime 965623 := by norm_num
theorem hc1965623 : (K28Cubic.c1 : ZMod 965623) ≠ 0 := by decide
theorem hpExp965623 : ¬ 965623 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 965623 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp965639 : Nat.Prime 965639 := by norm_num
theorem hc1965639 : (K28Cubic.c1 : ZMod 965639) ≠ 0 := by decide
theorem hpExp965639 : ¬ 965639 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 965639 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp965677 : Nat.Prime 965677 := by norm_num
theorem hc1965677 : (K28Cubic.c1 : ZMod 965677) ≠ 0 := by decide
theorem hpExp965677 : ¬ 965677 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 965677 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp965777 : Nat.Prime 965777 := by norm_num
theorem hc1965777 : (K28Cubic.c1 : ZMod 965777) ≠ 0 := by decide
theorem hpExp965777 : ¬ 965777 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 965777 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp965791 : Nat.Prime 965791 := by norm_num
theorem hc1965791 : (K28Cubic.c1 : ZMod 965791) ≠ 0 := by decide
theorem hpExp965791 : ¬ 965791 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 965791 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp965801 : Nat.Prime 965801 := by norm_num
theorem hc1965801 : (K28Cubic.c1 : ZMod 965801) ≠ 0 := by decide
theorem hpExp965801 : ¬ 965801 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 965801 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp965857 : Nat.Prime 965857 := by norm_num
theorem hc1965857 : (K28Cubic.c1 : ZMod 965857) ≠ 0 := by decide
theorem hpExp965857 : ¬ 965857 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 965857 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp965893 : Nat.Prime 965893 := by norm_num
theorem hc1965893 : (K28Cubic.c1 : ZMod 965893) ≠ 0 := by decide
theorem hpExp965893 : ¬ 965893 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 965893 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp965953 : Nat.Prime 965953 := by norm_num
theorem hc1965953 : (K28Cubic.c1 : ZMod 965953) ≠ 0 := by decide
theorem hpExp965953 : ¬ 965953 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 965953 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp965969 : Nat.Prime 965969 := by norm_num
theorem hc1965969 : (K28Cubic.c1 : ZMod 965969) ≠ 0 := by decide
theorem hpExp965969 : ¬ 965969 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 965969 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp965989 : Nat.Prime 965989 := by norm_num
theorem hc1965989 : (K28Cubic.c1 : ZMod 965989) ≠ 0 := by decide
theorem hpExp965989 : ¬ 965989 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 965989 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp966013 : Nat.Prime 966013 := by norm_num
theorem hc1966013 : (K28Cubic.c1 : ZMod 966013) ≠ 0 := by decide
theorem hpExp966013 : ¬ 966013 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 966013 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp966029 : Nat.Prime 966029 := by norm_num
theorem hc1966029 : (K28Cubic.c1 : ZMod 966029) ≠ 0 := by decide
theorem hpExp966029 : ¬ 966029 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 966029 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp966113 : Nat.Prime 966113 := by norm_num
theorem hc1966113 : (K28Cubic.c1 : ZMod 966113) ≠ 0 := by decide
theorem hpExp966113 : ¬ 966113 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 966113 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp966139 : Nat.Prime 966139 := by norm_num
theorem hc1966139 : (K28Cubic.c1 : ZMod 966139) ≠ 0 := by decide
theorem hpExp966139 : ¬ 966139 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 966139 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp966149 : Nat.Prime 966149 := by norm_num
theorem hc1966149 : (K28Cubic.c1 : ZMod 966149) ≠ 0 := by decide
theorem hpExp966149 : ¬ 966149 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 966149 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp966191 : Nat.Prime 966191 := by norm_num
theorem hc1966191 : (K28Cubic.c1 : ZMod 966191) ≠ 0 := by decide
theorem hpExp966191 : ¬ 966191 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 966191 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp966211 : Nat.Prime 966211 := by norm_num
theorem hc1966211 : (K28Cubic.c1 : ZMod 966211) ≠ 0 := by decide
theorem hpExp966211 : ¬ 966211 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 966211 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp966221 : Nat.Prime 966221 := by norm_num
theorem hc1966221 : (K28Cubic.c1 : ZMod 966221) ≠ 0 := by decide
theorem hpExp966221 : ¬ 966221 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 966221 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp966241 : Nat.Prime 966241 := by norm_num
theorem hc1966241 : (K28Cubic.c1 : ZMod 966241) ≠ 0 := by decide
theorem hpExp966241 : ¬ 966241 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 966241 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp966257 : Nat.Prime 966257 := by norm_num
theorem hc1966257 : (K28Cubic.c1 : ZMod 966257) ≠ 0 := by decide
theorem hpExp966257 : ¬ 966257 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 966257 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp966271 : Nat.Prime 966271 := by norm_num
theorem hc1966271 : (K28Cubic.c1 : ZMod 966271) ≠ 0 := by decide
theorem hpExp966271 : ¬ 966271 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 966271 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp966293 : Nat.Prime 966293 := by norm_num
theorem hc1966293 : (K28Cubic.c1 : ZMod 966293) ≠ 0 := by decide
theorem hpExp966293 : ¬ 966293 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 966293 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp966307 : Nat.Prime 966307 := by norm_num
theorem hc1966307 : (K28Cubic.c1 : ZMod 966307) ≠ 0 := by decide
theorem hpExp966307 : ¬ 966307 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 966307 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp966313 : Nat.Prime 966313 := by norm_num
theorem hc1966313 : (K28Cubic.c1 : ZMod 966313) ≠ 0 := by decide
theorem hpExp966313 : ¬ 966313 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 966313 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp966319 : Nat.Prime 966319 := by norm_num
theorem hc1966319 : (K28Cubic.c1 : ZMod 966319) ≠ 0 := by decide
theorem hpExp966319 : ¬ 966319 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 966319 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp966337 : Nat.Prime 966337 := by norm_num
theorem hc1966337 : (K28Cubic.c1 : ZMod 966337) ≠ 0 := by decide
theorem hpExp966337 : ¬ 966337 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 966337 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp966353 : Nat.Prime 966353 := by norm_num
theorem hc1966353 : (K28Cubic.c1 : ZMod 966353) ≠ 0 := by decide
theorem hpExp966353 : ¬ 966353 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 966353 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp966377 : Nat.Prime 966377 := by norm_num
theorem hc1966377 : (K28Cubic.c1 : ZMod 966377) ≠ 0 := by decide
theorem hpExp966377 : ¬ 966377 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 966377 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp966379 : Nat.Prime 966379 := by norm_num
theorem hc1966379 : (K28Cubic.c1 : ZMod 966379) ≠ 0 := by decide
theorem hpExp966379 : ¬ 966379 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 966379 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp966409 : Nat.Prime 966409 := by norm_num
theorem hc1966409 : (K28Cubic.c1 : ZMod 966409) ≠ 0 := by decide
theorem hpExp966409 : ¬ 966409 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 966409 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp966419 : Nat.Prime 966419 := by norm_num
theorem hc1966419 : (K28Cubic.c1 : ZMod 966419) ≠ 0 := by decide
theorem hpExp966419 : ¬ 966419 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 966419 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp966439 : Nat.Prime 966439 := by norm_num
theorem hc1966439 : (K28Cubic.c1 : ZMod 966439) ≠ 0 := by decide
theorem hpExp966439 : ¬ 966439 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 966439 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp966463 : Nat.Prime 966463 := by norm_num
theorem hc1966463 : (K28Cubic.c1 : ZMod 966463) ≠ 0 := by decide
theorem hpExp966463 : ¬ 966463 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 966463 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp966481 : Nat.Prime 966481 := by norm_num
theorem hc1966481 : (K28Cubic.c1 : ZMod 966481) ≠ 0 := by decide
theorem hpExp966481 : ¬ 966481 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 966481 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp966491 : Nat.Prime 966491 := by norm_num
theorem hc1966491 : (K28Cubic.c1 : ZMod 966491) ≠ 0 := by decide
theorem hpExp966491 : ¬ 966491 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 966491 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp966509 : Nat.Prime 966509 := by norm_num
theorem hc1966509 : (K28Cubic.c1 : ZMod 966509) ≠ 0 := by decide
theorem hpExp966509 : ¬ 966509 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 966509 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp966527 : Nat.Prime 966527 := by norm_num
theorem hc1966527 : (K28Cubic.c1 : ZMod 966527) ≠ 0 := by decide
theorem hpExp966527 : ¬ 966527 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 966527 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp966547 : Nat.Prime 966547 := by norm_num
theorem hc1966547 : (K28Cubic.c1 : ZMod 966547) ≠ 0 := by decide
theorem hpExp966547 : ¬ 966547 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 966547 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp966583 : Nat.Prime 966583 := by norm_num
theorem hc1966583 : (K28Cubic.c1 : ZMod 966583) ≠ 0 := by decide
theorem hpExp966583 : ¬ 966583 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 966583 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp966613 : Nat.Prime 966613 := by norm_num
theorem hc1966613 : (K28Cubic.c1 : ZMod 966613) ≠ 0 := by decide
theorem hpExp966613 : ¬ 966613 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 966613 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp966619 : Nat.Prime 966619 := by norm_num
theorem hc1966619 : (K28Cubic.c1 : ZMod 966619) ≠ 0 := by decide
theorem hpExp966619 : ¬ 966619 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 966619 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp966631 : Nat.Prime 966631 := by norm_num
theorem hc1966631 : (K28Cubic.c1 : ZMod 966631) ≠ 0 := by decide
theorem hpExp966631 : ¬ 966631 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 966631 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp966659 : Nat.Prime 966659 := by norm_num
theorem hc1966659 : (K28Cubic.c1 : ZMod 966659) ≠ 0 := by decide
theorem hpExp966659 : ¬ 966659 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 966659 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp966661 : Nat.Prime 966661 := by norm_num
theorem hc1966661 : (K28Cubic.c1 : ZMod 966661) ≠ 0 := by decide
theorem hpExp966661 : ¬ 966661 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 966661 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp966727 : Nat.Prime 966727 := by norm_num
theorem hc1966727 : (K28Cubic.c1 : ZMod 966727) ≠ 0 := by decide
theorem hpExp966727 : ¬ 966727 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 966727 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp966781 : Nat.Prime 966781 := by norm_num
theorem hc1966781 : (K28Cubic.c1 : ZMod 966781) ≠ 0 := by decide
theorem hpExp966781 : ¬ 966781 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 966781 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp966817 : Nat.Prime 966817 := by norm_num
theorem hc1966817 : (K28Cubic.c1 : ZMod 966817) ≠ 0 := by decide
theorem hpExp966817 : ¬ 966817 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 966817 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp966863 : Nat.Prime 966863 := by norm_num
theorem hc1966863 : (K28Cubic.c1 : ZMod 966863) ≠ 0 := by decide
theorem hpExp966863 : ¬ 966863 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 966863 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp966871 : Nat.Prime 966871 := by norm_num
theorem hc1966871 : (K28Cubic.c1 : ZMod 966871) ≠ 0 := by decide
theorem hpExp966871 : ¬ 966871 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 966871 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp966883 : Nat.Prime 966883 := by norm_num
theorem hc1966883 : (K28Cubic.c1 : ZMod 966883) ≠ 0 := by decide
theorem hpExp966883 : ¬ 966883 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 966883 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp966913 : Nat.Prime 966913 := by norm_num
theorem hc1966913 : (K28Cubic.c1 : ZMod 966913) ≠ 0 := by decide
theorem hpExp966913 : ¬ 966913 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 966913 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp966923 : Nat.Prime 966923 := by norm_num
theorem hc1966923 : (K28Cubic.c1 : ZMod 966923) ≠ 0 := by decide
theorem hpExp966923 : ¬ 966923 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 966923 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp966961 : Nat.Prime 966961 := by norm_num
theorem hc1966961 : (K28Cubic.c1 : ZMod 966961) ≠ 0 := by decide
theorem hpExp966961 : ¬ 966961 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 966961 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp966971 : Nat.Prime 966971 := by norm_num
theorem hc1966971 : (K28Cubic.c1 : ZMod 966971) ≠ 0 := by decide
theorem hpExp966971 : ¬ 966971 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 966971 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp966991 : Nat.Prime 966991 := by norm_num
theorem hc1966991 : (K28Cubic.c1 : ZMod 966991) ≠ 0 := by decide
theorem hpExp966991 : ¬ 966991 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 966991 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp966997 : Nat.Prime 966997 := by norm_num
theorem hc1966997 : (K28Cubic.c1 : ZMod 966997) ≠ 0 := by decide
theorem hpExp966997 : ¬ 966997 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 966997 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp967003 : Nat.Prime 967003 := by norm_num
theorem hc1967003 : (K28Cubic.c1 : ZMod 967003) ≠ 0 := by decide
theorem hpExp967003 : ¬ 967003 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 967003 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp967111 : Nat.Prime 967111 := by norm_num
theorem hc1967111 : (K28Cubic.c1 : ZMod 967111) ≠ 0 := by decide
theorem hpExp967111 : ¬ 967111 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 967111 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp967129 : Nat.Prime 967129 := by norm_num
theorem hc1967129 : (K28Cubic.c1 : ZMod 967129) ≠ 0 := by decide
theorem hpExp967129 : ¬ 967129 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 967129 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block75776

/-- Raw-root certificates 75776 through 76031; original columns are stored explicitly. -/
def cert75776 : Fin 256 → RootCert := ![
  { original := ⟨75793, by norm_num⟩, p := 963341, hp := Block75776.hp963341, r := 474221, t := 425745, hrt := by decide, hc1 := Block75776.hc1963341, hpExp := Block75776.hpExp963341, ht := by decide },
  { original := ⟨75794, by norm_num⟩, p := 963343, hp := Block75776.hp963343, r := 348477, t := 469661, hrt := by decide, hc1 := Block75776.hc1963343, hpExp := Block75776.hpExp963343, ht := by decide },
  { original := ⟨75795, by norm_num⟩, p := 963349, hp := Block75776.hp963349, r := 191318, t := 221036, hrt := by decide, hc1 := Block75776.hc1963349, hpExp := Block75776.hpExp963349, ht := by decide },
  { original := ⟨75796, by norm_num⟩, p := 963367, hp := Block75776.hp963367, r := 82029, t := 431934, hrt := by decide, hc1 := Block75776.hc1963367, hpExp := Block75776.hpExp963367, ht := by decide },
  { original := ⟨75797, by norm_num⟩, p := 963397, hp := Block75776.hp963397, r := 71359, t := 688885, hrt := by decide, hc1 := Block75776.hc1963397, hpExp := Block75776.hpExp963397, ht := by decide },
  { original := ⟨75798, by norm_num⟩, p := 963397, hp := Block75776.hp963397, r := 918685, t := 636970, hrt := by decide, hc1 := Block75776.hc1963397, hpExp := Block75776.hpExp963397, ht := by decide },
  { original := ⟨75799, by norm_num⟩, p := 963397, hp := Block75776.hp963397, r := 949155, t := 600939, hrt := by decide, hc1 := Block75776.hc1963397, hpExp := Block75776.hpExp963397, ht := by decide },
  { original := ⟨75800, by norm_num⟩, p := 963419, hp := Block75776.hp963419, r := 239022, t := 676471, hrt := by decide, hc1 := Block75776.hc1963419, hpExp := Block75776.hpExp963419, ht := by decide },
  { original := ⟨75801, by norm_num⟩, p := 963419, hp := Block75776.hp963419, r := 307883, t := 555529, hrt := by decide, hc1 := Block75776.hc1963419, hpExp := Block75776.hpExp963419, ht := by decide },
  { original := ⟨75802, by norm_num⟩, p := 963419, hp := Block75776.hp963419, r := 920846, t := 694838, hrt := by decide, hc1 := Block75776.hc1963419, hpExp := Block75776.hpExp963419, ht := by decide },
  { original := ⟨75803, by norm_num⟩, p := 963427, hp := Block75776.hp963427, r := 734164, t := 133142, hrt := by decide, hc1 := Block75776.hc1963427, hpExp := Block75776.hpExp963427, ht := by decide },
  { original := ⟨75804, by norm_num⟩, p := 963461, hp := Block75776.hp963461, r := 416154, t := 212061, hrt := by decide, hc1 := Block75776.hc1963461, hpExp := Block75776.hpExp963461, ht := by decide },
  { original := ⟨75805, by norm_num⟩, p := 963481, hp := Block75776.hp963481, r := 499878, t := 100485, hrt := by decide, hc1 := Block75776.hc1963481, hpExp := Block75776.hpExp963481, ht := by decide },
  { original := ⟨75806, by norm_num⟩, p := 963497, hp := Block75776.hp963497, r := 788931, t := 853536, hrt := by decide, hc1 := Block75776.hc1963497, hpExp := Block75776.hpExp963497, ht := by decide },
  { original := ⟨75807, by norm_num⟩, p := 963559, hp := Block75776.hp963559, r := 891575, t := 933118, hrt := by decide, hc1 := Block75776.hc1963559, hpExp := Block75776.hpExp963559, ht := by decide },
  { original := ⟨75808, by norm_num⟩, p := 963581, hp := Block75776.hp963581, r := 540215, t := 825880, hrt := by decide, hc1 := Block75776.hc1963581, hpExp := Block75776.hpExp963581, ht := by decide },
  { original := ⟨75809, by norm_num⟩, p := 963607, hp := Block75776.hp963607, r := 804056, t := 247101, hrt := by decide, hc1 := Block75776.hc1963607, hpExp := Block75776.hpExp963607, ht := by decide },
  { original := ⟨75810, by norm_num⟩, p := 963629, hp := Block75776.hp963629, r := 301450, t := 667560, hrt := by decide, hc1 := Block75776.hc1963629, hpExp := Block75776.hpExp963629, ht := by decide },
  { original := ⟨75811, by norm_num⟩, p := 963643, hp := Block75776.hp963643, r := 243767, t := 264444, hrt := by decide, hc1 := Block75776.hc1963643, hpExp := Block75776.hpExp963643, ht := by decide },
  { original := ⟨75812, by norm_num⟩, p := 963653, hp := Block75776.hp963653, r := 877182, t := 539670, hrt := by decide, hc1 := Block75776.hc1963653, hpExp := Block75776.hpExp963653, ht := by decide },
  { original := ⟨75813, by norm_num⟩, p := 963667, hp := Block75776.hp963667, r := 294270, t := 674492, hrt := by decide, hc1 := Block75776.hc1963667, hpExp := Block75776.hpExp963667, ht := by decide },
  { original := ⟨75814, by norm_num⟩, p := 963667, hp := Block75776.hp963667, r := 313328, t := 387708, hrt := by decide, hc1 := Block75776.hc1963667, hpExp := Block75776.hpExp963667, ht := by decide },
  { original := ⟨75815, by norm_num⟩, p := 963667, hp := Block75776.hp963667, r := 438955, t := 865134, hrt := by decide, hc1 := Block75776.hc1963667, hpExp := Block75776.hpExp963667, ht := by decide },
  { original := ⟨75816, by norm_num⟩, p := 963689, hp := Block75776.hp963689, r := 737304, t := 649692, hrt := by decide, hc1 := Block75776.hc1963689, hpExp := Block75776.hpExp963689, ht := by decide },
  { original := ⟨75817, by norm_num⟩, p := 963691, hp := Block75776.hp963691, r := 145209, t := 251039, hrt := by decide, hc1 := Block75776.hc1963691, hpExp := Block75776.hpExp963691, ht := by decide },
  { original := ⟨75818, by norm_num⟩, p := 963691, hp := Block75776.hp963691, r := 161166, t := 3629, hrt := by decide, hc1 := Block75776.hc1963691, hpExp := Block75776.hpExp963691, ht := by decide },
  { original := ⟨75819, by norm_num⟩, p := 963691, hp := Block75776.hp963691, r := 799334, t := 709023, hrt := by decide, hc1 := Block75776.hc1963691, hpExp := Block75776.hpExp963691, ht := by decide },
  { original := ⟨75820, by norm_num⟩, p := 963701, hp := Block75776.hp963701, r := 737320, t := 801271, hrt := by decide, hc1 := Block75776.hc1963701, hpExp := Block75776.hpExp963701, ht := by decide },
  { original := ⟨75821, by norm_num⟩, p := 963707, hp := Block75776.hp963707, r := 214339, t := 212479, hrt := by decide, hc1 := Block75776.hc1963707, hpExp := Block75776.hpExp963707, ht := by decide },
  { original := ⟨75822, by norm_num⟩, p := 963719, hp := Block75776.hp963719, r := 465831, t := 328808, hrt := by decide, hc1 := Block75776.hc1963719, hpExp := Block75776.hpExp963719, ht := by decide },
  { original := ⟨75823, by norm_num⟩, p := 963731, hp := Block75776.hp963731, r := 290005, t := 435927, hrt := by decide, hc1 := Block75776.hc1963731, hpExp := Block75776.hpExp963731, ht := by decide },
  { original := ⟨75824, by norm_num⟩, p := 963763, hp := Block75776.hp963763, r := 655160, t := 703843, hrt := by decide, hc1 := Block75776.hc1963763, hpExp := Block75776.hpExp963763, ht := by decide },
  { original := ⟨75825, by norm_num⟩, p := 963779, hp := Block75776.hp963779, r := 741799, t := 393035, hrt := by decide, hc1 := Block75776.hc1963779, hpExp := Block75776.hpExp963779, ht := by decide },
  { original := ⟨75826, by norm_num⟩, p := 963799, hp := Block75776.hp963799, r := 715932, t := 98804, hrt := by decide, hc1 := Block75776.hc1963799, hpExp := Block75776.hpExp963799, ht := by decide },
  { original := ⟨75827, by norm_num⟩, p := 963799, hp := Block75776.hp963799, r := 774035, t := 385837, hrt := by decide, hc1 := Block75776.hc1963799, hpExp := Block75776.hpExp963799, ht := by decide },
  { original := ⟨75828, by norm_num⟩, p := 963799, hp := Block75776.hp963799, r := 933886, t := 479158, hrt := by decide, hc1 := Block75776.hc1963799, hpExp := Block75776.hpExp963799, ht := by decide },
  { original := ⟨75829, by norm_num⟩, p := 963811, hp := Block75776.hp963811, r := 523058, t := 189397, hrt := by decide, hc1 := Block75776.hc1963811, hpExp := Block75776.hpExp963811, ht := by decide },
  { original := ⟨75830, by norm_num⟩, p := 963871, hp := Block75776.hp963871, r := 366122, t := 373212, hrt := by decide, hc1 := Block75776.hc1963871, hpExp := Block75776.hpExp963871, ht := by decide },
  { original := ⟨75831, by norm_num⟩, p := 963877, hp := Block75776.hp963877, r := 43364, t := 652281, hrt := by decide, hc1 := Block75776.hc1963877, hpExp := Block75776.hpExp963877, ht := by decide },
  { original := ⟨75832, by norm_num⟩, p := 963899, hp := Block75776.hp963899, r := 726598, t := 681708, hrt := by decide, hc1 := Block75776.hc1963899, hpExp := Block75776.hpExp963899, ht := by decide },
  { original := ⟨75833, by norm_num⟩, p := 963901, hp := Block75776.hp963901, r := 868742, t := 99827, hrt := by decide, hc1 := Block75776.hc1963901, hpExp := Block75776.hpExp963901, ht := by decide },
  { original := ⟨75834, by norm_num⟩, p := 963943, hp := Block75776.hp963943, r := 566495, t := 187836, hrt := by decide, hc1 := Block75776.hc1963943, hpExp := Block75776.hpExp963943, ht := by decide },
  { original := ⟨75835, by norm_num⟩, p := 963973, hp := Block75776.hp963973, r := 470412, t := 957532, hrt := by decide, hc1 := Block75776.hc1963973, hpExp := Block75776.hpExp963973, ht := by decide },
  { original := ⟨75836, by norm_num⟩, p := 963973, hp := Block75776.hp963973, r := 699668, t := 535084, hrt := by decide, hc1 := Block75776.hc1963973, hpExp := Block75776.hpExp963973, ht := by decide },
  { original := ⟨75837, by norm_num⟩, p := 963973, hp := Block75776.hp963973, r := 706413, t := 435330, hrt := by decide, hc1 := Block75776.hc1963973, hpExp := Block75776.hpExp963973, ht := by decide },
  { original := ⟨75838, by norm_num⟩, p := 964027, hp := Block75776.hp964027, r := 207822, t := 735735, hrt := by decide, hc1 := Block75776.hc1964027, hpExp := Block75776.hpExp964027, ht := by decide },
  { original := ⟨75839, by norm_num⟩, p := 964027, hp := Block75776.hp964027, r := 301137, t := 171233, hrt := by decide, hc1 := Block75776.hc1964027, hpExp := Block75776.hpExp964027, ht := by decide },
  { original := ⟨75840, by norm_num⟩, p := 964027, hp := Block75776.hp964027, r := 547807, t := 57059, hrt := by decide, hc1 := Block75776.hc1964027, hpExp := Block75776.hpExp964027, ht := by decide },
  { original := ⟨75841, by norm_num⟩, p := 964039, hp := Block75776.hp964039, r := 910330, t := 753982, hrt := by decide, hc1 := Block75776.hc1964039, hpExp := Block75776.hpExp964039, ht := by decide },
  { original := ⟨75842, by norm_num⟩, p := 964049, hp := Block75776.hp964049, r := 920847, t := 654394, hrt := by decide, hc1 := Block75776.hc1964049, hpExp := Block75776.hpExp964049, ht := by decide },
  { original := ⟨75843, by norm_num⟩, p := 964081, hp := Block75776.hp964081, r := 569942, t := 714340, hrt := by decide, hc1 := Block75776.hc1964081, hpExp := Block75776.hpExp964081, ht := by decide },
  { original := ⟨75844, by norm_num⟩, p := 964133, hp := Block75776.hp964133, r := 342935, t := 942579, hrt := by decide, hc1 := Block75776.hc1964133, hpExp := Block75776.hpExp964133, ht := by decide },
  { original := ⟨75845, by norm_num⟩, p := 964133, hp := Block75776.hp964133, r := 494861, t := 443074, hrt := by decide, hc1 := Block75776.hc1964133, hpExp := Block75776.hpExp964133, ht := by decide },
  { original := ⟨75846, by norm_num⟩, p := 964133, hp := Block75776.hp964133, r := 790946, t := 542613, hrt := by decide, hc1 := Block75776.hc1964133, hpExp := Block75776.hpExp964133, ht := by decide },
  { original := ⟨75847, by norm_num⟩, p := 964219, hp := Block75776.hp964219, r := 348203, t := 64606, hrt := by decide, hc1 := Block75776.hc1964219, hpExp := Block75776.hpExp964219, ht := by decide },
  { original := ⟨75848, by norm_num⟩, p := 964253, hp := Block75776.hp964253, r := 322489, t := 379837, hrt := by decide, hc1 := Block75776.hc1964253, hpExp := Block75776.hpExp964253, ht := by decide },
  { original := ⟨75849, by norm_num⟩, p := 964259, hp := Block75776.hp964259, r := 710292, t := 705165, hrt := by decide, hc1 := Block75776.hc1964259, hpExp := Block75776.hpExp964259, ht := by decide },
  { original := ⟨75850, by norm_num⟩, p := 964283, hp := Block75776.hp964283, r := 432924, t := 900721, hrt := by decide, hc1 := Block75776.hc1964283, hpExp := Block75776.hpExp964283, ht := by decide },
  { original := ⟨75851, by norm_num⟩, p := 964289, hp := Block75776.hp964289, r := 25621, t := 339054, hrt := by decide, hc1 := Block75776.hc1964289, hpExp := Block75776.hpExp964289, ht := by decide },
  { original := ⟨75852, by norm_num⟩, p := 964303, hp := Block75776.hp964303, r := 486215, t := 629318, hrt := by decide, hc1 := Block75776.hc1964303, hpExp := Block75776.hpExp964303, ht := by decide },
  { original := ⟨75853, by norm_num⟩, p := 964333, hp := Block75776.hp964333, r := 654465, t := 590672, hrt := by decide, hc1 := Block75776.hc1964333, hpExp := Block75776.hpExp964333, ht := by decide },
  { original := ⟨75854, by norm_num⟩, p := 964339, hp := Block75776.hp964339, r := 96203, t := 822309, hrt := by decide, hc1 := Block75776.hc1964339, hpExp := Block75776.hpExp964339, ht := by decide },
  { original := ⟨75855, by norm_num⟩, p := 964339, hp := Block75776.hp964339, r := 493886, t := 270681, hrt := by decide, hc1 := Block75776.hc1964339, hpExp := Block75776.hpExp964339, ht := by decide },
  { original := ⟨75856, by norm_num⟩, p := 964339, hp := Block75776.hp964339, r := 716701, t := 835688, hrt := by decide, hc1 := Block75776.hc1964339, hpExp := Block75776.hpExp964339, ht := by decide },
  { original := ⟨75857, by norm_num⟩, p := 964351, hp := Block75776.hp964351, r := 366901, t := 577063, hrt := by decide, hc1 := Block75776.hc1964351, hpExp := Block75776.hpExp964351, ht := by decide },
  { original := ⟨75858, by norm_num⟩, p := 964351, hp := Block75776.hp964351, r := 592374, t := 949971, hrt := by decide, hc1 := Block75776.hc1964351, hpExp := Block75776.hpExp964351, ht := by decide },
  { original := ⟨75859, by norm_num⟩, p := 964351, hp := Block75776.hp964351, r := 860947, t := 401668, hrt := by decide, hc1 := Block75776.hc1964351, hpExp := Block75776.hpExp964351, ht := by decide },
  { original := ⟨75860, by norm_num⟩, p := 964357, hp := Block75776.hp964357, r := 260798, t := 898180, hrt := by decide, hc1 := Block75776.hc1964357, hpExp := Block75776.hpExp964357, ht := by decide },
  { original := ⟨75861, by norm_num⟩, p := 964357, hp := Block75776.hp964357, r := 321219, t := 228997, hrt := by decide, hc1 := Block75776.hc1964357, hpExp := Block75776.hpExp964357, ht := by decide },
  { original := ⟨75862, by norm_num⟩, p := 964357, hp := Block75776.hp964357, r := 765555, t := 801537, hrt := by decide, hc1 := Block75776.hc1964357, hpExp := Block75776.hpExp964357, ht := by decide },
  { original := ⟨75863, by norm_num⟩, p := 964373, hp := Block75776.hp964373, r := 605654, t := 692998, hrt := by decide, hc1 := Block75776.hc1964373, hpExp := Block75776.hpExp964373, ht := by decide },
  { original := ⟨75864, by norm_num⟩, p := 964373, hp := Block75776.hp964373, r := 680115, t := 511782, hrt := by decide, hc1 := Block75776.hc1964373, hpExp := Block75776.hpExp964373, ht := by decide },
  { original := ⟨75865, by norm_num⟩, p := 964373, hp := Block75776.hp964373, r := 842367, t := 723966, hrt := by decide, hc1 := Block75776.hc1964373, hpExp := Block75776.hpExp964373, ht := by decide },
  { original := ⟨75866, by norm_num⟩, p := 964433, hp := Block75776.hp964433, r := 761216, t := 506266, hrt := by decide, hc1 := Block75776.hc1964433, hpExp := Block75776.hpExp964433, ht := by decide },
  { original := ⟨75867, by norm_num⟩, p := 964499, hp := Block75776.hp964499, r := 927446, t := 399148, hrt := by decide, hc1 := Block75776.hc1964499, hpExp := Block75776.hpExp964499, ht := by decide },
  { original := ⟨75868, by norm_num⟩, p := 964501, hp := Block75776.hp964501, r := 710488, t := 757701, hrt := by decide, hc1 := Block75776.hc1964501, hpExp := Block75776.hpExp964501, ht := by decide },
  { original := ⟨75869, by norm_num⟩, p := 964507, hp := Block75776.hp964507, r := 228926, t := 338379, hrt := by decide, hc1 := Block75776.hc1964507, hpExp := Block75776.hpExp964507, ht := by decide },
  { original := ⟨75870, by norm_num⟩, p := 964507, hp := Block75776.hp964507, r := 816939, t := 944857, hrt := by decide, hc1 := Block75776.hc1964507, hpExp := Block75776.hpExp964507, ht := by decide },
  { original := ⟨75871, by norm_num⟩, p := 964507, hp := Block75776.hp964507, r := 949836, t := 645778, hrt := by decide, hc1 := Block75776.hc1964507, hpExp := Block75776.hpExp964507, ht := by decide },
  { original := ⟨75872, by norm_num⟩, p := 964517, hp := Block75776.hp964517, r := 16405, t := 454068, hrt := by decide, hc1 := Block75776.hc1964517, hpExp := Block75776.hpExp964517, ht := by decide },
  { original := ⟨75873, by norm_num⟩, p := 964519, hp := Block75776.hp964519, r := 722027, t := 380008, hrt := by decide, hc1 := Block75776.hc1964519, hpExp := Block75776.hpExp964519, ht := by decide },
  { original := ⟨75874, by norm_num⟩, p := 964531, hp := Block75776.hp964531, r := 501755, t := 402163, hrt := by decide, hc1 := Block75776.hc1964531, hpExp := Block75776.hpExp964531, ht := by decide },
  { original := ⟨75875, by norm_num⟩, p := 964559, hp := Block75776.hp964559, r := 82181, t := 585670, hrt := by decide, hc1 := Block75776.hc1964559, hpExp := Block75776.hpExp964559, ht := by decide },
  { original := ⟨75876, by norm_num⟩, p := 964571, hp := Block75776.hp964571, r := 91807, t := 312534, hrt := by decide, hc1 := Block75776.hc1964571, hpExp := Block75776.hpExp964571, ht := by decide },
  { original := ⟨75877, by norm_num⟩, p := 964577, hp := Block75776.hp964577, r := 26931, t := 492153, hrt := by decide, hc1 := Block75776.hc1964577, hpExp := Block75776.hpExp964577, ht := by decide },
  { original := ⟨75878, by norm_num⟩, p := 964577, hp := Block75776.hp964577, r := 663653, t := 243574, hrt := by decide, hc1 := Block75776.hc1964577, hpExp := Block75776.hpExp964577, ht := by decide },
  { original := ⟨75879, by norm_num⟩, p := 964577, hp := Block75776.hp964577, r := 676320, t := 228850, hrt := by decide, hc1 := Block75776.hc1964577, hpExp := Block75776.hpExp964577, ht := by decide },
  { original := ⟨75880, by norm_num⟩, p := 964583, hp := Block75776.hp964583, r := 890901, t := 99068, hrt := by decide, hc1 := Block75776.hc1964583, hpExp := Block75776.hpExp964583, ht := by decide },
  { original := ⟨75881, by norm_num⟩, p := 964589, hp := Block75776.hp964589, r := 798432, t := 258982, hrt := by decide, hc1 := Block75776.hc1964589, hpExp := Block75776.hpExp964589, ht := by decide },
  { original := ⟨75882, by norm_num⟩, p := 964637, hp := Block75776.hp964637, r := 860368, t := 525066, hrt := by decide, hc1 := Block75776.hc1964637, hpExp := Block75776.hpExp964637, ht := by decide },
  { original := ⟨75883, by norm_num⟩, p := 964661, hp := Block75776.hp964661, r := 651404, t := 366915, hrt := by decide, hc1 := Block75776.hc1964661, hpExp := Block75776.hpExp964661, ht := by decide },
  { original := ⟨75884, by norm_num⟩, p := 964693, hp := Block75776.hp964693, r := 866412, t := 196140, hrt := by decide, hc1 := Block75776.hc1964693, hpExp := Block75776.hpExp964693, ht := by decide },
  { original := ⟨75885, by norm_num⟩, p := 964697, hp := Block75776.hp964697, r := 633573, t := 529643, hrt := by decide, hc1 := Block75776.hc1964697, hpExp := Block75776.hpExp964697, ht := by decide },
  { original := ⟨75886, by norm_num⟩, p := 964703, hp := Block75776.hp964703, r := 46470, t := 184168, hrt := by decide, hc1 := Block75776.hc1964703, hpExp := Block75776.hpExp964703, ht := by decide },
  { original := ⟨75887, by norm_num⟩, p := 964721, hp := Block75776.hp964721, r := 281208, t := 563546, hrt := by decide, hc1 := Block75776.hc1964721, hpExp := Block75776.hpExp964721, ht := by decide },
  { original := ⟨75888, by norm_num⟩, p := 964753, hp := Block75776.hp964753, r := 135366, t := 495165, hrt := by decide, hc1 := Block75776.hc1964753, hpExp := Block75776.hpExp964753, ht := by decide },
  { original := ⟨75889, by norm_num⟩, p := 964757, hp := Block75776.hp964757, r := 712269, t := 964661, hrt := by decide, hc1 := Block75776.hc1964757, hpExp := Block75776.hpExp964757, ht := by decide },
  { original := ⟨75890, by norm_num⟩, p := 964783, hp := Block75776.hp964783, r := 419240, t := 553691, hrt := by decide, hc1 := Block75776.hc1964783, hpExp := Block75776.hpExp964783, ht := by decide },
  { original := ⟨75891, by norm_num⟩, p := 964823, hp := Block75776.hp964823, r := 343464, t := 385158, hrt := by decide, hc1 := Block75776.hc1964823, hpExp := Block75776.hpExp964823, ht := by decide },
  { original := ⟨75892, by norm_num⟩, p := 964823, hp := Block75776.hp964823, r := 378661, t := 194421, hrt := by decide, hc1 := Block75776.hc1964823, hpExp := Block75776.hpExp964823, ht := by decide },
  { original := ⟨75893, by norm_num⟩, p := 964823, hp := Block75776.hp964823, r := 550989, t := 385244, hrt := by decide, hc1 := Block75776.hc1964823, hpExp := Block75776.hpExp964823, ht := by decide },
  { original := ⟨75894, by norm_num⟩, p := 964829, hp := Block75776.hp964829, r := 120606, t := 710462, hrt := by decide, hc1 := Block75776.hc1964829, hpExp := Block75776.hpExp964829, ht := by decide },
  { original := ⟨75895, by norm_num⟩, p := 964829, hp := Block75776.hp964829, r := 519073, t := 344332, hrt := by decide, hc1 := Block75776.hc1964829, hpExp := Block75776.hpExp964829, ht := by decide },
  { original := ⟨75896, by norm_num⟩, p := 964829, hp := Block75776.hp964829, r := 861124, t := 874864, hrt := by decide, hc1 := Block75776.hc1964829, hpExp := Block75776.hpExp964829, ht := by decide },
  { original := ⟨75897, by norm_num⟩, p := 964861, hp := Block75776.hp964861, r := 107916, t := 801735, hrt := by decide, hc1 := Block75776.hc1964861, hpExp := Block75776.hpExp964861, ht := by decide },
  { original := ⟨75898, by norm_num⟩, p := 964861, hp := Block75776.hp964861, r := 242942, t := 401984, hrt := by decide, hc1 := Block75776.hc1964861, hpExp := Block75776.hpExp964861, ht := by decide },
  { original := ⟨75899, by norm_num⟩, p := 964861, hp := Block75776.hp964861, r := 674382, t := 726003, hrt := by decide, hc1 := Block75776.hc1964861, hpExp := Block75776.hpExp964861, ht := by decide },
  { original := ⟨75900, by norm_num⟩, p := 964879, hp := Block75776.hp964879, r := 534453, t := 721545, hrt := by decide, hc1 := Block75776.hc1964879, hpExp := Block75776.hpExp964879, ht := by decide },
  { original := ⟨75901, by norm_num⟩, p := 964883, hp := Block75776.hp964883, r := 10390, t := 639695, hrt := by decide, hc1 := Block75776.hc1964883, hpExp := Block75776.hpExp964883, ht := by decide },
  { original := ⟨75902, by norm_num⟩, p := 964889, hp := Block75776.hp964889, r := 777499, t := 286343, hrt := by decide, hc1 := Block75776.hc1964889, hpExp := Block75776.hpExp964889, ht := by decide },
  { original := ⟨75903, by norm_num⟩, p := 964897, hp := Block75776.hp964897, r := 278640, t := 24868, hrt := by decide, hc1 := Block75776.hc1964897, hpExp := Block75776.hpExp964897, ht := by decide },
  { original := ⟨75904, by norm_num⟩, p := 964897, hp := Block75776.hp964897, r := 286939, t := 261853, hrt := by decide, hc1 := Block75776.hc1964897, hpExp := Block75776.hpExp964897, ht := by decide },
  { original := ⟨75905, by norm_num⟩, p := 964897, hp := Block75776.hp964897, r := 772145, t := 678176, hrt := by decide, hc1 := Block75776.hc1964897, hpExp := Block75776.hpExp964897, ht := by decide },
  { original := ⟨75906, by norm_num⟩, p := 964927, hp := Block75776.hp964927, r := 488282, t := 464364, hrt := by decide, hc1 := Block75776.hc1964927, hpExp := Block75776.hpExp964927, ht := by decide },
  { original := ⟨75907, by norm_num⟩, p := 964969, hp := Block75776.hp964969, r := 237325, t := 73695, hrt := by decide, hc1 := Block75776.hc1964969, hpExp := Block75776.hpExp964969, ht := by decide },
  { original := ⟨75908, by norm_num⟩, p := 964973, hp := Block75776.hp964973, r := 357981, t := 34250, hrt := by decide, hc1 := Block75776.hc1964973, hpExp := Block75776.hpExp964973, ht := by decide },
  { original := ⟨75909, by norm_num⟩, p := 965023, hp := Block75776.hp965023, r := 397483, t := 423972, hrt := by decide, hc1 := Block75776.hc1965023, hpExp := Block75776.hpExp965023, ht := by decide },
  { original := ⟨75910, by norm_num⟩, p := 965023, hp := Block75776.hp965023, r := 556544, t := 214163, hrt := by decide, hc1 := Block75776.hc1965023, hpExp := Block75776.hpExp965023, ht := by decide },
  { original := ⟨75911, by norm_num⟩, p := 965023, hp := Block75776.hp965023, r := 580926, t := 326888, hrt := by decide, hc1 := Block75776.hc1965023, hpExp := Block75776.hpExp965023, ht := by decide },
  { original := ⟨75912, by norm_num⟩, p := 965047, hp := Block75776.hp965047, r := 709132, t := 77584, hrt := by decide, hc1 := Block75776.hc1965047, hpExp := Block75776.hpExp965047, ht := by decide },
  { original := ⟨75913, by norm_num⟩, p := 965087, hp := Block75776.hp965087, r := 331999, t := 620771, hrt := by decide, hc1 := Block75776.hc1965087, hpExp := Block75776.hpExp965087, ht := by decide },
  { original := ⟨75914, by norm_num⟩, p := 965113, hp := Block75776.hp965113, r := 519154, t := 703898, hrt := by decide, hc1 := Block75776.hc1965113, hpExp := Block75776.hpExp965113, ht := by decide },
  { original := ⟨75915, by norm_num⟩, p := 965113, hp := Block75776.hp965113, r := 736893, t := 195810, hrt := by decide, hc1 := Block75776.hc1965113, hpExp := Block75776.hpExp965113, ht := by decide },
  { original := ⟨75916, by norm_num⟩, p := 965113, hp := Block75776.hp965113, r := 768557, t := 65405, hrt := by decide, hc1 := Block75776.hc1965113, hpExp := Block75776.hpExp965113, ht := by decide },
  { original := ⟨75917, by norm_num⟩, p := 965117, hp := Block75776.hp965117, r := 329355, t := 503906, hrt := by decide, hc1 := Block75776.hc1965117, hpExp := Block75776.hpExp965117, ht := by decide },
  { original := ⟨75918, by norm_num⟩, p := 965117, hp := Block75776.hp965117, r := 859449, t := 860715, hrt := by decide, hc1 := Block75776.hc1965117, hpExp := Block75776.hpExp965117, ht := by decide },
  { original := ⟨75919, by norm_num⟩, p := 965117, hp := Block75776.hp965117, r := 862606, t := 565613, hrt := by decide, hc1 := Block75776.hc1965117, hpExp := Block75776.hpExp965117, ht := by decide },
  { original := ⟨75920, by norm_num⟩, p := 965131, hp := Block75776.hp965131, r := 406208, t := 851624, hrt := by decide, hc1 := Block75776.hc1965131, hpExp := Block75776.hpExp965131, ht := by decide },
  { original := ⟨75921, by norm_num⟩, p := 965131, hp := Block75776.hp965131, r := 441827, t := 618270, hrt := by decide, hc1 := Block75776.hc1965131, hpExp := Block75776.hpExp965131, ht := by decide },
  { original := ⟨75922, by norm_num⟩, p := 965131, hp := Block75776.hp965131, r := 561634, t := 460368, hrt := by decide, hc1 := Block75776.hc1965131, hpExp := Block75776.hpExp965131, ht := by decide },
  { original := ⟨75923, by norm_num⟩, p := 965147, hp := Block75776.hp965147, r := 534120, t := 766426, hrt := by decide, hc1 := Block75776.hc1965147, hpExp := Block75776.hpExp965147, ht := by decide },
  { original := ⟨75924, by norm_num⟩, p := 965161, hp := Block75776.hp965161, r := 428187, t := 286292, hrt := by decide, hc1 := Block75776.hc1965161, hpExp := Block75776.hpExp965161, ht := by decide },
  { original := ⟨75925, by norm_num⟩, p := 965189, hp := Block75776.hp965189, r := 684803, t := 162972, hrt := by decide, hc1 := Block75776.hc1965189, hpExp := Block75776.hpExp965189, ht := by decide },
  { original := ⟨75926, by norm_num⟩, p := 965197, hp := Block75776.hp965197, r := 69018, t := 826005, hrt := by decide, hc1 := Block75776.hc1965197, hpExp := Block75776.hpExp965197, ht := by decide },
  { original := ⟨75927, by norm_num⟩, p := 965197, hp := Block75776.hp965197, r := 532587, t := 381010, hrt := by decide, hc1 := Block75776.hc1965197, hpExp := Block75776.hpExp965197, ht := by decide },
  { original := ⟨75928, by norm_num⟩, p := 965197, hp := Block75776.hp965197, r := 588067, t := 723379, hrt := by decide, hc1 := Block75776.hc1965197, hpExp := Block75776.hpExp965197, ht := by decide },
  { original := ⟨75929, by norm_num⟩, p := 965201, hp := Block75776.hp965201, r := 419619, t := 432329, hrt := by decide, hc1 := Block75776.hc1965201, hpExp := Block75776.hpExp965201, ht := by decide },
  { original := ⟨75930, by norm_num⟩, p := 965233, hp := Block75776.hp965233, r := 710900, t := 645804, hrt := by decide, hc1 := Block75776.hc1965233, hpExp := Block75776.hpExp965233, ht := by decide },
  { original := ⟨75931, by norm_num⟩, p := 965267, hp := Block75776.hp965267, r := 171674, t := 182482, hrt := by decide, hc1 := Block75776.hc1965267, hpExp := Block75776.hpExp965267, ht := by decide },
  { original := ⟨75932, by norm_num⟩, p := 965303, hp := Block75776.hp965303, r := 174786, t := 245370, hrt := by decide, hc1 := Block75776.hc1965303, hpExp := Block75776.hpExp965303, ht := by decide },
  { original := ⟨75933, by norm_num⟩, p := 965303, hp := Block75776.hp965303, r := 339547, t := 687619, hrt := by decide, hc1 := Block75776.hc1965303, hpExp := Block75776.hpExp965303, ht := by decide },
  { original := ⟨75934, by norm_num⟩, p := 965303, hp := Block75776.hp965303, r := 645117, t := 32314, hrt := by decide, hc1 := Block75776.hc1965303, hpExp := Block75776.hpExp965303, ht := by decide },
  { original := ⟨75935, by norm_num⟩, p := 965329, hp := Block75776.hp965329, r := 437144, t := 263891, hrt := by decide, hc1 := Block75776.hc1965329, hpExp := Block75776.hpExp965329, ht := by decide },
  { original := ⟨75936, by norm_num⟩, p := 965357, hp := Block75776.hp965357, r := 271275, t := 940123, hrt := by decide, hc1 := Block75776.hc1965357, hpExp := Block75776.hpExp965357, ht := by decide },
  { original := ⟨75937, by norm_num⟩, p := 965357, hp := Block75776.hp965357, r := 673619, t := 948771, hrt := by decide, hc1 := Block75776.hc1965357, hpExp := Block75776.hpExp965357, ht := by decide },
  { original := ⟨75938, by norm_num⟩, p := 965357, hp := Block75776.hp965357, r := 785091, t := 41820, hrt := by decide, hc1 := Block75776.hc1965357, hpExp := Block75776.hpExp965357, ht := by decide },
  { original := ⟨75939, by norm_num⟩, p := 965399, hp := Block75776.hp965399, r := 549444, t := 536939, hrt := by decide, hc1 := Block75776.hc1965399, hpExp := Block75776.hpExp965399, ht := by decide },
  { original := ⟨75940, by norm_num⟩, p := 965407, hp := Block75776.hp965407, r := 65550, t := 18166, hrt := by decide, hc1 := Block75776.hc1965407, hpExp := Block75776.hpExp965407, ht := by decide },
  { original := ⟨75941, by norm_num⟩, p := 965407, hp := Block75776.hp965407, r := 347488, t := 803954, hrt := by decide, hc1 := Block75776.hc1965407, hpExp := Block75776.hpExp965407, ht := by decide },
  { original := ⟨75942, by norm_num⟩, p := 965407, hp := Block75776.hp965407, r := 911974, t := 143287, hrt := by decide, hc1 := Block75776.hc1965407, hpExp := Block75776.hpExp965407, ht := by decide },
  { original := ⟨75943, by norm_num⟩, p := 965411, hp := Block75776.hp965411, r := 703624, t := 745630, hrt := by decide, hc1 := Block75776.hc1965411, hpExp := Block75776.hpExp965411, ht := by decide },
  { original := ⟨75944, by norm_num⟩, p := 965423, hp := Block75776.hp965423, r := 894003, t := 741954, hrt := by decide, hc1 := Block75776.hc1965423, hpExp := Block75776.hpExp965423, ht := by decide },
  { original := ⟨75945, by norm_num⟩, p := 965429, hp := Block75776.hp965429, r := 121293, t := 739197, hrt := by decide, hc1 := Block75776.hc1965429, hpExp := Block75776.hpExp965429, ht := by decide },
  { original := ⟨75946, by norm_num⟩, p := 965453, hp := Block75776.hp965453, r := 97936, t := 692807, hrt := by decide, hc1 := Block75776.hc1965453, hpExp := Block75776.hpExp965453, ht := by decide },
  { original := ⟨75947, by norm_num⟩, p := 965453, hp := Block75776.hp965453, r := 142753, t := 264781, hrt := by decide, hc1 := Block75776.hc1965453, hpExp := Block75776.hpExp965453, ht := by decide },
  { original := ⟨75948, by norm_num⟩, p := 965453, hp := Block75776.hp965453, r := 234281, t := 7865, hrt := by decide, hc1 := Block75776.hc1965453, hpExp := Block75776.hpExp965453, ht := by decide },
  { original := ⟨75949, by norm_num⟩, p := 965467, hp := Block75776.hp965467, r := 307100, t := 806016, hrt := by decide, hc1 := Block75776.hc1965467, hpExp := Block75776.hpExp965467, ht := by decide },
  { original := ⟨75950, by norm_num⟩, p := 965491, hp := Block75776.hp965491, r := 361178, t := 246288, hrt := by decide, hc1 := Block75776.hc1965491, hpExp := Block75776.hpExp965491, ht := by decide },
  { original := ⟨75951, by norm_num⟩, p := 965519, hp := Block75776.hp965519, r := 809430, t := 877310, hrt := by decide, hc1 := Block75776.hc1965519, hpExp := Block75776.hpExp965519, ht := by decide },
  { original := ⟨75952, by norm_num⟩, p := 965519, hp := Block75776.hp965519, r := 823276, t := 788131, hrt := by decide, hc1 := Block75776.hc1965519, hpExp := Block75776.hpExp965519, ht := by decide },
  { original := ⟨75953, by norm_num⟩, p := 965519, hp := Block75776.hp965519, r := 898970, t := 265597, hrt := by decide, hc1 := Block75776.hc1965519, hpExp := Block75776.hpExp965519, ht := by decide },
  { original := ⟨75954, by norm_num⟩, p := 965603, hp := Block75776.hp965603, r := 749472, t := 885221, hrt := by decide, hc1 := Block75776.hc1965603, hpExp := Block75776.hpExp965603, ht := by decide },
  { original := ⟨75955, by norm_num⟩, p := 965611, hp := Block75776.hp965611, r := 167382, t := 111479, hrt := by decide, hc1 := Block75776.hc1965611, hpExp := Block75776.hpExp965611, ht := by decide },
  { original := ⟨75956, by norm_num⟩, p := 965621, hp := Block75776.hp965621, r := 234250, t := 169871, hrt := by decide, hc1 := Block75776.hc1965621, hpExp := Block75776.hpExp965621, ht := by decide },
  { original := ⟨75957, by norm_num⟩, p := 965623, hp := Block75776.hp965623, r := 427343, t := 368348, hrt := by decide, hc1 := Block75776.hc1965623, hpExp := Block75776.hpExp965623, ht := by decide },
  { original := ⟨75958, by norm_num⟩, p := 965639, hp := Block75776.hp965639, r := 85619, t := 716984, hrt := by decide, hc1 := Block75776.hc1965639, hpExp := Block75776.hpExp965639, ht := by decide },
  { original := ⟨75959, by norm_num⟩, p := 965639, hp := Block75776.hp965639, r := 583042, t := 440219, hrt := by decide, hc1 := Block75776.hc1965639, hpExp := Block75776.hpExp965639, ht := by decide },
  { original := ⟨75960, by norm_num⟩, p := 965639, hp := Block75776.hp965639, r := 926955, t := 774075, hrt := by decide, hc1 := Block75776.hc1965639, hpExp := Block75776.hpExp965639, ht := by decide },
  { original := ⟨75961, by norm_num⟩, p := 965677, hp := Block75776.hp965677, r := 464256, t := 150118, hrt := by decide, hc1 := Block75776.hc1965677, hpExp := Block75776.hpExp965677, ht := by decide },
  { original := ⟨75962, by norm_num⟩, p := 965677, hp := Block75776.hp965677, r := 527432, t := 175045, hrt := by decide, hc1 := Block75776.hc1965677, hpExp := Block75776.hpExp965677, ht := by decide },
  { original := ⟨75963, by norm_num⟩, p := 965677, hp := Block75776.hp965677, r := 696055, t := 640514, hrt := by decide, hc1 := Block75776.hc1965677, hpExp := Block75776.hpExp965677, ht := by decide },
  { original := ⟨75964, by norm_num⟩, p := 965777, hp := Block75776.hp965777, r := 790845, t := 954953, hrt := by decide, hc1 := Block75776.hc1965777, hpExp := Block75776.hpExp965777, ht := by decide },
  { original := ⟨75965, by norm_num⟩, p := 965791, hp := Block75776.hp965791, r := 707774, t := 855144, hrt := by decide, hc1 := Block75776.hc1965791, hpExp := Block75776.hpExp965791, ht := by decide },
  { original := ⟨75966, by norm_num⟩, p := 965801, hp := Block75776.hp965801, r := 90577, t := 158929, hrt := by decide, hc1 := Block75776.hc1965801, hpExp := Block75776.hpExp965801, ht := by decide },
  { original := ⟨75967, by norm_num⟩, p := 965801, hp := Block75776.hp965801, r := 136672, t := 882080, hrt := by decide, hc1 := Block75776.hc1965801, hpExp := Block75776.hpExp965801, ht := by decide },
  { original := ⟨75968, by norm_num⟩, p := 965801, hp := Block75776.hp965801, r := 240073, t := 890593, hrt := by decide, hc1 := Block75776.hc1965801, hpExp := Block75776.hpExp965801, ht := by decide },
  { original := ⟨75969, by norm_num⟩, p := 965857, hp := Block75776.hp965857, r := 742420, t := 658525, hrt := by decide, hc1 := Block75776.hc1965857, hpExp := Block75776.hpExp965857, ht := by decide },
  { original := ⟨75970, by norm_num⟩, p := 965893, hp := Block75776.hp965893, r := 191218, t := 635403, hrt := by decide, hc1 := Block75776.hc1965893, hpExp := Block75776.hpExp965893, ht := by decide },
  { original := ⟨75971, by norm_num⟩, p := 965953, hp := Block75776.hp965953, r := 111284, t := 560467, hrt := by decide, hc1 := Block75776.hc1965953, hpExp := Block75776.hpExp965953, ht := by decide },
  { original := ⟨75972, by norm_num⟩, p := 965953, hp := Block75776.hp965953, r := 558796, t := 351856, hrt := by decide, hc1 := Block75776.hc1965953, hpExp := Block75776.hpExp965953, ht := by decide },
  { original := ⟨75973, by norm_num⟩, p := 965953, hp := Block75776.hp965953, r := 565898, t := 53630, hrt := by decide, hc1 := Block75776.hc1965953, hpExp := Block75776.hpExp965953, ht := by decide },
  { original := ⟨75974, by norm_num⟩, p := 965969, hp := Block75776.hp965969, r := 466649, t := 775632, hrt := by decide, hc1 := Block75776.hc1965969, hpExp := Block75776.hpExp965969, ht := by decide },
  { original := ⟨75975, by norm_num⟩, p := 965989, hp := Block75776.hp965989, r := 558817, t := 690973, hrt := by decide, hc1 := Block75776.hc1965989, hpExp := Block75776.hpExp965989, ht := by decide },
  { original := ⟨75976, by norm_num⟩, p := 966013, hp := Block75776.hp966013, r := 22914, t := 776126, hrt := by decide, hc1 := Block75776.hc1966013, hpExp := Block75776.hpExp966013, ht := by decide },
  { original := ⟨75977, by norm_num⟩, p := 966013, hp := Block75776.hp966013, r := 204257, t := 800841, hrt := by decide, hc1 := Block75776.hc1966013, hpExp := Block75776.hpExp966013, ht := by decide },
  { original := ⟨75978, by norm_num⟩, p := 966013, hp := Block75776.hp966013, r := 661111, t := 355059, hrt := by decide, hc1 := Block75776.hc1966013, hpExp := Block75776.hpExp966013, ht := by decide },
  { original := ⟨75979, by norm_num⟩, p := 966029, hp := Block75776.hp966029, r := 792761, t := 590991, hrt := by decide, hc1 := Block75776.hc1966029, hpExp := Block75776.hpExp966029, ht := by decide },
  { original := ⟨75980, by norm_num⟩, p := 966113, hp := Block75776.hp966113, r := 388337, t := 347771, hrt := by decide, hc1 := Block75776.hc1966113, hpExp := Block75776.hpExp966113, ht := by decide },
  { original := ⟨75981, by norm_num⟩, p := 966139, hp := Block75776.hp966139, r := 8581, t := 21716, hrt := by decide, hc1 := Block75776.hc1966139, hpExp := Block75776.hpExp966139, ht := by decide },
  { original := ⟨75982, by norm_num⟩, p := 966149, hp := Block75776.hp966149, r := 914058, t := 606785, hrt := by decide, hc1 := Block75776.hc1966149, hpExp := Block75776.hpExp966149, ht := by decide },
  { original := ⟨75983, by norm_num⟩, p := 966191, hp := Block75776.hp966191, r := 919754, t := 663160, hrt := by decide, hc1 := Block75776.hc1966191, hpExp := Block75776.hpExp966191, ht := by decide },
  { original := ⟨75984, by norm_num⟩, p := 966211, hp := Block75776.hp966211, r := 243548, t := 16826, hrt := by decide, hc1 := Block75776.hc1966211, hpExp := Block75776.hpExp966211, ht := by decide },
  { original := ⟨75985, by norm_num⟩, p := 966221, hp := Block75776.hp966221, r := 269763, t := 625765, hrt := by decide, hc1 := Block75776.hc1966221, hpExp := Block75776.hpExp966221, ht := by decide },
  { original := ⟨75986, by norm_num⟩, p := 966241, hp := Block75776.hp966241, r := 114001, t := 709241, hrt := by decide, hc1 := Block75776.hc1966241, hpExp := Block75776.hpExp966241, ht := by decide },
  { original := ⟨75987, by norm_num⟩, p := 966241, hp := Block75776.hp966241, r := 292312, t := 755506, hrt := by decide, hc1 := Block75776.hc1966241, hpExp := Block75776.hpExp966241, ht := by decide },
  { original := ⟨75988, by norm_num⟩, p := 966241, hp := Block75776.hp966241, r := 754923, t := 467735, hrt := by decide, hc1 := Block75776.hc1966241, hpExp := Block75776.hpExp966241, ht := by decide },
  { original := ⟨75989, by norm_num⟩, p := 966257, hp := Block75776.hp966257, r := 913357, t := 964755, hrt := by decide, hc1 := Block75776.hc1966257, hpExp := Block75776.hpExp966257, ht := by decide },
  { original := ⟨75990, by norm_num⟩, p := 966271, hp := Block75776.hp966271, r := 649919, t := 429735, hrt := by decide, hc1 := Block75776.hc1966271, hpExp := Block75776.hpExp966271, ht := by decide },
  { original := ⟨75991, by norm_num⟩, p := 966293, hp := Block75776.hp966293, r := 423794, t := 275516, hrt := by decide, hc1 := Block75776.hc1966293, hpExp := Block75776.hpExp966293, ht := by decide },
  { original := ⟨75992, by norm_num⟩, p := 966307, hp := Block75776.hp966307, r := 207124, t := 254432, hrt := by decide, hc1 := Block75776.hc1966307, hpExp := Block75776.hpExp966307, ht := by decide },
  { original := ⟨75993, by norm_num⟩, p := 966307, hp := Block75776.hp966307, r := 231443, t := 603496, hrt := by decide, hc1 := Block75776.hc1966307, hpExp := Block75776.hpExp966307, ht := by decide },
  { original := ⟨75994, by norm_num⟩, p := 966307, hp := Block75776.hp966307, r := 379525, t := 108379, hrt := by decide, hc1 := Block75776.hc1966307, hpExp := Block75776.hpExp966307, ht := by decide },
  { original := ⟨75995, by norm_num⟩, p := 966313, hp := Block75776.hp966313, r := 377647, t := 602313, hrt := by decide, hc1 := Block75776.hc1966313, hpExp := Block75776.hpExp966313, ht := by decide },
  { original := ⟨75996, by norm_num⟩, p := 966319, hp := Block75776.hp966319, r := 60075, t := 759694, hrt := by decide, hc1 := Block75776.hc1966319, hpExp := Block75776.hpExp966319, ht := by decide },
  { original := ⟨75997, by norm_num⟩, p := 966337, hp := Block75776.hp966337, r := 478462, t := 370235, hrt := by decide, hc1 := Block75776.hc1966337, hpExp := Block75776.hpExp966337, ht := by decide },
  { original := ⟨75998, by norm_num⟩, p := 966337, hp := Block75776.hp966337, r := 683636, t := 725874, hrt := by decide, hc1 := Block75776.hc1966337, hpExp := Block75776.hpExp966337, ht := by decide },
  { original := ⟨75999, by norm_num⟩, p := 966337, hp := Block75776.hp966337, r := 754158, t := 836565, hrt := by decide, hc1 := Block75776.hc1966337, hpExp := Block75776.hpExp966337, ht := by decide },
  { original := ⟨76000, by norm_num⟩, p := 966353, hp := Block75776.hp966353, r := 102315, t := 18033, hrt := by decide, hc1 := Block75776.hc1966353, hpExp := Block75776.hpExp966353, ht := by decide },
  { original := ⟨76001, by norm_num⟩, p := 966377, hp := Block75776.hp966377, r := 14035, t := 151734, hrt := by decide, hc1 := Block75776.hc1966377, hpExp := Block75776.hpExp966377, ht := by decide },
  { original := ⟨76002, by norm_num⟩, p := 966377, hp := Block75776.hp966377, r := 423992, t := 356842, hrt := by decide, hc1 := Block75776.hc1966377, hpExp := Block75776.hpExp966377, ht := by decide },
  { original := ⟨76003, by norm_num⟩, p := 966377, hp := Block75776.hp966377, r := 922860, t := 457801, hrt := by decide, hc1 := Block75776.hc1966377, hpExp := Block75776.hpExp966377, ht := by decide },
  { original := ⟨76004, by norm_num⟩, p := 966379, hp := Block75776.hp966379, r := 74538, t := 175035, hrt := by decide, hc1 := Block75776.hc1966379, hpExp := Block75776.hpExp966379, ht := by decide },
  { original := ⟨76005, by norm_num⟩, p := 966409, hp := Block75776.hp966409, r := 856158, t := 521889, hrt := by decide, hc1 := Block75776.hc1966409, hpExp := Block75776.hpExp966409, ht := by decide },
  { original := ⟨76006, by norm_num⟩, p := 966419, hp := Block75776.hp966419, r := 79909, t := 866030, hrt := by decide, hc1 := Block75776.hc1966419, hpExp := Block75776.hpExp966419, ht := by decide },
  { original := ⟨76007, by norm_num⟩, p := 966439, hp := Block75776.hp966439, r := 77245, t := 660327, hrt := by decide, hc1 := Block75776.hc1966439, hpExp := Block75776.hpExp966439, ht := by decide },
  { original := ⟨76008, by norm_num⟩, p := 966463, hp := Block75776.hp966463, r := 20651, t := 464642, hrt := by decide, hc1 := Block75776.hc1966463, hpExp := Block75776.hpExp966463, ht := by decide },
  { original := ⟨76009, by norm_num⟩, p := 966481, hp := Block75776.hp966481, r := 329037, t := 130009, hrt := by decide, hc1 := Block75776.hc1966481, hpExp := Block75776.hpExp966481, ht := by decide },
  { original := ⟨76010, by norm_num⟩, p := 966491, hp := Block75776.hp966491, r := 166838, t := 499969, hrt := by decide, hc1 := Block75776.hc1966491, hpExp := Block75776.hpExp966491, ht := by decide },
  { original := ⟨76011, by norm_num⟩, p := 966491, hp := Block75776.hp966491, r := 204710, t := 395110, hrt := by decide, hc1 := Block75776.hc1966491, hpExp := Block75776.hpExp966491, ht := by decide },
  { original := ⟨76012, by norm_num⟩, p := 966491, hp := Block75776.hp966491, r := 379107, t := 71412, hrt := by decide, hc1 := Block75776.hc1966491, hpExp := Block75776.hpExp966491, ht := by decide },
  { original := ⟨76013, by norm_num⟩, p := 966509, hp := Block75776.hp966509, r := 391985, t := 513001, hrt := by decide, hc1 := Block75776.hc1966509, hpExp := Block75776.hpExp966509, ht := by decide },
  { original := ⟨76014, by norm_num⟩, p := 966527, hp := Block75776.hp966527, r := 30680, t := 399980, hrt := by decide, hc1 := Block75776.hc1966527, hpExp := Block75776.hpExp966527, ht := by decide },
  { original := ⟨76015, by norm_num⟩, p := 966527, hp := Block75776.hp966527, r := 402720, t := 850620, hrt := by decide, hc1 := Block75776.hc1966527, hpExp := Block75776.hpExp966527, ht := by decide },
  { original := ⟨76016, by norm_num⟩, p := 966527, hp := Block75776.hp966527, r := 488659, t := 682454, hrt := by decide, hc1 := Block75776.hc1966527, hpExp := Block75776.hpExp966527, ht := by decide },
  { original := ⟨76017, by norm_num⟩, p := 966547, hp := Block75776.hp966547, r := 215913, t := 122940, hrt := by decide, hc1 := Block75776.hc1966547, hpExp := Block75776.hpExp966547, ht := by decide },
  { original := ⟨76018, by norm_num⟩, p := 966583, hp := Block75776.hp966583, r := 334168, t := 406091, hrt := by decide, hc1 := Block75776.hc1966583, hpExp := Block75776.hpExp966583, ht := by decide },
  { original := ⟨76019, by norm_num⟩, p := 966613, hp := Block75776.hp966613, r := 6344, t := 194133, hrt := by decide, hc1 := Block75776.hc1966613, hpExp := Block75776.hpExp966613, ht := by decide },
  { original := ⟨76020, by norm_num⟩, p := 966619, hp := Block75776.hp966619, r := 331611, t := 819622, hrt := by decide, hc1 := Block75776.hc1966619, hpExp := Block75776.hpExp966619, ht := by decide },
  { original := ⟨76021, by norm_num⟩, p := 966631, hp := Block75776.hp966631, r := 769675, t := 477136, hrt := by decide, hc1 := Block75776.hc1966631, hpExp := Block75776.hpExp966631, ht := by decide },
  { original := ⟨76022, by norm_num⟩, p := 966659, hp := Block75776.hp966659, r := 269414, t := 822088, hrt := by decide, hc1 := Block75776.hc1966659, hpExp := Block75776.hpExp966659, ht := by decide },
  { original := ⟨76023, by norm_num⟩, p := 966661, hp := Block75776.hp966661, r := 424034, t := 417324, hrt := by decide, hc1 := Block75776.hc1966661, hpExp := Block75776.hpExp966661, ht := by decide },
  { original := ⟨76024, by norm_num⟩, p := 966727, hp := Block75776.hp966727, r := 183020, t := 456346, hrt := by decide, hc1 := Block75776.hc1966727, hpExp := Block75776.hpExp966727, ht := by decide },
  { original := ⟨76025, by norm_num⟩, p := 966727, hp := Block75776.hp966727, r := 249640, t := 514563, hrt := by decide, hc1 := Block75776.hc1966727, hpExp := Block75776.hpExp966727, ht := by decide },
  { original := ⟨76026, by norm_num⟩, p := 966727, hp := Block75776.hp966727, r := 785498, t := 962545, hrt := by decide, hc1 := Block75776.hc1966727, hpExp := Block75776.hpExp966727, ht := by decide },
  { original := ⟨76027, by norm_num⟩, p := 966781, hp := Block75776.hp966781, r := 424752, t := 361064, hrt := by decide, hc1 := Block75776.hc1966781, hpExp := Block75776.hpExp966781, ht := by decide },
  { original := ⟨76028, by norm_num⟩, p := 966781, hp := Block75776.hp966781, r := 676310, t := 372887, hrt := by decide, hc1 := Block75776.hc1966781, hpExp := Block75776.hpExp966781, ht := by decide },
  { original := ⟨76029, by norm_num⟩, p := 966781, hp := Block75776.hp966781, r := 866096, t := 232830, hrt := by decide, hc1 := Block75776.hc1966781, hpExp := Block75776.hpExp966781, ht := by decide },
  { original := ⟨76030, by norm_num⟩, p := 966817, hp := Block75776.hp966817, r := 491241, t := 513935, hrt := by decide, hc1 := Block75776.hc1966817, hpExp := Block75776.hpExp966817, ht := by decide },
  { original := ⟨76031, by norm_num⟩, p := 966863, hp := Block75776.hp966863, r := 221724, t := 31962, hrt := by decide, hc1 := Block75776.hc1966863, hpExp := Block75776.hpExp966863, ht := by decide },
  { original := ⟨76032, by norm_num⟩, p := 966871, hp := Block75776.hp966871, r := 117210, t := 772681, hrt := by decide, hc1 := Block75776.hc1966871, hpExp := Block75776.hpExp966871, ht := by decide },
  { original := ⟨76033, by norm_num⟩, p := 966871, hp := Block75776.hp966871, r := 222794, t := 869916, hrt := by decide, hc1 := Block75776.hc1966871, hpExp := Block75776.hpExp966871, ht := by decide },
  { original := ⟨76034, by norm_num⟩, p := 966871, hp := Block75776.hp966871, r := 434904, t := 291145, hrt := by decide, hc1 := Block75776.hc1966871, hpExp := Block75776.hpExp966871, ht := by decide },
  { original := ⟨76035, by norm_num⟩, p := 966883, hp := Block75776.hp966883, r := 357631, t := 598715, hrt := by decide, hc1 := Block75776.hc1966883, hpExp := Block75776.hpExp966883, ht := by decide },
  { original := ⟨76036, by norm_num⟩, p := 966913, hp := Block75776.hp966913, r := 956701, t := 358608, hrt := by decide, hc1 := Block75776.hc1966913, hpExp := Block75776.hpExp966913, ht := by decide },
  { original := ⟨76037, by norm_num⟩, p := 966923, hp := Block75776.hp966923, r := 819462, t := 601891, hrt := by decide, hc1 := Block75776.hc1966923, hpExp := Block75776.hpExp966923, ht := by decide },
  { original := ⟨76038, by norm_num⟩, p := 966961, hp := Block75776.hp966961, r := 28226, t := 761053, hrt := by decide, hc1 := Block75776.hc1966961, hpExp := Block75776.hpExp966961, ht := by decide },
  { original := ⟨76039, by norm_num⟩, p := 966971, hp := Block75776.hp966971, r := 227575, t := 629645, hrt := by decide, hc1 := Block75776.hc1966971, hpExp := Block75776.hpExp966971, ht := by decide },
  { original := ⟨76040, by norm_num⟩, p := 966971, hp := Block75776.hp966971, r := 643077, t := 134835, hrt := by decide, hc1 := Block75776.hc1966971, hpExp := Block75776.hpExp966971, ht := by decide },
  { original := ⟨76041, by norm_num⟩, p := 966971, hp := Block75776.hp966971, r := 862147, t := 202491, hrt := by decide, hc1 := Block75776.hc1966971, hpExp := Block75776.hpExp966971, ht := by decide },
  { original := ⟨76042, by norm_num⟩, p := 966991, hp := Block75776.hp966991, r := 459625, t := 453274, hrt := by decide, hc1 := Block75776.hc1966991, hpExp := Block75776.hpExp966991, ht := by decide },
  { original := ⟨76043, by norm_num⟩, p := 966997, hp := Block75776.hp966997, r := 233495, t := 141209, hrt := by decide, hc1 := Block75776.hc1966997, hpExp := Block75776.hpExp966997, ht := by decide },
  { original := ⟨76044, by norm_num⟩, p := 966997, hp := Block75776.hp966997, r := 662206, t := 362551, hrt := by decide, hc1 := Block75776.hc1966997, hpExp := Block75776.hpExp966997, ht := by decide },
  { original := ⟨76045, by norm_num⟩, p := 966997, hp := Block75776.hp966997, r := 757893, t := 463237, hrt := by decide, hc1 := Block75776.hc1966997, hpExp := Block75776.hpExp966997, ht := by decide },
  { original := ⟨76046, by norm_num⟩, p := 967003, hp := Block75776.hp967003, r := 451574, t := 640956, hrt := by decide, hc1 := Block75776.hc1967003, hpExp := Block75776.hpExp967003, ht := by decide },
  { original := ⟨76047, by norm_num⟩, p := 967111, hp := Block75776.hp967111, r := 396327, t := 597528, hrt := by decide, hc1 := Block75776.hc1967111, hpExp := Block75776.hpExp967111, ht := by decide },
  { original := ⟨76048, by norm_num⟩, p := 967129, hp := Block75776.hp967129, r := 780544, t := 596405, hrt := by decide, hc1 := Block75776.hc1967129, hpExp := Block75776.hpExp967129, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime75776 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert75776 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert75776_original : CertSeq 75776 cert75776 := by intro i; fin_cases i <;> rfl

theorem cert75776_rawRoot (i : Fin 256) : rawEval (cert75776 i).p (cert75776 i).r = 0 := by
  exact cert_rawRoot (cert75776 i)

@[simp] theorem prime75776_absNorm (i : Fin 256) :
    (prime75776 i).asIdeal.absNorm = (cert75776 i).p := by
  simp [prime75776]

@[simp] theorem prime75776_inertiaDeg (i : Fin 256) :
    (prime75776 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime75776]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert75776_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert75776_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime75776_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime75776_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
