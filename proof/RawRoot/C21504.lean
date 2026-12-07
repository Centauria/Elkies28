import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block21504
theorem hp243263 : Nat.Prime 243263 := by norm_num
theorem hc1243263 : (K28Cubic.c1 : ZMod 243263) ≠ 0 := by decide
theorem hpExp243263 : ¬ 243263 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 243263 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp243311 : Nat.Prime 243311 := by norm_num
theorem hc1243311 : (K28Cubic.c1 : ZMod 243311) ≠ 0 := by decide
theorem hpExp243311 : ¬ 243311 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 243311 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp243367 : Nat.Prime 243367 := by norm_num
theorem hc1243367 : (K28Cubic.c1 : ZMod 243367) ≠ 0 := by decide
theorem hpExp243367 : ¬ 243367 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 243367 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp243403 : Nat.Prime 243403 := by norm_num
theorem hc1243403 : (K28Cubic.c1 : ZMod 243403) ≠ 0 := by decide
theorem hpExp243403 : ¬ 243403 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 243403 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp243421 : Nat.Prime 243421 := by norm_num
theorem hc1243421 : (K28Cubic.c1 : ZMod 243421) ≠ 0 := by decide
theorem hpExp243421 : ¬ 243421 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 243421 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp243437 : Nat.Prime 243437 := by norm_num
theorem hc1243437 : (K28Cubic.c1 : ZMod 243437) ≠ 0 := by decide
theorem hpExp243437 : ¬ 243437 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 243437 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp243461 : Nat.Prime 243461 := by norm_num
theorem hc1243461 : (K28Cubic.c1 : ZMod 243461) ≠ 0 := by decide
theorem hpExp243461 : ¬ 243461 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 243461 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp243469 : Nat.Prime 243469 := by norm_num
theorem hc1243469 : (K28Cubic.c1 : ZMod 243469) ≠ 0 := by decide
theorem hpExp243469 : ¬ 243469 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 243469 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp243487 : Nat.Prime 243487 := by norm_num
theorem hc1243487 : (K28Cubic.c1 : ZMod 243487) ≠ 0 := by decide
theorem hpExp243487 : ¬ 243487 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 243487 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp243517 : Nat.Prime 243517 := by norm_num
theorem hc1243517 : (K28Cubic.c1 : ZMod 243517) ≠ 0 := by decide
theorem hpExp243517 : ¬ 243517 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 243517 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp243521 : Nat.Prime 243521 := by norm_num
theorem hc1243521 : (K28Cubic.c1 : ZMod 243521) ≠ 0 := by decide
theorem hpExp243521 : ¬ 243521 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 243521 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp243533 : Nat.Prime 243533 := by norm_num
theorem hc1243533 : (K28Cubic.c1 : ZMod 243533) ≠ 0 := by decide
theorem hpExp243533 : ¬ 243533 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 243533 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp243539 : Nat.Prime 243539 := by norm_num
theorem hc1243539 : (K28Cubic.c1 : ZMod 243539) ≠ 0 := by decide
theorem hpExp243539 : ¬ 243539 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 243539 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp243577 : Nat.Prime 243577 := by norm_num
theorem hc1243577 : (K28Cubic.c1 : ZMod 243577) ≠ 0 := by decide
theorem hpExp243577 : ¬ 243577 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 243577 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp243589 : Nat.Prime 243589 := by norm_num
theorem hc1243589 : (K28Cubic.c1 : ZMod 243589) ≠ 0 := by decide
theorem hpExp243589 : ¬ 243589 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 243589 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp243613 : Nat.Prime 243613 := by norm_num
theorem hc1243613 : (K28Cubic.c1 : ZMod 243613) ≠ 0 := by decide
theorem hpExp243613 : ¬ 243613 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 243613 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp243623 : Nat.Prime 243623 := by norm_num
theorem hc1243623 : (K28Cubic.c1 : ZMod 243623) ≠ 0 := by decide
theorem hpExp243623 : ¬ 243623 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 243623 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp243643 : Nat.Prime 243643 := by norm_num
theorem hc1243643 : (K28Cubic.c1 : ZMod 243643) ≠ 0 := by decide
theorem hpExp243643 : ¬ 243643 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 243643 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp243671 : Nat.Prime 243671 := by norm_num
theorem hc1243671 : (K28Cubic.c1 : ZMod 243671) ≠ 0 := by decide
theorem hpExp243671 : ¬ 243671 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 243671 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp243701 : Nat.Prime 243701 := by norm_num
theorem hc1243701 : (K28Cubic.c1 : ZMod 243701) ≠ 0 := by decide
theorem hpExp243701 : ¬ 243701 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 243701 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp243703 : Nat.Prime 243703 := by norm_num
theorem hc1243703 : (K28Cubic.c1 : ZMod 243703) ≠ 0 := by decide
theorem hpExp243703 : ¬ 243703 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 243703 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp243709 : Nat.Prime 243709 := by norm_num
theorem hc1243709 : (K28Cubic.c1 : ZMod 243709) ≠ 0 := by decide
theorem hpExp243709 : ¬ 243709 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 243709 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp243769 : Nat.Prime 243769 := by norm_num
theorem hc1243769 : (K28Cubic.c1 : ZMod 243769) ≠ 0 := by decide
theorem hpExp243769 : ¬ 243769 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 243769 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp243781 : Nat.Prime 243781 := by norm_num
theorem hc1243781 : (K28Cubic.c1 : ZMod 243781) ≠ 0 := by decide
theorem hpExp243781 : ¬ 243781 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 243781 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp243787 : Nat.Prime 243787 := by norm_num
theorem hc1243787 : (K28Cubic.c1 : ZMod 243787) ≠ 0 := by decide
theorem hpExp243787 : ¬ 243787 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 243787 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp243809 : Nat.Prime 243809 := by norm_num
theorem hc1243809 : (K28Cubic.c1 : ZMod 243809) ≠ 0 := by decide
theorem hpExp243809 : ¬ 243809 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 243809 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp243829 : Nat.Prime 243829 := by norm_num
theorem hc1243829 : (K28Cubic.c1 : ZMod 243829) ≠ 0 := by decide
theorem hpExp243829 : ¬ 243829 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 243829 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp243839 : Nat.Prime 243839 := by norm_num
theorem hc1243839 : (K28Cubic.c1 : ZMod 243839) ≠ 0 := by decide
theorem hpExp243839 : ¬ 243839 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 243839 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp243857 : Nat.Prime 243857 := by norm_num
theorem hc1243857 : (K28Cubic.c1 : ZMod 243857) ≠ 0 := by decide
theorem hpExp243857 : ¬ 243857 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 243857 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp243863 : Nat.Prime 243863 := by norm_num
theorem hc1243863 : (K28Cubic.c1 : ZMod 243863) ≠ 0 := by decide
theorem hpExp243863 : ¬ 243863 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 243863 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp243931 : Nat.Prime 243931 := by norm_num
theorem hc1243931 : (K28Cubic.c1 : ZMod 243931) ≠ 0 := by decide
theorem hpExp243931 : ¬ 243931 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 243931 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp244003 : Nat.Prime 244003 := by norm_num
theorem hc1244003 : (K28Cubic.c1 : ZMod 244003) ≠ 0 := by decide
theorem hpExp244003 : ¬ 244003 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 244003 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp244043 : Nat.Prime 244043 := by norm_num
theorem hc1244043 : (K28Cubic.c1 : ZMod 244043) ≠ 0 := by decide
theorem hpExp244043 : ¬ 244043 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 244043 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp244091 : Nat.Prime 244091 := by norm_num
theorem hc1244091 : (K28Cubic.c1 : ZMod 244091) ≠ 0 := by decide
theorem hpExp244091 : ¬ 244091 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 244091 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp244109 : Nat.Prime 244109 := by norm_num
theorem hc1244109 : (K28Cubic.c1 : ZMod 244109) ≠ 0 := by decide
theorem hpExp244109 : ¬ 244109 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 244109 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp244121 : Nat.Prime 244121 := by norm_num
theorem hc1244121 : (K28Cubic.c1 : ZMod 244121) ≠ 0 := by decide
theorem hpExp244121 : ¬ 244121 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 244121 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp244159 : Nat.Prime 244159 := by norm_num
theorem hc1244159 : (K28Cubic.c1 : ZMod 244159) ≠ 0 := by decide
theorem hpExp244159 : ¬ 244159 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 244159 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp244177 : Nat.Prime 244177 := by norm_num
theorem hc1244177 : (K28Cubic.c1 : ZMod 244177) ≠ 0 := by decide
theorem hpExp244177 : ¬ 244177 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 244177 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp244247 : Nat.Prime 244247 := by norm_num
theorem hc1244247 : (K28Cubic.c1 : ZMod 244247) ≠ 0 := by decide
theorem hpExp244247 : ¬ 244247 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 244247 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp244261 : Nat.Prime 244261 := by norm_num
theorem hc1244261 : (K28Cubic.c1 : ZMod 244261) ≠ 0 := by decide
theorem hpExp244261 : ¬ 244261 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 244261 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp244291 : Nat.Prime 244291 := by norm_num
theorem hc1244291 : (K28Cubic.c1 : ZMod 244291) ≠ 0 := by decide
theorem hpExp244291 : ¬ 244291 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 244291 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp244303 : Nat.Prime 244303 := by norm_num
theorem hc1244303 : (K28Cubic.c1 : ZMod 244303) ≠ 0 := by decide
theorem hpExp244303 : ¬ 244303 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 244303 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp244333 : Nat.Prime 244333 := by norm_num
theorem hc1244333 : (K28Cubic.c1 : ZMod 244333) ≠ 0 := by decide
theorem hpExp244333 : ¬ 244333 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 244333 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp244357 : Nat.Prime 244357 := by norm_num
theorem hc1244357 : (K28Cubic.c1 : ZMod 244357) ≠ 0 := by decide
theorem hpExp244357 : ¬ 244357 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 244357 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp244367 : Nat.Prime 244367 := by norm_num
theorem hc1244367 : (K28Cubic.c1 : ZMod 244367) ≠ 0 := by decide
theorem hpExp244367 : ¬ 244367 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 244367 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp244381 : Nat.Prime 244381 := by norm_num
theorem hc1244381 : (K28Cubic.c1 : ZMod 244381) ≠ 0 := by decide
theorem hpExp244381 : ¬ 244381 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 244381 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp244393 : Nat.Prime 244393 := by norm_num
theorem hc1244393 : (K28Cubic.c1 : ZMod 244393) ≠ 0 := by decide
theorem hpExp244393 : ¬ 244393 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 244393 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp244399 : Nat.Prime 244399 := by norm_num
theorem hc1244399 : (K28Cubic.c1 : ZMod 244399) ≠ 0 := by decide
theorem hpExp244399 : ¬ 244399 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 244399 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp244403 : Nat.Prime 244403 := by norm_num
theorem hc1244403 : (K28Cubic.c1 : ZMod 244403) ≠ 0 := by decide
theorem hpExp244403 : ¬ 244403 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 244403 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp244411 : Nat.Prime 244411 := by norm_num
theorem hc1244411 : (K28Cubic.c1 : ZMod 244411) ≠ 0 := by decide
theorem hpExp244411 : ¬ 244411 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 244411 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp244423 : Nat.Prime 244423 := by norm_num
theorem hc1244423 : (K28Cubic.c1 : ZMod 244423) ≠ 0 := by decide
theorem hpExp244423 : ¬ 244423 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 244423 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp244429 : Nat.Prime 244429 := by norm_num
theorem hc1244429 : (K28Cubic.c1 : ZMod 244429) ≠ 0 := by decide
theorem hpExp244429 : ¬ 244429 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 244429 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp244451 : Nat.Prime 244451 := by norm_num
theorem hc1244451 : (K28Cubic.c1 : ZMod 244451) ≠ 0 := by decide
theorem hpExp244451 : ¬ 244451 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 244451 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp244457 : Nat.Prime 244457 := by norm_num
theorem hc1244457 : (K28Cubic.c1 : ZMod 244457) ≠ 0 := by decide
theorem hpExp244457 : ¬ 244457 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 244457 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp244463 : Nat.Prime 244463 := by norm_num
theorem hc1244463 : (K28Cubic.c1 : ZMod 244463) ≠ 0 := by decide
theorem hpExp244463 : ¬ 244463 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 244463 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp244471 : Nat.Prime 244471 := by norm_num
theorem hc1244471 : (K28Cubic.c1 : ZMod 244471) ≠ 0 := by decide
theorem hpExp244471 : ¬ 244471 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 244471 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp244481 : Nat.Prime 244481 := by norm_num
theorem hc1244481 : (K28Cubic.c1 : ZMod 244481) ≠ 0 := by decide
theorem hpExp244481 : ¬ 244481 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 244481 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp244493 : Nat.Prime 244493 := by norm_num
theorem hc1244493 : (K28Cubic.c1 : ZMod 244493) ≠ 0 := by decide
theorem hpExp244493 : ¬ 244493 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 244493 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp244507 : Nat.Prime 244507 := by norm_num
theorem hc1244507 : (K28Cubic.c1 : ZMod 244507) ≠ 0 := by decide
theorem hpExp244507 : ¬ 244507 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 244507 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp244529 : Nat.Prime 244529 := by norm_num
theorem hc1244529 : (K28Cubic.c1 : ZMod 244529) ≠ 0 := by decide
theorem hpExp244529 : ¬ 244529 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 244529 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp244547 : Nat.Prime 244547 := by norm_num
theorem hc1244547 : (K28Cubic.c1 : ZMod 244547) ≠ 0 := by decide
theorem hpExp244547 : ¬ 244547 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 244547 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp244553 : Nat.Prime 244553 := by norm_num
theorem hc1244553 : (K28Cubic.c1 : ZMod 244553) ≠ 0 := by decide
theorem hpExp244553 : ¬ 244553 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 244553 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp244567 : Nat.Prime 244567 := by norm_num
theorem hc1244567 : (K28Cubic.c1 : ZMod 244567) ≠ 0 := by decide
theorem hpExp244567 : ¬ 244567 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 244567 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp244619 : Nat.Prime 244619 := by norm_num
theorem hc1244619 : (K28Cubic.c1 : ZMod 244619) ≠ 0 := by decide
theorem hpExp244619 : ¬ 244619 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 244619 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp244637 : Nat.Prime 244637 := by norm_num
theorem hc1244637 : (K28Cubic.c1 : ZMod 244637) ≠ 0 := by decide
theorem hpExp244637 : ¬ 244637 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 244637 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp244691 : Nat.Prime 244691 := by norm_num
theorem hc1244691 : (K28Cubic.c1 : ZMod 244691) ≠ 0 := by decide
theorem hpExp244691 : ¬ 244691 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 244691 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp244703 : Nat.Prime 244703 := by norm_num
theorem hc1244703 : (K28Cubic.c1 : ZMod 244703) ≠ 0 := by decide
theorem hpExp244703 : ¬ 244703 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 244703 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp244711 : Nat.Prime 244711 := by norm_num
theorem hc1244711 : (K28Cubic.c1 : ZMod 244711) ≠ 0 := by decide
theorem hpExp244711 : ¬ 244711 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 244711 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp244721 : Nat.Prime 244721 := by norm_num
theorem hc1244721 : (K28Cubic.c1 : ZMod 244721) ≠ 0 := by decide
theorem hpExp244721 : ¬ 244721 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 244721 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp244733 : Nat.Prime 244733 := by norm_num
theorem hc1244733 : (K28Cubic.c1 : ZMod 244733) ≠ 0 := by decide
theorem hpExp244733 : ¬ 244733 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 244733 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp244753 : Nat.Prime 244753 := by norm_num
theorem hc1244753 : (K28Cubic.c1 : ZMod 244753) ≠ 0 := by decide
theorem hpExp244753 : ¬ 244753 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 244753 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp244781 : Nat.Prime 244781 := by norm_num
theorem hc1244781 : (K28Cubic.c1 : ZMod 244781) ≠ 0 := by decide
theorem hpExp244781 : ¬ 244781 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 244781 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp244787 : Nat.Prime 244787 := by norm_num
theorem hc1244787 : (K28Cubic.c1 : ZMod 244787) ≠ 0 := by decide
theorem hpExp244787 : ¬ 244787 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 244787 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp244837 : Nat.Prime 244837 := by norm_num
theorem hc1244837 : (K28Cubic.c1 : ZMod 244837) ≠ 0 := by decide
theorem hpExp244837 : ¬ 244837 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 244837 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp244841 : Nat.Prime 244841 := by norm_num
theorem hc1244841 : (K28Cubic.c1 : ZMod 244841) ≠ 0 := by decide
theorem hpExp244841 : ¬ 244841 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 244841 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp244843 : Nat.Prime 244843 := by norm_num
theorem hc1244843 : (K28Cubic.c1 : ZMod 244843) ≠ 0 := by decide
theorem hpExp244843 : ¬ 244843 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 244843 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp244861 : Nat.Prime 244861 := by norm_num
theorem hc1244861 : (K28Cubic.c1 : ZMod 244861) ≠ 0 := by decide
theorem hpExp244861 : ¬ 244861 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 244861 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp244873 : Nat.Prime 244873 := by norm_num
theorem hc1244873 : (K28Cubic.c1 : ZMod 244873) ≠ 0 := by decide
theorem hpExp244873 : ¬ 244873 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 244873 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp244877 : Nat.Prime 244877 := by norm_num
theorem hc1244877 : (K28Cubic.c1 : ZMod 244877) ≠ 0 := by decide
theorem hpExp244877 : ¬ 244877 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 244877 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp244889 : Nat.Prime 244889 := by norm_num
theorem hc1244889 : (K28Cubic.c1 : ZMod 244889) ≠ 0 := by decide
theorem hpExp244889 : ¬ 244889 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 244889 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp244897 : Nat.Prime 244897 := by norm_num
theorem hc1244897 : (K28Cubic.c1 : ZMod 244897) ≠ 0 := by decide
theorem hpExp244897 : ¬ 244897 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 244897 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp244939 : Nat.Prime 244939 := by norm_num
theorem hc1244939 : (K28Cubic.c1 : ZMod 244939) ≠ 0 := by decide
theorem hpExp244939 : ¬ 244939 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 244939 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp244957 : Nat.Prime 244957 := by norm_num
theorem hc1244957 : (K28Cubic.c1 : ZMod 244957) ≠ 0 := by decide
theorem hpExp244957 : ¬ 244957 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 244957 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp244997 : Nat.Prime 244997 := by norm_num
theorem hc1244997 : (K28Cubic.c1 : ZMod 244997) ≠ 0 := by decide
theorem hpExp244997 : ¬ 244997 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 244997 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp245023 : Nat.Prime 245023 := by norm_num
theorem hc1245023 : (K28Cubic.c1 : ZMod 245023) ≠ 0 := by decide
theorem hpExp245023 : ¬ 245023 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 245023 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp245029 : Nat.Prime 245029 := by norm_num
theorem hc1245029 : (K28Cubic.c1 : ZMod 245029) ≠ 0 := by decide
theorem hpExp245029 : ¬ 245029 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 245029 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp245033 : Nat.Prime 245033 := by norm_num
theorem hc1245033 : (K28Cubic.c1 : ZMod 245033) ≠ 0 := by decide
theorem hpExp245033 : ¬ 245033 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 245033 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp245039 : Nat.Prime 245039 := by norm_num
theorem hc1245039 : (K28Cubic.c1 : ZMod 245039) ≠ 0 := by decide
theorem hpExp245039 : ¬ 245039 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 245039 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp245071 : Nat.Prime 245071 := by norm_num
theorem hc1245071 : (K28Cubic.c1 : ZMod 245071) ≠ 0 := by decide
theorem hpExp245071 : ¬ 245071 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 245071 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp245083 : Nat.Prime 245083 := by norm_num
theorem hc1245083 : (K28Cubic.c1 : ZMod 245083) ≠ 0 := by decide
theorem hpExp245083 : ¬ 245083 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 245083 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp245107 : Nat.Prime 245107 := by norm_num
theorem hc1245107 : (K28Cubic.c1 : ZMod 245107) ≠ 0 := by decide
theorem hpExp245107 : ¬ 245107 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 245107 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp245129 : Nat.Prime 245129 := by norm_num
theorem hc1245129 : (K28Cubic.c1 : ZMod 245129) ≠ 0 := by decide
theorem hpExp245129 : ¬ 245129 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 245129 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp245149 : Nat.Prime 245149 := by norm_num
theorem hc1245149 : (K28Cubic.c1 : ZMod 245149) ≠ 0 := by decide
theorem hpExp245149 : ¬ 245149 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 245149 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp245171 : Nat.Prime 245171 := by norm_num
theorem hc1245171 : (K28Cubic.c1 : ZMod 245171) ≠ 0 := by decide
theorem hpExp245171 : ¬ 245171 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 245171 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp245173 : Nat.Prime 245173 := by norm_num
theorem hc1245173 : (K28Cubic.c1 : ZMod 245173) ≠ 0 := by decide
theorem hpExp245173 : ¬ 245173 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 245173 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp245183 : Nat.Prime 245183 := by norm_num
theorem hc1245183 : (K28Cubic.c1 : ZMod 245183) ≠ 0 := by decide
theorem hpExp245183 : ¬ 245183 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 245183 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp245209 : Nat.Prime 245209 := by norm_num
theorem hc1245209 : (K28Cubic.c1 : ZMod 245209) ≠ 0 := by decide
theorem hpExp245209 : ¬ 245209 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 245209 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp245257 : Nat.Prime 245257 := by norm_num
theorem hc1245257 : (K28Cubic.c1 : ZMod 245257) ≠ 0 := by decide
theorem hpExp245257 : ¬ 245257 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 245257 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp245261 : Nat.Prime 245261 := by norm_num
theorem hc1245261 : (K28Cubic.c1 : ZMod 245261) ≠ 0 := by decide
theorem hpExp245261 : ¬ 245261 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 245261 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp245279 : Nat.Prime 245279 := by norm_num
theorem hc1245279 : (K28Cubic.c1 : ZMod 245279) ≠ 0 := by decide
theorem hpExp245279 : ¬ 245279 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 245279 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp245291 : Nat.Prime 245291 := by norm_num
theorem hc1245291 : (K28Cubic.c1 : ZMod 245291) ≠ 0 := by decide
theorem hpExp245291 : ¬ 245291 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 245291 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp245317 : Nat.Prime 245317 := by norm_num
theorem hc1245317 : (K28Cubic.c1 : ZMod 245317) ≠ 0 := by decide
theorem hpExp245317 : ¬ 245317 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 245317 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp245321 : Nat.Prime 245321 := by norm_num
theorem hc1245321 : (K28Cubic.c1 : ZMod 245321) ≠ 0 := by decide
theorem hpExp245321 : ¬ 245321 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 245321 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp245339 : Nat.Prime 245339 := by norm_num
theorem hc1245339 : (K28Cubic.c1 : ZMod 245339) ≠ 0 := by decide
theorem hpExp245339 : ¬ 245339 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 245339 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp245419 : Nat.Prime 245419 := by norm_num
theorem hc1245419 : (K28Cubic.c1 : ZMod 245419) ≠ 0 := by decide
theorem hpExp245419 : ¬ 245419 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 245419 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp245437 : Nat.Prime 245437 := by norm_num
theorem hc1245437 : (K28Cubic.c1 : ZMod 245437) ≠ 0 := by decide
theorem hpExp245437 : ¬ 245437 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 245437 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp245471 : Nat.Prime 245471 := by norm_num
theorem hc1245471 : (K28Cubic.c1 : ZMod 245471) ≠ 0 := by decide
theorem hpExp245471 : ¬ 245471 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 245471 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp245501 : Nat.Prime 245501 := by norm_num
theorem hc1245501 : (K28Cubic.c1 : ZMod 245501) ≠ 0 := by decide
theorem hpExp245501 : ¬ 245501 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 245501 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp245527 : Nat.Prime 245527 := by norm_num
theorem hc1245527 : (K28Cubic.c1 : ZMod 245527) ≠ 0 := by decide
theorem hpExp245527 : ¬ 245527 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 245527 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp245561 : Nat.Prime 245561 := by norm_num
theorem hc1245561 : (K28Cubic.c1 : ZMod 245561) ≠ 0 := by decide
theorem hpExp245561 : ¬ 245561 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 245561 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp245587 : Nat.Prime 245587 := by norm_num
theorem hc1245587 : (K28Cubic.c1 : ZMod 245587) ≠ 0 := by decide
theorem hpExp245587 : ¬ 245587 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 245587 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp245593 : Nat.Prime 245593 := by norm_num
theorem hc1245593 : (K28Cubic.c1 : ZMod 245593) ≠ 0 := by decide
theorem hpExp245593 : ¬ 245593 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 245593 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp245621 : Nat.Prime 245621 := by norm_num
theorem hc1245621 : (K28Cubic.c1 : ZMod 245621) ≠ 0 := by decide
theorem hpExp245621 : ¬ 245621 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 245621 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp245627 : Nat.Prime 245627 := by norm_num
theorem hc1245627 : (K28Cubic.c1 : ZMod 245627) ≠ 0 := by decide
theorem hpExp245627 : ¬ 245627 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 245627 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp245629 : Nat.Prime 245629 := by norm_num
theorem hc1245629 : (K28Cubic.c1 : ZMod 245629) ≠ 0 := by decide
theorem hpExp245629 : ¬ 245629 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 245629 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp245639 : Nat.Prime 245639 := by norm_num
theorem hc1245639 : (K28Cubic.c1 : ZMod 245639) ≠ 0 := by decide
theorem hpExp245639 : ¬ 245639 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 245639 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp245653 : Nat.Prime 245653 := by norm_num
theorem hc1245653 : (K28Cubic.c1 : ZMod 245653) ≠ 0 := by decide
theorem hpExp245653 : ¬ 245653 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 245653 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp245671 : Nat.Prime 245671 := by norm_num
theorem hc1245671 : (K28Cubic.c1 : ZMod 245671) ≠ 0 := by decide
theorem hpExp245671 : ¬ 245671 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 245671 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp245711 : Nat.Prime 245711 := by norm_num
theorem hc1245711 : (K28Cubic.c1 : ZMod 245711) ≠ 0 := by decide
theorem hpExp245711 : ¬ 245711 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 245711 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp245719 : Nat.Prime 245719 := by norm_num
theorem hc1245719 : (K28Cubic.c1 : ZMod 245719) ≠ 0 := by decide
theorem hpExp245719 : ¬ 245719 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 245719 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp245723 : Nat.Prime 245723 := by norm_num
theorem hc1245723 : (K28Cubic.c1 : ZMod 245723) ≠ 0 := by decide
theorem hpExp245723 : ¬ 245723 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 245723 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp245741 : Nat.Prime 245741 := by norm_num
theorem hc1245741 : (K28Cubic.c1 : ZMod 245741) ≠ 0 := by decide
theorem hpExp245741 : ¬ 245741 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 245741 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp245747 : Nat.Prime 245747 := by norm_num
theorem hc1245747 : (K28Cubic.c1 : ZMod 245747) ≠ 0 := by decide
theorem hpExp245747 : ¬ 245747 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 245747 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp245753 : Nat.Prime 245753 := by norm_num
theorem hc1245753 : (K28Cubic.c1 : ZMod 245753) ≠ 0 := by decide
theorem hpExp245753 : ¬ 245753 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 245753 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp245759 : Nat.Prime 245759 := by norm_num
theorem hc1245759 : (K28Cubic.c1 : ZMod 245759) ≠ 0 := by decide
theorem hpExp245759 : ¬ 245759 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 245759 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp245771 : Nat.Prime 245771 := by norm_num
theorem hc1245771 : (K28Cubic.c1 : ZMod 245771) ≠ 0 := by decide
theorem hpExp245771 : ¬ 245771 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 245771 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp245783 : Nat.Prime 245783 := by norm_num
theorem hc1245783 : (K28Cubic.c1 : ZMod 245783) ≠ 0 := by decide
theorem hpExp245783 : ¬ 245783 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 245783 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp245821 : Nat.Prime 245821 := by norm_num
theorem hc1245821 : (K28Cubic.c1 : ZMod 245821) ≠ 0 := by decide
theorem hpExp245821 : ¬ 245821 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 245821 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp245849 : Nat.Prime 245849 := by norm_num
theorem hc1245849 : (K28Cubic.c1 : ZMod 245849) ≠ 0 := by decide
theorem hpExp245849 : ¬ 245849 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 245849 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp245863 : Nat.Prime 245863 := by norm_num
theorem hc1245863 : (K28Cubic.c1 : ZMod 245863) ≠ 0 := by decide
theorem hpExp245863 : ¬ 245863 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 245863 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp245897 : Nat.Prime 245897 := by norm_num
theorem hc1245897 : (K28Cubic.c1 : ZMod 245897) ≠ 0 := by decide
theorem hpExp245897 : ¬ 245897 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 245897 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp245899 : Nat.Prime 245899 := by norm_num
theorem hc1245899 : (K28Cubic.c1 : ZMod 245899) ≠ 0 := by decide
theorem hpExp245899 : ¬ 245899 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 245899 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp245911 : Nat.Prime 245911 := by norm_num
theorem hc1245911 : (K28Cubic.c1 : ZMod 245911) ≠ 0 := by decide
theorem hpExp245911 : ¬ 245911 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 245911 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp245963 : Nat.Prime 245963 := by norm_num
theorem hc1245963 : (K28Cubic.c1 : ZMod 245963) ≠ 0 := by decide
theorem hpExp245963 : ¬ 245963 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 245963 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp245977 : Nat.Prime 245977 := by norm_num
theorem hc1245977 : (K28Cubic.c1 : ZMod 245977) ≠ 0 := by decide
theorem hpExp245977 : ¬ 245977 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 245977 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp245981 : Nat.Prime 245981 := by norm_num
theorem hc1245981 : (K28Cubic.c1 : ZMod 245981) ≠ 0 := by decide
theorem hpExp245981 : ¬ 245981 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 245981 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp245983 : Nat.Prime 245983 := by norm_num
theorem hc1245983 : (K28Cubic.c1 : ZMod 245983) ≠ 0 := by decide
theorem hpExp245983 : ¬ 245983 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 245983 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp245989 : Nat.Prime 245989 := by norm_num
theorem hc1245989 : (K28Cubic.c1 : ZMod 245989) ≠ 0 := by decide
theorem hpExp245989 : ¬ 245989 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 245989 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp246011 : Nat.Prime 246011 := by norm_num
theorem hc1246011 : (K28Cubic.c1 : ZMod 246011) ≠ 0 := by decide
theorem hpExp246011 : ¬ 246011 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 246011 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp246017 : Nat.Prime 246017 := by norm_num
theorem hc1246017 : (K28Cubic.c1 : ZMod 246017) ≠ 0 := by decide
theorem hpExp246017 : ¬ 246017 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 246017 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp246073 : Nat.Prime 246073 := by norm_num
theorem hc1246073 : (K28Cubic.c1 : ZMod 246073) ≠ 0 := by decide
theorem hpExp246073 : ¬ 246073 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 246073 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp246119 : Nat.Prime 246119 := by norm_num
theorem hc1246119 : (K28Cubic.c1 : ZMod 246119) ≠ 0 := by decide
theorem hpExp246119 : ¬ 246119 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 246119 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp246121 : Nat.Prime 246121 := by norm_num
theorem hc1246121 : (K28Cubic.c1 : ZMod 246121) ≠ 0 := by decide
theorem hpExp246121 : ¬ 246121 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 246121 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp246131 : Nat.Prime 246131 := by norm_num
theorem hc1246131 : (K28Cubic.c1 : ZMod 246131) ≠ 0 := by decide
theorem hpExp246131 : ¬ 246131 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 246131 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp246133 : Nat.Prime 246133 := by norm_num
theorem hc1246133 : (K28Cubic.c1 : ZMod 246133) ≠ 0 := by decide
theorem hpExp246133 : ¬ 246133 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 246133 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp246151 : Nat.Prime 246151 := by norm_num
theorem hc1246151 : (K28Cubic.c1 : ZMod 246151) ≠ 0 := by decide
theorem hpExp246151 : ¬ 246151 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 246151 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp246167 : Nat.Prime 246167 := by norm_num
theorem hc1246167 : (K28Cubic.c1 : ZMod 246167) ≠ 0 := by decide
theorem hpExp246167 : ¬ 246167 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 246167 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp246173 : Nat.Prime 246173 := by norm_num
theorem hc1246173 : (K28Cubic.c1 : ZMod 246173) ≠ 0 := by decide
theorem hpExp246173 : ¬ 246173 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 246173 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp246193 : Nat.Prime 246193 := by norm_num
theorem hc1246193 : (K28Cubic.c1 : ZMod 246193) ≠ 0 := by decide
theorem hpExp246193 : ¬ 246193 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 246193 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp246209 : Nat.Prime 246209 := by norm_num
theorem hc1246209 : (K28Cubic.c1 : ZMod 246209) ≠ 0 := by decide
theorem hpExp246209 : ¬ 246209 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 246209 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp246217 : Nat.Prime 246217 := by norm_num
theorem hc1246217 : (K28Cubic.c1 : ZMod 246217) ≠ 0 := by decide
theorem hpExp246217 : ¬ 246217 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 246217 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp246241 : Nat.Prime 246241 := by norm_num
theorem hc1246241 : (K28Cubic.c1 : ZMod 246241) ≠ 0 := by decide
theorem hpExp246241 : ¬ 246241 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 246241 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp246247 : Nat.Prime 246247 := by norm_num
theorem hc1246247 : (K28Cubic.c1 : ZMod 246247) ≠ 0 := by decide
theorem hpExp246247 : ¬ 246247 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 246247 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp246251 : Nat.Prime 246251 := by norm_num
theorem hc1246251 : (K28Cubic.c1 : ZMod 246251) ≠ 0 := by decide
theorem hpExp246251 : ¬ 246251 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 246251 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp246277 : Nat.Prime 246277 := by norm_num
theorem hc1246277 : (K28Cubic.c1 : ZMod 246277) ≠ 0 := by decide
theorem hpExp246277 : ¬ 246277 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 246277 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp246317 : Nat.Prime 246317 := by norm_num
theorem hc1246317 : (K28Cubic.c1 : ZMod 246317) ≠ 0 := by decide
theorem hpExp246317 : ¬ 246317 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 246317 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp246329 : Nat.Prime 246329 := by norm_num
theorem hc1246329 : (K28Cubic.c1 : ZMod 246329) ≠ 0 := by decide
theorem hpExp246329 : ¬ 246329 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 246329 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp246343 : Nat.Prime 246343 := by norm_num
theorem hc1246343 : (K28Cubic.c1 : ZMod 246343) ≠ 0 := by decide
theorem hpExp246343 : ¬ 246343 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 246343 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp246349 : Nat.Prime 246349 := by norm_num
theorem hc1246349 : (K28Cubic.c1 : ZMod 246349) ≠ 0 := by decide
theorem hpExp246349 : ¬ 246349 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 246349 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp246391 : Nat.Prime 246391 := by norm_num
theorem hc1246391 : (K28Cubic.c1 : ZMod 246391) ≠ 0 := by decide
theorem hpExp246391 : ¬ 246391 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 246391 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp246403 : Nat.Prime 246403 := by norm_num
theorem hc1246403 : (K28Cubic.c1 : ZMod 246403) ≠ 0 := by decide
theorem hpExp246403 : ¬ 246403 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 246403 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp246473 : Nat.Prime 246473 := by norm_num
theorem hc1246473 : (K28Cubic.c1 : ZMod 246473) ≠ 0 := by decide
theorem hpExp246473 : ¬ 246473 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 246473 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp246497 : Nat.Prime 246497 := by norm_num
theorem hc1246497 : (K28Cubic.c1 : ZMod 246497) ≠ 0 := by decide
theorem hpExp246497 : ¬ 246497 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 246497 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp246509 : Nat.Prime 246509 := by norm_num
theorem hc1246509 : (K28Cubic.c1 : ZMod 246509) ≠ 0 := by decide
theorem hpExp246509 : ¬ 246509 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 246509 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp246511 : Nat.Prime 246511 := by norm_num
theorem hc1246511 : (K28Cubic.c1 : ZMod 246511) ≠ 0 := by decide
theorem hpExp246511 : ¬ 246511 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 246511 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp246523 : Nat.Prime 246523 := by norm_num
theorem hc1246523 : (K28Cubic.c1 : ZMod 246523) ≠ 0 := by decide
theorem hpExp246523 : ¬ 246523 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 246523 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp246539 : Nat.Prime 246539 := by norm_num
theorem hc1246539 : (K28Cubic.c1 : ZMod 246539) ≠ 0 := by decide
theorem hpExp246539 : ¬ 246539 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 246539 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp246557 : Nat.Prime 246557 := by norm_num
theorem hc1246557 : (K28Cubic.c1 : ZMod 246557) ≠ 0 := by decide
theorem hpExp246557 : ¬ 246557 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 246557 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp246569 : Nat.Prime 246569 := by norm_num
theorem hc1246569 : (K28Cubic.c1 : ZMod 246569) ≠ 0 := by decide
theorem hpExp246569 : ¬ 246569 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 246569 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp246577 : Nat.Prime 246577 := by norm_num
theorem hc1246577 : (K28Cubic.c1 : ZMod 246577) ≠ 0 := by decide
theorem hpExp246577 : ¬ 246577 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 246577 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp246611 : Nat.Prime 246611 := by norm_num
theorem hc1246611 : (K28Cubic.c1 : ZMod 246611) ≠ 0 := by decide
theorem hpExp246611 : ¬ 246611 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 246611 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp246661 : Nat.Prime 246661 := by norm_num
theorem hc1246661 : (K28Cubic.c1 : ZMod 246661) ≠ 0 := by decide
theorem hpExp246661 : ¬ 246661 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 246661 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp246689 : Nat.Prime 246689 := by norm_num
theorem hc1246689 : (K28Cubic.c1 : ZMod 246689) ≠ 0 := by decide
theorem hpExp246689 : ¬ 246689 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 246689 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block21504

/-- Raw-root certificates 21504 through 21759; original columns are stored explicitly. -/
def cert21504 : Fin 256 → RootCert := ![
  { original := ⟨21521, by norm_num⟩, p := 243263, hp := Block21504.hp243263, r := 33274, t := 122013, hrt := by decide, hc1 := Block21504.hc1243263, hpExp := Block21504.hpExp243263, ht := by decide },
  { original := ⟨21522, by norm_num⟩, p := 243263, hp := Block21504.hp243263, r := 92339, t := 35284, hrt := by decide, hc1 := Block21504.hc1243263, hpExp := Block21504.hpExp243263, ht := by decide },
  { original := ⟨21523, by norm_num⟩, p := 243263, hp := Block21504.hp243263, r := 136219, t := 85966, hrt := by decide, hc1 := Block21504.hc1243263, hpExp := Block21504.hpExp243263, ht := by decide },
  { original := ⟨21524, by norm_num⟩, p := 243311, hp := Block21504.hp243311, r := 100110, t := 204574, hrt := by decide, hc1 := Block21504.hc1243311, hpExp := Block21504.hpExp243311, ht := by decide },
  { original := ⟨21525, by norm_num⟩, p := 243311, hp := Block21504.hp243311, r := 133894, t := 98819, hrt := by decide, hc1 := Block21504.hc1243311, hpExp := Block21504.hpExp243311, ht := by decide },
  { original := ⟨21526, by norm_num⟩, p := 243311, hp := Block21504.hp243311, r := 179516, t := 183229, hrt := by decide, hc1 := Block21504.hc1243311, hpExp := Block21504.hpExp243311, ht := by decide },
  { original := ⟨21527, by norm_num⟩, p := 243367, hp := Block21504.hp243367, r := 62506, t := 174572, hrt := by decide, hc1 := Block21504.hc1243367, hpExp := Block21504.hpExp243367, ht := by decide },
  { original := ⟨21528, by norm_num⟩, p := 243403, hp := Block21504.hp243403, r := 236091, t := 225695, hrt := by decide, hc1 := Block21504.hc1243403, hpExp := Block21504.hpExp243403, ht := by decide },
  { original := ⟨21529, by norm_num⟩, p := 243421, hp := Block21504.hp243421, r := 56615, t := 216698, hrt := by decide, hc1 := Block21504.hc1243421, hpExp := Block21504.hpExp243421, ht := by decide },
  { original := ⟨21530, by norm_num⟩, p := 243421, hp := Block21504.hp243421, r := 108373, t := 237448, hrt := by decide, hc1 := Block21504.hc1243421, hpExp := Block21504.hpExp243421, ht := by decide },
  { original := ⟨21531, by norm_num⟩, p := 243421, hp := Block21504.hp243421, r := 192369, t := 32696, hrt := by decide, hc1 := Block21504.hc1243421, hpExp := Block21504.hpExp243421, ht := by decide },
  { original := ⟨21532, by norm_num⟩, p := 243437, hp := Block21504.hp243437, r := 3998, t := 21215, hrt := by decide, hc1 := Block21504.hc1243437, hpExp := Block21504.hpExp243437, ht := by decide },
  { original := ⟨21533, by norm_num⟩, p := 243461, hp := Block21504.hp243461, r := 40648, t := 73296, hrt := by decide, hc1 := Block21504.hc1243461, hpExp := Block21504.hpExp243461, ht := by decide },
  { original := ⟨21534, by norm_num⟩, p := 243469, hp := Block21504.hp243469, r := 88621, t := 160840, hrt := by decide, hc1 := Block21504.hc1243469, hpExp := Block21504.hpExp243469, ht := by decide },
  { original := ⟨21535, by norm_num⟩, p := 243469, hp := Block21504.hp243469, r := 199200, t := 162559, hrt := by decide, hc1 := Block21504.hc1243469, hpExp := Block21504.hpExp243469, ht := by decide },
  { original := ⟨21536, by norm_num⟩, p := 243469, hp := Block21504.hp243469, r := 237455, t := 163539, hrt := by decide, hc1 := Block21504.hc1243469, hpExp := Block21504.hpExp243469, ht := by decide },
  { original := ⟨21537, by norm_num⟩, p := 243487, hp := Block21504.hp243487, r := 28935, t := 575, hrt := by decide, hc1 := Block21504.hc1243487, hpExp := Block21504.hpExp243487, ht := by decide },
  { original := ⟨21538, by norm_num⟩, p := 243517, hp := Block21504.hp243517, r := 6139, t := 122133, hrt := by decide, hc1 := Block21504.hc1243517, hpExp := Block21504.hpExp243517, ht := by decide },
  { original := ⟨21539, by norm_num⟩, p := 243517, hp := Block21504.hp243517, r := 142146, t := 217285, hrt := by decide, hc1 := Block21504.hc1243517, hpExp := Block21504.hpExp243517, ht := by decide },
  { original := ⟨21540, by norm_num⟩, p := 243517, hp := Block21504.hp243517, r := 156437, t := 147616, hrt := by decide, hc1 := Block21504.hc1243517, hpExp := Block21504.hpExp243517, ht := by decide },
  { original := ⟨21541, by norm_num⟩, p := 243521, hp := Block21504.hp243521, r := 199610, t := 109307, hrt := by decide, hc1 := Block21504.hc1243521, hpExp := Block21504.hpExp243521, ht := by decide },
  { original := ⟨21542, by norm_num⟩, p := 243533, hp := Block21504.hp243533, r := 83326, t := 63142, hrt := by decide, hc1 := Block21504.hc1243533, hpExp := Block21504.hpExp243533, ht := by decide },
  { original := ⟨21543, by norm_num⟩, p := 243533, hp := Block21504.hp243533, r := 173525, t := 193553, hrt := by decide, hc1 := Block21504.hc1243533, hpExp := Block21504.hpExp243533, ht := by decide },
  { original := ⟨21544, by norm_num⟩, p := 243533, hp := Block21504.hp243533, r := 209713, t := 230371, hrt := by decide, hc1 := Block21504.hc1243533, hpExp := Block21504.hpExp243533, ht := by decide },
  { original := ⟨21545, by norm_num⟩, p := 243539, hp := Block21504.hp243539, r := 46496, t := 56129, hrt := by decide, hc1 := Block21504.hc1243539, hpExp := Block21504.hpExp243539, ht := by decide },
  { original := ⟨21546, by norm_num⟩, p := 243577, hp := Block21504.hp243577, r := 24354, t := 194047, hrt := by decide, hc1 := Block21504.hc1243577, hpExp := Block21504.hpExp243577, ht := by decide },
  { original := ⟨21547, by norm_num⟩, p := 243589, hp := Block21504.hp243589, r := 218707, t := 112429, hrt := by decide, hc1 := Block21504.hc1243589, hpExp := Block21504.hpExp243589, ht := by decide },
  { original := ⟨21548, by norm_num⟩, p := 243613, hp := Block21504.hp243613, r := 127877, t := 219326, hrt := by decide, hc1 := Block21504.hc1243613, hpExp := Block21504.hpExp243613, ht := by decide },
  { original := ⟨21549, by norm_num⟩, p := 243623, hp := Block21504.hp243623, r := 3852, t := 102000, hrt := by decide, hc1 := Block21504.hc1243623, hpExp := Block21504.hpExp243623, ht := by decide },
  { original := ⟨21550, by norm_num⟩, p := 243643, hp := Block21504.hp243643, r := 133562, t := 212964, hrt := by decide, hc1 := Block21504.hc1243643, hpExp := Block21504.hpExp243643, ht := by decide },
  { original := ⟨21551, by norm_num⟩, p := 243671, hp := Block21504.hp243671, r := 48261, t := 26328, hrt := by decide, hc1 := Block21504.hc1243671, hpExp := Block21504.hpExp243671, ht := by decide },
  { original := ⟨21552, by norm_num⟩, p := 243671, hp := Block21504.hp243671, r := 157387, t := 73642, hrt := by decide, hc1 := Block21504.hc1243671, hpExp := Block21504.hpExp243671, ht := by decide },
  { original := ⟨21553, by norm_num⟩, p := 243671, hp := Block21504.hp243671, r := 216249, t := 143701, hrt := by decide, hc1 := Block21504.hc1243671, hpExp := Block21504.hpExp243671, ht := by decide },
  { original := ⟨21554, by norm_num⟩, p := 243701, hp := Block21504.hp243701, r := 91720, t := 225937, hrt := by decide, hc1 := Block21504.hc1243701, hpExp := Block21504.hpExp243701, ht := by decide },
  { original := ⟨21555, by norm_num⟩, p := 243703, hp := Block21504.hp243703, r := 204017, t := 194277, hrt := by decide, hc1 := Block21504.hc1243703, hpExp := Block21504.hpExp243703, ht := by decide },
  { original := ⟨21556, by norm_num⟩, p := 243709, hp := Block21504.hp243709, r := 232299, t := 203694, hrt := by decide, hc1 := Block21504.hc1243709, hpExp := Block21504.hpExp243709, ht := by decide },
  { original := ⟨21557, by norm_num⟩, p := 243769, hp := Block21504.hp243769, r := 25313, t := 242022, hrt := by decide, hc1 := Block21504.hc1243769, hpExp := Block21504.hpExp243769, ht := by decide },
  { original := ⟨21558, by norm_num⟩, p := 243781, hp := Block21504.hp243781, r := 147925, t := 183266, hrt := by decide, hc1 := Block21504.hc1243781, hpExp := Block21504.hpExp243781, ht := by decide },
  { original := ⟨21559, by norm_num⟩, p := 243787, hp := Block21504.hp243787, r := 194065, t := 177364, hrt := by decide, hc1 := Block21504.hc1243787, hpExp := Block21504.hpExp243787, ht := by decide },
  { original := ⟨21560, by norm_num⟩, p := 243809, hp := Block21504.hp243809, r := 184811, t := 95927, hrt := by decide, hc1 := Block21504.hc1243809, hpExp := Block21504.hpExp243809, ht := by decide },
  { original := ⟨21561, by norm_num⟩, p := 243829, hp := Block21504.hp243829, r := 94744, t := 43936, hrt := by decide, hc1 := Block21504.hc1243829, hpExp := Block21504.hpExp243829, ht := by decide },
  { original := ⟨21562, by norm_num⟩, p := 243839, hp := Block21504.hp243839, r := 165143, t := 146652, hrt := by decide, hc1 := Block21504.hc1243839, hpExp := Block21504.hpExp243839, ht := by decide },
  { original := ⟨21563, by norm_num⟩, p := 243857, hp := Block21504.hp243857, r := 134894, t := 61565, hrt := by decide, hc1 := Block21504.hc1243857, hpExp := Block21504.hpExp243857, ht := by decide },
  { original := ⟨21564, by norm_num⟩, p := 243863, hp := Block21504.hp243863, r := 16682, t := 89718, hrt := by decide, hc1 := Block21504.hc1243863, hpExp := Block21504.hpExp243863, ht := by decide },
  { original := ⟨21565, by norm_num⟩, p := 243863, hp := Block21504.hp243863, r := 178796, t := 63484, hrt := by decide, hc1 := Block21504.hc1243863, hpExp := Block21504.hpExp243863, ht := by decide },
  { original := ⟨21566, by norm_num⟩, p := 243863, hp := Block21504.hp243863, r := 180817, t := 90661, hrt := by decide, hc1 := Block21504.hc1243863, hpExp := Block21504.hpExp243863, ht := by decide },
  { original := ⟨21567, by norm_num⟩, p := 243931, hp := Block21504.hp243931, r := 225015, t := 49659, hrt := by decide, hc1 := Block21504.hc1243931, hpExp := Block21504.hpExp243931, ht := by decide },
  { original := ⟨21568, by norm_num⟩, p := 244003, hp := Block21504.hp244003, r := 10600, t := 178744, hrt := by decide, hc1 := Block21504.hc1244003, hpExp := Block21504.hpExp244003, ht := by decide },
  { original := ⟨21569, by norm_num⟩, p := 244043, hp := Block21504.hp244043, r := 127046, t := 174836, hrt := by decide, hc1 := Block21504.hc1244043, hpExp := Block21504.hpExp244043, ht := by decide },
  { original := ⟨21570, by norm_num⟩, p := 244091, hp := Block21504.hp244091, r := 32739, t := 118871, hrt := by decide, hc1 := Block21504.hc1244091, hpExp := Block21504.hpExp244091, ht := by decide },
  { original := ⟨21571, by norm_num⟩, p := 244109, hp := Block21504.hp244109, r := 48634, t := 186185, hrt := by decide, hc1 := Block21504.hc1244109, hpExp := Block21504.hpExp244109, ht := by decide },
  { original := ⟨21572, by norm_num⟩, p := 244121, hp := Block21504.hp244121, r := 79126, t := 56600, hrt := by decide, hc1 := Block21504.hc1244121, hpExp := Block21504.hpExp244121, ht := by decide },
  { original := ⟨21573, by norm_num⟩, p := 244121, hp := Block21504.hp244121, r := 169018, t := 57625, hrt := by decide, hc1 := Block21504.hc1244121, hpExp := Block21504.hpExp244121, ht := by decide },
  { original := ⟨21574, by norm_num⟩, p := 244121, hp := Block21504.hp244121, r := 239313, t := 129896, hrt := by decide, hc1 := Block21504.hc1244121, hpExp := Block21504.hpExp244121, ht := by decide },
  { original := ⟨21575, by norm_num⟩, p := 244159, hp := Block21504.hp244159, r := 8119, t := 168077, hrt := by decide, hc1 := Block21504.hc1244159, hpExp := Block21504.hpExp244159, ht := by decide },
  { original := ⟨21576, by norm_num⟩, p := 244177, hp := Block21504.hp244177, r := 27685, t := 116046, hrt := by decide, hc1 := Block21504.hc1244177, hpExp := Block21504.hpExp244177, ht := by decide },
  { original := ⟨21577, by norm_num⟩, p := 244177, hp := Block21504.hp244177, r := 110262, t := 199713, hrt := by decide, hc1 := Block21504.hc1244177, hpExp := Block21504.hpExp244177, ht := by decide },
  { original := ⟨21578, by norm_num⟩, p := 244177, hp := Block21504.hp244177, r := 241414, t := 172595, hrt := by decide, hc1 := Block21504.hc1244177, hpExp := Block21504.hpExp244177, ht := by decide },
  { original := ⟨21579, by norm_num⟩, p := 244247, hp := Block21504.hp244247, r := 147677, t := 70561, hrt := by decide, hc1 := Block21504.hc1244247, hpExp := Block21504.hpExp244247, ht := by decide },
  { original := ⟨21580, by norm_num⟩, p := 244247, hp := Block21504.hp244247, r := 164816, t := 20584, hrt := by decide, hc1 := Block21504.hc1244247, hpExp := Block21504.hpExp244247, ht := by decide },
  { original := ⟨21581, by norm_num⟩, p := 244247, hp := Block21504.hp244247, r := 212017, t := 153102, hrt := by decide, hc1 := Block21504.hc1244247, hpExp := Block21504.hpExp244247, ht := by decide },
  { original := ⟨21582, by norm_num⟩, p := 244261, hp := Block21504.hp244261, r := 213926, t := 120798, hrt := by decide, hc1 := Block21504.hc1244261, hpExp := Block21504.hpExp244261, ht := by decide },
  { original := ⟨21583, by norm_num⟩, p := 244291, hp := Block21504.hp244291, r := 67524, t := 194475, hrt := by decide, hc1 := Block21504.hc1244291, hpExp := Block21504.hpExp244291, ht := by decide },
  { original := ⟨21584, by norm_num⟩, p := 244303, hp := Block21504.hp244303, r := 184562, t := 167721, hrt := by decide, hc1 := Block21504.hc1244303, hpExp := Block21504.hpExp244303, ht := by decide },
  { original := ⟨21585, by norm_num⟩, p := 244333, hp := Block21504.hp244333, r := 233717, t := 138465, hrt := by decide, hc1 := Block21504.hc1244333, hpExp := Block21504.hpExp244333, ht := by decide },
  { original := ⟨21586, by norm_num⟩, p := 244357, hp := Block21504.hp244357, r := 91447, t := 231258, hrt := by decide, hc1 := Block21504.hc1244357, hpExp := Block21504.hpExp244357, ht := by decide },
  { original := ⟨21587, by norm_num⟩, p := 244367, hp := Block21504.hp244367, r := 160694, t := 22668, hrt := by decide, hc1 := Block21504.hc1244367, hpExp := Block21504.hpExp244367, ht := by decide },
  { original := ⟨21588, by norm_num⟩, p := 244381, hp := Block21504.hp244381, r := 231880, t := 15244, hrt := by decide, hc1 := Block21504.hc1244381, hpExp := Block21504.hpExp244381, ht := by decide },
  { original := ⟨21589, by norm_num⟩, p := 244393, hp := Block21504.hp244393, r := 160067, t := 155041, hrt := by decide, hc1 := Block21504.hc1244393, hpExp := Block21504.hpExp244393, ht := by decide },
  { original := ⟨21590, by norm_num⟩, p := 244399, hp := Block21504.hp244399, r := 233713, t := 59307, hrt := by decide, hc1 := Block21504.hc1244399, hpExp := Block21504.hpExp244399, ht := by decide },
  { original := ⟨21591, by norm_num⟩, p := 244403, hp := Block21504.hp244403, r := 135536, t := 154650, hrt := by decide, hc1 := Block21504.hc1244403, hpExp := Block21504.hpExp244403, ht := by decide },
  { original := ⟨21592, by norm_num⟩, p := 244403, hp := Block21504.hp244403, r := 138933, t := 1648, hrt := by decide, hc1 := Block21504.hc1244403, hpExp := Block21504.hpExp244403, ht := by decide },
  { original := ⟨21593, by norm_num⟩, p := 244403, hp := Block21504.hp244403, r := 169902, t := 88105, hrt := by decide, hc1 := Block21504.hc1244403, hpExp := Block21504.hpExp244403, ht := by decide },
  { original := ⟨21594, by norm_num⟩, p := 244411, hp := Block21504.hp244411, r := 54373, t := 138918, hrt := by decide, hc1 := Block21504.hc1244411, hpExp := Block21504.hpExp244411, ht := by decide },
  { original := ⟨21595, by norm_num⟩, p := 244423, hp := Block21504.hp244423, r := 198087, t := 103496, hrt := by decide, hc1 := Block21504.hc1244423, hpExp := Block21504.hpExp244423, ht := by decide },
  { original := ⟨21596, by norm_num⟩, p := 244429, hp := Block21504.hp244429, r := 224980, t := 152748, hrt := by decide, hc1 := Block21504.hc1244429, hpExp := Block21504.hpExp244429, ht := by decide },
  { original := ⟨21597, by norm_num⟩, p := 244451, hp := Block21504.hp244451, r := 235103, t := 192092, hrt := by decide, hc1 := Block21504.hc1244451, hpExp := Block21504.hpExp244451, ht := by decide },
  { original := ⟨21598, by norm_num⟩, p := 244457, hp := Block21504.hp244457, r := 26450, t := 64079, hrt := by decide, hc1 := Block21504.hc1244457, hpExp := Block21504.hpExp244457, ht := by decide },
  { original := ⟨21599, by norm_num⟩, p := 244463, hp := Block21504.hp244463, r := 212598, t := 17564, hrt := by decide, hc1 := Block21504.hc1244463, hpExp := Block21504.hpExp244463, ht := by decide },
  { original := ⟨21600, by norm_num⟩, p := 244471, hp := Block21504.hp244471, r := 48354, t := 118163, hrt := by decide, hc1 := Block21504.hc1244471, hpExp := Block21504.hpExp244471, ht := by decide },
  { original := ⟨21601, by norm_num⟩, p := 244481, hp := Block21504.hp244481, r := 83321, t := 219637, hrt := by decide, hc1 := Block21504.hc1244481, hpExp := Block21504.hpExp244481, ht := by decide },
  { original := ⟨21602, by norm_num⟩, p := 244493, hp := Block21504.hp244493, r := 58815, t := 46609, hrt := by decide, hc1 := Block21504.hc1244493, hpExp := Block21504.hpExp244493, ht := by decide },
  { original := ⟨21603, by norm_num⟩, p := 244493, hp := Block21504.hp244493, r := 134958, t := 96398, hrt := by decide, hc1 := Block21504.hc1244493, hpExp := Block21504.hpExp244493, ht := by decide },
  { original := ⟨21604, by norm_num⟩, p := 244493, hp := Block21504.hp244493, r := 150930, t := 101486, hrt := by decide, hc1 := Block21504.hc1244493, hpExp := Block21504.hpExp244493, ht := by decide },
  { original := ⟨21605, by norm_num⟩, p := 244507, hp := Block21504.hp244507, r := 121150, t := 239849, hrt := by decide, hc1 := Block21504.hc1244507, hpExp := Block21504.hpExp244507, ht := by decide },
  { original := ⟨21606, by norm_num⟩, p := 244507, hp := Block21504.hp244507, r := 150954, t := 197979, hrt := by decide, hc1 := Block21504.hc1244507, hpExp := Block21504.hpExp244507, ht := by decide },
  { original := ⟨21607, by norm_num⟩, p := 244507, hp := Block21504.hp244507, r := 218094, t := 51186, hrt := by decide, hc1 := Block21504.hc1244507, hpExp := Block21504.hpExp244507, ht := by decide },
  { original := ⟨21608, by norm_num⟩, p := 244529, hp := Block21504.hp244529, r := 148183, t := 82064, hrt := by decide, hc1 := Block21504.hc1244529, hpExp := Block21504.hpExp244529, ht := by decide },
  { original := ⟨21609, by norm_num⟩, p := 244547, hp := Block21504.hp244547, r := 106378, t := 190995, hrt := by decide, hc1 := Block21504.hc1244547, hpExp := Block21504.hpExp244547, ht := by decide },
  { original := ⟨21610, by norm_num⟩, p := 244553, hp := Block21504.hp244553, r := 236008, t := 243745, hrt := by decide, hc1 := Block21504.hc1244553, hpExp := Block21504.hpExp244553, ht := by decide },
  { original := ⟨21611, by norm_num⟩, p := 244567, hp := Block21504.hp244567, r := 134785, t := 183216, hrt := by decide, hc1 := Block21504.hc1244567, hpExp := Block21504.hpExp244567, ht := by decide },
  { original := ⟨21612, by norm_num⟩, p := 244619, hp := Block21504.hp244619, r := 234486, t := 107034, hrt := by decide, hc1 := Block21504.hc1244619, hpExp := Block21504.hpExp244619, ht := by decide },
  { original := ⟨21613, by norm_num⟩, p := 244637, hp := Block21504.hp244637, r := 16497, t := 31246, hrt := by decide, hc1 := Block21504.hc1244637, hpExp := Block21504.hpExp244637, ht := by decide },
  { original := ⟨21614, by norm_num⟩, p := 244691, hp := Block21504.hp244691, r := 122943, t := 63939, hrt := by decide, hc1 := Block21504.hc1244691, hpExp := Block21504.hpExp244691, ht := by decide },
  { original := ⟨21615, by norm_num⟩, p := 244691, hp := Block21504.hp244691, r := 173059, t := 162123, hrt := by decide, hc1 := Block21504.hc1244691, hpExp := Block21504.hpExp244691, ht := by decide },
  { original := ⟨21616, by norm_num⟩, p := 244691, hp := Block21504.hp244691, r := 187460, t := 18629, hrt := by decide, hc1 := Block21504.hc1244691, hpExp := Block21504.hpExp244691, ht := by decide },
  { original := ⟨21617, by norm_num⟩, p := 244703, hp := Block21504.hp244703, r := 110460, t := 70032, hrt := by decide, hc1 := Block21504.hc1244703, hpExp := Block21504.hpExp244703, ht := by decide },
  { original := ⟨21618, by norm_num⟩, p := 244703, hp := Block21504.hp244703, r := 139154, t := 232401, hrt := by decide, hc1 := Block21504.hc1244703, hpExp := Block21504.hpExp244703, ht := by decide },
  { original := ⟨21619, by norm_num⟩, p := 244703, hp := Block21504.hp244703, r := 139977, t := 186973, hrt := by decide, hc1 := Block21504.hc1244703, hpExp := Block21504.hpExp244703, ht := by decide },
  { original := ⟨21620, by norm_num⟩, p := 244711, hp := Block21504.hp244711, r := 212212, t := 16536, hrt := by decide, hc1 := Block21504.hc1244711, hpExp := Block21504.hpExp244711, ht := by decide },
  { original := ⟨21621, by norm_num⟩, p := 244721, hp := Block21504.hp244721, r := 37007, t := 100783, hrt := by decide, hc1 := Block21504.hc1244721, hpExp := Block21504.hpExp244721, ht := by decide },
  { original := ⟨21622, by norm_num⟩, p := 244733, hp := Block21504.hp244733, r := 49226, t := 1396, hrt := by decide, hc1 := Block21504.hc1244733, hpExp := Block21504.hpExp244733, ht := by decide },
  { original := ⟨21623, by norm_num⟩, p := 244753, hp := Block21504.hp244753, r := 193969, t := 86401, hrt := by decide, hc1 := Block21504.hc1244753, hpExp := Block21504.hpExp244753, ht := by decide },
  { original := ⟨21624, by norm_num⟩, p := 244781, hp := Block21504.hp244781, r := 8101, t := 129457, hrt := by decide, hc1 := Block21504.hc1244781, hpExp := Block21504.hpExp244781, ht := by decide },
  { original := ⟨21625, by norm_num⟩, p := 244787, hp := Block21504.hp244787, r := 165452, t := 54314, hrt := by decide, hc1 := Block21504.hc1244787, hpExp := Block21504.hpExp244787, ht := by decide },
  { original := ⟨21626, by norm_num⟩, p := 244837, hp := Block21504.hp244837, r := 134072, t := 185361, hrt := by decide, hc1 := Block21504.hc1244837, hpExp := Block21504.hpExp244837, ht := by decide },
  { original := ⟨21627, by norm_num⟩, p := 244841, hp := Block21504.hp244841, r := 188808, t := 200470, hrt := by decide, hc1 := Block21504.hc1244841, hpExp := Block21504.hpExp244841, ht := by decide },
  { original := ⟨21628, by norm_num⟩, p := 244841, hp := Block21504.hp244841, r := 197607, t := 54460, hrt := by decide, hc1 := Block21504.hc1244841, hpExp := Block21504.hpExp244841, ht := by decide },
  { original := ⟨21629, by norm_num⟩, p := 244841, hp := Block21504.hp244841, r := 213334, t := 234752, hrt := by decide, hc1 := Block21504.hc1244841, hpExp := Block21504.hpExp244841, ht := by decide },
  { original := ⟨21630, by norm_num⟩, p := 244843, hp := Block21504.hp244843, r := 242637, t := 153539, hrt := by decide, hc1 := Block21504.hc1244843, hpExp := Block21504.hpExp244843, ht := by decide },
  { original := ⟨21631, by norm_num⟩, p := 244861, hp := Block21504.hp244861, r := 168243, t := 222991, hrt := by decide, hc1 := Block21504.hc1244861, hpExp := Block21504.hpExp244861, ht := by decide },
  { original := ⟨21632, by norm_num⟩, p := 244873, hp := Block21504.hp244873, r := 104598, t := 208390, hrt := by decide, hc1 := Block21504.hc1244873, hpExp := Block21504.hpExp244873, ht := by decide },
  { original := ⟨21633, by norm_num⟩, p := 244877, hp := Block21504.hp244877, r := 53704, t := 214957, hrt := by decide, hc1 := Block21504.hc1244877, hpExp := Block21504.hpExp244877, ht := by decide },
  { original := ⟨21634, by norm_num⟩, p := 244889, hp := Block21504.hp244889, r := 154318, t := 34010, hrt := by decide, hc1 := Block21504.hc1244889, hpExp := Block21504.hpExp244889, ht := by decide },
  { original := ⟨21635, by norm_num⟩, p := 244897, hp := Block21504.hp244897, r := 229041, t := 169472, hrt := by decide, hc1 := Block21504.hc1244897, hpExp := Block21504.hpExp244897, ht := by decide },
  { original := ⟨21636, by norm_num⟩, p := 244939, hp := Block21504.hp244939, r := 119806, t := 145909, hrt := by decide, hc1 := Block21504.hc1244939, hpExp := Block21504.hpExp244939, ht := by decide },
  { original := ⟨21637, by norm_num⟩, p := 244939, hp := Block21504.hp244939, r := 130040, t := 57331, hrt := by decide, hc1 := Block21504.hc1244939, hpExp := Block21504.hpExp244939, ht := by decide },
  { original := ⟨21638, by norm_num⟩, p := 244939, hp := Block21504.hp244939, r := 145628, t := 41699, hrt := by decide, hc1 := Block21504.hc1244939, hpExp := Block21504.hpExp244939, ht := by decide },
  { original := ⟨21639, by norm_num⟩, p := 244957, hp := Block21504.hp244957, r := 47124, t := 132414, hrt := by decide, hc1 := Block21504.hc1244957, hpExp := Block21504.hpExp244957, ht := by decide },
  { original := ⟨21640, by norm_num⟩, p := 244957, hp := Block21504.hp244957, r := 93894, t := 210316, hrt := by decide, hc1 := Block21504.hc1244957, hpExp := Block21504.hpExp244957, ht := by decide },
  { original := ⟨21641, by norm_num⟩, p := 244957, hp := Block21504.hp244957, r := 119817, t := 147184, hrt := by decide, hc1 := Block21504.hc1244957, hpExp := Block21504.hpExp244957, ht := by decide },
  { original := ⟨21642, by norm_num⟩, p := 244997, hp := Block21504.hp244997, r := 164530, t := 117866, hrt := by decide, hc1 := Block21504.hc1244997, hpExp := Block21504.hpExp244997, ht := by decide },
  { original := ⟨21643, by norm_num⟩, p := 245023, hp := Block21504.hp245023, r := 156765, t := 124198, hrt := by decide, hc1 := Block21504.hc1245023, hpExp := Block21504.hpExp245023, ht := by decide },
  { original := ⟨21644, by norm_num⟩, p := 245029, hp := Block21504.hp245029, r := 65865, t := 9002, hrt := by decide, hc1 := Block21504.hc1245029, hpExp := Block21504.hpExp245029, ht := by decide },
  { original := ⟨21645, by norm_num⟩, p := 245033, hp := Block21504.hp245033, r := 216036, t := 149716, hrt := by decide, hc1 := Block21504.hc1245033, hpExp := Block21504.hpExp245033, ht := by decide },
  { original := ⟨21646, by norm_num⟩, p := 245039, hp := Block21504.hp245039, r := 161764, t := 36861, hrt := by decide, hc1 := Block21504.hc1245039, hpExp := Block21504.hpExp245039, ht := by decide },
  { original := ⟨21647, by norm_num⟩, p := 245071, hp := Block21504.hp245071, r := 54969, t := 219511, hrt := by decide, hc1 := Block21504.hc1245071, hpExp := Block21504.hpExp245071, ht := by decide },
  { original := ⟨21648, by norm_num⟩, p := 245071, hp := Block21504.hp245071, r := 72580, t := 128968, hrt := by decide, hc1 := Block21504.hc1245071, hpExp := Block21504.hpExp245071, ht := by decide },
  { original := ⟨21649, by norm_num⟩, p := 245071, hp := Block21504.hp245071, r := 211478, t := 141663, hrt := by decide, hc1 := Block21504.hc1245071, hpExp := Block21504.hpExp245071, ht := by decide },
  { original := ⟨21650, by norm_num⟩, p := 245083, hp := Block21504.hp245083, r := 16716, t := 119505, hrt := by decide, hc1 := Block21504.hc1245083, hpExp := Block21504.hpExp245083, ht := by decide },
  { original := ⟨21651, by norm_num⟩, p := 245107, hp := Block21504.hp245107, r := 55737, t := 140539, hrt := by decide, hc1 := Block21504.hc1245107, hpExp := Block21504.hpExp245107, ht := by decide },
  { original := ⟨21652, by norm_num⟩, p := 245129, hp := Block21504.hp245129, r := 183189, t := 29686, hrt := by decide, hc1 := Block21504.hc1245129, hpExp := Block21504.hpExp245129, ht := by decide },
  { original := ⟨21653, by norm_num⟩, p := 245149, hp := Block21504.hp245149, r := 186099, t := 214100, hrt := by decide, hc1 := Block21504.hc1245149, hpExp := Block21504.hpExp245149, ht := by decide },
  { original := ⟨21654, by norm_num⟩, p := 245171, hp := Block21504.hp245171, r := 131468, t := 212366, hrt := by decide, hc1 := Block21504.hc1245171, hpExp := Block21504.hpExp245171, ht := by decide },
  { original := ⟨21655, by norm_num⟩, p := 245173, hp := Block21504.hp245173, r := 110328, t := 149395, hrt := by decide, hc1 := Block21504.hc1245173, hpExp := Block21504.hpExp245173, ht := by decide },
  { original := ⟨21656, by norm_num⟩, p := 245183, hp := Block21504.hp245183, r := 203141, t := 175443, hrt := by decide, hc1 := Block21504.hc1245183, hpExp := Block21504.hpExp245183, ht := by decide },
  { original := ⟨21657, by norm_num⟩, p := 245209, hp := Block21504.hp245209, r := 19288, t := 26193, hrt := by decide, hc1 := Block21504.hc1245209, hpExp := Block21504.hpExp245209, ht := by decide },
  { original := ⟨21658, by norm_num⟩, p := 245257, hp := Block21504.hp245257, r := 236785, t := 97265, hrt := by decide, hc1 := Block21504.hc1245257, hpExp := Block21504.hpExp245257, ht := by decide },
  { original := ⟨21659, by norm_num⟩, p := 245261, hp := Block21504.hp245261, r := 151492, t := 59432, hrt := by decide, hc1 := Block21504.hc1245261, hpExp := Block21504.hpExp245261, ht := by decide },
  { original := ⟨21660, by norm_num⟩, p := 245279, hp := Block21504.hp245279, r := 16519, t := 49340, hrt := by decide, hc1 := Block21504.hc1245279, hpExp := Block21504.hpExp245279, ht := by decide },
  { original := ⟨21661, by norm_num⟩, p := 245279, hp := Block21504.hp245279, r := 109075, t := 173768, hrt := by decide, hc1 := Block21504.hc1245279, hpExp := Block21504.hpExp245279, ht := by decide },
  { original := ⟨21662, by norm_num⟩, p := 245279, hp := Block21504.hp245279, r := 226591, t := 22171, hrt := by decide, hc1 := Block21504.hc1245279, hpExp := Block21504.hpExp245279, ht := by decide },
  { original := ⟨21663, by norm_num⟩, p := 245291, hp := Block21504.hp245291, r := 167489, t := 17279, hrt := by decide, hc1 := Block21504.hc1245291, hpExp := Block21504.hpExp245291, ht := by decide },
  { original := ⟨21664, by norm_num⟩, p := 245317, hp := Block21504.hp245317, r := 151731, t := 129771, hrt := by decide, hc1 := Block21504.hc1245317, hpExp := Block21504.hpExp245317, ht := by decide },
  { original := ⟨21665, by norm_num⟩, p := 245321, hp := Block21504.hp245321, r := 163108, t := 124686, hrt := by decide, hc1 := Block21504.hc1245321, hpExp := Block21504.hpExp245321, ht := by decide },
  { original := ⟨21666, by norm_num⟩, p := 245339, hp := Block21504.hp245339, r := 854, t := 233072, hrt := by decide, hc1 := Block21504.hc1245339, hpExp := Block21504.hpExp245339, ht := by decide },
  { original := ⟨21667, by norm_num⟩, p := 245339, hp := Block21504.hp245339, r := 26503, t := 79314, hrt := by decide, hc1 := Block21504.hc1245339, hpExp := Block21504.hpExp245339, ht := by decide },
  { original := ⟨21668, by norm_num⟩, p := 245339, hp := Block21504.hp245339, r := 84517, t := 178292, hrt := by decide, hc1 := Block21504.hc1245339, hpExp := Block21504.hpExp245339, ht := by decide },
  { original := ⟨21669, by norm_num⟩, p := 245419, hp := Block21504.hp245419, r := 61320, t := 96921, hrt := by decide, hc1 := Block21504.hc1245419, hpExp := Block21504.hpExp245419, ht := by decide },
  { original := ⟨21670, by norm_num⟩, p := 245419, hp := Block21504.hp245419, r := 147962, t := 131905, hrt := by decide, hc1 := Block21504.hc1245419, hpExp := Block21504.hpExp245419, ht := by decide },
  { original := ⟨21671, by norm_num⟩, p := 245419, hp := Block21504.hp245419, r := 211678, t := 16593, hrt := by decide, hc1 := Block21504.hc1245419, hpExp := Block21504.hpExp245419, ht := by decide },
  { original := ⟨21672, by norm_num⟩, p := 245437, hp := Block21504.hp245437, r := 218023, t := 100944, hrt := by decide, hc1 := Block21504.hc1245437, hpExp := Block21504.hpExp245437, ht := by decide },
  { original := ⟨21673, by norm_num⟩, p := 245471, hp := Block21504.hp245471, r := 175905, t := 196695, hrt := by decide, hc1 := Block21504.hc1245471, hpExp := Block21504.hpExp245471, ht := by decide },
  { original := ⟨21674, by norm_num⟩, p := 245501, hp := Block21504.hp245501, r := 45132, t := 38278, hrt := by decide, hc1 := Block21504.hc1245501, hpExp := Block21504.hpExp245501, ht := by decide },
  { original := ⟨21675, by norm_num⟩, p := 245527, hp := Block21504.hp245527, r := 34506, t := 26894, hrt := by decide, hc1 := Block21504.hc1245527, hpExp := Block21504.hpExp245527, ht := by decide },
  { original := ⟨21676, by norm_num⟩, p := 245527, hp := Block21504.hp245527, r := 36756, t := 219328, hrt := by decide, hc1 := Block21504.hc1245527, hpExp := Block21504.hpExp245527, ht := by decide },
  { original := ⟨21677, by norm_num⟩, p := 245527, hp := Block21504.hp245527, r := 175829, t := 244832, hrt := by decide, hc1 := Block21504.hc1245527, hpExp := Block21504.hpExp245527, ht := by decide },
  { original := ⟨21678, by norm_num⟩, p := 245561, hp := Block21504.hp245561, r := 131833, t := 144919, hrt := by decide, hc1 := Block21504.hc1245561, hpExp := Block21504.hpExp245561, ht := by decide },
  { original := ⟨21679, by norm_num⟩, p := 245587, hp := Block21504.hp245587, r := 75064, t := 22850, hrt := by decide, hc1 := Block21504.hc1245587, hpExp := Block21504.hpExp245587, ht := by decide },
  { original := ⟨21680, by norm_num⟩, p := 245593, hp := Block21504.hp245593, r := 81724, t := 125159, hrt := by decide, hc1 := Block21504.hc1245593, hpExp := Block21504.hpExp245593, ht := by decide },
  { original := ⟨21681, by norm_num⟩, p := 245593, hp := Block21504.hp245593, r := 99440, t := 72184, hrt := by decide, hc1 := Block21504.hc1245593, hpExp := Block21504.hpExp245593, ht := by decide },
  { original := ⟨21682, by norm_num⟩, p := 245593, hp := Block21504.hp245593, r := 171384, t := 48250, hrt := by decide, hc1 := Block21504.hc1245593, hpExp := Block21504.hpExp245593, ht := by decide },
  { original := ⟨21683, by norm_num⟩, p := 245621, hp := Block21504.hp245621, r := 196778, t := 235548, hrt := by decide, hc1 := Block21504.hc1245621, hpExp := Block21504.hpExp245621, ht := by decide },
  { original := ⟨21684, by norm_num⟩, p := 245627, hp := Block21504.hp245627, r := 15630, t := 108982, hrt := by decide, hc1 := Block21504.hc1245627, hpExp := Block21504.hpExp245627, ht := by decide },
  { original := ⟨21685, by norm_num⟩, p := 245629, hp := Block21504.hp245629, r := 26040, t := 177847, hrt := by decide, hc1 := Block21504.hc1245629, hpExp := Block21504.hpExp245629, ht := by decide },
  { original := ⟨21686, by norm_num⟩, p := 245639, hp := Block21504.hp245639, r := 65320, t := 159365, hrt := by decide, hc1 := Block21504.hc1245639, hpExp := Block21504.hpExp245639, ht := by decide },
  { original := ⟨21687, by norm_num⟩, p := 245639, hp := Block21504.hp245639, r := 91263, t := 139180, hrt := by decide, hc1 := Block21504.hc1245639, hpExp := Block21504.hpExp245639, ht := by decide },
  { original := ⟨21688, by norm_num⟩, p := 245639, hp := Block21504.hp245639, r := 234923, t := 192733, hrt := by decide, hc1 := Block21504.hc1245639, hpExp := Block21504.hpExp245639, ht := by decide },
  { original := ⟨21689, by norm_num⟩, p := 245653, hp := Block21504.hp245653, r := 200420, t := 221869, hrt := by decide, hc1 := Block21504.hc1245653, hpExp := Block21504.hpExp245653, ht := by decide },
  { original := ⟨21690, by norm_num⟩, p := 245671, hp := Block21504.hp245671, r := 8976, t := 50623, hrt := by decide, hc1 := Block21504.hc1245671, hpExp := Block21504.hpExp245671, ht := by decide },
  { original := ⟨21691, by norm_num⟩, p := 245711, hp := Block21504.hp245711, r := 90042, t := 149866, hrt := by decide, hc1 := Block21504.hc1245711, hpExp := Block21504.hpExp245711, ht := by decide },
  { original := ⟨21692, by norm_num⟩, p := 245719, hp := Block21504.hp245719, r := 67501, t := 235325, hrt := by decide, hc1 := Block21504.hc1245719, hpExp := Block21504.hpExp245719, ht := by decide },
  { original := ⟨21693, by norm_num⟩, p := 245723, hp := Block21504.hp245723, r := 63216, t := 68817, hrt := by decide, hc1 := Block21504.hc1245723, hpExp := Block21504.hpExp245723, ht := by decide },
  { original := ⟨21694, by norm_num⟩, p := 245723, hp := Block21504.hp245723, r := 72612, t := 20204, hrt := by decide, hc1 := Block21504.hc1245723, hpExp := Block21504.hpExp245723, ht := by decide },
  { original := ⟨21695, by norm_num⟩, p := 245723, hp := Block21504.hp245723, r := 239864, t := 156702, hrt := by decide, hc1 := Block21504.hc1245723, hpExp := Block21504.hpExp245723, ht := by decide },
  { original := ⟨21696, by norm_num⟩, p := 245741, hp := Block21504.hp245741, r := 92654, t := 228563, hrt := by decide, hc1 := Block21504.hc1245741, hpExp := Block21504.hpExp245741, ht := by decide },
  { original := ⟨21697, by norm_num⟩, p := 245747, hp := Block21504.hp245747, r := 103879, t := 138558, hrt := by decide, hc1 := Block21504.hc1245747, hpExp := Block21504.hpExp245747, ht := by decide },
  { original := ⟨21698, by norm_num⟩, p := 245753, hp := Block21504.hp245753, r := 149851, t := 239063, hrt := by decide, hc1 := Block21504.hc1245753, hpExp := Block21504.hpExp245753, ht := by decide },
  { original := ⟨21699, by norm_num⟩, p := 245759, hp := Block21504.hp245759, r := 142527, t := 221335, hrt := by decide, hc1 := Block21504.hc1245759, hpExp := Block21504.hpExp245759, ht := by decide },
  { original := ⟨21700, by norm_num⟩, p := 245771, hp := Block21504.hp245771, r := 109680, t := 90949, hrt := by decide, hc1 := Block21504.hc1245771, hpExp := Block21504.hpExp245771, ht := by decide },
  { original := ⟨21701, by norm_num⟩, p := 245771, hp := Block21504.hp245771, r := 137697, t := 44315, hrt := by decide, hc1 := Block21504.hc1245771, hpExp := Block21504.hpExp245771, ht := by decide },
  { original := ⟨21702, by norm_num⟩, p := 245771, hp := Block21504.hp245771, r := 177763, t := 110507, hrt := by decide, hc1 := Block21504.hc1245771, hpExp := Block21504.hpExp245771, ht := by decide },
  { original := ⟨21703, by norm_num⟩, p := 245783, hp := Block21504.hp245783, r := 183137, t := 21057, hrt := by decide, hc1 := Block21504.hc1245783, hpExp := Block21504.hpExp245783, ht := by decide },
  { original := ⟨21704, by norm_num⟩, p := 245821, hp := Block21504.hp245821, r := 27539, t := 231089, hrt := by decide, hc1 := Block21504.hc1245821, hpExp := Block21504.hpExp245821, ht := by decide },
  { original := ⟨21705, by norm_num⟩, p := 245849, hp := Block21504.hp245849, r := 130647, t := 130875, hrt := by decide, hc1 := Block21504.hc1245849, hpExp := Block21504.hpExp245849, ht := by decide },
  { original := ⟨21706, by norm_num⟩, p := 245863, hp := Block21504.hp245863, r := 2124, t := 144887, hrt := by decide, hc1 := Block21504.hc1245863, hpExp := Block21504.hpExp245863, ht := by decide },
  { original := ⟨21707, by norm_num⟩, p := 245863, hp := Block21504.hp245863, r := 19514, t := 22375, hrt := by decide, hc1 := Block21504.hc1245863, hpExp := Block21504.hpExp245863, ht := by decide },
  { original := ⟨21708, by norm_num⟩, p := 245863, hp := Block21504.hp245863, r := 199671, t := 78601, hrt := by decide, hc1 := Block21504.hc1245863, hpExp := Block21504.hpExp245863, ht := by decide },
  { original := ⟨21709, by norm_num⟩, p := 245897, hp := Block21504.hp245897, r := 228926, t := 224318, hrt := by decide, hc1 := Block21504.hc1245897, hpExp := Block21504.hpExp245897, ht := by decide },
  { original := ⟨21710, by norm_num⟩, p := 245899, hp := Block21504.hp245899, r := 54544, t := 63495, hrt := by decide, hc1 := Block21504.hc1245899, hpExp := Block21504.hpExp245899, ht := by decide },
  { original := ⟨21711, by norm_num⟩, p := 245899, hp := Block21504.hp245899, r := 65277, t := 133023, hrt := by decide, hc1 := Block21504.hc1245899, hpExp := Block21504.hpExp245899, ht := by decide },
  { original := ⟨21712, by norm_num⟩, p := 245899, hp := Block21504.hp245899, r := 70947, t := 49381, hrt := by decide, hc1 := Block21504.hc1245899, hpExp := Block21504.hpExp245899, ht := by decide },
  { original := ⟨21713, by norm_num⟩, p := 245911, hp := Block21504.hp245911, r := 22310, t := 175252, hrt := by decide, hc1 := Block21504.hc1245911, hpExp := Block21504.hpExp245911, ht := by decide },
  { original := ⟨21714, by norm_num⟩, p := 245963, hp := Block21504.hp245963, r := 22776, t := 1626, hrt := by decide, hc1 := Block21504.hc1245963, hpExp := Block21504.hpExp245963, ht := by decide },
  { original := ⟨21715, by norm_num⟩, p := 245977, hp := Block21504.hp245977, r := 141382, t := 182778, hrt := by decide, hc1 := Block21504.hc1245977, hpExp := Block21504.hpExp245977, ht := by decide },
  { original := ⟨21716, by norm_num⟩, p := 245981, hp := Block21504.hp245981, r := 209252, t := 239611, hrt := by decide, hc1 := Block21504.hc1245981, hpExp := Block21504.hpExp245981, ht := by decide },
  { original := ⟨21717, by norm_num⟩, p := 245983, hp := Block21504.hp245983, r := 93301, t := 15520, hrt := by decide, hc1 := Block21504.hc1245983, hpExp := Block21504.hpExp245983, ht := by decide },
  { original := ⟨21718, by norm_num⟩, p := 245983, hp := Block21504.hp245983, r := 154051, t := 37842, hrt := by decide, hc1 := Block21504.hc1245983, hpExp := Block21504.hpExp245983, ht := by decide },
  { original := ⟨21719, by norm_num⟩, p := 245983, hp := Block21504.hp245983, r := 229046, t := 192621, hrt := by decide, hc1 := Block21504.hc1245983, hpExp := Block21504.hpExp245983, ht := by decide },
  { original := ⟨21720, by norm_num⟩, p := 245989, hp := Block21504.hp245989, r := 193677, t := 124905, hrt := by decide, hc1 := Block21504.hc1245989, hpExp := Block21504.hpExp245989, ht := by decide },
  { original := ⟨21721, by norm_num⟩, p := 246011, hp := Block21504.hp246011, r := 29089, t := 214229, hrt := by decide, hc1 := Block21504.hc1246011, hpExp := Block21504.hpExp246011, ht := by decide },
  { original := ⟨21722, by norm_num⟩, p := 246011, hp := Block21504.hp246011, r := 68238, t := 222289, hrt := by decide, hc1 := Block21504.hc1246011, hpExp := Block21504.hpExp246011, ht := by decide },
  { original := ⟨21723, by norm_num⟩, p := 246011, hp := Block21504.hp246011, r := 205395, t := 55504, hrt := by decide, hc1 := Block21504.hc1246011, hpExp := Block21504.hpExp246011, ht := by decide },
  { original := ⟨21724, by norm_num⟩, p := 246017, hp := Block21504.hp246017, r := 158281, t := 121027, hrt := by decide, hc1 := Block21504.hc1246017, hpExp := Block21504.hpExp246017, ht := by decide },
  { original := ⟨21725, by norm_num⟩, p := 246073, hp := Block21504.hp246073, r := 8788, t := 215852, hrt := by decide, hc1 := Block21504.hc1246073, hpExp := Block21504.hpExp246073, ht := by decide },
  { original := ⟨21726, by norm_num⟩, p := 246073, hp := Block21504.hp246073, r := 108630, t := 105466, hrt := by decide, hc1 := Block21504.hc1246073, hpExp := Block21504.hpExp246073, ht := by decide },
  { original := ⟨21727, by norm_num⟩, p := 246073, hp := Block21504.hp246073, r := 241807, t := 170828, hrt := by decide, hc1 := Block21504.hc1246073, hpExp := Block21504.hpExp246073, ht := by decide },
  { original := ⟨21728, by norm_num⟩, p := 246119, hp := Block21504.hp246119, r := 5899, t := 56529, hrt := by decide, hc1 := Block21504.hc1246119, hpExp := Block21504.hpExp246119, ht := by decide },
  { original := ⟨21729, by norm_num⟩, p := 246119, hp := Block21504.hp246119, r := 76016, t := 215602, hrt := by decide, hc1 := Block21504.hc1246119, hpExp := Block21504.hpExp246119, ht := by decide },
  { original := ⟨21730, by norm_num⟩, p := 246119, hp := Block21504.hp246119, r := 188378, t := 220107, hrt := by decide, hc1 := Block21504.hc1246119, hpExp := Block21504.hpExp246119, ht := by decide },
  { original := ⟨21731, by norm_num⟩, p := 246121, hp := Block21504.hp246121, r := 24894, t := 231631, hrt := by decide, hc1 := Block21504.hc1246121, hpExp := Block21504.hpExp246121, ht := by decide },
  { original := ⟨21732, by norm_num⟩, p := 246131, hp := Block21504.hp246131, r := 17687, t := 21516, hrt := by decide, hc1 := Block21504.hc1246131, hpExp := Block21504.hpExp246131, ht := by decide },
  { original := ⟨21733, by norm_num⟩, p := 246133, hp := Block21504.hp246133, r := 206094, t := 4358, hrt := by decide, hc1 := Block21504.hc1246133, hpExp := Block21504.hpExp246133, ht := by decide },
  { original := ⟨21734, by norm_num⟩, p := 246151, hp := Block21504.hp246151, r := 231167, t := 183138, hrt := by decide, hc1 := Block21504.hc1246151, hpExp := Block21504.hpExp246151, ht := by decide },
  { original := ⟨21735, by norm_num⟩, p := 246167, hp := Block21504.hp246167, r := 54467, t := 11170, hrt := by decide, hc1 := Block21504.hc1246167, hpExp := Block21504.hpExp246167, ht := by decide },
  { original := ⟨21736, by norm_num⟩, p := 246173, hp := Block21504.hp246173, r := 84202, t := 58257, hrt := by decide, hc1 := Block21504.hc1246173, hpExp := Block21504.hpExp246173, ht := by decide },
  { original := ⟨21737, by norm_num⟩, p := 246193, hp := Block21504.hp246193, r := 65533, t := 132403, hrt := by decide, hc1 := Block21504.hc1246193, hpExp := Block21504.hpExp246193, ht := by decide },
  { original := ⟨21738, by norm_num⟩, p := 246209, hp := Block21504.hp246209, r := 178515, t := 153489, hrt := by decide, hc1 := Block21504.hc1246209, hpExp := Block21504.hpExp246209, ht := by decide },
  { original := ⟨21739, by norm_num⟩, p := 246217, hp := Block21504.hp246217, r := 145366, t := 149917, hrt := by decide, hc1 := Block21504.hc1246217, hpExp := Block21504.hpExp246217, ht := by decide },
  { original := ⟨21740, by norm_num⟩, p := 246241, hp := Block21504.hp246241, r := 123002, t := 92220, hrt := by decide, hc1 := Block21504.hc1246241, hpExp := Block21504.hpExp246241, ht := by decide },
  { original := ⟨21741, by norm_num⟩, p := 246247, hp := Block21504.hp246247, r := 17334, t := 242054, hrt := by decide, hc1 := Block21504.hc1246247, hpExp := Block21504.hpExp246247, ht := by decide },
  { original := ⟨21742, by norm_num⟩, p := 246251, hp := Block21504.hp246251, r := 130915, t := 217359, hrt := by decide, hc1 := Block21504.hc1246251, hpExp := Block21504.hpExp246251, ht := by decide },
  { original := ⟨21743, by norm_num⟩, p := 246277, hp := Block21504.hp246277, r := 52037, t := 109831, hrt := by decide, hc1 := Block21504.hc1246277, hpExp := Block21504.hpExp246277, ht := by decide },
  { original := ⟨21744, by norm_num⟩, p := 246277, hp := Block21504.hp246277, r := 97998, t := 98208, hrt := by decide, hc1 := Block21504.hc1246277, hpExp := Block21504.hpExp246277, ht := by decide },
  { original := ⟨21745, by norm_num⟩, p := 246277, hp := Block21504.hp246277, r := 205124, t := 38238, hrt := by decide, hc1 := Block21504.hc1246277, hpExp := Block21504.hpExp246277, ht := by decide },
  { original := ⟨21746, by norm_num⟩, p := 246317, hp := Block21504.hp246317, r := 97704, t := 227886, hrt := by decide, hc1 := Block21504.hc1246317, hpExp := Block21504.hpExp246317, ht := by decide },
  { original := ⟨21747, by norm_num⟩, p := 246317, hp := Block21504.hp246317, r := 159458, t := 63642, hrt := by decide, hc1 := Block21504.hc1246317, hpExp := Block21504.hpExp246317, ht := by decide },
  { original := ⟨21748, by norm_num⟩, p := 246317, hp := Block21504.hp246317, r := 193208, t := 201106, hrt := by decide, hc1 := Block21504.hc1246317, hpExp := Block21504.hpExp246317, ht := by decide },
  { original := ⟨21749, by norm_num⟩, p := 246329, hp := Block21504.hp246329, r := 245455, t := 41493, hrt := by decide, hc1 := Block21504.hc1246329, hpExp := Block21504.hpExp246329, ht := by decide },
  { original := ⟨21750, by norm_num⟩, p := 246343, hp := Block21504.hp246343, r := 35180, t := 89893, hrt := by decide, hc1 := Block21504.hc1246343, hpExp := Block21504.hpExp246343, ht := by decide },
  { original := ⟨21751, by norm_num⟩, p := 246349, hp := Block21504.hp246349, r := 36276, t := 178425, hrt := by decide, hc1 := Block21504.hc1246349, hpExp := Block21504.hpExp246349, ht := by decide },
  { original := ⟨21752, by norm_num⟩, p := 246349, hp := Block21504.hp246349, r := 45214, t := 121788, hrt := by decide, hc1 := Block21504.hc1246349, hpExp := Block21504.hpExp246349, ht := by decide },
  { original := ⟨21753, by norm_num⟩, p := 246349, hp := Block21504.hp246349, r := 110519, t := 192485, hrt := by decide, hc1 := Block21504.hc1246349, hpExp := Block21504.hpExp246349, ht := by decide },
  { original := ⟨21754, by norm_num⟩, p := 246391, hp := Block21504.hp246391, r := 56468, t := 84582, hrt := by decide, hc1 := Block21504.hc1246391, hpExp := Block21504.hpExp246391, ht := by decide },
  { original := ⟨21755, by norm_num⟩, p := 246403, hp := Block21504.hp246403, r := 27128, t := 147971, hrt := by decide, hc1 := Block21504.hc1246403, hpExp := Block21504.hpExp246403, ht := by decide },
  { original := ⟨21756, by norm_num⟩, p := 246473, hp := Block21504.hp246473, r := 74456, t := 223620, hrt := by decide, hc1 := Block21504.hc1246473, hpExp := Block21504.hpExp246473, ht := by decide },
  { original := ⟨21757, by norm_num⟩, p := 246497, hp := Block21504.hp246497, r := 37797, t := 11643, hrt := by decide, hc1 := Block21504.hc1246497, hpExp := Block21504.hpExp246497, ht := by decide },
  { original := ⟨21758, by norm_num⟩, p := 246497, hp := Block21504.hp246497, r := 187198, t := 223059, hrt := by decide, hc1 := Block21504.hc1246497, hpExp := Block21504.hpExp246497, ht := by decide },
  { original := ⟨21759, by norm_num⟩, p := 246497, hp := Block21504.hp246497, r := 210845, t := 11795, hrt := by decide, hc1 := Block21504.hc1246497, hpExp := Block21504.hpExp246497, ht := by decide },
  { original := ⟨21760, by norm_num⟩, p := 246509, hp := Block21504.hp246509, r := 192423, t := 65519, hrt := by decide, hc1 := Block21504.hc1246509, hpExp := Block21504.hpExp246509, ht := by decide },
  { original := ⟨21761, by norm_num⟩, p := 246511, hp := Block21504.hp246511, r := 208735, t := 109214, hrt := by decide, hc1 := Block21504.hc1246511, hpExp := Block21504.hpExp246511, ht := by decide },
  { original := ⟨21762, by norm_num⟩, p := 246511, hp := Block21504.hp246511, r := 231210, t := 33969, hrt := by decide, hc1 := Block21504.hc1246511, hpExp := Block21504.hpExp246511, ht := by decide },
  { original := ⟨21763, by norm_num⟩, p := 246511, hp := Block21504.hp246511, r := 240060, t := 103328, hrt := by decide, hc1 := Block21504.hc1246511, hpExp := Block21504.hpExp246511, ht := by decide },
  { original := ⟨21764, by norm_num⟩, p := 246523, hp := Block21504.hp246523, r := 132328, t := 131312, hrt := by decide, hc1 := Block21504.hc1246523, hpExp := Block21504.hpExp246523, ht := by decide },
  { original := ⟨21765, by norm_num⟩, p := 246539, hp := Block21504.hp246539, r := 216698, t := 77934, hrt := by decide, hc1 := Block21504.hc1246539, hpExp := Block21504.hpExp246539, ht := by decide },
  { original := ⟨21766, by norm_num⟩, p := 246557, hp := Block21504.hp246557, r := 11924, t := 202283, hrt := by decide, hc1 := Block21504.hc1246557, hpExp := Block21504.hpExp246557, ht := by decide },
  { original := ⟨21767, by norm_num⟩, p := 246557, hp := Block21504.hp246557, r := 119542, t := 199096, hrt := by decide, hc1 := Block21504.hc1246557, hpExp := Block21504.hpExp246557, ht := by decide },
  { original := ⟨21768, by norm_num⟩, p := 246557, hp := Block21504.hp246557, r := 205901, t := 91735, hrt := by decide, hc1 := Block21504.hc1246557, hpExp := Block21504.hpExp246557, ht := by decide },
  { original := ⟨21769, by norm_num⟩, p := 246569, hp := Block21504.hp246569, r := 234142, t := 131306, hrt := by decide, hc1 := Block21504.hc1246569, hpExp := Block21504.hpExp246569, ht := by decide },
  { original := ⟨21770, by norm_num⟩, p := 246577, hp := Block21504.hp246577, r := 10666, t := 161844, hrt := by decide, hc1 := Block21504.hc1246577, hpExp := Block21504.hpExp246577, ht := by decide },
  { original := ⟨21771, by norm_num⟩, p := 246577, hp := Block21504.hp246577, r := 90379, t := 242356, hrt := by decide, hc1 := Block21504.hc1246577, hpExp := Block21504.hpExp246577, ht := by decide },
  { original := ⟨21772, by norm_num⟩, p := 246577, hp := Block21504.hp246577, r := 158107, t := 88954, hrt := by decide, hc1 := Block21504.hc1246577, hpExp := Block21504.hpExp246577, ht := by decide },
  { original := ⟨21773, by norm_num⟩, p := 246611, hp := Block21504.hp246611, r := 218034, t := 98732, hrt := by decide, hc1 := Block21504.hc1246611, hpExp := Block21504.hpExp246611, ht := by decide },
  { original := ⟨21774, by norm_num⟩, p := 246661, hp := Block21504.hp246661, r := 196496, t := 171918, hrt := by decide, hc1 := Block21504.hc1246661, hpExp := Block21504.hpExp246661, ht := by decide },
  { original := ⟨21775, by norm_num⟩, p := 246689, hp := Block21504.hp246689, r := 145171, t := 34042, hrt := by decide, hc1 := Block21504.hc1246689, hpExp := Block21504.hpExp246689, ht := by decide },
  { original := ⟨21776, by norm_num⟩, p := 246689, hp := Block21504.hp246689, r := 184107, t := 129588, hrt := by decide, hc1 := Block21504.hc1246689, hpExp := Block21504.hpExp246689, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime21504 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert21504 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert21504_original : CertSeq 21504 cert21504 := by intro i; fin_cases i <;> rfl

theorem cert21504_rawRoot (i : Fin 256) : rawEval (cert21504 i).p (cert21504 i).r = 0 := by
  exact cert_rawRoot (cert21504 i)

@[simp] theorem prime21504_absNorm (i : Fin 256) :
    (prime21504 i).asIdeal.absNorm = (cert21504 i).p := by
  simp [prime21504]

@[simp] theorem prime21504_inertiaDeg (i : Fin 256) :
    (prime21504 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime21504]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert21504_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert21504_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime21504_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime21504_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
