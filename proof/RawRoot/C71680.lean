import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block71680
theorem hp907237 : Nat.Prime 907237 := by norm_num
theorem hc1907237 : (K28Cubic.c1 : ZMod 907237) ≠ 0 := by decide
theorem hpExp907237 : ¬ 907237 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 907237 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp907297 : Nat.Prime 907297 := by norm_num
theorem hc1907297 : (K28Cubic.c1 : ZMod 907297) ≠ 0 := by decide
theorem hpExp907297 : ¬ 907297 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 907297 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp907301 : Nat.Prime 907301 := by norm_num
theorem hc1907301 : (K28Cubic.c1 : ZMod 907301) ≠ 0 := by decide
theorem hpExp907301 : ¬ 907301 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 907301 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp907331 : Nat.Prime 907331 := by norm_num
theorem hc1907331 : (K28Cubic.c1 : ZMod 907331) ≠ 0 := by decide
theorem hpExp907331 : ¬ 907331 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 907331 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp907363 : Nat.Prime 907363 := by norm_num
theorem hc1907363 : (K28Cubic.c1 : ZMod 907363) ≠ 0 := by decide
theorem hpExp907363 : ¬ 907363 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 907363 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp907367 : Nat.Prime 907367 := by norm_num
theorem hc1907367 : (K28Cubic.c1 : ZMod 907367) ≠ 0 := by decide
theorem hpExp907367 : ¬ 907367 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 907367 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp907369 : Nat.Prime 907369 := by norm_num
theorem hc1907369 : (K28Cubic.c1 : ZMod 907369) ≠ 0 := by decide
theorem hpExp907369 : ¬ 907369 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 907369 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp907391 : Nat.Prime 907391 := by norm_num
theorem hc1907391 : (K28Cubic.c1 : ZMod 907391) ≠ 0 := by decide
theorem hpExp907391 : ¬ 907391 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 907391 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp907393 : Nat.Prime 907393 := by norm_num
theorem hc1907393 : (K28Cubic.c1 : ZMod 907393) ≠ 0 := by decide
theorem hpExp907393 : ¬ 907393 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 907393 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp907427 : Nat.Prime 907427 := by norm_num
theorem hc1907427 : (K28Cubic.c1 : ZMod 907427) ≠ 0 := by decide
theorem hpExp907427 : ¬ 907427 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 907427 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp907433 : Nat.Prime 907433 := by norm_num
theorem hc1907433 : (K28Cubic.c1 : ZMod 907433) ≠ 0 := by decide
theorem hpExp907433 : ¬ 907433 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 907433 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp907447 : Nat.Prime 907447 := by norm_num
theorem hc1907447 : (K28Cubic.c1 : ZMod 907447) ≠ 0 := by decide
theorem hpExp907447 : ¬ 907447 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 907447 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp907457 : Nat.Prime 907457 := by norm_num
theorem hc1907457 : (K28Cubic.c1 : ZMod 907457) ≠ 0 := by decide
theorem hpExp907457 : ¬ 907457 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 907457 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp907469 : Nat.Prime 907469 := by norm_num
theorem hc1907469 : (K28Cubic.c1 : ZMod 907469) ≠ 0 := by decide
theorem hpExp907469 : ¬ 907469 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 907469 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp907481 : Nat.Prime 907481 := by norm_num
theorem hc1907481 : (K28Cubic.c1 : ZMod 907481) ≠ 0 := by decide
theorem hpExp907481 : ¬ 907481 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 907481 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp907493 : Nat.Prime 907493 := by norm_num
theorem hc1907493 : (K28Cubic.c1 : ZMod 907493) ≠ 0 := by decide
theorem hpExp907493 : ¬ 907493 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 907493 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp907507 : Nat.Prime 907507 := by norm_num
theorem hc1907507 : (K28Cubic.c1 : ZMod 907507) ≠ 0 := by decide
theorem hpExp907507 : ¬ 907507 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 907507 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp907513 : Nat.Prime 907513 := by norm_num
theorem hc1907513 : (K28Cubic.c1 : ZMod 907513) ≠ 0 := by decide
theorem hpExp907513 : ¬ 907513 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 907513 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp907549 : Nat.Prime 907549 := by norm_num
theorem hc1907549 : (K28Cubic.c1 : ZMod 907549) ≠ 0 := by decide
theorem hpExp907549 : ¬ 907549 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 907549 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp907561 : Nat.Prime 907561 := by norm_num
theorem hc1907561 : (K28Cubic.c1 : ZMod 907561) ≠ 0 := by decide
theorem hpExp907561 : ¬ 907561 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 907561 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp907567 : Nat.Prime 907567 := by norm_num
theorem hc1907567 : (K28Cubic.c1 : ZMod 907567) ≠ 0 := by decide
theorem hpExp907567 : ¬ 907567 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 907567 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp907583 : Nat.Prime 907583 := by norm_num
theorem hc1907583 : (K28Cubic.c1 : ZMod 907583) ≠ 0 := by decide
theorem hpExp907583 : ¬ 907583 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 907583 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp907589 : Nat.Prime 907589 := by norm_num
theorem hc1907589 : (K28Cubic.c1 : ZMod 907589) ≠ 0 := by decide
theorem hpExp907589 : ¬ 907589 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 907589 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp907667 : Nat.Prime 907667 := by norm_num
theorem hc1907667 : (K28Cubic.c1 : ZMod 907667) ≠ 0 := by decide
theorem hpExp907667 : ¬ 907667 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 907667 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp907693 : Nat.Prime 907693 := by norm_num
theorem hc1907693 : (K28Cubic.c1 : ZMod 907693) ≠ 0 := by decide
theorem hpExp907693 : ¬ 907693 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 907693 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp907723 : Nat.Prime 907723 := by norm_num
theorem hc1907723 : (K28Cubic.c1 : ZMod 907723) ≠ 0 := by decide
theorem hpExp907723 : ¬ 907723 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 907723 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp907733 : Nat.Prime 907733 := by norm_num
theorem hc1907733 : (K28Cubic.c1 : ZMod 907733) ≠ 0 := by decide
theorem hpExp907733 : ¬ 907733 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 907733 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp907757 : Nat.Prime 907757 := by norm_num
theorem hc1907757 : (K28Cubic.c1 : ZMod 907757) ≠ 0 := by decide
theorem hpExp907757 : ¬ 907757 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 907757 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp907807 : Nat.Prime 907807 := by norm_num
theorem hc1907807 : (K28Cubic.c1 : ZMod 907807) ≠ 0 := by decide
theorem hpExp907807 : ¬ 907807 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 907807 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp907811 : Nat.Prime 907811 := by norm_num
theorem hc1907811 : (K28Cubic.c1 : ZMod 907811) ≠ 0 := by decide
theorem hpExp907811 : ¬ 907811 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 907811 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp907831 : Nat.Prime 907831 := by norm_num
theorem hc1907831 : (K28Cubic.c1 : ZMod 907831) ≠ 0 := by decide
theorem hpExp907831 : ¬ 907831 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 907831 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp907843 : Nat.Prime 907843 := by norm_num
theorem hc1907843 : (K28Cubic.c1 : ZMod 907843) ≠ 0 := by decide
theorem hpExp907843 : ¬ 907843 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 907843 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp907849 : Nat.Prime 907849 := by norm_num
theorem hc1907849 : (K28Cubic.c1 : ZMod 907849) ≠ 0 := by decide
theorem hpExp907849 : ¬ 907849 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 907849 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp907871 : Nat.Prime 907871 := by norm_num
theorem hc1907871 : (K28Cubic.c1 : ZMod 907871) ≠ 0 := by decide
theorem hpExp907871 : ¬ 907871 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 907871 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp907909 : Nat.Prime 907909 := by norm_num
theorem hc1907909 : (K28Cubic.c1 : ZMod 907909) ≠ 0 := by decide
theorem hpExp907909 : ¬ 907909 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 907909 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp907913 : Nat.Prime 907913 := by norm_num
theorem hc1907913 : (K28Cubic.c1 : ZMod 907913) ≠ 0 := by decide
theorem hpExp907913 : ¬ 907913 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 907913 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp907927 : Nat.Prime 907927 := by norm_num
theorem hc1907927 : (K28Cubic.c1 : ZMod 907927) ≠ 0 := by decide
theorem hpExp907927 : ¬ 907927 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 907927 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp907957 : Nat.Prime 907957 := by norm_num
theorem hc1907957 : (K28Cubic.c1 : ZMod 907957) ≠ 0 := by decide
theorem hpExp907957 : ¬ 907957 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 907957 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp907967 : Nat.Prime 907967 := by norm_num
theorem hc1907967 : (K28Cubic.c1 : ZMod 907967) ≠ 0 := by decide
theorem hpExp907967 : ¬ 907967 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 907967 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp907999 : Nat.Prime 907999 := by norm_num
theorem hc1907999 : (K28Cubic.c1 : ZMod 907999) ≠ 0 := by decide
theorem hpExp907999 : ¬ 907999 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 907999 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp908003 : Nat.Prime 908003 := by norm_num
theorem hc1908003 : (K28Cubic.c1 : ZMod 908003) ≠ 0 := by decide
theorem hpExp908003 : ¬ 908003 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 908003 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp908041 : Nat.Prime 908041 := by norm_num
theorem hc1908041 : (K28Cubic.c1 : ZMod 908041) ≠ 0 := by decide
theorem hpExp908041 : ¬ 908041 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 908041 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp908057 : Nat.Prime 908057 := by norm_num
theorem hc1908057 : (K28Cubic.c1 : ZMod 908057) ≠ 0 := by decide
theorem hpExp908057 : ¬ 908057 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 908057 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp908101 : Nat.Prime 908101 := by norm_num
theorem hc1908101 : (K28Cubic.c1 : ZMod 908101) ≠ 0 := by decide
theorem hpExp908101 : ¬ 908101 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 908101 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp908113 : Nat.Prime 908113 := by norm_num
theorem hc1908113 : (K28Cubic.c1 : ZMod 908113) ≠ 0 := by decide
theorem hpExp908113 : ¬ 908113 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 908113 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp908183 : Nat.Prime 908183 := by norm_num
theorem hc1908183 : (K28Cubic.c1 : ZMod 908183) ≠ 0 := by decide
theorem hpExp908183 : ¬ 908183 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 908183 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp908213 : Nat.Prime 908213 := by norm_num
theorem hc1908213 : (K28Cubic.c1 : ZMod 908213) ≠ 0 := by decide
theorem hpExp908213 : ¬ 908213 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 908213 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp908221 : Nat.Prime 908221 := by norm_num
theorem hc1908221 : (K28Cubic.c1 : ZMod 908221) ≠ 0 := by decide
theorem hpExp908221 : ¬ 908221 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 908221 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp908287 : Nat.Prime 908287 := by norm_num
theorem hc1908287 : (K28Cubic.c1 : ZMod 908287) ≠ 0 := by decide
theorem hpExp908287 : ¬ 908287 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 908287 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp908317 : Nat.Prime 908317 := by norm_num
theorem hc1908317 : (K28Cubic.c1 : ZMod 908317) ≠ 0 := by decide
theorem hpExp908317 : ¬ 908317 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 908317 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp908321 : Nat.Prime 908321 := by norm_num
theorem hc1908321 : (K28Cubic.c1 : ZMod 908321) ≠ 0 := by decide
theorem hpExp908321 : ¬ 908321 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 908321 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp908353 : Nat.Prime 908353 := by norm_num
theorem hc1908353 : (K28Cubic.c1 : ZMod 908353) ≠ 0 := by decide
theorem hpExp908353 : ¬ 908353 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 908353 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp908359 : Nat.Prime 908359 := by norm_num
theorem hc1908359 : (K28Cubic.c1 : ZMod 908359) ≠ 0 := by decide
theorem hpExp908359 : ¬ 908359 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 908359 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp908363 : Nat.Prime 908363 := by norm_num
theorem hc1908363 : (K28Cubic.c1 : ZMod 908363) ≠ 0 := by decide
theorem hpExp908363 : ¬ 908363 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 908363 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp908377 : Nat.Prime 908377 := by norm_num
theorem hc1908377 : (K28Cubic.c1 : ZMod 908377) ≠ 0 := by decide
theorem hpExp908377 : ¬ 908377 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 908377 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp908441 : Nat.Prime 908441 := by norm_num
theorem hc1908441 : (K28Cubic.c1 : ZMod 908441) ≠ 0 := by decide
theorem hpExp908441 : ¬ 908441 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 908441 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp908449 : Nat.Prime 908449 := by norm_num
theorem hc1908449 : (K28Cubic.c1 : ZMod 908449) ≠ 0 := by decide
theorem hpExp908449 : ¬ 908449 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 908449 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp908459 : Nat.Prime 908459 := by norm_num
theorem hc1908459 : (K28Cubic.c1 : ZMod 908459) ≠ 0 := by decide
theorem hpExp908459 : ¬ 908459 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 908459 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp908503 : Nat.Prime 908503 := by norm_num
theorem hc1908503 : (K28Cubic.c1 : ZMod 908503) ≠ 0 := by decide
theorem hpExp908503 : ¬ 908503 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 908503 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp908521 : Nat.Prime 908521 := by norm_num
theorem hc1908521 : (K28Cubic.c1 : ZMod 908521) ≠ 0 := by decide
theorem hpExp908521 : ¬ 908521 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 908521 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp908527 : Nat.Prime 908527 := by norm_num
theorem hc1908527 : (K28Cubic.c1 : ZMod 908527) ≠ 0 := by decide
theorem hpExp908527 : ¬ 908527 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 908527 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp908539 : Nat.Prime 908539 := by norm_num
theorem hc1908539 : (K28Cubic.c1 : ZMod 908539) ≠ 0 := by decide
theorem hpExp908539 : ¬ 908539 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 908539 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp908543 : Nat.Prime 908543 := by norm_num
theorem hc1908543 : (K28Cubic.c1 : ZMod 908543) ≠ 0 := by decide
theorem hpExp908543 : ¬ 908543 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 908543 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp908549 : Nat.Prime 908549 := by norm_num
theorem hc1908549 : (K28Cubic.c1 : ZMod 908549) ≠ 0 := by decide
theorem hpExp908549 : ¬ 908549 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 908549 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp908573 : Nat.Prime 908573 := by norm_num
theorem hc1908573 : (K28Cubic.c1 : ZMod 908573) ≠ 0 := by decide
theorem hpExp908573 : ¬ 908573 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 908573 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp908597 : Nat.Prime 908597 := by norm_num
theorem hc1908597 : (K28Cubic.c1 : ZMod 908597) ≠ 0 := by decide
theorem hpExp908597 : ¬ 908597 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 908597 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp908603 : Nat.Prime 908603 := by norm_num
theorem hc1908603 : (K28Cubic.c1 : ZMod 908603) ≠ 0 := by decide
theorem hpExp908603 : ¬ 908603 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 908603 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp908623 : Nat.Prime 908623 := by norm_num
theorem hc1908623 : (K28Cubic.c1 : ZMod 908623) ≠ 0 := by decide
theorem hpExp908623 : ¬ 908623 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 908623 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp908653 : Nat.Prime 908653 := by norm_num
theorem hc1908653 : (K28Cubic.c1 : ZMod 908653) ≠ 0 := by decide
theorem hpExp908653 : ¬ 908653 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 908653 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp908669 : Nat.Prime 908669 := by norm_num
theorem hc1908669 : (K28Cubic.c1 : ZMod 908669) ≠ 0 := by decide
theorem hpExp908669 : ¬ 908669 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 908669 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp908671 : Nat.Prime 908671 := by norm_num
theorem hc1908671 : (K28Cubic.c1 : ZMod 908671) ≠ 0 := by decide
theorem hpExp908671 : ¬ 908671 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 908671 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp908711 : Nat.Prime 908711 := by norm_num
theorem hc1908711 : (K28Cubic.c1 : ZMod 908711) ≠ 0 := by decide
theorem hpExp908711 : ¬ 908711 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 908711 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp908723 : Nat.Prime 908723 := by norm_num
theorem hc1908723 : (K28Cubic.c1 : ZMod 908723) ≠ 0 := by decide
theorem hpExp908723 : ¬ 908723 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 908723 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp908741 : Nat.Prime 908741 := by norm_num
theorem hc1908741 : (K28Cubic.c1 : ZMod 908741) ≠ 0 := by decide
theorem hpExp908741 : ¬ 908741 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 908741 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp908749 : Nat.Prime 908749 := by norm_num
theorem hc1908749 : (K28Cubic.c1 : ZMod 908749) ≠ 0 := by decide
theorem hpExp908749 : ¬ 908749 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 908749 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp908759 : Nat.Prime 908759 := by norm_num
theorem hc1908759 : (K28Cubic.c1 : ZMod 908759) ≠ 0 := by decide
theorem hpExp908759 : ¬ 908759 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 908759 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp908771 : Nat.Prime 908771 := by norm_num
theorem hc1908771 : (K28Cubic.c1 : ZMod 908771) ≠ 0 := by decide
theorem hpExp908771 : ¬ 908771 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 908771 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp908807 : Nat.Prime 908807 := by norm_num
theorem hc1908807 : (K28Cubic.c1 : ZMod 908807) ≠ 0 := by decide
theorem hpExp908807 : ¬ 908807 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 908807 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp908819 : Nat.Prime 908819 := by norm_num
theorem hc1908819 : (K28Cubic.c1 : ZMod 908819) ≠ 0 := by decide
theorem hpExp908819 : ¬ 908819 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 908819 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp908821 : Nat.Prime 908821 := by norm_num
theorem hc1908821 : (K28Cubic.c1 : ZMod 908821) ≠ 0 := by decide
theorem hpExp908821 : ¬ 908821 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 908821 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp908849 : Nat.Prime 908849 := by norm_num
theorem hc1908849 : (K28Cubic.c1 : ZMod 908849) ≠ 0 := by decide
theorem hpExp908849 : ¬ 908849 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 908849 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp908851 : Nat.Prime 908851 := by norm_num
theorem hc1908851 : (K28Cubic.c1 : ZMod 908851) ≠ 0 := by decide
theorem hpExp908851 : ¬ 908851 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 908851 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp908857 : Nat.Prime 908857 := by norm_num
theorem hc1908857 : (K28Cubic.c1 : ZMod 908857) ≠ 0 := by decide
theorem hpExp908857 : ¬ 908857 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 908857 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp908861 : Nat.Prime 908861 := by norm_num
theorem hc1908861 : (K28Cubic.c1 : ZMod 908861) ≠ 0 := by decide
theorem hpExp908861 : ¬ 908861 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 908861 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp908863 : Nat.Prime 908863 := by norm_num
theorem hc1908863 : (K28Cubic.c1 : ZMod 908863) ≠ 0 := by decide
theorem hpExp908863 : ¬ 908863 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 908863 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp908879 : Nat.Prime 908879 := by norm_num
theorem hc1908879 : (K28Cubic.c1 : ZMod 908879) ≠ 0 := by decide
theorem hpExp908879 : ¬ 908879 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 908879 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp908881 : Nat.Prime 908881 := by norm_num
theorem hc1908881 : (K28Cubic.c1 : ZMod 908881) ≠ 0 := by decide
theorem hpExp908881 : ¬ 908881 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 908881 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp908893 : Nat.Prime 908893 := by norm_num
theorem hc1908893 : (K28Cubic.c1 : ZMod 908893) ≠ 0 := by decide
theorem hpExp908893 : ¬ 908893 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 908893 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp908909 : Nat.Prime 908909 := by norm_num
theorem hc1908909 : (K28Cubic.c1 : ZMod 908909) ≠ 0 := by decide
theorem hpExp908909 : ¬ 908909 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 908909 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp908927 : Nat.Prime 908927 := by norm_num
theorem hc1908927 : (K28Cubic.c1 : ZMod 908927) ≠ 0 := by decide
theorem hpExp908927 : ¬ 908927 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 908927 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp908959 : Nat.Prime 908959 := by norm_num
theorem hc1908959 : (K28Cubic.c1 : ZMod 908959) ≠ 0 := by decide
theorem hpExp908959 : ¬ 908959 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 908959 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp909019 : Nat.Prime 909019 := by norm_num
theorem hc1909019 : (K28Cubic.c1 : ZMod 909019) ≠ 0 := by decide
theorem hpExp909019 : ¬ 909019 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 909019 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp909031 : Nat.Prime 909031 := by norm_num
theorem hc1909031 : (K28Cubic.c1 : ZMod 909031) ≠ 0 := by decide
theorem hpExp909031 : ¬ 909031 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 909031 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp909043 : Nat.Prime 909043 := by norm_num
theorem hc1909043 : (K28Cubic.c1 : ZMod 909043) ≠ 0 := by decide
theorem hpExp909043 : ¬ 909043 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 909043 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp909047 : Nat.Prime 909047 := by norm_num
theorem hc1909047 : (K28Cubic.c1 : ZMod 909047) ≠ 0 := by decide
theorem hpExp909047 : ¬ 909047 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 909047 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp909071 : Nat.Prime 909071 := by norm_num
theorem hc1909071 : (K28Cubic.c1 : ZMod 909071) ≠ 0 := by decide
theorem hpExp909071 : ¬ 909071 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 909071 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp909089 : Nat.Prime 909089 := by norm_num
theorem hc1909089 : (K28Cubic.c1 : ZMod 909089) ≠ 0 := by decide
theorem hpExp909089 : ¬ 909089 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 909089 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp909091 : Nat.Prime 909091 := by norm_num
theorem hc1909091 : (K28Cubic.c1 : ZMod 909091) ≠ 0 := by decide
theorem hpExp909091 : ¬ 909091 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 909091 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp909113 : Nat.Prime 909113 := by norm_num
theorem hc1909113 : (K28Cubic.c1 : ZMod 909113) ≠ 0 := by decide
theorem hpExp909113 : ¬ 909113 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 909113 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp909133 : Nat.Prime 909133 := by norm_num
theorem hc1909133 : (K28Cubic.c1 : ZMod 909133) ≠ 0 := by decide
theorem hpExp909133 : ¬ 909133 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 909133 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp909151 : Nat.Prime 909151 := by norm_num
theorem hc1909151 : (K28Cubic.c1 : ZMod 909151) ≠ 0 := by decide
theorem hpExp909151 : ¬ 909151 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 909151 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp909217 : Nat.Prime 909217 := by norm_num
theorem hc1909217 : (K28Cubic.c1 : ZMod 909217) ≠ 0 := by decide
theorem hpExp909217 : ¬ 909217 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 909217 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp909239 : Nat.Prime 909239 := by norm_num
theorem hc1909239 : (K28Cubic.c1 : ZMod 909239) ≠ 0 := by decide
theorem hpExp909239 : ¬ 909239 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 909239 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp909247 : Nat.Prime 909247 := by norm_num
theorem hc1909247 : (K28Cubic.c1 : ZMod 909247) ≠ 0 := by decide
theorem hpExp909247 : ¬ 909247 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 909247 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp909253 : Nat.Prime 909253 := by norm_num
theorem hc1909253 : (K28Cubic.c1 : ZMod 909253) ≠ 0 := by decide
theorem hpExp909253 : ¬ 909253 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 909253 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp909281 : Nat.Prime 909281 := by norm_num
theorem hc1909281 : (K28Cubic.c1 : ZMod 909281) ≠ 0 := by decide
theorem hpExp909281 : ¬ 909281 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 909281 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp909287 : Nat.Prime 909287 := by norm_num
theorem hc1909287 : (K28Cubic.c1 : ZMod 909287) ≠ 0 := by decide
theorem hpExp909287 : ¬ 909287 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 909287 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp909289 : Nat.Prime 909289 := by norm_num
theorem hc1909289 : (K28Cubic.c1 : ZMod 909289) ≠ 0 := by decide
theorem hpExp909289 : ¬ 909289 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 909289 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp909299 : Nat.Prime 909299 := by norm_num
theorem hc1909299 : (K28Cubic.c1 : ZMod 909299) ≠ 0 := by decide
theorem hpExp909299 : ¬ 909299 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 909299 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp909301 : Nat.Prime 909301 := by norm_num
theorem hc1909301 : (K28Cubic.c1 : ZMod 909301) ≠ 0 := by decide
theorem hpExp909301 : ¬ 909301 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 909301 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp909317 : Nat.Prime 909317 := by norm_num
theorem hc1909317 : (K28Cubic.c1 : ZMod 909317) ≠ 0 := by decide
theorem hpExp909317 : ¬ 909317 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 909317 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp909319 : Nat.Prime 909319 := by norm_num
theorem hc1909319 : (K28Cubic.c1 : ZMod 909319) ≠ 0 := by decide
theorem hpExp909319 : ¬ 909319 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 909319 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp909329 : Nat.Prime 909329 := by norm_num
theorem hc1909329 : (K28Cubic.c1 : ZMod 909329) ≠ 0 := by decide
theorem hpExp909329 : ¬ 909329 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 909329 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp909379 : Nat.Prime 909379 := by norm_num
theorem hc1909379 : (K28Cubic.c1 : ZMod 909379) ≠ 0 := by decide
theorem hpExp909379 : ¬ 909379 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 909379 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp909383 : Nat.Prime 909383 := by norm_num
theorem hc1909383 : (K28Cubic.c1 : ZMod 909383) ≠ 0 := by decide
theorem hpExp909383 : ¬ 909383 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 909383 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp909401 : Nat.Prime 909401 := by norm_num
theorem hc1909401 : (K28Cubic.c1 : ZMod 909401) ≠ 0 := by decide
theorem hpExp909401 : ¬ 909401 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 909401 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp909409 : Nat.Prime 909409 := by norm_num
theorem hc1909409 : (K28Cubic.c1 : ZMod 909409) ≠ 0 := by decide
theorem hpExp909409 : ¬ 909409 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 909409 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp909437 : Nat.Prime 909437 := by norm_num
theorem hc1909437 : (K28Cubic.c1 : ZMod 909437) ≠ 0 := by decide
theorem hpExp909437 : ¬ 909437 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 909437 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp909451 : Nat.Prime 909451 := by norm_num
theorem hc1909451 : (K28Cubic.c1 : ZMod 909451) ≠ 0 := by decide
theorem hpExp909451 : ¬ 909451 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 909451 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp909463 : Nat.Prime 909463 := by norm_num
theorem hc1909463 : (K28Cubic.c1 : ZMod 909463) ≠ 0 := by decide
theorem hpExp909463 : ¬ 909463 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 909463 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp909539 : Nat.Prime 909539 := by norm_num
theorem hc1909539 : (K28Cubic.c1 : ZMod 909539) ≠ 0 := by decide
theorem hpExp909539 : ¬ 909539 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 909539 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp909547 : Nat.Prime 909547 := by norm_num
theorem hc1909547 : (K28Cubic.c1 : ZMod 909547) ≠ 0 := by decide
theorem hpExp909547 : ¬ 909547 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 909547 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp909611 : Nat.Prime 909611 := by norm_num
theorem hc1909611 : (K28Cubic.c1 : ZMod 909611) ≠ 0 := by decide
theorem hpExp909611 : ¬ 909611 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 909611 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp909631 : Nat.Prime 909631 := by norm_num
theorem hc1909631 : (K28Cubic.c1 : ZMod 909631) ≠ 0 := by decide
theorem hpExp909631 : ¬ 909631 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 909631 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp909679 : Nat.Prime 909679 := by norm_num
theorem hc1909679 : (K28Cubic.c1 : ZMod 909679) ≠ 0 := by decide
theorem hpExp909679 : ¬ 909679 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 909679 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp909683 : Nat.Prime 909683 := by norm_num
theorem hc1909683 : (K28Cubic.c1 : ZMod 909683) ≠ 0 := by decide
theorem hpExp909683 : ¬ 909683 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 909683 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp909691 : Nat.Prime 909691 := by norm_num
theorem hc1909691 : (K28Cubic.c1 : ZMod 909691) ≠ 0 := by decide
theorem hpExp909691 : ¬ 909691 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 909691 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp909731 : Nat.Prime 909731 := by norm_num
theorem hc1909731 : (K28Cubic.c1 : ZMod 909731) ≠ 0 := by decide
theorem hpExp909731 : ¬ 909731 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 909731 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp909737 : Nat.Prime 909737 := by norm_num
theorem hc1909737 : (K28Cubic.c1 : ZMod 909737) ≠ 0 := by decide
theorem hpExp909737 : ¬ 909737 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 909737 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp909743 : Nat.Prime 909743 := by norm_num
theorem hc1909743 : (K28Cubic.c1 : ZMod 909743) ≠ 0 := by decide
theorem hpExp909743 : ¬ 909743 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 909743 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp909761 : Nat.Prime 909761 := by norm_num
theorem hc1909761 : (K28Cubic.c1 : ZMod 909761) ≠ 0 := by decide
theorem hpExp909761 : ¬ 909761 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 909761 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp909773 : Nat.Prime 909773 := by norm_num
theorem hc1909773 : (K28Cubic.c1 : ZMod 909773) ≠ 0 := by decide
theorem hpExp909773 : ¬ 909773 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 909773 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp909787 : Nat.Prime 909787 := by norm_num
theorem hc1909787 : (K28Cubic.c1 : ZMod 909787) ≠ 0 := by decide
theorem hpExp909787 : ¬ 909787 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 909787 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp909803 : Nat.Prime 909803 := by norm_num
theorem hc1909803 : (K28Cubic.c1 : ZMod 909803) ≠ 0 := by decide
theorem hpExp909803 : ¬ 909803 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 909803 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp909809 : Nat.Prime 909809 := by norm_num
theorem hc1909809 : (K28Cubic.c1 : ZMod 909809) ≠ 0 := by decide
theorem hpExp909809 : ¬ 909809 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 909809 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp909829 : Nat.Prime 909829 := by norm_num
theorem hc1909829 : (K28Cubic.c1 : ZMod 909829) ≠ 0 := by decide
theorem hpExp909829 : ¬ 909829 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 909829 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp909833 : Nat.Prime 909833 := by norm_num
theorem hc1909833 : (K28Cubic.c1 : ZMod 909833) ≠ 0 := by decide
theorem hpExp909833 : ¬ 909833 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 909833 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp909859 : Nat.Prime 909859 := by norm_num
theorem hc1909859 : (K28Cubic.c1 : ZMod 909859) ≠ 0 := by decide
theorem hpExp909859 : ¬ 909859 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 909859 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp909889 : Nat.Prime 909889 := by norm_num
theorem hc1909889 : (K28Cubic.c1 : ZMod 909889) ≠ 0 := by decide
theorem hpExp909889 : ¬ 909889 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 909889 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp909899 : Nat.Prime 909899 := by norm_num
theorem hc1909899 : (K28Cubic.c1 : ZMod 909899) ≠ 0 := by decide
theorem hpExp909899 : ¬ 909899 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 909899 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp909901 : Nat.Prime 909901 := by norm_num
theorem hc1909901 : (K28Cubic.c1 : ZMod 909901) ≠ 0 := by decide
theorem hpExp909901 : ¬ 909901 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 909901 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp909907 : Nat.Prime 909907 := by norm_num
theorem hc1909907 : (K28Cubic.c1 : ZMod 909907) ≠ 0 := by decide
theorem hpExp909907 : ¬ 909907 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 909907 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp909911 : Nat.Prime 909911 := by norm_num
theorem hc1909911 : (K28Cubic.c1 : ZMod 909911) ≠ 0 := by decide
theorem hpExp909911 : ¬ 909911 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 909911 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp909917 : Nat.Prime 909917 := by norm_num
theorem hc1909917 : (K28Cubic.c1 : ZMod 909917) ≠ 0 := by decide
theorem hpExp909917 : ¬ 909917 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 909917 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp909971 : Nat.Prime 909971 := by norm_num
theorem hc1909971 : (K28Cubic.c1 : ZMod 909971) ≠ 0 := by decide
theorem hpExp909971 : ¬ 909971 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 909971 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp909973 : Nat.Prime 909973 := by norm_num
theorem hc1909973 : (K28Cubic.c1 : ZMod 909973) ≠ 0 := by decide
theorem hpExp909973 : ¬ 909973 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 909973 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp909977 : Nat.Prime 909977 := by norm_num
theorem hc1909977 : (K28Cubic.c1 : ZMod 909977) ≠ 0 := by decide
theorem hpExp909977 : ¬ 909977 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 909977 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp910003 : Nat.Prime 910003 := by norm_num
theorem hc1910003 : (K28Cubic.c1 : ZMod 910003) ≠ 0 := by decide
theorem hpExp910003 : ¬ 910003 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 910003 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp910031 : Nat.Prime 910031 := by norm_num
theorem hc1910031 : (K28Cubic.c1 : ZMod 910031) ≠ 0 := by decide
theorem hpExp910031 : ¬ 910031 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 910031 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp910093 : Nat.Prime 910093 := by norm_num
theorem hc1910093 : (K28Cubic.c1 : ZMod 910093) ≠ 0 := by decide
theorem hpExp910093 : ¬ 910093 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 910093 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp910099 : Nat.Prime 910099 := by norm_num
theorem hc1910099 : (K28Cubic.c1 : ZMod 910099) ≠ 0 := by decide
theorem hpExp910099 : ¬ 910099 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 910099 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp910103 : Nat.Prime 910103 := by norm_num
theorem hc1910103 : (K28Cubic.c1 : ZMod 910103) ≠ 0 := by decide
theorem hpExp910103 : ¬ 910103 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 910103 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp910109 : Nat.Prime 910109 := by norm_num
theorem hc1910109 : (K28Cubic.c1 : ZMod 910109) ≠ 0 := by decide
theorem hpExp910109 : ¬ 910109 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 910109 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp910127 : Nat.Prime 910127 := by norm_num
theorem hc1910127 : (K28Cubic.c1 : ZMod 910127) ≠ 0 := by decide
theorem hpExp910127 : ¬ 910127 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 910127 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp910139 : Nat.Prime 910139 := by norm_num
theorem hc1910139 : (K28Cubic.c1 : ZMod 910139) ≠ 0 := by decide
theorem hpExp910139 : ¬ 910139 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 910139 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp910171 : Nat.Prime 910171 := by norm_num
theorem hc1910171 : (K28Cubic.c1 : ZMod 910171) ≠ 0 := by decide
theorem hpExp910171 : ¬ 910171 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 910171 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp910177 : Nat.Prime 910177 := by norm_num
theorem hc1910177 : (K28Cubic.c1 : ZMod 910177) ≠ 0 := by decide
theorem hpExp910177 : ¬ 910177 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 910177 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp910199 : Nat.Prime 910199 := by norm_num
theorem hc1910199 : (K28Cubic.c1 : ZMod 910199) ≠ 0 := by decide
theorem hpExp910199 : ¬ 910199 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 910199 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp910201 : Nat.Prime 910201 := by norm_num
theorem hc1910201 : (K28Cubic.c1 : ZMod 910201) ≠ 0 := by decide
theorem hpExp910201 : ¬ 910201 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 910201 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp910207 : Nat.Prime 910207 := by norm_num
theorem hc1910207 : (K28Cubic.c1 : ZMod 910207) ≠ 0 := by decide
theorem hpExp910207 : ¬ 910207 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 910207 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp910213 : Nat.Prime 910213 := by norm_num
theorem hc1910213 : (K28Cubic.c1 : ZMod 910213) ≠ 0 := by decide
theorem hpExp910213 : ¬ 910213 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 910213 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp910279 : Nat.Prime 910279 := by norm_num
theorem hc1910279 : (K28Cubic.c1 : ZMod 910279) ≠ 0 := by decide
theorem hpExp910279 : ¬ 910279 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 910279 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block71680

/-- Raw-root certificates 71680 through 71935; original columns are stored explicitly. -/
def cert71680 : Fin 256 → RootCert := ![
  { original := ⟨71697, by norm_num⟩, p := 907237, hp := Block71680.hp907237, r := 111385, t := 634855, hrt := by decide, hc1 := Block71680.hc1907237, hpExp := Block71680.hpExp907237, ht := by decide },
  { original := ⟨71698, by norm_num⟩, p := 907237, hp := Block71680.hp907237, r := 268941, t := 579052, hrt := by decide, hc1 := Block71680.hc1907237, hpExp := Block71680.hpExp907237, ht := by decide },
  { original := ⟨71699, by norm_num⟩, p := 907237, hp := Block71680.hp907237, r := 691362, t := 600567, hrt := by decide, hc1 := Block71680.hc1907237, hpExp := Block71680.hpExp907237, ht := by decide },
  { original := ⟨71700, by norm_num⟩, p := 907297, hp := Block71680.hp907297, r := 125553, t := 181270, hrt := by decide, hc1 := Block71680.hc1907297, hpExp := Block71680.hpExp907297, ht := by decide },
  { original := ⟨71701, by norm_num⟩, p := 907301, hp := Block71680.hp907301, r := 296630, t := 467004, hrt := by decide, hc1 := Block71680.hc1907301, hpExp := Block71680.hpExp907301, ht := by decide },
  { original := ⟨71702, by norm_num⟩, p := 907331, hp := Block71680.hp907331, r := 30870, t := 308510, hrt := by decide, hc1 := Block71680.hc1907331, hpExp := Block71680.hpExp907331, ht := by decide },
  { original := ⟨71703, by norm_num⟩, p := 907363, hp := Block71680.hp907363, r := 37766, t := 596731, hrt := by decide, hc1 := Block71680.hc1907363, hpExp := Block71680.hpExp907363, ht := by decide },
  { original := ⟨71704, by norm_num⟩, p := 907363, hp := Block71680.hp907363, r := 245952, t := 342308, hrt := by decide, hc1 := Block71680.hc1907363, hpExp := Block71680.hpExp907363, ht := by decide },
  { original := ⟨71705, by norm_num⟩, p := 907363, hp := Block71680.hp907363, r := 724718, t := 875687, hrt := by decide, hc1 := Block71680.hc1907363, hpExp := Block71680.hpExp907363, ht := by decide },
  { original := ⟨71706, by norm_num⟩, p := 907367, hp := Block71680.hp907367, r := 608619, t := 882011, hrt := by decide, hc1 := Block71680.hc1907367, hpExp := Block71680.hpExp907367, ht := by decide },
  { original := ⟨71707, by norm_num⟩, p := 907369, hp := Block71680.hp907369, r := 5591, t := 592497, hrt := by decide, hc1 := Block71680.hc1907369, hpExp := Block71680.hpExp907369, ht := by decide },
  { original := ⟨71708, by norm_num⟩, p := 907369, hp := Block71680.hp907369, r := 376543, t := 416165, hrt := by decide, hc1 := Block71680.hc1907369, hpExp := Block71680.hpExp907369, ht := by decide },
  { original := ⟨71709, by norm_num⟩, p := 907369, hp := Block71680.hp907369, r := 797037, t := 806076, hrt := by decide, hc1 := Block71680.hc1907369, hpExp := Block71680.hpExp907369, ht := by decide },
  { original := ⟨71710, by norm_num⟩, p := 907391, hp := Block71680.hp907391, r := 249641, t := 199739, hrt := by decide, hc1 := Block71680.hc1907391, hpExp := Block71680.hpExp907391, ht := by decide },
  { original := ⟨71711, by norm_num⟩, p := 907391, hp := Block71680.hp907391, r := 442653, t := 871245, hrt := by decide, hc1 := Block71680.hc1907391, hpExp := Block71680.hpExp907391, ht := by decide },
  { original := ⟨71712, by norm_num⟩, p := 907391, hp := Block71680.hp907391, r := 480468, t := 743798, hrt := by decide, hc1 := Block71680.hc1907391, hpExp := Block71680.hpExp907391, ht := by decide },
  { original := ⟨71713, by norm_num⟩, p := 907393, hp := Block71680.hp907393, r := 595905, t := 177502, hrt := by decide, hc1 := Block71680.hc1907393, hpExp := Block71680.hpExp907393, ht := by decide },
  { original := ⟨71714, by norm_num⟩, p := 907427, hp := Block71680.hp907427, r := 403521, t := 264324, hrt := by decide, hc1 := Block71680.hc1907427, hpExp := Block71680.hpExp907427, ht := by decide },
  { original := ⟨71715, by norm_num⟩, p := 907427, hp := Block71680.hp907427, r := 411883, t := 429646, hrt := by decide, hc1 := Block71680.hc1907427, hpExp := Block71680.hpExp907427, ht := by decide },
  { original := ⟨71716, by norm_num⟩, p := 907427, hp := Block71680.hp907427, r := 459086, t := 213457, hrt := by decide, hc1 := Block71680.hc1907427, hpExp := Block71680.hpExp907427, ht := by decide },
  { original := ⟨71717, by norm_num⟩, p := 907433, hp := Block71680.hp907433, r := 580428, t := 654467, hrt := by decide, hc1 := Block71680.hc1907433, hpExp := Block71680.hpExp907433, ht := by decide },
  { original := ⟨71718, by norm_num⟩, p := 907447, hp := Block71680.hp907447, r := 158915, t := 771015, hrt := by decide, hc1 := Block71680.hc1907447, hpExp := Block71680.hpExp907447, ht := by decide },
  { original := ⟨71719, by norm_num⟩, p := 907457, hp := Block71680.hp907457, r := 676606, t := 288709, hrt := by decide, hc1 := Block71680.hc1907457, hpExp := Block71680.hpExp907457, ht := by decide },
  { original := ⟨71720, by norm_num⟩, p := 907457, hp := Block71680.hp907457, r := 753291, t := 470398, hrt := by decide, hc1 := Block71680.hc1907457, hpExp := Block71680.hpExp907457, ht := by decide },
  { original := ⟨71721, by norm_num⟩, p := 907457, hp := Block71680.hp907457, r := 883765, t := 148350, hrt := by decide, hc1 := Block71680.hc1907457, hpExp := Block71680.hpExp907457, ht := by decide },
  { original := ⟨71722, by norm_num⟩, p := 907469, hp := Block71680.hp907469, r := 829672, t := 72933, hrt := by decide, hc1 := Block71680.hc1907469, hpExp := Block71680.hpExp907469, ht := by decide },
  { original := ⟨71723, by norm_num⟩, p := 907481, hp := Block71680.hp907481, r := 250023, t := 688340, hrt := by decide, hc1 := Block71680.hc1907481, hpExp := Block71680.hpExp907481, ht := by decide },
  { original := ⟨71724, by norm_num⟩, p := 907493, hp := Block71680.hp907493, r := 92818, t := 327973, hrt := by decide, hc1 := Block71680.hc1907493, hpExp := Block71680.hpExp907493, ht := by decide },
  { original := ⟨71725, by norm_num⟩, p := 907493, hp := Block71680.hp907493, r := 576856, t := 211512, hrt := by decide, hc1 := Block71680.hc1907493, hpExp := Block71680.hpExp907493, ht := by decide },
  { original := ⟨71726, by norm_num⟩, p := 907493, hp := Block71680.hp907493, r := 622396, t := 368008, hrt := by decide, hc1 := Block71680.hc1907493, hpExp := Block71680.hpExp907493, ht := by decide },
  { original := ⟨71727, by norm_num⟩, p := 907507, hp := Block71680.hp907507, r := 801856, t := 513589, hrt := by decide, hc1 := Block71680.hc1907507, hpExp := Block71680.hpExp907507, ht := by decide },
  { original := ⟨71728, by norm_num⟩, p := 907513, hp := Block71680.hp907513, r := 776677, t := 785873, hrt := by decide, hc1 := Block71680.hc1907513, hpExp := Block71680.hpExp907513, ht := by decide },
  { original := ⟨71729, by norm_num⟩, p := 907549, hp := Block71680.hp907549, r := 157896, t := 105341, hrt := by decide, hc1 := Block71680.hc1907549, hpExp := Block71680.hpExp907549, ht := by decide },
  { original := ⟨71730, by norm_num⟩, p := 907549, hp := Block71680.hp907549, r := 464863, t := 900102, hrt := by decide, hc1 := Block71680.hc1907549, hpExp := Block71680.hpExp907549, ht := by decide },
  { original := ⟨71731, by norm_num⟩, p := 907549, hp := Block71680.hp907549, r := 766378, t := 809655, hrt := by decide, hc1 := Block71680.hc1907549, hpExp := Block71680.hpExp907549, ht := by decide },
  { original := ⟨71732, by norm_num⟩, p := 907561, hp := Block71680.hp907561, r := 690365, t := 791066, hrt := by decide, hc1 := Block71680.hc1907561, hpExp := Block71680.hpExp907561, ht := by decide },
  { original := ⟨71733, by norm_num⟩, p := 907567, hp := Block71680.hp907567, r := 824784, t := 707543, hrt := by decide, hc1 := Block71680.hc1907567, hpExp := Block71680.hpExp907567, ht := by decide },
  { original := ⟨71734, by norm_num⟩, p := 907583, hp := Block71680.hp907583, r := 509791, t := 236168, hrt := by decide, hc1 := Block71680.hc1907583, hpExp := Block71680.hpExp907583, ht := by decide },
  { original := ⟨71735, by norm_num⟩, p := 907589, hp := Block71680.hp907589, r := 92853, t := 621377, hrt := by decide, hc1 := Block71680.hc1907589, hpExp := Block71680.hpExp907589, ht := by decide },
  { original := ⟨71736, by norm_num⟩, p := 907667, hp := Block71680.hp907667, r := 806511, t := 828321, hrt := by decide, hc1 := Block71680.hc1907667, hpExp := Block71680.hpExp907667, ht := by decide },
  { original := ⟨71737, by norm_num⟩, p := 907693, hp := Block71680.hp907693, r := 11115, t := 600349, hrt := by decide, hc1 := Block71680.hc1907693, hpExp := Block71680.hpExp907693, ht := by decide },
  { original := ⟨71738, by norm_num⟩, p := 907693, hp := Block71680.hp907693, r := 349022, t := 678803, hrt := by decide, hc1 := Block71680.hc1907693, hpExp := Block71680.hpExp907693, ht := by decide },
  { original := ⟨71739, by norm_num⟩, p := 907693, hp := Block71680.hp907693, r := 475188, t := 536234, hrt := by decide, hc1 := Block71680.hc1907693, hpExp := Block71680.hpExp907693, ht := by decide },
  { original := ⟨71740, by norm_num⟩, p := 907723, hp := Block71680.hp907723, r := 542138, t := 742841, hrt := by decide, hc1 := Block71680.hc1907723, hpExp := Block71680.hpExp907723, ht := by decide },
  { original := ⟨71741, by norm_num⟩, p := 907723, hp := Block71680.hp907723, r := 605635, t := 369822, hrt := by decide, hc1 := Block71680.hc1907723, hpExp := Block71680.hpExp907723, ht := by decide },
  { original := ⟨71742, by norm_num⟩, p := 907723, hp := Block71680.hp907723, r := 888445, t := 702783, hrt := by decide, hc1 := Block71680.hc1907723, hpExp := Block71680.hpExp907723, ht := by decide },
  { original := ⟨71743, by norm_num⟩, p := 907733, hp := Block71680.hp907733, r := 340065, t := 396167, hrt := by decide, hc1 := Block71680.hc1907733, hpExp := Block71680.hpExp907733, ht := by decide },
  { original := ⟨71744, by norm_num⟩, p := 907757, hp := Block71680.hp907757, r := 443156, t := 601310, hrt := by decide, hc1 := Block71680.hc1907757, hpExp := Block71680.hpExp907757, ht := by decide },
  { original := ⟨71745, by norm_num⟩, p := 907807, hp := Block71680.hp907807, r := 167329, t := 529861, hrt := by decide, hc1 := Block71680.hc1907807, hpExp := Block71680.hpExp907807, ht := by decide },
  { original := ⟨71746, by norm_num⟩, p := 907807, hp := Block71680.hp907807, r := 300969, t := 574657, hrt := by decide, hc1 := Block71680.hc1907807, hpExp := Block71680.hpExp907807, ht := by decide },
  { original := ⟨71747, by norm_num⟩, p := 907807, hp := Block71680.hp907807, r := 480063, t := 711096, hrt := by decide, hc1 := Block71680.hc1907807, hpExp := Block71680.hpExp907807, ht := by decide },
  { original := ⟨71748, by norm_num⟩, p := 907811, hp := Block71680.hp907811, r := 138596, t := 410399, hrt := by decide, hc1 := Block71680.hc1907811, hpExp := Block71680.hpExp907811, ht := by decide },
  { original := ⟨71749, by norm_num⟩, p := 907831, hp := Block71680.hp907831, r := 669970, t := 321872, hrt := by decide, hc1 := Block71680.hc1907831, hpExp := Block71680.hpExp907831, ht := by decide },
  { original := ⟨71750, by norm_num⟩, p := 907843, hp := Block71680.hp907843, r := 115033, t := 735072, hrt := by decide, hc1 := Block71680.hc1907843, hpExp := Block71680.hpExp907843, ht := by decide },
  { original := ⟨71751, by norm_num⟩, p := 907843, hp := Block71680.hp907843, r := 515206, t := 67150, hrt := by decide, hc1 := Block71680.hc1907843, hpExp := Block71680.hpExp907843, ht := by decide },
  { original := ⟨71752, by norm_num⟩, p := 907843, hp := Block71680.hp907843, r := 620092, t := 105621, hrt := by decide, hc1 := Block71680.hc1907843, hpExp := Block71680.hpExp907843, ht := by decide },
  { original := ⟨71753, by norm_num⟩, p := 907849, hp := Block71680.hp907849, r := 898038, t := 811117, hrt := by decide, hc1 := Block71680.hc1907849, hpExp := Block71680.hpExp907849, ht := by decide },
  { original := ⟨71754, by norm_num⟩, p := 907871, hp := Block71680.hp907871, r := 67113, t := 240614, hrt := by decide, hc1 := Block71680.hc1907871, hpExp := Block71680.hpExp907871, ht := by decide },
  { original := ⟨71755, by norm_num⟩, p := 907909, hp := Block71680.hp907909, r := 566080, t := 255307, hrt := by decide, hc1 := Block71680.hc1907909, hpExp := Block71680.hpExp907909, ht := by decide },
  { original := ⟨71756, by norm_num⟩, p := 907913, hp := Block71680.hp907913, r := 416531, t := 473479, hrt := by decide, hc1 := Block71680.hc1907913, hpExp := Block71680.hpExp907913, ht := by decide },
  { original := ⟨71757, by norm_num⟩, p := 907927, hp := Block71680.hp907927, r := 196759, t := 25013, hrt := by decide, hc1 := Block71680.hc1907927, hpExp := Block71680.hpExp907927, ht := by decide },
  { original := ⟨71758, by norm_num⟩, p := 907957, hp := Block71680.hp907957, r := 79383, t := 521144, hrt := by decide, hc1 := Block71680.hc1907957, hpExp := Block71680.hpExp907957, ht := by decide },
  { original := ⟨71759, by norm_num⟩, p := 907967, hp := Block71680.hp907967, r := 451904, t := 97191, hrt := by decide, hc1 := Block71680.hc1907967, hpExp := Block71680.hpExp907967, ht := by decide },
  { original := ⟨71760, by norm_num⟩, p := 907999, hp := Block71680.hp907999, r := 745333, t := 905278, hrt := by decide, hc1 := Block71680.hc1907999, hpExp := Block71680.hpExp907999, ht := by decide },
  { original := ⟨71761, by norm_num⟩, p := 908003, hp := Block71680.hp908003, r := 26949, t := 455105, hrt := by decide, hc1 := Block71680.hc1908003, hpExp := Block71680.hpExp908003, ht := by decide },
  { original := ⟨71762, by norm_num⟩, p := 908003, hp := Block71680.hp908003, r := 429619, t := 223391, hrt := by decide, hc1 := Block71680.hc1908003, hpExp := Block71680.hpExp908003, ht := by decide },
  { original := ⟨71763, by norm_num⟩, p := 908003, hp := Block71680.hp908003, r := 525703, t := 229507, hrt := by decide, hc1 := Block71680.hc1908003, hpExp := Block71680.hpExp908003, ht := by decide },
  { original := ⟨71764, by norm_num⟩, p := 908041, hp := Block71680.hp908041, r := 230080, t := 375980, hrt := by decide, hc1 := Block71680.hc1908041, hpExp := Block71680.hpExp908041, ht := by decide },
  { original := ⟨71765, by norm_num⟩, p := 908041, hp := Block71680.hp908041, r := 353981, t := 558925, hrt := by decide, hc1 := Block71680.hc1908041, hpExp := Block71680.hpExp908041, ht := by decide },
  { original := ⟨71766, by norm_num⟩, p := 908041, hp := Block71680.hp908041, r := 563508, t := 881177, hrt := by decide, hc1 := Block71680.hc1908041, hpExp := Block71680.hpExp908041, ht := by decide },
  { original := ⟨71767, by norm_num⟩, p := 908057, hp := Block71680.hp908057, r := 724115, t := 61077, hrt := by decide, hc1 := Block71680.hc1908057, hpExp := Block71680.hpExp908057, ht := by decide },
  { original := ⟨71768, by norm_num⟩, p := 908101, hp := Block71680.hp908101, r := 340901, t := 19477, hrt := by decide, hc1 := Block71680.hc1908101, hpExp := Block71680.hpExp908101, ht := by decide },
  { original := ⟨71769, by norm_num⟩, p := 908113, hp := Block71680.hp908113, r := 352694, t := 858442, hrt := by decide, hc1 := Block71680.hc1908113, hpExp := Block71680.hpExp908113, ht := by decide },
  { original := ⟨71770, by norm_num⟩, p := 908183, hp := Block71680.hp908183, r := 266580, t := 405477, hrt := by decide, hc1 := Block71680.hc1908183, hpExp := Block71680.hpExp908183, ht := by decide },
  { original := ⟨71771, by norm_num⟩, p := 908213, hp := Block71680.hp908213, r := 436391, t := 747026, hrt := by decide, hc1 := Block71680.hc1908213, hpExp := Block71680.hpExp908213, ht := by decide },
  { original := ⟨71772, by norm_num⟩, p := 908221, hp := Block71680.hp908221, r := 307086, t := 165528, hrt := by decide, hc1 := Block71680.hc1908221, hpExp := Block71680.hpExp908221, ht := by decide },
  { original := ⟨71773, by norm_num⟩, p := 908221, hp := Block71680.hp908221, r := 380914, t := 273361, hrt := by decide, hc1 := Block71680.hc1908221, hpExp := Block71680.hpExp908221, ht := by decide },
  { original := ⟨71774, by norm_num⟩, p := 908221, hp := Block71680.hp908221, r := 821226, t := 469332, hrt := by decide, hc1 := Block71680.hc1908221, hpExp := Block71680.hpExp908221, ht := by decide },
  { original := ⟨71775, by norm_num⟩, p := 908287, hp := Block71680.hp908287, r := 901896, t := 173716, hrt := by decide, hc1 := Block71680.hc1908287, hpExp := Block71680.hpExp908287, ht := by decide },
  { original := ⟨71776, by norm_num⟩, p := 908317, hp := Block71680.hp908317, r := 295674, t := 209134, hrt := by decide, hc1 := Block71680.hc1908317, hpExp := Block71680.hpExp908317, ht := by decide },
  { original := ⟨71777, by norm_num⟩, p := 908321, hp := Block71680.hp908321, r := 851441, t := 807499, hrt := by decide, hc1 := Block71680.hc1908321, hpExp := Block71680.hpExp908321, ht := by decide },
  { original := ⟨71778, by norm_num⟩, p := 908353, hp := Block71680.hp908353, r := 149694, t := 364629, hrt := by decide, hc1 := Block71680.hc1908353, hpExp := Block71680.hpExp908353, ht := by decide },
  { original := ⟨71779, by norm_num⟩, p := 908359, hp := Block71680.hp908359, r := 630717, t := 80215, hrt := by decide, hc1 := Block71680.hc1908359, hpExp := Block71680.hpExp908359, ht := by decide },
  { original := ⟨71780, by norm_num⟩, p := 908363, hp := Block71680.hp908363, r := 721820, t := 834826, hrt := by decide, hc1 := Block71680.hc1908363, hpExp := Block71680.hpExp908363, ht := by decide },
  { original := ⟨71781, by norm_num⟩, p := 908377, hp := Block71680.hp908377, r := 491623, t := 484521, hrt := by decide, hc1 := Block71680.hc1908377, hpExp := Block71680.hpExp908377, ht := by decide },
  { original := ⟨71782, by norm_num⟩, p := 908377, hp := Block71680.hp908377, r := 575673, t := 733125, hrt := by decide, hc1 := Block71680.hc1908377, hpExp := Block71680.hpExp908377, ht := by decide },
  { original := ⟨71783, by norm_num⟩, p := 908377, hp := Block71680.hp908377, r := 783543, t := 599108, hrt := by decide, hc1 := Block71680.hc1908377, hpExp := Block71680.hpExp908377, ht := by decide },
  { original := ⟨71784, by norm_num⟩, p := 908441, hp := Block71680.hp908441, r := 441477, t := 526297, hrt := by decide, hc1 := Block71680.hc1908441, hpExp := Block71680.hpExp908441, ht := by decide },
  { original := ⟨71785, by norm_num⟩, p := 908449, hp := Block71680.hp908449, r := 170716, t := 279167, hrt := by decide, hc1 := Block71680.hc1908449, hpExp := Block71680.hpExp908449, ht := by decide },
  { original := ⟨71786, by norm_num⟩, p := 908449, hp := Block71680.hp908449, r := 400515, t := 285251, hrt := by decide, hc1 := Block71680.hc1908449, hpExp := Block71680.hpExp908449, ht := by decide },
  { original := ⟨71787, by norm_num⟩, p := 908449, hp := Block71680.hp908449, r := 899362, t := 344031, hrt := by decide, hc1 := Block71680.hc1908449, hpExp := Block71680.hpExp908449, ht := by decide },
  { original := ⟨71788, by norm_num⟩, p := 908459, hp := Block71680.hp908459, r := 374650, t := 532346, hrt := by decide, hc1 := Block71680.hc1908459, hpExp := Block71680.hpExp908459, ht := by decide },
  { original := ⟨71789, by norm_num⟩, p := 908459, hp := Block71680.hp908459, r := 852497, t := 66713, hrt := by decide, hc1 := Block71680.hc1908459, hpExp := Block71680.hpExp908459, ht := by decide },
  { original := ⟨71790, by norm_num⟩, p := 908459, hp := Block71680.hp908459, r := 881279, t := 309400, hrt := by decide, hc1 := Block71680.hc1908459, hpExp := Block71680.hpExp908459, ht := by decide },
  { original := ⟨71791, by norm_num⟩, p := 908503, hp := Block71680.hp908503, r := 788874, t := 638399, hrt := by decide, hc1 := Block71680.hc1908503, hpExp := Block71680.hpExp908503, ht := by decide },
  { original := ⟨71792, by norm_num⟩, p := 908521, hp := Block71680.hp908521, r := 453765, t := 831873, hrt := by decide, hc1 := Block71680.hc1908521, hpExp := Block71680.hpExp908521, ht := by decide },
  { original := ⟨71793, by norm_num⟩, p := 908527, hp := Block71680.hp908527, r := 350852, t := 902342, hrt := by decide, hc1 := Block71680.hc1908527, hpExp := Block71680.hpExp908527, ht := by decide },
  { original := ⟨71794, by norm_num⟩, p := 908527, hp := Block71680.hp908527, r := 858408, t := 893974, hrt := by decide, hc1 := Block71680.hc1908527, hpExp := Block71680.hpExp908527, ht := by decide },
  { original := ⟨71795, by norm_num⟩, p := 908527, hp := Block71680.hp908527, r := 882771, t := 20738, hrt := by decide, hc1 := Block71680.hc1908527, hpExp := Block71680.hpExp908527, ht := by decide },
  { original := ⟨71796, by norm_num⟩, p := 908539, hp := Block71680.hp908539, r := 368616, t := 872232, hrt := by decide, hc1 := Block71680.hc1908539, hpExp := Block71680.hpExp908539, ht := by decide },
  { original := ⟨71797, by norm_num⟩, p := 908543, hp := Block71680.hp908543, r := 244328, t := 564664, hrt := by decide, hc1 := Block71680.hc1908543, hpExp := Block71680.hpExp908543, ht := by decide },
  { original := ⟨71798, by norm_num⟩, p := 908549, hp := Block71680.hp908549, r := 118965, t := 704566, hrt := by decide, hc1 := Block71680.hc1908549, hpExp := Block71680.hpExp908549, ht := by decide },
  { original := ⟨71799, by norm_num⟩, p := 908573, hp := Block71680.hp908573, r := 702813, t := 755877, hrt := by decide, hc1 := Block71680.hc1908573, hpExp := Block71680.hpExp908573, ht := by decide },
  { original := ⟨71800, by norm_num⟩, p := 908597, hp := Block71680.hp908597, r := 753599, t := 613672, hrt := by decide, hc1 := Block71680.hc1908597, hpExp := Block71680.hpExp908597, ht := by decide },
  { original := ⟨71801, by norm_num⟩, p := 908603, hp := Block71680.hp908603, r := 581737, t := 474368, hrt := by decide, hc1 := Block71680.hc1908603, hpExp := Block71680.hpExp908603, ht := by decide },
  { original := ⟨71802, by norm_num⟩, p := 908603, hp := Block71680.hp908603, r := 655904, t := 436537, hrt := by decide, hc1 := Block71680.hc1908603, hpExp := Block71680.hpExp908603, ht := by decide },
  { original := ⟨71803, by norm_num⟩, p := 908603, hp := Block71680.hp908603, r := 764783, t := 906301, hrt := by decide, hc1 := Block71680.hc1908603, hpExp := Block71680.hpExp908603, ht := by decide },
  { original := ⟨71804, by norm_num⟩, p := 908623, hp := Block71680.hp908623, r := 399393, t := 402976, hrt := by decide, hc1 := Block71680.hc1908623, hpExp := Block71680.hpExp908623, ht := by decide },
  { original := ⟨71805, by norm_num⟩, p := 908653, hp := Block71680.hp908653, r := 756585, t := 393391, hrt := by decide, hc1 := Block71680.hc1908653, hpExp := Block71680.hpExp908653, ht := by decide },
  { original := ⟨71806, by norm_num⟩, p := 908669, hp := Block71680.hp908669, r := 211157, t := 209659, hrt := by decide, hc1 := Block71680.hc1908669, hpExp := Block71680.hpExp908669, ht := by decide },
  { original := ⟨71807, by norm_num⟩, p := 908671, hp := Block71680.hp908671, r := 312116, t := 524760, hrt := by decide, hc1 := Block71680.hc1908671, hpExp := Block71680.hpExp908671, ht := by decide },
  { original := ⟨71808, by norm_num⟩, p := 908671, hp := Block71680.hp908671, r := 523901, t := 389613, hrt := by decide, hc1 := Block71680.hc1908671, hpExp := Block71680.hpExp908671, ht := by decide },
  { original := ⟨71809, by norm_num⟩, p := 908671, hp := Block71680.hp908671, r := 782231, t := 902969, hrt := by decide, hc1 := Block71680.hc1908671, hpExp := Block71680.hpExp908671, ht := by decide },
  { original := ⟨71810, by norm_num⟩, p := 908711, hp := Block71680.hp908711, r := 419405, t := 371724, hrt := by decide, hc1 := Block71680.hc1908711, hpExp := Block71680.hpExp908711, ht := by decide },
  { original := ⟨71811, by norm_num⟩, p := 908723, hp := Block71680.hp908723, r := 139110, t := 177745, hrt := by decide, hc1 := Block71680.hc1908723, hpExp := Block71680.hpExp908723, ht := by decide },
  { original := ⟨71812, by norm_num⟩, p := 908723, hp := Block71680.hp908723, r := 636406, t := 478985, hrt := by decide, hc1 := Block71680.hc1908723, hpExp := Block71680.hpExp908723, ht := by decide },
  { original := ⟨71813, by norm_num⟩, p := 908723, hp := Block71680.hp908723, r := 890173, t := 251993, hrt := by decide, hc1 := Block71680.hc1908723, hpExp := Block71680.hpExp908723, ht := by decide },
  { original := ⟨71814, by norm_num⟩, p := 908741, hp := Block71680.hp908741, r := 572308, t := 394396, hrt := by decide, hc1 := Block71680.hc1908741, hpExp := Block71680.hpExp908741, ht := by decide },
  { original := ⟨71815, by norm_num⟩, p := 908749, hp := Block71680.hp908749, r := 637181, t := 655044, hrt := by decide, hc1 := Block71680.hc1908749, hpExp := Block71680.hpExp908749, ht := by decide },
  { original := ⟨71816, by norm_num⟩, p := 908759, hp := Block71680.hp908759, r := 303185, t := 519901, hrt := by decide, hc1 := Block71680.hc1908759, hpExp := Block71680.hpExp908759, ht := by decide },
  { original := ⟨71817, by norm_num⟩, p := 908771, hp := Block71680.hp908771, r := 114052, t := 699807, hrt := by decide, hc1 := Block71680.hc1908771, hpExp := Block71680.hpExp908771, ht := by decide },
  { original := ⟨71818, by norm_num⟩, p := 908807, hp := Block71680.hp908807, r := 215314, t := 93538, hrt := by decide, hc1 := Block71680.hc1908807, hpExp := Block71680.hpExp908807, ht := by decide },
  { original := ⟨71819, by norm_num⟩, p := 908819, hp := Block71680.hp908819, r := 180964, t := 517292, hrt := by decide, hc1 := Block71680.hc1908819, hpExp := Block71680.hpExp908819, ht := by decide },
  { original := ⟨71820, by norm_num⟩, p := 908821, hp := Block71680.hp908821, r := 392430, t := 220691, hrt := by decide, hc1 := Block71680.hc1908821, hpExp := Block71680.hpExp908821, ht := by decide },
  { original := ⟨71821, by norm_num⟩, p := 908849, hp := Block71680.hp908849, r := 107270, t := 830299, hrt := by decide, hc1 := Block71680.hc1908849, hpExp := Block71680.hpExp908849, ht := by decide },
  { original := ⟨71822, by norm_num⟩, p := 908851, hp := Block71680.hp908851, r := 402777, t := 572039, hrt := by decide, hc1 := Block71680.hc1908851, hpExp := Block71680.hpExp908851, ht := by decide },
  { original := ⟨71823, by norm_num⟩, p := 908857, hp := Block71680.hp908857, r := 462508, t := 409584, hrt := by decide, hc1 := Block71680.hc1908857, hpExp := Block71680.hpExp908857, ht := by decide },
  { original := ⟨71824, by norm_num⟩, p := 908861, hp := Block71680.hp908861, r := 493668, t := 91471, hrt := by decide, hc1 := Block71680.hc1908861, hpExp := Block71680.hpExp908861, ht := by decide },
  { original := ⟨71825, by norm_num⟩, p := 908863, hp := Block71680.hp908863, r := 709434, t := 851499, hrt := by decide, hc1 := Block71680.hc1908863, hpExp := Block71680.hpExp908863, ht := by decide },
  { original := ⟨71826, by norm_num⟩, p := 908879, hp := Block71680.hp908879, r := 280317, t := 670118, hrt := by decide, hc1 := Block71680.hc1908879, hpExp := Block71680.hpExp908879, ht := by decide },
  { original := ⟨71827, by norm_num⟩, p := 908879, hp := Block71680.hp908879, r := 403910, t := 787120, hrt := by decide, hc1 := Block71680.hc1908879, hpExp := Block71680.hpExp908879, ht := by decide },
  { original := ⟨71828, by norm_num⟩, p := 908879, hp := Block71680.hp908879, r := 666014, t := 360520, hrt := by decide, hc1 := Block71680.hc1908879, hpExp := Block71680.hpExp908879, ht := by decide },
  { original := ⟨71829, by norm_num⟩, p := 908881, hp := Block71680.hp908881, r := 603613, t := 424085, hrt := by decide, hc1 := Block71680.hc1908881, hpExp := Block71680.hpExp908881, ht := by decide },
  { original := ⟨71830, by norm_num⟩, p := 908893, hp := Block71680.hp908893, r := 866272, t := 509286, hrt := by decide, hc1 := Block71680.hc1908893, hpExp := Block71680.hpExp908893, ht := by decide },
  { original := ⟨71831, by norm_num⟩, p := 908909, hp := Block71680.hp908909, r := 277671, t := 25991, hrt := by decide, hc1 := Block71680.hc1908909, hpExp := Block71680.hpExp908909, ht := by decide },
  { original := ⟨71832, by norm_num⟩, p := 908927, hp := Block71680.hp908927, r := 122267, t := 210742, hrt := by decide, hc1 := Block71680.hc1908927, hpExp := Block71680.hpExp908927, ht := by decide },
  { original := ⟨71833, by norm_num⟩, p := 908927, hp := Block71680.hp908927, r := 380223, t := 449346, hrt := by decide, hc1 := Block71680.hc1908927, hpExp := Block71680.hpExp908927, ht := by decide },
  { original := ⟨71834, by norm_num⟩, p := 908927, hp := Block71680.hp908927, r := 769842, t := 248839, hrt := by decide, hc1 := Block71680.hc1908927, hpExp := Block71680.hpExp908927, ht := by decide },
  { original := ⟨71835, by norm_num⟩, p := 908959, hp := Block71680.hp908959, r := 348327, t := 882101, hrt := by decide, hc1 := Block71680.hc1908959, hpExp := Block71680.hpExp908959, ht := by decide },
  { original := ⟨71836, by norm_num⟩, p := 908959, hp := Block71680.hp908959, r := 355650, t := 367996, hrt := by decide, hc1 := Block71680.hc1908959, hpExp := Block71680.hpExp908959, ht := by decide },
  { original := ⟨71837, by norm_num⟩, p := 908959, hp := Block71680.hp908959, r := 712883, t := 567821, hrt := by decide, hc1 := Block71680.hc1908959, hpExp := Block71680.hpExp908959, ht := by decide },
  { original := ⟨71838, by norm_num⟩, p := 909019, hp := Block71680.hp909019, r := 243490, t := 417853, hrt := by decide, hc1 := Block71680.hc1909019, hpExp := Block71680.hpExp909019, ht := by decide },
  { original := ⟨71839, by norm_num⟩, p := 909031, hp := Block71680.hp909031, r := 841952, t := 201467, hrt := by decide, hc1 := Block71680.hc1909031, hpExp := Block71680.hpExp909031, ht := by decide },
  { original := ⟨71840, by norm_num⟩, p := 909043, hp := Block71680.hp909043, r := 269526, t := 325754, hrt := by decide, hc1 := Block71680.hc1909043, hpExp := Block71680.hpExp909043, ht := by decide },
  { original := ⟨71841, by norm_num⟩, p := 909047, hp := Block71680.hp909047, r := 102682, t := 34889, hrt := by decide, hc1 := Block71680.hc1909047, hpExp := Block71680.hpExp909047, ht := by decide },
  { original := ⟨71842, by norm_num⟩, p := 909071, hp := Block71680.hp909071, r := 558932, t := 711084, hrt := by decide, hc1 := Block71680.hc1909071, hpExp := Block71680.hpExp909071, ht := by decide },
  { original := ⟨71843, by norm_num⟩, p := 909089, hp := Block71680.hp909089, r := 599766, t := 11387, hrt := by decide, hc1 := Block71680.hc1909089, hpExp := Block71680.hpExp909089, ht := by decide },
  { original := ⟨71844, by norm_num⟩, p := 909091, hp := Block71680.hp909091, r := 156690, t := 766700, hrt := by decide, hc1 := Block71680.hc1909091, hpExp := Block71680.hpExp909091, ht := by decide },
  { original := ⟨71845, by norm_num⟩, p := 909113, hp := Block71680.hp909113, r := 327751, t := 834269, hrt := by decide, hc1 := Block71680.hc1909113, hpExp := Block71680.hpExp909113, ht := by decide },
  { original := ⟨71846, by norm_num⟩, p := 909133, hp := Block71680.hp909133, r := 73538, t := 342492, hrt := by decide, hc1 := Block71680.hc1909133, hpExp := Block71680.hpExp909133, ht := by decide },
  { original := ⟨71847, by norm_num⟩, p := 909133, hp := Block71680.hp909133, r := 101996, t := 467026, hrt := by decide, hc1 := Block71680.hc1909133, hpExp := Block71680.hpExp909133, ht := by decide },
  { original := ⟨71848, by norm_num⟩, p := 909133, hp := Block71680.hp909133, r := 630866, t := 99615, hrt := by decide, hc1 := Block71680.hc1909133, hpExp := Block71680.hpExp909133, ht := by decide },
  { original := ⟨71849, by norm_num⟩, p := 909151, hp := Block71680.hp909151, r := 89046, t := 477295, hrt := by decide, hc1 := Block71680.hc1909151, hpExp := Block71680.hpExp909151, ht := by decide },
  { original := ⟨71850, by norm_num⟩, p := 909151, hp := Block71680.hp909151, r := 186483, t := 525349, hrt := by decide, hc1 := Block71680.hc1909151, hpExp := Block71680.hpExp909151, ht := by decide },
  { original := ⟨71851, by norm_num⟩, p := 909151, hp := Block71680.hp909151, r := 380945, t := 815658, hrt := by decide, hc1 := Block71680.hc1909151, hpExp := Block71680.hpExp909151, ht := by decide },
  { original := ⟨71852, by norm_num⟩, p := 909217, hp := Block71680.hp909217, r := 42119, t := 671209, hrt := by decide, hc1 := Block71680.hc1909217, hpExp := Block71680.hpExp909217, ht := by decide },
  { original := ⟨71853, by norm_num⟩, p := 909217, hp := Block71680.hp909217, r := 663293, t := 413474, hrt := by decide, hc1 := Block71680.hc1909217, hpExp := Block71680.hpExp909217, ht := by decide },
  { original := ⟨71854, by norm_num⟩, p := 909217, hp := Block71680.hp909217, r := 861769, t := 733751, hrt := by decide, hc1 := Block71680.hc1909217, hpExp := Block71680.hpExp909217, ht := by decide },
  { original := ⟨71855, by norm_num⟩, p := 909239, hp := Block71680.hp909239, r := 633506, t := 429097, hrt := by decide, hc1 := Block71680.hc1909239, hpExp := Block71680.hpExp909239, ht := by decide },
  { original := ⟨71856, by norm_num⟩, p := 909247, hp := Block71680.hp909247, r := 316417, t := 19021, hrt := by decide, hc1 := Block71680.hc1909247, hpExp := Block71680.hpExp909247, ht := by decide },
  { original := ⟨71857, by norm_num⟩, p := 909253, hp := Block71680.hp909253, r := 138390, t := 406690, hrt := by decide, hc1 := Block71680.hc1909253, hpExp := Block71680.hpExp909253, ht := by decide },
  { original := ⟨71858, by norm_num⟩, p := 909253, hp := Block71680.hp909253, r := 532270, t := 853761, hrt := by decide, hc1 := Block71680.hc1909253, hpExp := Block71680.hpExp909253, ht := by decide },
  { original := ⟨71859, by norm_num⟩, p := 909253, hp := Block71680.hp909253, r := 626632, t := 558055, hrt := by decide, hc1 := Block71680.hc1909253, hpExp := Block71680.hpExp909253, ht := by decide },
  { original := ⟨71860, by norm_num⟩, p := 909281, hp := Block71680.hp909281, r := 162215, t := 388452, hrt := by decide, hc1 := Block71680.hc1909281, hpExp := Block71680.hpExp909281, ht := by decide },
  { original := ⟨71861, by norm_num⟩, p := 909287, hp := Block71680.hp909287, r := 747515, t := 801135, hrt := by decide, hc1 := Block71680.hc1909287, hpExp := Block71680.hpExp909287, ht := by decide },
  { original := ⟨71862, by norm_num⟩, p := 909287, hp := Block71680.hp909287, r := 800369, t := 270561, hrt := by decide, hc1 := Block71680.hc1909287, hpExp := Block71680.hpExp909287, ht := by decide },
  { original := ⟨71863, by norm_num⟩, p := 909287, hp := Block71680.hp909287, r := 853721, t := 746878, hrt := by decide, hc1 := Block71680.hc1909287, hpExp := Block71680.hpExp909287, ht := by decide },
  { original := ⟨71864, by norm_num⟩, p := 909289, hp := Block71680.hp909289, r := 288855, t := 373620, hrt := by decide, hc1 := Block71680.hc1909289, hpExp := Block71680.hpExp909289, ht := by decide },
  { original := ⟨71865, by norm_num⟩, p := 909299, hp := Block71680.hp909299, r := 635873, t := 264164, hrt := by decide, hc1 := Block71680.hc1909299, hpExp := Block71680.hpExp909299, ht := by decide },
  { original := ⟨71866, by norm_num⟩, p := 909301, hp := Block71680.hp909301, r := 669300, t := 651043, hrt := by decide, hc1 := Block71680.hc1909301, hpExp := Block71680.hpExp909301, ht := by decide },
  { original := ⟨71867, by norm_num⟩, p := 909317, hp := Block71680.hp909317, r := 360047, t := 183759, hrt := by decide, hc1 := Block71680.hc1909317, hpExp := Block71680.hpExp909317, ht := by decide },
  { original := ⟨71868, by norm_num⟩, p := 909319, hp := Block71680.hp909319, r := 740853, t := 705482, hrt := by decide, hc1 := Block71680.hc1909319, hpExp := Block71680.hpExp909319, ht := by decide },
  { original := ⟨71869, by norm_num⟩, p := 909329, hp := Block71680.hp909329, r := 403878, t := 670559, hrt := by decide, hc1 := Block71680.hc1909329, hpExp := Block71680.hpExp909329, ht := by decide },
  { original := ⟨71870, by norm_num⟩, p := 909329, hp := Block71680.hp909329, r := 643019, t := 352898, hrt := by decide, hc1 := Block71680.hc1909329, hpExp := Block71680.hpExp909329, ht := by decide },
  { original := ⟨71871, by norm_num⟩, p := 909329, hp := Block71680.hp909329, r := 807750, t := 795201, hrt := by decide, hc1 := Block71680.hc1909329, hpExp := Block71680.hpExp909329, ht := by decide },
  { original := ⟨71872, by norm_num⟩, p := 909379, hp := Block71680.hp909379, r := 303768, t := 756057, hrt := by decide, hc1 := Block71680.hc1909379, hpExp := Block71680.hpExp909379, ht := by decide },
  { original := ⟨71873, by norm_num⟩, p := 909379, hp := Block71680.hp909379, r := 476711, t := 619398, hrt := by decide, hc1 := Block71680.hc1909379, hpExp := Block71680.hpExp909379, ht := by decide },
  { original := ⟨71874, by norm_num⟩, p := 909379, hp := Block71680.hp909379, r := 493029, t := 443303, hrt := by decide, hc1 := Block71680.hc1909379, hpExp := Block71680.hpExp909379, ht := by decide },
  { original := ⟨71875, by norm_num⟩, p := 909383, hp := Block71680.hp909383, r := 82776, t := 317907, hrt := by decide, hc1 := Block71680.hc1909383, hpExp := Block71680.hpExp909383, ht := by decide },
  { original := ⟨71876, by norm_num⟩, p := 909383, hp := Block71680.hp909383, r := 434402, t := 379121, hrt := by decide, hc1 := Block71680.hc1909383, hpExp := Block71680.hpExp909383, ht := by decide },
  { original := ⟨71877, by norm_num⟩, p := 909383, hp := Block71680.hp909383, r := 602325, t := 212355, hrt := by decide, hc1 := Block71680.hc1909383, hpExp := Block71680.hpExp909383, ht := by decide },
  { original := ⟨71878, by norm_num⟩, p := 909401, hp := Block71680.hp909401, r := 94127, t := 229436, hrt := by decide, hc1 := Block71680.hc1909401, hpExp := Block71680.hpExp909401, ht := by decide },
  { original := ⟨71879, by norm_num⟩, p := 909401, hp := Block71680.hp909401, r := 349397, t := 52638, hrt := by decide, hc1 := Block71680.hc1909401, hpExp := Block71680.hpExp909401, ht := by decide },
  { original := ⟨71880, by norm_num⟩, p := 909401, hp := Block71680.hp909401, r := 447334, t := 627327, hrt := by decide, hc1 := Block71680.hc1909401, hpExp := Block71680.hpExp909401, ht := by decide },
  { original := ⟨71881, by norm_num⟩, p := 909409, hp := Block71680.hp909409, r := 519558, t := 171201, hrt := by decide, hc1 := Block71680.hc1909409, hpExp := Block71680.hpExp909409, ht := by decide },
  { original := ⟨71882, by norm_num⟩, p := 909437, hp := Block71680.hp909437, r := 463073, t := 453439, hrt := by decide, hc1 := Block71680.hc1909437, hpExp := Block71680.hpExp909437, ht := by decide },
  { original := ⟨71883, by norm_num⟩, p := 909451, hp := Block71680.hp909451, r := 166110, t := 188452, hrt := by decide, hc1 := Block71680.hc1909451, hpExp := Block71680.hpExp909451, ht := by decide },
  { original := ⟨71884, by norm_num⟩, p := 909463, hp := Block71680.hp909463, r := 396177, t := 220291, hrt := by decide, hc1 := Block71680.hc1909463, hpExp := Block71680.hpExp909463, ht := by decide },
  { original := ⟨71885, by norm_num⟩, p := 909463, hp := Block71680.hp909463, r := 569449, t := 775617, hrt := by decide, hc1 := Block71680.hc1909463, hpExp := Block71680.hpExp909463, ht := by decide },
  { original := ⟨71886, by norm_num⟩, p := 909463, hp := Block71680.hp909463, r := 736510, t := 823018, hrt := by decide, hc1 := Block71680.hc1909463, hpExp := Block71680.hpExp909463, ht := by decide },
  { original := ⟨71887, by norm_num⟩, p := 909539, hp := Block71680.hp909539, r := 274875, t := 667573, hrt := by decide, hc1 := Block71680.hc1909539, hpExp := Block71680.hpExp909539, ht := by decide },
  { original := ⟨71888, by norm_num⟩, p := 909547, hp := Block71680.hp909547, r := 275841, t := 285515, hrt := by decide, hc1 := Block71680.hc1909547, hpExp := Block71680.hpExp909547, ht := by decide },
  { original := ⟨71889, by norm_num⟩, p := 909547, hp := Block71680.hp909547, r := 326823, t := 711294, hrt := by decide, hc1 := Block71680.hc1909547, hpExp := Block71680.hpExp909547, ht := by decide },
  { original := ⟨71890, by norm_num⟩, p := 909547, hp := Block71680.hp909547, r := 812981, t := 822285, hrt := by decide, hc1 := Block71680.hc1909547, hpExp := Block71680.hpExp909547, ht := by decide },
  { original := ⟨71891, by norm_num⟩, p := 909611, hp := Block71680.hp909611, r := 272745, t := 420491, hrt := by decide, hc1 := Block71680.hc1909611, hpExp := Block71680.hpExp909611, ht := by decide },
  { original := ⟨71892, by norm_num⟩, p := 909611, hp := Block71680.hp909611, r := 580817, t := 555833, hrt := by decide, hc1 := Block71680.hc1909611, hpExp := Block71680.hpExp909611, ht := by decide },
  { original := ⟨71893, by norm_num⟩, p := 909611, hp := Block71680.hp909611, r := 884281, t := 842898, hrt := by decide, hc1 := Block71680.hc1909611, hpExp := Block71680.hpExp909611, ht := by decide },
  { original := ⟨71894, by norm_num⟩, p := 909631, hp := Block71680.hp909631, r := 250536, t := 678917, hrt := by decide, hc1 := Block71680.hc1909631, hpExp := Block71680.hpExp909631, ht := by decide },
  { original := ⟨71895, by norm_num⟩, p := 909679, hp := Block71680.hp909679, r := 167974, t := 236713, hrt := by decide, hc1 := Block71680.hc1909679, hpExp := Block71680.hpExp909679, ht := by decide },
  { original := ⟨71896, by norm_num⟩, p := 909679, hp := Block71680.hp909679, r := 214218, t := 253826, hrt := by decide, hc1 := Block71680.hc1909679, hpExp := Block71680.hpExp909679, ht := by decide },
  { original := ⟨71897, by norm_num⟩, p := 909679, hp := Block71680.hp909679, r := 907272, t := 419140, hrt := by decide, hc1 := Block71680.hc1909679, hpExp := Block71680.hpExp909679, ht := by decide },
  { original := ⟨71898, by norm_num⟩, p := 909683, hp := Block71680.hp909683, r := 290048, t := 224442, hrt := by decide, hc1 := Block71680.hc1909683, hpExp := Block71680.hpExp909683, ht := by decide },
  { original := ⟨71899, by norm_num⟩, p := 909683, hp := Block71680.hp909683, r := 734778, t := 637704, hrt := by decide, hc1 := Block71680.hc1909683, hpExp := Block71680.hpExp909683, ht := by decide },
  { original := ⟨71900, by norm_num⟩, p := 909683, hp := Block71680.hp909683, r := 802678, t := 47537, hrt := by decide, hc1 := Block71680.hc1909683, hpExp := Block71680.hpExp909683, ht := by decide },
  { original := ⟨71901, by norm_num⟩, p := 909691, hp := Block71680.hp909691, r := 140065, t := 387311, hrt := by decide, hc1 := Block71680.hc1909691, hpExp := Block71680.hpExp909691, ht := by decide },
  { original := ⟨71902, by norm_num⟩, p := 909731, hp := Block71680.hp909731, r := 655433, t := 52221, hrt := by decide, hc1 := Block71680.hc1909731, hpExp := Block71680.hpExp909731, ht := by decide },
  { original := ⟨71903, by norm_num⟩, p := 909737, hp := Block71680.hp909737, r := 240023, t := 490528, hrt := by decide, hc1 := Block71680.hc1909737, hpExp := Block71680.hpExp909737, ht := by decide },
  { original := ⟨71904, by norm_num⟩, p := 909743, hp := Block71680.hp909743, r := 291692, t := 130366, hrt := by decide, hc1 := Block71680.hc1909743, hpExp := Block71680.hpExp909743, ht := by decide },
  { original := ⟨71905, by norm_num⟩, p := 909761, hp := Block71680.hp909761, r := 485277, t := 264273, hrt := by decide, hc1 := Block71680.hc1909761, hpExp := Block71680.hpExp909761, ht := by decide },
  { original := ⟨71906, by norm_num⟩, p := 909773, hp := Block71680.hp909773, r := 368913, t := 585385, hrt := by decide, hc1 := Block71680.hc1909773, hpExp := Block71680.hpExp909773, ht := by decide },
  { original := ⟨71907, by norm_num⟩, p := 909787, hp := Block71680.hp909787, r := 233747, t := 554348, hrt := by decide, hc1 := Block71680.hc1909787, hpExp := Block71680.hpExp909787, ht := by decide },
  { original := ⟨71908, by norm_num⟩, p := 909787, hp := Block71680.hp909787, r := 535124, t := 656816, hrt := by decide, hc1 := Block71680.hc1909787, hpExp := Block71680.hpExp909787, ht := by decide },
  { original := ⟨71909, by norm_num⟩, p := 909787, hp := Block71680.hp909787, r := 620706, t := 608410, hrt := by decide, hc1 := Block71680.hc1909787, hpExp := Block71680.hpExp909787, ht := by decide },
  { original := ⟨71910, by norm_num⟩, p := 909803, hp := Block71680.hp909803, r := 187547, t := 114184, hrt := by decide, hc1 := Block71680.hc1909803, hpExp := Block71680.hpExp909803, ht := by decide },
  { original := ⟨71911, by norm_num⟩, p := 909803, hp := Block71680.hp909803, r := 243305, t := 42489, hrt := by decide, hc1 := Block71680.hc1909803, hpExp := Block71680.hpExp909803, ht := by decide },
  { original := ⟨71912, by norm_num⟩, p := 909803, hp := Block71680.hp909803, r := 790669, t := 753130, hrt := by decide, hc1 := Block71680.hc1909803, hpExp := Block71680.hpExp909803, ht := by decide },
  { original := ⟨71913, by norm_num⟩, p := 909809, hp := Block71680.hp909809, r := 266011, t := 902742, hrt := by decide, hc1 := Block71680.hc1909809, hpExp := Block71680.hpExp909809, ht := by decide },
  { original := ⟨71914, by norm_num⟩, p := 909829, hp := Block71680.hp909829, r := 492821, t := 322832, hrt := by decide, hc1 := Block71680.hc1909829, hpExp := Block71680.hpExp909829, ht := by decide },
  { original := ⟨71915, by norm_num⟩, p := 909833, hp := Block71680.hp909833, r := 472322, t := 246374, hrt := by decide, hc1 := Block71680.hc1909833, hpExp := Block71680.hpExp909833, ht := by decide },
  { original := ⟨71916, by norm_num⟩, p := 909859, hp := Block71680.hp909859, r := 676889, t := 264250, hrt := by decide, hc1 := Block71680.hc1909859, hpExp := Block71680.hpExp909859, ht := by decide },
  { original := ⟨71917, by norm_num⟩, p := 909889, hp := Block71680.hp909889, r := 178956, t := 266413, hrt := by decide, hc1 := Block71680.hc1909889, hpExp := Block71680.hpExp909889, ht := by decide },
  { original := ⟨71918, by norm_num⟩, p := 909889, hp := Block71680.hp909889, r := 776102, t := 270436, hrt := by decide, hc1 := Block71680.hc1909889, hpExp := Block71680.hpExp909889, ht := by decide },
  { original := ⟨71919, by norm_num⟩, p := 909889, hp := Block71680.hp909889, r := 882043, t := 373040, hrt := by decide, hc1 := Block71680.hc1909889, hpExp := Block71680.hpExp909889, ht := by decide },
  { original := ⟨71920, by norm_num⟩, p := 909899, hp := Block71680.hp909899, r := 260706, t := 522830, hrt := by decide, hc1 := Block71680.hc1909899, hpExp := Block71680.hpExp909899, ht := by decide },
  { original := ⟨71921, by norm_num⟩, p := 909901, hp := Block71680.hp909901, r := 96769, t := 103907, hrt := by decide, hc1 := Block71680.hc1909901, hpExp := Block71680.hpExp909901, ht := by decide },
  { original := ⟨71922, by norm_num⟩, p := 909907, hp := Block71680.hp909907, r := 377172, t := 17121, hrt := by decide, hc1 := Block71680.hc1909907, hpExp := Block71680.hpExp909907, ht := by decide },
  { original := ⟨71923, by norm_num⟩, p := 909911, hp := Block71680.hp909911, r := 443989, t := 5675, hrt := by decide, hc1 := Block71680.hc1909911, hpExp := Block71680.hpExp909911, ht := by decide },
  { original := ⟨71924, by norm_num⟩, p := 909911, hp := Block71680.hp909911, r := 649769, t := 135217, hrt := by decide, hc1 := Block71680.hc1909911, hpExp := Block71680.hpExp909911, ht := by decide },
  { original := ⟨71925, by norm_num⟩, p := 909911, hp := Block71680.hp909911, r := 817931, t := 769019, hrt := by decide, hc1 := Block71680.hc1909911, hpExp := Block71680.hpExp909911, ht := by decide },
  { original := ⟨71926, by norm_num⟩, p := 909917, hp := Block71680.hp909917, r := 359083, t := 130479, hrt := by decide, hc1 := Block71680.hc1909917, hpExp := Block71680.hpExp909917, ht := by decide },
  { original := ⟨71927, by norm_num⟩, p := 909971, hp := Block71680.hp909971, r := 535, t := 15188, hrt := by decide, hc1 := Block71680.hc1909971, hpExp := Block71680.hpExp909971, ht := by decide },
  { original := ⟨71928, by norm_num⟩, p := 909971, hp := Block71680.hp909971, r := 124745, t := 38184, hrt := by decide, hc1 := Block71680.hc1909971, hpExp := Block71680.hpExp909971, ht := by decide },
  { original := ⟨71929, by norm_num⟩, p := 909971, hp := Block71680.hp909971, r := 372724, t := 856599, hrt := by decide, hc1 := Block71680.hc1909971, hpExp := Block71680.hpExp909971, ht := by decide },
  { original := ⟨71930, by norm_num⟩, p := 909973, hp := Block71680.hp909973, r := 837704, t := 143835, hrt := by decide, hc1 := Block71680.hc1909973, hpExp := Block71680.hpExp909973, ht := by decide },
  { original := ⟨71931, by norm_num⟩, p := 909977, hp := Block71680.hp909977, r := 215128, t := 536507, hrt := by decide, hc1 := Block71680.hc1909977, hpExp := Block71680.hpExp909977, ht := by decide },
  { original := ⟨71932, by norm_num⟩, p := 910003, hp := Block71680.hp910003, r := 356046, t := 288665, hrt := by decide, hc1 := Block71680.hc1910003, hpExp := Block71680.hpExp910003, ht := by decide },
  { original := ⟨71933, by norm_num⟩, p := 910031, hp := Block71680.hp910031, r := 4811, t := 100266, hrt := by decide, hc1 := Block71680.hc1910031, hpExp := Block71680.hpExp910031, ht := by decide },
  { original := ⟨71934, by norm_num⟩, p := 910031, hp := Block71680.hp910031, r := 642522, t := 504502, hrt := by decide, hc1 := Block71680.hc1910031, hpExp := Block71680.hpExp910031, ht := by decide },
  { original := ⟨71935, by norm_num⟩, p := 910031, hp := Block71680.hp910031, r := 703001, t := 305263, hrt := by decide, hc1 := Block71680.hc1910031, hpExp := Block71680.hpExp910031, ht := by decide },
  { original := ⟨71936, by norm_num⟩, p := 910093, hp := Block71680.hp910093, r := 621931, t := 401761, hrt := by decide, hc1 := Block71680.hc1910093, hpExp := Block71680.hpExp910093, ht := by decide },
  { original := ⟨71937, by norm_num⟩, p := 910099, hp := Block71680.hp910099, r := 204367, t := 592101, hrt := by decide, hc1 := Block71680.hc1910099, hpExp := Block71680.hpExp910099, ht := by decide },
  { original := ⟨71938, by norm_num⟩, p := 910099, hp := Block71680.hp910099, r := 597356, t := 23823, hrt := by decide, hc1 := Block71680.hc1910099, hpExp := Block71680.hpExp910099, ht := by decide },
  { original := ⟨71939, by norm_num⟩, p := 910099, hp := Block71680.hp910099, r := 853820, t := 294175, hrt := by decide, hc1 := Block71680.hc1910099, hpExp := Block71680.hpExp910099, ht := by decide },
  { original := ⟨71940, by norm_num⟩, p := 910103, hp := Block71680.hp910103, r := 373357, t := 252354, hrt := by decide, hc1 := Block71680.hc1910103, hpExp := Block71680.hpExp910103, ht := by decide },
  { original := ⟨71941, by norm_num⟩, p := 910109, hp := Block71680.hp910109, r := 904564, t := 516654, hrt := by decide, hc1 := Block71680.hc1910109, hpExp := Block71680.hpExp910109, ht := by decide },
  { original := ⟨71942, by norm_num⟩, p := 910127, hp := Block71680.hp910127, r := 326346, t := 456937, hrt := by decide, hc1 := Block71680.hc1910127, hpExp := Block71680.hpExp910127, ht := by decide },
  { original := ⟨71943, by norm_num⟩, p := 910139, hp := Block71680.hp910139, r := 45900, t := 177914, hrt := by decide, hc1 := Block71680.hc1910139, hpExp := Block71680.hpExp910139, ht := by decide },
  { original := ⟨71944, by norm_num⟩, p := 910171, hp := Block71680.hp910171, r := 157011, t := 212735, hrt := by decide, hc1 := Block71680.hc1910171, hpExp := Block71680.hpExp910171, ht := by decide },
  { original := ⟨71945, by norm_num⟩, p := 910177, hp := Block71680.hp910177, r := 179448, t := 113272, hrt := by decide, hc1 := Block71680.hc1910177, hpExp := Block71680.hpExp910177, ht := by decide },
  { original := ⟨71946, by norm_num⟩, p := 910177, hp := Block71680.hp910177, r := 192102, t := 635641, hrt := by decide, hc1 := Block71680.hc1910177, hpExp := Block71680.hpExp910177, ht := by decide },
  { original := ⟨71947, by norm_num⟩, p := 910177, hp := Block71680.hp910177, r := 498085, t := 161264, hrt := by decide, hc1 := Block71680.hc1910177, hpExp := Block71680.hpExp910177, ht := by decide },
  { original := ⟨71948, by norm_num⟩, p := 910199, hp := Block71680.hp910199, r := 698769, t := 625029, hrt := by decide, hc1 := Block71680.hc1910199, hpExp := Block71680.hpExp910199, ht := by decide },
  { original := ⟨71949, by norm_num⟩, p := 910201, hp := Block71680.hp910201, r := 745087, t := 588718, hrt := by decide, hc1 := Block71680.hc1910201, hpExp := Block71680.hpExp910201, ht := by decide },
  { original := ⟨71950, by norm_num⟩, p := 910207, hp := Block71680.hp910207, r := 28899, t := 492618, hrt := by decide, hc1 := Block71680.hc1910207, hpExp := Block71680.hpExp910207, ht := by decide },
  { original := ⟨71951, by norm_num⟩, p := 910213, hp := Block71680.hp910213, r := 344296, t := 231155, hrt := by decide, hc1 := Block71680.hc1910213, hpExp := Block71680.hpExp910213, ht := by decide },
  { original := ⟨71952, by norm_num⟩, p := 910279, hp := Block71680.hp910279, r := 500234, t := 160407, hrt := by decide, hc1 := Block71680.hc1910279, hpExp := Block71680.hpExp910279, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime71680 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert71680 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert71680_original : CertSeq 71680 cert71680 := by intro i; fin_cases i <;> rfl

theorem cert71680_rawRoot (i : Fin 256) : rawEval (cert71680 i).p (cert71680 i).r = 0 := by
  exact cert_rawRoot (cert71680 i)

@[simp] theorem prime71680_absNorm (i : Fin 256) :
    (prime71680 i).asIdeal.absNorm = (cert71680 i).p := by
  simp [prime71680]

@[simp] theorem prime71680_inertiaDeg (i : Fin 256) :
    (prime71680 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime71680]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert71680_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert71680_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime71680_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime71680_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
