import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block31744
theorem hp373453 : Nat.Prime 373453 := by norm_num
theorem hc1373453 : (K28Cubic.c1 : ZMod 373453) ≠ 0 := by decide
theorem hpExp373453 : ¬ 373453 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 373453 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp373459 : Nat.Prime 373459 := by norm_num
theorem hc1373459 : (K28Cubic.c1 : ZMod 373459) ≠ 0 := by decide
theorem hpExp373459 : ¬ 373459 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 373459 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp373463 : Nat.Prime 373463 := by norm_num
theorem hc1373463 : (K28Cubic.c1 : ZMod 373463) ≠ 0 := by decide
theorem hpExp373463 : ¬ 373463 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 373463 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp373487 : Nat.Prime 373487 := by norm_num
theorem hc1373487 : (K28Cubic.c1 : ZMod 373487) ≠ 0 := by decide
theorem hpExp373487 : ¬ 373487 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 373487 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp373489 : Nat.Prime 373489 := by norm_num
theorem hc1373489 : (K28Cubic.c1 : ZMod 373489) ≠ 0 := by decide
theorem hpExp373489 : ¬ 373489 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 373489 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp373501 : Nat.Prime 373501 := by norm_num
theorem hc1373501 : (K28Cubic.c1 : ZMod 373501) ≠ 0 := by decide
theorem hpExp373501 : ¬ 373501 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 373501 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp373517 : Nat.Prime 373517 := by norm_num
theorem hc1373517 : (K28Cubic.c1 : ZMod 373517) ≠ 0 := by decide
theorem hpExp373517 : ¬ 373517 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 373517 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp373553 : Nat.Prime 373553 := by norm_num
theorem hc1373553 : (K28Cubic.c1 : ZMod 373553) ≠ 0 := by decide
theorem hpExp373553 : ¬ 373553 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 373553 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp373561 : Nat.Prime 373561 := by norm_num
theorem hc1373561 : (K28Cubic.c1 : ZMod 373561) ≠ 0 := by decide
theorem hpExp373561 : ¬ 373561 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 373561 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp373567 : Nat.Prime 373567 := by norm_num
theorem hc1373567 : (K28Cubic.c1 : ZMod 373567) ≠ 0 := by decide
theorem hpExp373567 : ¬ 373567 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 373567 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp373613 : Nat.Prime 373613 := by norm_num
theorem hc1373613 : (K28Cubic.c1 : ZMod 373613) ≠ 0 := by decide
theorem hpExp373613 : ¬ 373613 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 373613 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp373621 : Nat.Prime 373621 := by norm_num
theorem hc1373621 : (K28Cubic.c1 : ZMod 373621) ≠ 0 := by decide
theorem hpExp373621 : ¬ 373621 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 373621 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp373631 : Nat.Prime 373631 := by norm_num
theorem hc1373631 : (K28Cubic.c1 : ZMod 373631) ≠ 0 := by decide
theorem hpExp373631 : ¬ 373631 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 373631 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp373657 : Nat.Prime 373657 := by norm_num
theorem hc1373657 : (K28Cubic.c1 : ZMod 373657) ≠ 0 := by decide
theorem hpExp373657 : ¬ 373657 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 373657 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp373661 : Nat.Prime 373661 := by norm_num
theorem hc1373661 : (K28Cubic.c1 : ZMod 373661) ≠ 0 := by decide
theorem hpExp373661 : ¬ 373661 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 373661 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp373669 : Nat.Prime 373669 := by norm_num
theorem hc1373669 : (K28Cubic.c1 : ZMod 373669) ≠ 0 := by decide
theorem hpExp373669 : ¬ 373669 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 373669 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp373693 : Nat.Prime 373693 := by norm_num
theorem hc1373693 : (K28Cubic.c1 : ZMod 373693) ≠ 0 := by decide
theorem hpExp373693 : ¬ 373693 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 373693 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp373717 : Nat.Prime 373717 := by norm_num
theorem hc1373717 : (K28Cubic.c1 : ZMod 373717) ≠ 0 := by decide
theorem hpExp373717 : ¬ 373717 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 373717 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp373757 : Nat.Prime 373757 := by norm_num
theorem hc1373757 : (K28Cubic.c1 : ZMod 373757) ≠ 0 := by decide
theorem hpExp373757 : ¬ 373757 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 373757 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp373777 : Nat.Prime 373777 := by norm_num
theorem hc1373777 : (K28Cubic.c1 : ZMod 373777) ≠ 0 := by decide
theorem hpExp373777 : ¬ 373777 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 373777 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp373823 : Nat.Prime 373823 := by norm_num
theorem hc1373823 : (K28Cubic.c1 : ZMod 373823) ≠ 0 := by decide
theorem hpExp373823 : ¬ 373823 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 373823 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp373837 : Nat.Prime 373837 := by norm_num
theorem hc1373837 : (K28Cubic.c1 : ZMod 373837) ≠ 0 := by decide
theorem hpExp373837 : ¬ 373837 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 373837 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp373859 : Nat.Prime 373859 := by norm_num
theorem hc1373859 : (K28Cubic.c1 : ZMod 373859) ≠ 0 := by decide
theorem hpExp373859 : ¬ 373859 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 373859 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp373861 : Nat.Prime 373861 := by norm_num
theorem hc1373861 : (K28Cubic.c1 : ZMod 373861) ≠ 0 := by decide
theorem hpExp373861 : ¬ 373861 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 373861 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp373903 : Nat.Prime 373903 := by norm_num
theorem hc1373903 : (K28Cubic.c1 : ZMod 373903) ≠ 0 := by decide
theorem hpExp373903 : ¬ 373903 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 373903 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp373909 : Nat.Prime 373909 := by norm_num
theorem hc1373909 : (K28Cubic.c1 : ZMod 373909) ≠ 0 := by decide
theorem hpExp373909 : ¬ 373909 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 373909 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp373943 : Nat.Prime 373943 := by norm_num
theorem hc1373943 : (K28Cubic.c1 : ZMod 373943) ≠ 0 := by decide
theorem hpExp373943 : ¬ 373943 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 373943 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp373963 : Nat.Prime 373963 := by norm_num
theorem hc1373963 : (K28Cubic.c1 : ZMod 373963) ≠ 0 := by decide
theorem hpExp373963 : ¬ 373963 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 373963 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp373987 : Nat.Prime 373987 := by norm_num
theorem hc1373987 : (K28Cubic.c1 : ZMod 373987) ≠ 0 := by decide
theorem hpExp373987 : ¬ 373987 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 373987 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp373999 : Nat.Prime 373999 := by norm_num
theorem hc1373999 : (K28Cubic.c1 : ZMod 373999) ≠ 0 := by decide
theorem hpExp373999 : ¬ 373999 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 373999 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp374029 : Nat.Prime 374029 := by norm_num
theorem hc1374029 : (K28Cubic.c1 : ZMod 374029) ≠ 0 := by decide
theorem hpExp374029 : ¬ 374029 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 374029 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp374047 : Nat.Prime 374047 := by norm_num
theorem hc1374047 : (K28Cubic.c1 : ZMod 374047) ≠ 0 := by decide
theorem hpExp374047 : ¬ 374047 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 374047 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp374069 : Nat.Prime 374069 := by norm_num
theorem hc1374069 : (K28Cubic.c1 : ZMod 374069) ≠ 0 := by decide
theorem hpExp374069 : ¬ 374069 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 374069 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp374083 : Nat.Prime 374083 := by norm_num
theorem hc1374083 : (K28Cubic.c1 : ZMod 374083) ≠ 0 := by decide
theorem hpExp374083 : ¬ 374083 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 374083 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp374089 : Nat.Prime 374089 := by norm_num
theorem hc1374089 : (K28Cubic.c1 : ZMod 374089) ≠ 0 := by decide
theorem hpExp374089 : ¬ 374089 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 374089 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp374093 : Nat.Prime 374093 := by norm_num
theorem hc1374093 : (K28Cubic.c1 : ZMod 374093) ≠ 0 := by decide
theorem hpExp374093 : ¬ 374093 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 374093 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp374111 : Nat.Prime 374111 := by norm_num
theorem hc1374111 : (K28Cubic.c1 : ZMod 374111) ≠ 0 := by decide
theorem hpExp374111 : ¬ 374111 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 374111 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp374123 : Nat.Prime 374123 := by norm_num
theorem hc1374123 : (K28Cubic.c1 : ZMod 374123) ≠ 0 := by decide
theorem hpExp374123 : ¬ 374123 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 374123 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp374149 : Nat.Prime 374149 := by norm_num
theorem hc1374149 : (K28Cubic.c1 : ZMod 374149) ≠ 0 := by decide
theorem hpExp374149 : ¬ 374149 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 374149 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp374159 : Nat.Prime 374159 := by norm_num
theorem hc1374159 : (K28Cubic.c1 : ZMod 374159) ≠ 0 := by decide
theorem hpExp374159 : ¬ 374159 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 374159 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp374177 : Nat.Prime 374177 := by norm_num
theorem hc1374177 : (K28Cubic.c1 : ZMod 374177) ≠ 0 := by decide
theorem hpExp374177 : ¬ 374177 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 374177 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp374203 : Nat.Prime 374203 := by norm_num
theorem hc1374203 : (K28Cubic.c1 : ZMod 374203) ≠ 0 := by decide
theorem hpExp374203 : ¬ 374203 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 374203 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp374291 : Nat.Prime 374291 := by norm_num
theorem hc1374291 : (K28Cubic.c1 : ZMod 374291) ≠ 0 := by decide
theorem hpExp374291 : ¬ 374291 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 374291 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp374293 : Nat.Prime 374293 := by norm_num
theorem hc1374293 : (K28Cubic.c1 : ZMod 374293) ≠ 0 := by decide
theorem hpExp374293 : ¬ 374293 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 374293 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp374299 : Nat.Prime 374299 := by norm_num
theorem hc1374299 : (K28Cubic.c1 : ZMod 374299) ≠ 0 := by decide
theorem hpExp374299 : ¬ 374299 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 374299 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp374317 : Nat.Prime 374317 := by norm_num
theorem hc1374317 : (K28Cubic.c1 : ZMod 374317) ≠ 0 := by decide
theorem hpExp374317 : ¬ 374317 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 374317 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp374351 : Nat.Prime 374351 := by norm_num
theorem hc1374351 : (K28Cubic.c1 : ZMod 374351) ≠ 0 := by decide
theorem hpExp374351 : ¬ 374351 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 374351 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp374389 : Nat.Prime 374389 := by norm_num
theorem hc1374389 : (K28Cubic.c1 : ZMod 374389) ≠ 0 := by decide
theorem hpExp374389 : ¬ 374389 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 374389 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp374441 : Nat.Prime 374441 := by norm_num
theorem hc1374441 : (K28Cubic.c1 : ZMod 374441) ≠ 0 := by decide
theorem hpExp374441 : ¬ 374441 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 374441 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp374447 : Nat.Prime 374447 := by norm_num
theorem hc1374447 : (K28Cubic.c1 : ZMod 374447) ≠ 0 := by decide
theorem hpExp374447 : ¬ 374447 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 374447 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp374461 : Nat.Prime 374461 := by norm_num
theorem hc1374461 : (K28Cubic.c1 : ZMod 374461) ≠ 0 := by decide
theorem hpExp374461 : ¬ 374461 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 374461 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp374483 : Nat.Prime 374483 := by norm_num
theorem hc1374483 : (K28Cubic.c1 : ZMod 374483) ≠ 0 := by decide
theorem hpExp374483 : ¬ 374483 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 374483 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp374501 : Nat.Prime 374501 := by norm_num
theorem hc1374501 : (K28Cubic.c1 : ZMod 374501) ≠ 0 := by decide
theorem hpExp374501 : ¬ 374501 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 374501 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp374531 : Nat.Prime 374531 := by norm_num
theorem hc1374531 : (K28Cubic.c1 : ZMod 374531) ≠ 0 := by decide
theorem hpExp374531 : ¬ 374531 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 374531 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp374537 : Nat.Prime 374537 := by norm_num
theorem hc1374537 : (K28Cubic.c1 : ZMod 374537) ≠ 0 := by decide
theorem hpExp374537 : ¬ 374537 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 374537 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp374557 : Nat.Prime 374557 := by norm_num
theorem hc1374557 : (K28Cubic.c1 : ZMod 374557) ≠ 0 := by decide
theorem hpExp374557 : ¬ 374557 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 374557 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp374587 : Nat.Prime 374587 := by norm_num
theorem hc1374587 : (K28Cubic.c1 : ZMod 374587) ≠ 0 := by decide
theorem hpExp374587 : ¬ 374587 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 374587 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp374639 : Nat.Prime 374639 := by norm_num
theorem hc1374639 : (K28Cubic.c1 : ZMod 374639) ≠ 0 := by decide
theorem hpExp374639 : ¬ 374639 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 374639 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp374653 : Nat.Prime 374653 := by norm_num
theorem hc1374653 : (K28Cubic.c1 : ZMod 374653) ≠ 0 := by decide
theorem hpExp374653 : ¬ 374653 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 374653 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp374669 : Nat.Prime 374669 := by norm_num
theorem hc1374669 : (K28Cubic.c1 : ZMod 374669) ≠ 0 := by decide
theorem hpExp374669 : ¬ 374669 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 374669 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp374677 : Nat.Prime 374677 := by norm_num
theorem hc1374677 : (K28Cubic.c1 : ZMod 374677) ≠ 0 := by decide
theorem hpExp374677 : ¬ 374677 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 374677 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp374687 : Nat.Prime 374687 := by norm_num
theorem hc1374687 : (K28Cubic.c1 : ZMod 374687) ≠ 0 := by decide
theorem hpExp374687 : ¬ 374687 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 374687 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp374701 : Nat.Prime 374701 := by norm_num
theorem hc1374701 : (K28Cubic.c1 : ZMod 374701) ≠ 0 := by decide
theorem hpExp374701 : ¬ 374701 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 374701 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp374741 : Nat.Prime 374741 := by norm_num
theorem hc1374741 : (K28Cubic.c1 : ZMod 374741) ≠ 0 := by decide
theorem hpExp374741 : ¬ 374741 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 374741 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp374753 : Nat.Prime 374753 := by norm_num
theorem hc1374753 : (K28Cubic.c1 : ZMod 374753) ≠ 0 := by decide
theorem hpExp374753 : ¬ 374753 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 374753 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp374761 : Nat.Prime 374761 := by norm_num
theorem hc1374761 : (K28Cubic.c1 : ZMod 374761) ≠ 0 := by decide
theorem hpExp374761 : ¬ 374761 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 374761 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp374771 : Nat.Prime 374771 := by norm_num
theorem hc1374771 : (K28Cubic.c1 : ZMod 374771) ≠ 0 := by decide
theorem hpExp374771 : ¬ 374771 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 374771 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp374783 : Nat.Prime 374783 := by norm_num
theorem hc1374783 : (K28Cubic.c1 : ZMod 374783) ≠ 0 := by decide
theorem hpExp374783 : ¬ 374783 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 374783 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp374789 : Nat.Prime 374789 := by norm_num
theorem hc1374789 : (K28Cubic.c1 : ZMod 374789) ≠ 0 := by decide
theorem hpExp374789 : ¬ 374789 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 374789 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp374797 : Nat.Prime 374797 := by norm_num
theorem hc1374797 : (K28Cubic.c1 : ZMod 374797) ≠ 0 := by decide
theorem hpExp374797 : ¬ 374797 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 374797 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp374807 : Nat.Prime 374807 := by norm_num
theorem hc1374807 : (K28Cubic.c1 : ZMod 374807) ≠ 0 := by decide
theorem hpExp374807 : ¬ 374807 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 374807 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp374819 : Nat.Prime 374819 := by norm_num
theorem hc1374819 : (K28Cubic.c1 : ZMod 374819) ≠ 0 := by decide
theorem hpExp374819 : ¬ 374819 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 374819 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp374837 : Nat.Prime 374837 := by norm_num
theorem hc1374837 : (K28Cubic.c1 : ZMod 374837) ≠ 0 := by decide
theorem hpExp374837 : ¬ 374837 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 374837 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp374839 : Nat.Prime 374839 := by norm_num
theorem hc1374839 : (K28Cubic.c1 : ZMod 374839) ≠ 0 := by decide
theorem hpExp374839 : ¬ 374839 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 374839 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp374849 : Nat.Prime 374849 := by norm_num
theorem hc1374849 : (K28Cubic.c1 : ZMod 374849) ≠ 0 := by decide
theorem hpExp374849 : ¬ 374849 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 374849 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp374879 : Nat.Prime 374879 := by norm_num
theorem hc1374879 : (K28Cubic.c1 : ZMod 374879) ≠ 0 := by decide
theorem hpExp374879 : ¬ 374879 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 374879 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp374887 : Nat.Prime 374887 := by norm_num
theorem hc1374887 : (K28Cubic.c1 : ZMod 374887) ≠ 0 := by decide
theorem hpExp374887 : ¬ 374887 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 374887 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp374893 : Nat.Prime 374893 := by norm_num
theorem hc1374893 : (K28Cubic.c1 : ZMod 374893) ≠ 0 := by decide
theorem hpExp374893 : ¬ 374893 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 374893 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp374903 : Nat.Prime 374903 := by norm_num
theorem hc1374903 : (K28Cubic.c1 : ZMod 374903) ≠ 0 := by decide
theorem hpExp374903 : ¬ 374903 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 374903 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp374909 : Nat.Prime 374909 := by norm_num
theorem hc1374909 : (K28Cubic.c1 : ZMod 374909) ≠ 0 := by decide
theorem hpExp374909 : ¬ 374909 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 374909 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp374953 : Nat.Prime 374953 := by norm_num
theorem hc1374953 : (K28Cubic.c1 : ZMod 374953) ≠ 0 := by decide
theorem hpExp374953 : ¬ 374953 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 374953 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp374977 : Nat.Prime 374977 := by norm_num
theorem hc1374977 : (K28Cubic.c1 : ZMod 374977) ≠ 0 := by decide
theorem hpExp374977 : ¬ 374977 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 374977 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp374981 : Nat.Prime 374981 := by norm_num
theorem hc1374981 : (K28Cubic.c1 : ZMod 374981) ≠ 0 := by decide
theorem hpExp374981 : ¬ 374981 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 374981 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp374993 : Nat.Prime 374993 := by norm_num
theorem hc1374993 : (K28Cubic.c1 : ZMod 374993) ≠ 0 := by decide
theorem hpExp374993 : ¬ 374993 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 374993 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp375019 : Nat.Prime 375019 := by norm_num
theorem hc1375019 : (K28Cubic.c1 : ZMod 375019) ≠ 0 := by decide
theorem hpExp375019 : ¬ 375019 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 375019 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp375029 : Nat.Prime 375029 := by norm_num
theorem hc1375029 : (K28Cubic.c1 : ZMod 375029) ≠ 0 := by decide
theorem hpExp375029 : ¬ 375029 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 375029 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp375083 : Nat.Prime 375083 := by norm_num
theorem hc1375083 : (K28Cubic.c1 : ZMod 375083) ≠ 0 := by decide
theorem hpExp375083 : ¬ 375083 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 375083 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp375091 : Nat.Prime 375091 := by norm_num
theorem hc1375091 : (K28Cubic.c1 : ZMod 375091) ≠ 0 := by decide
theorem hpExp375091 : ¬ 375091 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 375091 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp375097 : Nat.Prime 375097 := by norm_num
theorem hc1375097 : (K28Cubic.c1 : ZMod 375097) ≠ 0 := by decide
theorem hpExp375097 : ¬ 375097 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 375097 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp375103 : Nat.Prime 375103 := by norm_num
theorem hc1375103 : (K28Cubic.c1 : ZMod 375103) ≠ 0 := by decide
theorem hpExp375103 : ¬ 375103 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 375103 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp375113 : Nat.Prime 375113 := by norm_num
theorem hc1375113 : (K28Cubic.c1 : ZMod 375113) ≠ 0 := by decide
theorem hpExp375113 : ¬ 375113 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 375113 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp375149 : Nat.Prime 375149 := by norm_num
theorem hc1375149 : (K28Cubic.c1 : ZMod 375149) ≠ 0 := by decide
theorem hpExp375149 : ¬ 375149 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 375149 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp375203 : Nat.Prime 375203 := by norm_num
theorem hc1375203 : (K28Cubic.c1 : ZMod 375203) ≠ 0 := by decide
theorem hpExp375203 : ¬ 375203 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 375203 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp375209 : Nat.Prime 375209 := by norm_num
theorem hc1375209 : (K28Cubic.c1 : ZMod 375209) ≠ 0 := by decide
theorem hpExp375209 : ¬ 375209 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 375209 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp375227 : Nat.Prime 375227 := by norm_num
theorem hc1375227 : (K28Cubic.c1 : ZMod 375227) ≠ 0 := by decide
theorem hpExp375227 : ¬ 375227 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 375227 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp375233 : Nat.Prime 375233 := by norm_num
theorem hc1375233 : (K28Cubic.c1 : ZMod 375233) ≠ 0 := by decide
theorem hpExp375233 : ¬ 375233 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 375233 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp375251 : Nat.Prime 375251 := by norm_num
theorem hc1375251 : (K28Cubic.c1 : ZMod 375251) ≠ 0 := by decide
theorem hpExp375251 : ¬ 375251 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 375251 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp375253 : Nat.Prime 375253 := by norm_num
theorem hc1375253 : (K28Cubic.c1 : ZMod 375253) ≠ 0 := by decide
theorem hpExp375253 : ¬ 375253 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 375253 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp375259 : Nat.Prime 375259 := by norm_num
theorem hc1375259 : (K28Cubic.c1 : ZMod 375259) ≠ 0 := by decide
theorem hpExp375259 : ¬ 375259 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 375259 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp375283 : Nat.Prime 375283 := by norm_num
theorem hc1375283 : (K28Cubic.c1 : ZMod 375283) ≠ 0 := by decide
theorem hpExp375283 : ¬ 375283 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 375283 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp375311 : Nat.Prime 375311 := by norm_num
theorem hc1375311 : (K28Cubic.c1 : ZMod 375311) ≠ 0 := by decide
theorem hpExp375311 : ¬ 375311 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 375311 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp375367 : Nat.Prime 375367 := by norm_num
theorem hc1375367 : (K28Cubic.c1 : ZMod 375367) ≠ 0 := by decide
theorem hpExp375367 : ¬ 375367 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 375367 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp375371 : Nat.Prime 375371 := by norm_num
theorem hc1375371 : (K28Cubic.c1 : ZMod 375371) ≠ 0 := by decide
theorem hpExp375371 : ¬ 375371 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 375371 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp375373 : Nat.Prime 375373 := by norm_num
theorem hc1375373 : (K28Cubic.c1 : ZMod 375373) ≠ 0 := by decide
theorem hpExp375373 : ¬ 375373 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 375373 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp375391 : Nat.Prime 375391 := by norm_num
theorem hc1375391 : (K28Cubic.c1 : ZMod 375391) ≠ 0 := by decide
theorem hpExp375391 : ¬ 375391 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 375391 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp375407 : Nat.Prime 375407 := by norm_num
theorem hc1375407 : (K28Cubic.c1 : ZMod 375407) ≠ 0 := by decide
theorem hpExp375407 : ¬ 375407 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 375407 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp375413 : Nat.Prime 375413 := by norm_num
theorem hc1375413 : (K28Cubic.c1 : ZMod 375413) ≠ 0 := by decide
theorem hpExp375413 : ¬ 375413 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 375413 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp375457 : Nat.Prime 375457 := by norm_num
theorem hc1375457 : (K28Cubic.c1 : ZMod 375457) ≠ 0 := by decide
theorem hpExp375457 : ¬ 375457 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 375457 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp375467 : Nat.Prime 375467 := by norm_num
theorem hc1375467 : (K28Cubic.c1 : ZMod 375467) ≠ 0 := by decide
theorem hpExp375467 : ¬ 375467 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 375467 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp375481 : Nat.Prime 375481 := by norm_num
theorem hc1375481 : (K28Cubic.c1 : ZMod 375481) ≠ 0 := by decide
theorem hpExp375481 : ¬ 375481 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 375481 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp375509 : Nat.Prime 375509 := by norm_num
theorem hc1375509 : (K28Cubic.c1 : ZMod 375509) ≠ 0 := by decide
theorem hpExp375509 : ¬ 375509 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 375509 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp375511 : Nat.Prime 375511 := by norm_num
theorem hc1375511 : (K28Cubic.c1 : ZMod 375511) ≠ 0 := by decide
theorem hpExp375511 : ¬ 375511 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 375511 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp375523 : Nat.Prime 375523 := by norm_num
theorem hc1375523 : (K28Cubic.c1 : ZMod 375523) ≠ 0 := by decide
theorem hpExp375523 : ¬ 375523 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 375523 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp375527 : Nat.Prime 375527 := by norm_num
theorem hc1375527 : (K28Cubic.c1 : ZMod 375527) ≠ 0 := by decide
theorem hpExp375527 : ¬ 375527 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 375527 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp375533 : Nat.Prime 375533 := by norm_num
theorem hc1375533 : (K28Cubic.c1 : ZMod 375533) ≠ 0 := by decide
theorem hpExp375533 : ¬ 375533 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 375533 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp375553 : Nat.Prime 375553 := by norm_num
theorem hc1375553 : (K28Cubic.c1 : ZMod 375553) ≠ 0 := by decide
theorem hpExp375553 : ¬ 375553 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 375553 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp375559 : Nat.Prime 375559 := by norm_num
theorem hc1375559 : (K28Cubic.c1 : ZMod 375559) ≠ 0 := by decide
theorem hpExp375559 : ¬ 375559 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 375559 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp375563 : Nat.Prime 375563 := by norm_num
theorem hc1375563 : (K28Cubic.c1 : ZMod 375563) ≠ 0 := by decide
theorem hpExp375563 : ¬ 375563 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 375563 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp375569 : Nat.Prime 375569 := by norm_num
theorem hc1375569 : (K28Cubic.c1 : ZMod 375569) ≠ 0 := by decide
theorem hpExp375569 : ¬ 375569 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 375569 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp375593 : Nat.Prime 375593 := by norm_num
theorem hc1375593 : (K28Cubic.c1 : ZMod 375593) ≠ 0 := by decide
theorem hpExp375593 : ¬ 375593 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 375593 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp375607 : Nat.Prime 375607 := by norm_num
theorem hc1375607 : (K28Cubic.c1 : ZMod 375607) ≠ 0 := by decide
theorem hpExp375607 : ¬ 375607 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 375607 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp375631 : Nat.Prime 375631 := by norm_num
theorem hc1375631 : (K28Cubic.c1 : ZMod 375631) ≠ 0 := by decide
theorem hpExp375631 : ¬ 375631 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 375631 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp375643 : Nat.Prime 375643 := by norm_num
theorem hc1375643 : (K28Cubic.c1 : ZMod 375643) ≠ 0 := by decide
theorem hpExp375643 : ¬ 375643 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 375643 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp375647 : Nat.Prime 375647 := by norm_num
theorem hc1375647 : (K28Cubic.c1 : ZMod 375647) ≠ 0 := by decide
theorem hpExp375647 : ¬ 375647 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 375647 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp375667 : Nat.Prime 375667 := by norm_num
theorem hc1375667 : (K28Cubic.c1 : ZMod 375667) ≠ 0 := by decide
theorem hpExp375667 : ¬ 375667 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 375667 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp375673 : Nat.Prime 375673 := by norm_num
theorem hc1375673 : (K28Cubic.c1 : ZMod 375673) ≠ 0 := by decide
theorem hpExp375673 : ¬ 375673 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 375673 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp375703 : Nat.Prime 375703 := by norm_num
theorem hc1375703 : (K28Cubic.c1 : ZMod 375703) ≠ 0 := by decide
theorem hpExp375703 : ¬ 375703 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 375703 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp375709 : Nat.Prime 375709 := by norm_num
theorem hc1375709 : (K28Cubic.c1 : ZMod 375709) ≠ 0 := by decide
theorem hpExp375709 : ¬ 375709 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 375709 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp375743 : Nat.Prime 375743 := by norm_num
theorem hc1375743 : (K28Cubic.c1 : ZMod 375743) ≠ 0 := by decide
theorem hpExp375743 : ¬ 375743 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 375743 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp375757 : Nat.Prime 375757 := by norm_num
theorem hc1375757 : (K28Cubic.c1 : ZMod 375757) ≠ 0 := by decide
theorem hpExp375757 : ¬ 375757 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 375757 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp375761 : Nat.Prime 375761 := by norm_num
theorem hc1375761 : (K28Cubic.c1 : ZMod 375761) ≠ 0 := by decide
theorem hpExp375761 : ¬ 375761 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 375761 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp375773 : Nat.Prime 375773 := by norm_num
theorem hc1375773 : (K28Cubic.c1 : ZMod 375773) ≠ 0 := by decide
theorem hpExp375773 : ¬ 375773 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 375773 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp375779 : Nat.Prime 375779 := by norm_num
theorem hc1375779 : (K28Cubic.c1 : ZMod 375779) ≠ 0 := by decide
theorem hpExp375779 : ¬ 375779 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 375779 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp375787 : Nat.Prime 375787 := by norm_num
theorem hc1375787 : (K28Cubic.c1 : ZMod 375787) ≠ 0 := by decide
theorem hpExp375787 : ¬ 375787 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 375787 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp375799 : Nat.Prime 375799 := by norm_num
theorem hc1375799 : (K28Cubic.c1 : ZMod 375799) ≠ 0 := by decide
theorem hpExp375799 : ¬ 375799 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 375799 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp375833 : Nat.Prime 375833 := by norm_num
theorem hc1375833 : (K28Cubic.c1 : ZMod 375833) ≠ 0 := by decide
theorem hpExp375833 : ¬ 375833 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 375833 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp375899 : Nat.Prime 375899 := by norm_num
theorem hc1375899 : (K28Cubic.c1 : ZMod 375899) ≠ 0 := by decide
theorem hpExp375899 : ¬ 375899 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 375899 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp375901 : Nat.Prime 375901 := by norm_num
theorem hc1375901 : (K28Cubic.c1 : ZMod 375901) ≠ 0 := by decide
theorem hpExp375901 : ¬ 375901 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 375901 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp375923 : Nat.Prime 375923 := by norm_num
theorem hc1375923 : (K28Cubic.c1 : ZMod 375923) ≠ 0 := by decide
theorem hpExp375923 : ¬ 375923 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 375923 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp375931 : Nat.Prime 375931 := by norm_num
theorem hc1375931 : (K28Cubic.c1 : ZMod 375931) ≠ 0 := by decide
theorem hpExp375931 : ¬ 375931 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 375931 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp375967 : Nat.Prime 375967 := by norm_num
theorem hc1375967 : (K28Cubic.c1 : ZMod 375967) ≠ 0 := by decide
theorem hpExp375967 : ¬ 375967 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 375967 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp375983 : Nat.Prime 375983 := by norm_num
theorem hc1375983 : (K28Cubic.c1 : ZMod 375983) ≠ 0 := by decide
theorem hpExp375983 : ¬ 375983 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 375983 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp376001 : Nat.Prime 376001 := by norm_num
theorem hc1376001 : (K28Cubic.c1 : ZMod 376001) ≠ 0 := by decide
theorem hpExp376001 : ¬ 376001 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 376001 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp376039 : Nat.Prime 376039 := by norm_num
theorem hc1376039 : (K28Cubic.c1 : ZMod 376039) ≠ 0 := by decide
theorem hpExp376039 : ¬ 376039 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 376039 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp376049 : Nat.Prime 376049 := by norm_num
theorem hc1376049 : (K28Cubic.c1 : ZMod 376049) ≠ 0 := by decide
theorem hpExp376049 : ¬ 376049 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 376049 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp376063 : Nat.Prime 376063 := by norm_num
theorem hc1376063 : (K28Cubic.c1 : ZMod 376063) ≠ 0 := by decide
theorem hpExp376063 : ¬ 376063 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 376063 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp376097 : Nat.Prime 376097 := by norm_num
theorem hc1376097 : (K28Cubic.c1 : ZMod 376097) ≠ 0 := by decide
theorem hpExp376097 : ¬ 376097 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 376097 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp376099 : Nat.Prime 376099 := by norm_num
theorem hc1376099 : (K28Cubic.c1 : ZMod 376099) ≠ 0 := by decide
theorem hpExp376099 : ¬ 376099 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 376099 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp376133 : Nat.Prime 376133 := by norm_num
theorem hc1376133 : (K28Cubic.c1 : ZMod 376133) ≠ 0 := by decide
theorem hpExp376133 : ¬ 376133 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 376133 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp376153 : Nat.Prime 376153 := by norm_num
theorem hc1376153 : (K28Cubic.c1 : ZMod 376153) ≠ 0 := by decide
theorem hpExp376153 : ¬ 376153 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 376153 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp376171 : Nat.Prime 376171 := by norm_num
theorem hc1376171 : (K28Cubic.c1 : ZMod 376171) ≠ 0 := by decide
theorem hpExp376171 : ¬ 376171 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 376171 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp376183 : Nat.Prime 376183 := by norm_num
theorem hc1376183 : (K28Cubic.c1 : ZMod 376183) ≠ 0 := by decide
theorem hpExp376183 : ¬ 376183 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 376183 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp376199 : Nat.Prime 376199 := by norm_num
theorem hc1376199 : (K28Cubic.c1 : ZMod 376199) ≠ 0 := by decide
theorem hpExp376199 : ¬ 376199 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 376199 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp376237 : Nat.Prime 376237 := by norm_num
theorem hc1376237 : (K28Cubic.c1 : ZMod 376237) ≠ 0 := by decide
theorem hpExp376237 : ¬ 376237 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 376237 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp376291 : Nat.Prime 376291 := by norm_num
theorem hc1376291 : (K28Cubic.c1 : ZMod 376291) ≠ 0 := by decide
theorem hpExp376291 : ¬ 376291 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 376291 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp376297 : Nat.Prime 376297 := by norm_num
theorem hc1376297 : (K28Cubic.c1 : ZMod 376297) ≠ 0 := by decide
theorem hpExp376297 : ¬ 376297 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 376297 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp376307 : Nat.Prime 376307 := by norm_num
theorem hc1376307 : (K28Cubic.c1 : ZMod 376307) ≠ 0 := by decide
theorem hpExp376307 : ¬ 376307 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 376307 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp376373 : Nat.Prime 376373 := by norm_num
theorem hc1376373 : (K28Cubic.c1 : ZMod 376373) ≠ 0 := by decide
theorem hpExp376373 : ¬ 376373 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 376373 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp376393 : Nat.Prime 376393 := by norm_num
theorem hc1376393 : (K28Cubic.c1 : ZMod 376393) ≠ 0 := by decide
theorem hpExp376393 : ¬ 376393 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 376393 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp376399 : Nat.Prime 376399 := by norm_num
theorem hc1376399 : (K28Cubic.c1 : ZMod 376399) ≠ 0 := by decide
theorem hpExp376399 : ¬ 376399 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 376399 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp376417 : Nat.Prime 376417 := by norm_num
theorem hc1376417 : (K28Cubic.c1 : ZMod 376417) ≠ 0 := by decide
theorem hpExp376417 : ¬ 376417 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 376417 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp376463 : Nat.Prime 376463 := by norm_num
theorem hc1376463 : (K28Cubic.c1 : ZMod 376463) ≠ 0 := by decide
theorem hpExp376463 : ¬ 376463 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 376463 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp376469 : Nat.Prime 376469 := by norm_num
theorem hc1376469 : (K28Cubic.c1 : ZMod 376469) ≠ 0 := by decide
theorem hpExp376469 : ¬ 376469 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 376469 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp376471 : Nat.Prime 376471 := by norm_num
theorem hc1376471 : (K28Cubic.c1 : ZMod 376471) ≠ 0 := by decide
theorem hpExp376471 : ¬ 376471 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 376471 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp376483 : Nat.Prime 376483 := by norm_num
theorem hc1376483 : (K28Cubic.c1 : ZMod 376483) ≠ 0 := by decide
theorem hpExp376483 : ¬ 376483 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 376483 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp376501 : Nat.Prime 376501 := by norm_num
theorem hc1376501 : (K28Cubic.c1 : ZMod 376501) ≠ 0 := by decide
theorem hpExp376501 : ¬ 376501 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 376501 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp376511 : Nat.Prime 376511 := by norm_num
theorem hc1376511 : (K28Cubic.c1 : ZMod 376511) ≠ 0 := by decide
theorem hpExp376511 : ¬ 376511 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 376511 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp376529 : Nat.Prime 376529 := by norm_num
theorem hc1376529 : (K28Cubic.c1 : ZMod 376529) ≠ 0 := by decide
theorem hpExp376529 : ¬ 376529 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 376529 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp376531 : Nat.Prime 376531 := by norm_num
theorem hc1376531 : (K28Cubic.c1 : ZMod 376531) ≠ 0 := by decide
theorem hpExp376531 : ¬ 376531 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 376531 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp376547 : Nat.Prime 376547 := by norm_num
theorem hc1376547 : (K28Cubic.c1 : ZMod 376547) ≠ 0 := by decide
theorem hpExp376547 : ¬ 376547 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 376547 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp376573 : Nat.Prime 376573 := by norm_num
theorem hc1376573 : (K28Cubic.c1 : ZMod 376573) ≠ 0 := by decide
theorem hpExp376573 : ¬ 376573 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 376573 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp376577 : Nat.Prime 376577 := by norm_num
theorem hc1376577 : (K28Cubic.c1 : ZMod 376577) ≠ 0 := by decide
theorem hpExp376577 : ¬ 376577 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 376577 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp376589 : Nat.Prime 376589 := by norm_num
theorem hc1376589 : (K28Cubic.c1 : ZMod 376589) ≠ 0 := by decide
theorem hpExp376589 : ¬ 376589 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 376589 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp376603 : Nat.Prime 376603 := by norm_num
theorem hc1376603 : (K28Cubic.c1 : ZMod 376603) ≠ 0 := by decide
theorem hpExp376603 : ¬ 376603 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 376603 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp376609 : Nat.Prime 376609 := by norm_num
theorem hc1376609 : (K28Cubic.c1 : ZMod 376609) ≠ 0 := by decide
theorem hpExp376609 : ¬ 376609 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 376609 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp376699 : Nat.Prime 376699 := by norm_num
theorem hc1376699 : (K28Cubic.c1 : ZMod 376699) ≠ 0 := by decide
theorem hpExp376699 : ¬ 376699 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 376699 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp376709 : Nat.Prime 376709 := by norm_num
theorem hc1376709 : (K28Cubic.c1 : ZMod 376709) ≠ 0 := by decide
theorem hpExp376709 : ¬ 376709 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 376709 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp376721 : Nat.Prime 376721 := by norm_num
theorem hc1376721 : (K28Cubic.c1 : ZMod 376721) ≠ 0 := by decide
theorem hpExp376721 : ¬ 376721 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 376721 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp376729 : Nat.Prime 376729 := by norm_num
theorem hc1376729 : (K28Cubic.c1 : ZMod 376729) ≠ 0 := by decide
theorem hpExp376729 : ¬ 376729 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 376729 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp376757 : Nat.Prime 376757 := by norm_num
theorem hc1376757 : (K28Cubic.c1 : ZMod 376757) ≠ 0 := by decide
theorem hpExp376757 : ¬ 376757 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 376757 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp376769 : Nat.Prime 376769 := by norm_num
theorem hc1376769 : (K28Cubic.c1 : ZMod 376769) ≠ 0 := by decide
theorem hpExp376769 : ¬ 376769 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 376769 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp376787 : Nat.Prime 376787 := by norm_num
theorem hc1376787 : (K28Cubic.c1 : ZMod 376787) ≠ 0 := by decide
theorem hpExp376787 : ¬ 376787 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 376787 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp376793 : Nat.Prime 376793 := by norm_num
theorem hc1376793 : (K28Cubic.c1 : ZMod 376793) ≠ 0 := by decide
theorem hpExp376793 : ¬ 376793 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 376793 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block31744

/-- Raw-root certificates 31744 through 31999; original columns are stored explicitly. -/
def cert31744 : Fin 256 → RootCert := ![
  { original := ⟨31761, by norm_num⟩, p := 373453, hp := Block31744.hp373453, r := 295920, t := 3057, hrt := by decide, hc1 := Block31744.hc1373453, hpExp := Block31744.hpExp373453, ht := by decide },
  { original := ⟨31762, by norm_num⟩, p := 373459, hp := Block31744.hp373459, r := 77578, t := 86170, hrt := by decide, hc1 := Block31744.hc1373459, hpExp := Block31744.hpExp373459, ht := by decide },
  { original := ⟨31763, by norm_num⟩, p := 373463, hp := Block31744.hp373463, r := 9970, t := 104797, hrt := by decide, hc1 := Block31744.hc1373463, hpExp := Block31744.hpExp373463, ht := by decide },
  { original := ⟨31764, by norm_num⟩, p := 373487, hp := Block31744.hp373487, r := 39614, t := 337216, hrt := by decide, hc1 := Block31744.hc1373487, hpExp := Block31744.hpExp373487, ht := by decide },
  { original := ⟨31765, by norm_num⟩, p := 373487, hp := Block31744.hp373487, r := 199362, t := 53790, hrt := by decide, hc1 := Block31744.hc1373487, hpExp := Block31744.hpExp373487, ht := by decide },
  { original := ⟨31766, by norm_num⟩, p := 373487, hp := Block31744.hp373487, r := 242519, t := 355968, hrt := by decide, hc1 := Block31744.hc1373487, hpExp := Block31744.hpExp373487, ht := by decide },
  { original := ⟨31767, by norm_num⟩, p := 373489, hp := Block31744.hp373489, r := 347326, t := 344967, hrt := by decide, hc1 := Block31744.hc1373489, hpExp := Block31744.hpExp373489, ht := by decide },
  { original := ⟨31768, by norm_num⟩, p := 373501, hp := Block31744.hp373501, r := 142885, t := 282508, hrt := by decide, hc1 := Block31744.hc1373501, hpExp := Block31744.hpExp373501, ht := by decide },
  { original := ⟨31769, by norm_num⟩, p := 373517, hp := Block31744.hp373517, r := 335959, t := 265624, hrt := by decide, hc1 := Block31744.hc1373517, hpExp := Block31744.hpExp373517, ht := by decide },
  { original := ⟨31770, by norm_num⟩, p := 373553, hp := Block31744.hp373553, r := 26589, t := 200655, hrt := by decide, hc1 := Block31744.hc1373553, hpExp := Block31744.hpExp373553, ht := by decide },
  { original := ⟨31771, by norm_num⟩, p := 373561, hp := Block31744.hp373561, r := 49750, t := 114874, hrt := by decide, hc1 := Block31744.hc1373561, hpExp := Block31744.hpExp373561, ht := by decide },
  { original := ⟨31772, by norm_num⟩, p := 373567, hp := Block31744.hp373567, r := 42258, t := 123967, hrt := by decide, hc1 := Block31744.hc1373567, hpExp := Block31744.hpExp373567, ht := by decide },
  { original := ⟨31773, by norm_num⟩, p := 373613, hp := Block31744.hp373613, r := 222451, t := 101108, hrt := by decide, hc1 := Block31744.hc1373613, hpExp := Block31744.hpExp373613, ht := by decide },
  { original := ⟨31774, by norm_num⟩, p := 373621, hp := Block31744.hp373621, r := 24091, t := 172884, hrt := by decide, hc1 := Block31744.hc1373621, hpExp := Block31744.hpExp373621, ht := by decide },
  { original := ⟨31775, by norm_num⟩, p := 373631, hp := Block31744.hp373631, r := 46692, t := 100382, hrt := by decide, hc1 := Block31744.hc1373631, hpExp := Block31744.hpExp373631, ht := by decide },
  { original := ⟨31776, by norm_num⟩, p := 373631, hp := Block31744.hp373631, r := 92327, t := 240092, hrt := by decide, hc1 := Block31744.hc1373631, hpExp := Block31744.hpExp373631, ht := by decide },
  { original := ⟨31777, by norm_num⟩, p := 373631, hp := Block31744.hp373631, r := 207805, t := 33157, hrt := by decide, hc1 := Block31744.hc1373631, hpExp := Block31744.hpExp373631, ht := by decide },
  { original := ⟨31778, by norm_num⟩, p := 373657, hp := Block31744.hp373657, r := 212447, t := 147715, hrt := by decide, hc1 := Block31744.hc1373657, hpExp := Block31744.hpExp373657, ht := by decide },
  { original := ⟨31779, by norm_num⟩, p := 373661, hp := Block31744.hp373661, r := 231751, t := 332876, hrt := by decide, hc1 := Block31744.hc1373661, hpExp := Block31744.hpExp373661, ht := by decide },
  { original := ⟨31780, by norm_num⟩, p := 373669, hp := Block31744.hp373669, r := 23432, t := 354556, hrt := by decide, hc1 := Block31744.hc1373669, hpExp := Block31744.hpExp373669, ht := by decide },
  { original := ⟨31781, by norm_num⟩, p := 373693, hp := Block31744.hp373693, r := 128446, t := 340354, hrt := by decide, hc1 := Block31744.hc1373693, hpExp := Block31744.hpExp373693, ht := by decide },
  { original := ⟨31782, by norm_num⟩, p := 373717, hp := Block31744.hp373717, r := 191760, t := 271431, hrt := by decide, hc1 := Block31744.hc1373717, hpExp := Block31744.hpExp373717, ht := by decide },
  { original := ⟨31783, by norm_num⟩, p := 373757, hp := Block31744.hp373757, r := 79681, t := 193068, hrt := by decide, hc1 := Block31744.hc1373757, hpExp := Block31744.hpExp373757, ht := by decide },
  { original := ⟨31784, by norm_num⟩, p := 373777, hp := Block31744.hp373777, r := 212613, t := 64444, hrt := by decide, hc1 := Block31744.hc1373777, hpExp := Block31744.hpExp373777, ht := by decide },
  { original := ⟨31785, by norm_num⟩, p := 373823, hp := Block31744.hp373823, r := 848, t := 320458, hrt := by decide, hc1 := Block31744.hc1373823, hpExp := Block31744.hpExp373823, ht := by decide },
  { original := ⟨31786, by norm_num⟩, p := 373837, hp := Block31744.hp373837, r := 110481, t := 232139, hrt := by decide, hc1 := Block31744.hc1373837, hpExp := Block31744.hpExp373837, ht := by decide },
  { original := ⟨31787, by norm_num⟩, p := 373837, hp := Block31744.hp373837, r := 139388, t := 10954, hrt := by decide, hc1 := Block31744.hc1373837, hpExp := Block31744.hpExp373837, ht := by decide },
  { original := ⟨31788, by norm_num⟩, p := 373837, hp := Block31744.hp373837, r := 355926, t := 130744, hrt := by decide, hc1 := Block31744.hc1373837, hpExp := Block31744.hpExp373837, ht := by decide },
  { original := ⟨31789, by norm_num⟩, p := 373859, hp := Block31744.hp373859, r := 170013, t := 267321, hrt := by decide, hc1 := Block31744.hc1373859, hpExp := Block31744.hpExp373859, ht := by decide },
  { original := ⟨31790, by norm_num⟩, p := 373861, hp := Block31744.hp373861, r := 15599, t := 289288, hrt := by decide, hc1 := Block31744.hc1373861, hpExp := Block31744.hpExp373861, ht := by decide },
  { original := ⟨31791, by norm_num⟩, p := 373861, hp := Block31744.hp373861, r := 41472, t := 264065, hrt := by decide, hc1 := Block31744.hc1373861, hpExp := Block31744.hpExp373861, ht := by decide },
  { original := ⟨31792, by norm_num⟩, p := 373861, hp := Block31744.hp373861, r := 171334, t := 194369, hrt := by decide, hc1 := Block31744.hc1373861, hpExp := Block31744.hpExp373861, ht := by decide },
  { original := ⟨31793, by norm_num⟩, p := 373903, hp := Block31744.hp373903, r := 15758, t := 40617, hrt := by decide, hc1 := Block31744.hc1373903, hpExp := Block31744.hpExp373903, ht := by decide },
  { original := ⟨31794, by norm_num⟩, p := 373903, hp := Block31744.hp373903, r := 72787, t := 96501, hrt := by decide, hc1 := Block31744.hc1373903, hpExp := Block31744.hpExp373903, ht := by decide },
  { original := ⟨31795, by norm_num⟩, p := 373903, hp := Block31744.hp373903, r := 180886, t := 236785, hrt := by decide, hc1 := Block31744.hc1373903, hpExp := Block31744.hpExp373903, ht := by decide },
  { original := ⟨31796, by norm_num⟩, p := 373909, hp := Block31744.hp373909, r := 4183, t := 101800, hrt := by decide, hc1 := Block31744.hc1373909, hpExp := Block31744.hpExp373909, ht := by decide },
  { original := ⟨31797, by norm_num⟩, p := 373943, hp := Block31744.hp373943, r := 152568, t := 65782, hrt := by decide, hc1 := Block31744.hc1373943, hpExp := Block31744.hpExp373943, ht := by decide },
  { original := ⟨31798, by norm_num⟩, p := 373963, hp := Block31744.hp373963, r := 200003, t := 247130, hrt := by decide, hc1 := Block31744.hc1373963, hpExp := Block31744.hpExp373963, ht := by decide },
  { original := ⟨31799, by norm_num⟩, p := 373987, hp := Block31744.hp373987, r := 62410, t := 49992, hrt := by decide, hc1 := Block31744.hc1373987, hpExp := Block31744.hpExp373987, ht := by decide },
  { original := ⟨31800, by norm_num⟩, p := 373999, hp := Block31744.hp373999, r := 165447, t := 124369, hrt := by decide, hc1 := Block31744.hc1373999, hpExp := Block31744.hpExp373999, ht := by decide },
  { original := ⟨31801, by norm_num⟩, p := 374029, hp := Block31744.hp374029, r := 332068, t := 122710, hrt := by decide, hc1 := Block31744.hc1374029, hpExp := Block31744.hpExp374029, ht := by decide },
  { original := ⟨31802, by norm_num⟩, p := 374047, hp := Block31744.hp374047, r := 110348, t := 10351, hrt := by decide, hc1 := Block31744.hc1374047, hpExp := Block31744.hpExp374047, ht := by decide },
  { original := ⟨31803, by norm_num⟩, p := 374069, hp := Block31744.hp374069, r := 83004, t := 234712, hrt := by decide, hc1 := Block31744.hc1374069, hpExp := Block31744.hpExp374069, ht := by decide },
  { original := ⟨31804, by norm_num⟩, p := 374083, hp := Block31744.hp374083, r := 260883, t := 294556, hrt := by decide, hc1 := Block31744.hc1374083, hpExp := Block31744.hpExp374083, ht := by decide },
  { original := ⟨31805, by norm_num⟩, p := 374089, hp := Block31744.hp374089, r := 334952, t := 271525, hrt := by decide, hc1 := Block31744.hc1374089, hpExp := Block31744.hpExp374089, ht := by decide },
  { original := ⟨31806, by norm_num⟩, p := 374093, hp := Block31744.hp374093, r := 179163, t := 36878, hrt := by decide, hc1 := Block31744.hc1374093, hpExp := Block31744.hpExp374093, ht := by decide },
  { original := ⟨31807, by norm_num⟩, p := 374111, hp := Block31744.hp374111, r := 114003, t := 228761, hrt := by decide, hc1 := Block31744.hc1374111, hpExp := Block31744.hpExp374111, ht := by decide },
  { original := ⟨31808, by norm_num⟩, p := 374123, hp := Block31744.hp374123, r := 278973, t := 158705, hrt := by decide, hc1 := Block31744.hc1374123, hpExp := Block31744.hpExp374123, ht := by decide },
  { original := ⟨31809, by norm_num⟩, p := 374123, hp := Block31744.hp374123, r := 322434, t := 287736, hrt := by decide, hc1 := Block31744.hc1374123, hpExp := Block31744.hpExp374123, ht := by decide },
  { original := ⟨31810, by norm_num⟩, p := 374123, hp := Block31744.hp374123, r := 355724, t := 301805, hrt := by decide, hc1 := Block31744.hc1374123, hpExp := Block31744.hpExp374123, ht := by decide },
  { original := ⟨31811, by norm_num⟩, p := 374149, hp := Block31744.hp374149, r := 197551, t := 75844, hrt := by decide, hc1 := Block31744.hc1374149, hpExp := Block31744.hpExp374149, ht := by decide },
  { original := ⟨31812, by norm_num⟩, p := 374159, hp := Block31744.hp374159, r := 2681, t := 271676, hrt := by decide, hc1 := Block31744.hc1374159, hpExp := Block31744.hpExp374159, ht := by decide },
  { original := ⟨31813, by norm_num⟩, p := 374159, hp := Block31744.hp374159, r := 88252, t := 135512, hrt := by decide, hc1 := Block31744.hc1374159, hpExp := Block31744.hpExp374159, ht := by decide },
  { original := ⟨31814, by norm_num⟩, p := 374159, hp := Block31744.hp374159, r := 247058, t := 341130, hrt := by decide, hc1 := Block31744.hc1374159, hpExp := Block31744.hpExp374159, ht := by decide },
  { original := ⟨31815, by norm_num⟩, p := 374177, hp := Block31744.hp374177, r := 261186, t := 332342, hrt := by decide, hc1 := Block31744.hc1374177, hpExp := Block31744.hpExp374177, ht := by decide },
  { original := ⟨31816, by norm_num⟩, p := 374177, hp := Block31744.hp374177, r := 322543, t := 61473, hrt := by decide, hc1 := Block31744.hc1374177, hpExp := Block31744.hpExp374177, ht := by decide },
  { original := ⟨31817, by norm_num⟩, p := 374177, hp := Block31744.hp374177, r := 369174, t := 354539, hrt := by decide, hc1 := Block31744.hc1374177, hpExp := Block31744.hpExp374177, ht := by decide },
  { original := ⟨31818, by norm_num⟩, p := 374203, hp := Block31744.hp374203, r := 192123, t := 179374, hrt := by decide, hc1 := Block31744.hc1374203, hpExp := Block31744.hpExp374203, ht := by decide },
  { original := ⟨31819, by norm_num⟩, p := 374291, hp := Block31744.hp374291, r := 241894, t := 85972, hrt := by decide, hc1 := Block31744.hc1374291, hpExp := Block31744.hpExp374291, ht := by decide },
  { original := ⟨31820, by norm_num⟩, p := 374293, hp := Block31744.hp374293, r := 48343, t := 82749, hrt := by decide, hc1 := Block31744.hc1374293, hpExp := Block31744.hpExp374293, ht := by decide },
  { original := ⟨31821, by norm_num⟩, p := 374299, hp := Block31744.hp374299, r := 167877, t := 138125, hrt := by decide, hc1 := Block31744.hc1374299, hpExp := Block31744.hpExp374299, ht := by decide },
  { original := ⟨31822, by norm_num⟩, p := 374317, hp := Block31744.hp374317, r := 120066, t := 209818, hrt := by decide, hc1 := Block31744.hc1374317, hpExp := Block31744.hpExp374317, ht := by decide },
  { original := ⟨31823, by norm_num⟩, p := 374351, hp := Block31744.hp374351, r := 83911, t := 348520, hrt := by decide, hc1 := Block31744.hc1374351, hpExp := Block31744.hpExp374351, ht := by decide },
  { original := ⟨31824, by norm_num⟩, p := 374389, hp := Block31744.hp374389, r := 169264, t := 123503, hrt := by decide, hc1 := Block31744.hc1374389, hpExp := Block31744.hpExp374389, ht := by decide },
  { original := ⟨31825, by norm_num⟩, p := 374389, hp := Block31744.hp374389, r := 268585, t := 82537, hrt := by decide, hc1 := Block31744.hc1374389, hpExp := Block31744.hpExp374389, ht := by decide },
  { original := ⟨31826, by norm_num⟩, p := 374389, hp := Block31744.hp374389, r := 337430, t := 168349, hrt := by decide, hc1 := Block31744.hc1374389, hpExp := Block31744.hpExp374389, ht := by decide },
  { original := ⟨31827, by norm_num⟩, p := 374441, hp := Block31744.hp374441, r := 42324, t := 32129, hrt := by decide, hc1 := Block31744.hc1374441, hpExp := Block31744.hpExp374441, ht := by decide },
  { original := ⟨31828, by norm_num⟩, p := 374447, hp := Block31744.hp374447, r := 31761, t := 10533, hrt := by decide, hc1 := Block31744.hc1374447, hpExp := Block31744.hpExp374447, ht := by decide },
  { original := ⟨31829, by norm_num⟩, p := 374447, hp := Block31744.hp374447, r := 344716, t := 307078, hrt := by decide, hc1 := Block31744.hc1374447, hpExp := Block31744.hpExp374447, ht := by decide },
  { original := ⟨31830, by norm_num⟩, p := 374447, hp := Block31744.hp374447, r := 345269, t := 56836, hrt := by decide, hc1 := Block31744.hc1374447, hpExp := Block31744.hpExp374447, ht := by decide },
  { original := ⟨31831, by norm_num⟩, p := 374461, hp := Block31744.hp374461, r := 307552, t := 129623, hrt := by decide, hc1 := Block31744.hc1374461, hpExp := Block31744.hpExp374461, ht := by decide },
  { original := ⟨31832, by norm_num⟩, p := 374483, hp := Block31744.hp374483, r := 194048, t := 114847, hrt := by decide, hc1 := Block31744.hc1374483, hpExp := Block31744.hpExp374483, ht := by decide },
  { original := ⟨31833, by norm_num⟩, p := 374501, hp := Block31744.hp374501, r := 367387, t := 80987, hrt := by decide, hc1 := Block31744.hc1374501, hpExp := Block31744.hpExp374501, ht := by decide },
  { original := ⟨31834, by norm_num⟩, p := 374531, hp := Block31744.hp374531, r := 252322, t := 138542, hrt := by decide, hc1 := Block31744.hc1374531, hpExp := Block31744.hpExp374531, ht := by decide },
  { original := ⟨31835, by norm_num⟩, p := 374537, hp := Block31744.hp374537, r := 61097, t := 17984, hrt := by decide, hc1 := Block31744.hc1374537, hpExp := Block31744.hpExp374537, ht := by decide },
  { original := ⟨31836, by norm_num⟩, p := 374557, hp := Block31744.hp374557, r := 306473, t := 89797, hrt := by decide, hc1 := Block31744.hc1374557, hpExp := Block31744.hpExp374557, ht := by decide },
  { original := ⟨31837, by norm_num⟩, p := 374587, hp := Block31744.hp374587, r := 196534, t := 171193, hrt := by decide, hc1 := Block31744.hc1374587, hpExp := Block31744.hpExp374587, ht := by decide },
  { original := ⟨31838, by norm_num⟩, p := 374639, hp := Block31744.hp374639, r := 201152, t := 280214, hrt := by decide, hc1 := Block31744.hc1374639, hpExp := Block31744.hpExp374639, ht := by decide },
  { original := ⟨31839, by norm_num⟩, p := 374639, hp := Block31744.hp374639, r := 301142, t := 278371, hrt := by decide, hc1 := Block31744.hc1374639, hpExp := Block31744.hpExp374639, ht := by decide },
  { original := ⟨31840, by norm_num⟩, p := 374639, hp := Block31744.hp374639, r := 351959, t := 190693, hrt := by decide, hc1 := Block31744.hc1374639, hpExp := Block31744.hpExp374639, ht := by decide },
  { original := ⟨31841, by norm_num⟩, p := 374653, hp := Block31744.hp374653, r := 234179, t := 328455, hrt := by decide, hc1 := Block31744.hc1374653, hpExp := Block31744.hpExp374653, ht := by decide },
  { original := ⟨31842, by norm_num⟩, p := 374669, hp := Block31744.hp374669, r := 341985, t := 37460, hrt := by decide, hc1 := Block31744.hc1374669, hpExp := Block31744.hpExp374669, ht := by decide },
  { original := ⟨31843, by norm_num⟩, p := 374677, hp := Block31744.hp374677, r := 106416, t := 219440, hrt := by decide, hc1 := Block31744.hc1374677, hpExp := Block31744.hpExp374677, ht := by decide },
  { original := ⟨31844, by norm_num⟩, p := 374687, hp := Block31744.hp374687, r := 9667, t := 44011, hrt := by decide, hc1 := Block31744.hc1374687, hpExp := Block31744.hpExp374687, ht := by decide },
  { original := ⟨31845, by norm_num⟩, p := 374701, hp := Block31744.hp374701, r := 102382, t := 289090, hrt := by decide, hc1 := Block31744.hc1374701, hpExp := Block31744.hpExp374701, ht := by decide },
  { original := ⟨31846, by norm_num⟩, p := 374741, hp := Block31744.hp374741, r := 340380, t := 259216, hrt := by decide, hc1 := Block31744.hc1374741, hpExp := Block31744.hpExp374741, ht := by decide },
  { original := ⟨31847, by norm_num⟩, p := 374753, hp := Block31744.hp374753, r := 72468, t := 182243, hrt := by decide, hc1 := Block31744.hc1374753, hpExp := Block31744.hpExp374753, ht := by decide },
  { original := ⟨31848, by norm_num⟩, p := 374761, hp := Block31744.hp374761, r := 265061, t := 52586, hrt := by decide, hc1 := Block31744.hc1374761, hpExp := Block31744.hpExp374761, ht := by decide },
  { original := ⟨31849, by norm_num⟩, p := 374771, hp := Block31744.hp374771, r := 115222, t := 290370, hrt := by decide, hc1 := Block31744.hc1374771, hpExp := Block31744.hpExp374771, ht := by decide },
  { original := ⟨31850, by norm_num⟩, p := 374771, hp := Block31744.hp374771, r := 259789, t := 137058, hrt := by decide, hc1 := Block31744.hc1374771, hpExp := Block31744.hpExp374771, ht := by decide },
  { original := ⟨31851, by norm_num⟩, p := 374771, hp := Block31744.hp374771, r := 278893, t := 322114, hrt := by decide, hc1 := Block31744.hc1374771, hpExp := Block31744.hpExp374771, ht := by decide },
  { original := ⟨31852, by norm_num⟩, p := 374783, hp := Block31744.hp374783, r := 224772, t := 360200, hrt := by decide, hc1 := Block31744.hc1374783, hpExp := Block31744.hpExp374783, ht := by decide },
  { original := ⟨31853, by norm_num⟩, p := 374789, hp := Block31744.hp374789, r := 21741, t := 284681, hrt := by decide, hc1 := Block31744.hc1374789, hpExp := Block31744.hpExp374789, ht := by decide },
  { original := ⟨31854, by norm_num⟩, p := 374797, hp := Block31744.hp374797, r := 362781, t := 197642, hrt := by decide, hc1 := Block31744.hc1374797, hpExp := Block31744.hpExp374797, ht := by decide },
  { original := ⟨31855, by norm_num⟩, p := 374807, hp := Block31744.hp374807, r := 202407, t := 13152, hrt := by decide, hc1 := Block31744.hc1374807, hpExp := Block31744.hpExp374807, ht := by decide },
  { original := ⟨31856, by norm_num⟩, p := 374819, hp := Block31744.hp374819, r := 142719, t := 89555, hrt := by decide, hc1 := Block31744.hc1374819, hpExp := Block31744.hpExp374819, ht := by decide },
  { original := ⟨31857, by norm_num⟩, p := 374819, hp := Block31744.hp374819, r := 162247, t := 84556, hrt := by decide, hc1 := Block31744.hc1374819, hpExp := Block31744.hpExp374819, ht := by decide },
  { original := ⟨31858, by norm_num⟩, p := 374819, hp := Block31744.hp374819, r := 323789, t := 200708, hrt := by decide, hc1 := Block31744.hc1374819, hpExp := Block31744.hpExp374819, ht := by decide },
  { original := ⟨31859, by norm_num⟩, p := 374837, hp := Block31744.hp374837, r := 5920, t := 40416, hrt := by decide, hc1 := Block31744.hc1374837, hpExp := Block31744.hpExp374837, ht := by decide },
  { original := ⟨31860, by norm_num⟩, p := 374839, hp := Block31744.hp374839, r := 14421, t := 230621, hrt := by decide, hc1 := Block31744.hc1374839, hpExp := Block31744.hpExp374839, ht := by decide },
  { original := ⟨31861, by norm_num⟩, p := 374849, hp := Block31744.hp374849, r := 356293, t := 184354, hrt := by decide, hc1 := Block31744.hc1374849, hpExp := Block31744.hpExp374849, ht := by decide },
  { original := ⟨31862, by norm_num⟩, p := 374879, hp := Block31744.hp374879, r := 145911, t := 67369, hrt := by decide, hc1 := Block31744.hc1374879, hpExp := Block31744.hpExp374879, ht := by decide },
  { original := ⟨31863, by norm_num⟩, p := 374887, hp := Block31744.hp374887, r := 117986, t := 91079, hrt := by decide, hc1 := Block31744.hc1374887, hpExp := Block31744.hpExp374887, ht := by decide },
  { original := ⟨31864, by norm_num⟩, p := 374893, hp := Block31744.hp374893, r := 66915, t := 242819, hrt := by decide, hc1 := Block31744.hc1374893, hpExp := Block31744.hpExp374893, ht := by decide },
  { original := ⟨31865, by norm_num⟩, p := 374903, hp := Block31744.hp374903, r := 366625, t := 313219, hrt := by decide, hc1 := Block31744.hc1374903, hpExp := Block31744.hpExp374903, ht := by decide },
  { original := ⟨31866, by norm_num⟩, p := 374909, hp := Block31744.hp374909, r := 187875, t := 163605, hrt := by decide, hc1 := Block31744.hc1374909, hpExp := Block31744.hpExp374909, ht := by decide },
  { original := ⟨31867, by norm_num⟩, p := 374953, hp := Block31744.hp374953, r := 53317, t := 210220, hrt := by decide, hc1 := Block31744.hc1374953, hpExp := Block31744.hpExp374953, ht := by decide },
  { original := ⟨31868, by norm_num⟩, p := 374953, hp := Block31744.hp374953, r := 56245, t := 120972, hrt := by decide, hc1 := Block31744.hc1374953, hpExp := Block31744.hpExp374953, ht := by decide },
  { original := ⟨31869, by norm_num⟩, p := 374953, hp := Block31744.hp374953, r := 144618, t := 43761, hrt := by decide, hc1 := Block31744.hc1374953, hpExp := Block31744.hpExp374953, ht := by decide },
  { original := ⟨31870, by norm_num⟩, p := 374977, hp := Block31744.hp374977, r := 362812, t := 126134, hrt := by decide, hc1 := Block31744.hc1374977, hpExp := Block31744.hpExp374977, ht := by decide },
  { original := ⟨31871, by norm_num⟩, p := 374981, hp := Block31744.hp374981, r := 18410, t := 95629, hrt := by decide, hc1 := Block31744.hc1374981, hpExp := Block31744.hpExp374981, ht := by decide },
  { original := ⟨31872, by norm_num⟩, p := 374993, hp := Block31744.hp374993, r := 127870, t := 359583, hrt := by decide, hc1 := Block31744.hc1374993, hpExp := Block31744.hpExp374993, ht := by decide },
  { original := ⟨31873, by norm_num⟩, p := 375019, hp := Block31744.hp375019, r := 13332, t := 83531, hrt := by decide, hc1 := Block31744.hc1375019, hpExp := Block31744.hpExp375019, ht := by decide },
  { original := ⟨31874, by norm_num⟩, p := 375029, hp := Block31744.hp375029, r := 140930, t := 244927, hrt := by decide, hc1 := Block31744.hc1375029, hpExp := Block31744.hpExp375029, ht := by decide },
  { original := ⟨31875, by norm_num⟩, p := 375029, hp := Block31744.hp375029, r := 239533, t := 307591, hrt := by decide, hc1 := Block31744.hc1375029, hpExp := Block31744.hpExp375029, ht := by decide },
  { original := ⟨31876, by norm_num⟩, p := 375029, hp := Block31744.hp375029, r := 345046, t := 197540, hrt := by decide, hc1 := Block31744.hc1375029, hpExp := Block31744.hpExp375029, ht := by decide },
  { original := ⟨31877, by norm_num⟩, p := 375083, hp := Block31744.hp375083, r := 294759, t := 20060, hrt := by decide, hc1 := Block31744.hc1375083, hpExp := Block31744.hpExp375083, ht := by decide },
  { original := ⟨31878, by norm_num⟩, p := 375091, hp := Block31744.hp375091, r := 115742, t := 270318, hrt := by decide, hc1 := Block31744.hc1375091, hpExp := Block31744.hpExp375091, ht := by decide },
  { original := ⟨31879, by norm_num⟩, p := 375097, hp := Block31744.hp375097, r := 193354, t := 316782, hrt := by decide, hc1 := Block31744.hc1375097, hpExp := Block31744.hpExp375097, ht := by decide },
  { original := ⟨31880, by norm_num⟩, p := 375103, hp := Block31744.hp375103, r := 31450, t := 129515, hrt := by decide, hc1 := Block31744.hc1375103, hpExp := Block31744.hpExp375103, ht := by decide },
  { original := ⟨31881, by norm_num⟩, p := 375103, hp := Block31744.hp375103, r := 51948, t := 184517, hrt := by decide, hc1 := Block31744.hc1375103, hpExp := Block31744.hpExp375103, ht := by decide },
  { original := ⟨31882, by norm_num⟩, p := 375103, hp := Block31744.hp375103, r := 363805, t := 61071, hrt := by decide, hc1 := Block31744.hc1375103, hpExp := Block31744.hpExp375103, ht := by decide },
  { original := ⟨31883, by norm_num⟩, p := 375113, hp := Block31744.hp375113, r := 120129, t := 256180, hrt := by decide, hc1 := Block31744.hc1375113, hpExp := Block31744.hpExp375113, ht := by decide },
  { original := ⟨31884, by norm_num⟩, p := 375149, hp := Block31744.hp375149, r := 157217, t := 41448, hrt := by decide, hc1 := Block31744.hc1375149, hpExp := Block31744.hpExp375149, ht := by decide },
  { original := ⟨31885, by norm_num⟩, p := 375203, hp := Block31744.hp375203, r := 149791, t := 278572, hrt := by decide, hc1 := Block31744.hc1375203, hpExp := Block31744.hpExp375203, ht := by decide },
  { original := ⟨31886, by norm_num⟩, p := 375209, hp := Block31744.hp375209, r := 2093, t := 46776, hrt := by decide, hc1 := Block31744.hc1375209, hpExp := Block31744.hpExp375209, ht := by decide },
  { original := ⟨31887, by norm_num⟩, p := 375227, hp := Block31744.hp375227, r := 200763, t := 121333, hrt := by decide, hc1 := Block31744.hc1375227, hpExp := Block31744.hpExp375227, ht := by decide },
  { original := ⟨31888, by norm_num⟩, p := 375233, hp := Block31744.hp375233, r := 256055, t := 96789, hrt := by decide, hc1 := Block31744.hc1375233, hpExp := Block31744.hpExp375233, ht := by decide },
  { original := ⟨31889, by norm_num⟩, p := 375251, hp := Block31744.hp375251, r := 43395, t := 244769, hrt := by decide, hc1 := Block31744.hc1375251, hpExp := Block31744.hpExp375251, ht := by decide },
  { original := ⟨31890, by norm_num⟩, p := 375253, hp := Block31744.hp375253, r := 20275, t := 195816, hrt := by decide, hc1 := Block31744.hc1375253, hpExp := Block31744.hpExp375253, ht := by decide },
  { original := ⟨31891, by norm_num⟩, p := 375259, hp := Block31744.hp375259, r := 263816, t := 105149, hrt := by decide, hc1 := Block31744.hc1375259, hpExp := Block31744.hpExp375259, ht := by decide },
  { original := ⟨31892, by norm_num⟩, p := 375283, hp := Block31744.hp375283, r := 53748, t := 368971, hrt := by decide, hc1 := Block31744.hc1375283, hpExp := Block31744.hpExp375283, ht := by decide },
  { original := ⟨31893, by norm_num⟩, p := 375311, hp := Block31744.hp375311, r := 234248, t := 86268, hrt := by decide, hc1 := Block31744.hc1375311, hpExp := Block31744.hpExp375311, ht := by decide },
  { original := ⟨31894, by norm_num⟩, p := 375367, hp := Block31744.hp375367, r := 106497, t := 257610, hrt := by decide, hc1 := Block31744.hc1375367, hpExp := Block31744.hpExp375367, ht := by decide },
  { original := ⟨31895, by norm_num⟩, p := 375367, hp := Block31744.hp375367, r := 221096, t := 125464, hrt := by decide, hc1 := Block31744.hc1375367, hpExp := Block31744.hpExp375367, ht := by decide },
  { original := ⟨31896, by norm_num⟩, p := 375367, hp := Block31744.hp375367, r := 240224, t := 367660, hrt := by decide, hc1 := Block31744.hc1375367, hpExp := Block31744.hpExp375367, ht := by decide },
  { original := ⟨31897, by norm_num⟩, p := 375371, hp := Block31744.hp375371, r := 274686, t := 182307, hrt := by decide, hc1 := Block31744.hc1375371, hpExp := Block31744.hpExp375371, ht := by decide },
  { original := ⟨31898, by norm_num⟩, p := 375373, hp := Block31744.hp375373, r := 281956, t := 72437, hrt := by decide, hc1 := Block31744.hc1375373, hpExp := Block31744.hpExp375373, ht := by decide },
  { original := ⟨31899, by norm_num⟩, p := 375391, hp := Block31744.hp375391, r := 1898, t := 328511, hrt := by decide, hc1 := Block31744.hc1375391, hpExp := Block31744.hpExp375391, ht := by decide },
  { original := ⟨31900, by norm_num⟩, p := 375407, hp := Block31744.hp375407, r := 211722, t := 234064, hrt := by decide, hc1 := Block31744.hc1375407, hpExp := Block31744.hpExp375407, ht := by decide },
  { original := ⟨31901, by norm_num⟩, p := 375407, hp := Block31744.hp375407, r := 314104, t := 306420, hrt := by decide, hc1 := Block31744.hc1375407, hpExp := Block31744.hpExp375407, ht := by decide },
  { original := ⟨31902, by norm_num⟩, p := 375407, hp := Block31744.hp375407, r := 345058, t := 210330, hrt := by decide, hc1 := Block31744.hc1375407, hpExp := Block31744.hpExp375407, ht := by decide },
  { original := ⟨31903, by norm_num⟩, p := 375413, hp := Block31744.hp375413, r := 204861, t := 181183, hrt := by decide, hc1 := Block31744.hc1375413, hpExp := Block31744.hpExp375413, ht := by decide },
  { original := ⟨31904, by norm_num⟩, p := 375457, hp := Block31744.hp375457, r := 316654, t := 86464, hrt := by decide, hc1 := Block31744.hc1375457, hpExp := Block31744.hpExp375457, ht := by decide },
  { original := ⟨31905, by norm_num⟩, p := 375467, hp := Block31744.hp375467, r := 349743, t := 112625, hrt := by decide, hc1 := Block31744.hc1375467, hpExp := Block31744.hpExp375467, ht := by decide },
  { original := ⟨31906, by norm_num⟩, p := 375481, hp := Block31744.hp375481, r := 280749, t := 91905, hrt := by decide, hc1 := Block31744.hc1375481, hpExp := Block31744.hpExp375481, ht := by decide },
  { original := ⟨31907, by norm_num⟩, p := 375509, hp := Block31744.hp375509, r := 262127, t := 181011, hrt := by decide, hc1 := Block31744.hc1375509, hpExp := Block31744.hpExp375509, ht := by decide },
  { original := ⟨31908, by norm_num⟩, p := 375511, hp := Block31744.hp375511, r := 352683, t := 275442, hrt := by decide, hc1 := Block31744.hc1375511, hpExp := Block31744.hpExp375511, ht := by decide },
  { original := ⟨31909, by norm_num⟩, p := 375523, hp := Block31744.hp375523, r := 36129, t := 57674, hrt := by decide, hc1 := Block31744.hc1375523, hpExp := Block31744.hpExp375523, ht := by decide },
  { original := ⟨31910, by norm_num⟩, p := 375523, hp := Block31744.hp375523, r := 36399, t := 27779, hrt := by decide, hc1 := Block31744.hc1375523, hpExp := Block31744.hpExp375523, ht := by decide },
  { original := ⟨31911, by norm_num⟩, p := 375523, hp := Block31744.hp375523, r := 372811, t := 290070, hrt := by decide, hc1 := Block31744.hc1375523, hpExp := Block31744.hpExp375523, ht := by decide },
  { original := ⟨31912, by norm_num⟩, p := 375527, hp := Block31744.hp375527, r := 158224, t := 91997, hrt := by decide, hc1 := Block31744.hc1375527, hpExp := Block31744.hpExp375527, ht := by decide },
  { original := ⟨31913, by norm_num⟩, p := 375527, hp := Block31744.hp375527, r := 299184, t := 295026, hrt := by decide, hc1 := Block31744.hc1375527, hpExp := Block31744.hpExp375527, ht := by decide },
  { original := ⟨31914, by norm_num⟩, p := 375527, hp := Block31744.hp375527, r := 343860, t := 364031, hrt := by decide, hc1 := Block31744.hc1375527, hpExp := Block31744.hpExp375527, ht := by decide },
  { original := ⟨31915, by norm_num⟩, p := 375533, hp := Block31744.hp375533, r := 247922, t := 328578, hrt := by decide, hc1 := Block31744.hc1375533, hpExp := Block31744.hpExp375533, ht := by decide },
  { original := ⟨31916, by norm_num⟩, p := 375553, hp := Block31744.hp375553, r := 28516, t := 284760, hrt := by decide, hc1 := Block31744.hc1375553, hpExp := Block31744.hpExp375553, ht := by decide },
  { original := ⟨31917, by norm_num⟩, p := 375553, hp := Block31744.hp375553, r := 98511, t := 713, hrt := by decide, hc1 := Block31744.hc1375553, hpExp := Block31744.hpExp375553, ht := by decide },
  { original := ⟨31918, by norm_num⟩, p := 375553, hp := Block31744.hp375553, r := 316207, t := 90080, hrt := by decide, hc1 := Block31744.hc1375553, hpExp := Block31744.hpExp375553, ht := by decide },
  { original := ⟨31919, by norm_num⟩, p := 375559, hp := Block31744.hp375559, r := 184551, t := 306343, hrt := by decide, hc1 := Block31744.hc1375559, hpExp := Block31744.hpExp375559, ht := by decide },
  { original := ⟨31920, by norm_num⟩, p := 375563, hp := Block31744.hp375563, r := 75217, t := 177959, hrt := by decide, hc1 := Block31744.hc1375563, hpExp := Block31744.hpExp375563, ht := by decide },
  { original := ⟨31921, by norm_num⟩, p := 375569, hp := Block31744.hp375569, r := 109444, t := 43619, hrt := by decide, hc1 := Block31744.hc1375569, hpExp := Block31744.hpExp375569, ht := by decide },
  { original := ⟨31922, by norm_num⟩, p := 375593, hp := Block31744.hp375593, r := 139806, t := 44461, hrt := by decide, hc1 := Block31744.hc1375593, hpExp := Block31744.hpExp375593, ht := by decide },
  { original := ⟨31923, by norm_num⟩, p := 375607, hp := Block31744.hp375607, r := 348293, t := 325967, hrt := by decide, hc1 := Block31744.hc1375607, hpExp := Block31744.hpExp375607, ht := by decide },
  { original := ⟨31924, by norm_num⟩, p := 375631, hp := Block31744.hp375631, r := 71892, t := 120477, hrt := by decide, hc1 := Block31744.hc1375631, hpExp := Block31744.hpExp375631, ht := by decide },
  { original := ⟨31925, by norm_num⟩, p := 375643, hp := Block31744.hp375643, r := 30407, t := 56413, hrt := by decide, hc1 := Block31744.hc1375643, hpExp := Block31744.hpExp375643, ht := by decide },
  { original := ⟨31926, by norm_num⟩, p := 375643, hp := Block31744.hp375643, r := 83226, t := 319948, hrt := by decide, hc1 := Block31744.hc1375643, hpExp := Block31744.hpExp375643, ht := by decide },
  { original := ⟨31927, by norm_num⟩, p := 375643, hp := Block31744.hp375643, r := 319756, t := 374925, hrt := by decide, hc1 := Block31744.hc1375643, hpExp := Block31744.hpExp375643, ht := by decide },
  { original := ⟨31928, by norm_num⟩, p := 375647, hp := Block31744.hp375647, r := 14784, t := 334095, hrt := by decide, hc1 := Block31744.hc1375647, hpExp := Block31744.hpExp375647, ht := by decide },
  { original := ⟨31929, by norm_num⟩, p := 375667, hp := Block31744.hp375667, r := 9410, t := 263492, hrt := by decide, hc1 := Block31744.hc1375667, hpExp := Block31744.hpExp375667, ht := by decide },
  { original := ⟨31930, by norm_num⟩, p := 375667, hp := Block31744.hp375667, r := 226648, t := 344832, hrt := by decide, hc1 := Block31744.hc1375667, hpExp := Block31744.hpExp375667, ht := by decide },
  { original := ⟨31931, by norm_num⟩, p := 375667, hp := Block31744.hp375667, r := 281330, t := 143010, hrt := by decide, hc1 := Block31744.hc1375667, hpExp := Block31744.hpExp375667, ht := by decide },
  { original := ⟨31932, by norm_num⟩, p := 375673, hp := Block31744.hp375673, r := 267636, t := 337270, hrt := by decide, hc1 := Block31744.hc1375673, hpExp := Block31744.hpExp375673, ht := by decide },
  { original := ⟨31933, by norm_num⟩, p := 375703, hp := Block31744.hp375703, r := 95056, t := 135169, hrt := by decide, hc1 := Block31744.hc1375703, hpExp := Block31744.hpExp375703, ht := by decide },
  { original := ⟨31934, by norm_num⟩, p := 375709, hp := Block31744.hp375709, r := 195302, t := 210473, hrt := by decide, hc1 := Block31744.hc1375709, hpExp := Block31744.hpExp375709, ht := by decide },
  { original := ⟨31935, by norm_num⟩, p := 375709, hp := Block31744.hp375709, r := 222102, t := 21039, hrt := by decide, hc1 := Block31744.hc1375709, hpExp := Block31744.hpExp375709, ht := by decide },
  { original := ⟨31936, by norm_num⟩, p := 375709, hp := Block31744.hp375709, r := 368251, t := 144197, hrt := by decide, hc1 := Block31744.hc1375709, hpExp := Block31744.hpExp375709, ht := by decide },
  { original := ⟨31937, by norm_num⟩, p := 375743, hp := Block31744.hp375743, r := 310845, t := 370884, hrt := by decide, hc1 := Block31744.hc1375743, hpExp := Block31744.hpExp375743, ht := by decide },
  { original := ⟨31938, by norm_num⟩, p := 375757, hp := Block31744.hp375757, r := 45868, t := 71724, hrt := by decide, hc1 := Block31744.hc1375757, hpExp := Block31744.hpExp375757, ht := by decide },
  { original := ⟨31939, by norm_num⟩, p := 375761, hp := Block31744.hp375761, r := 234274, t := 27770, hrt := by decide, hc1 := Block31744.hc1375761, hpExp := Block31744.hpExp375761, ht := by decide },
  { original := ⟨31940, by norm_num⟩, p := 375773, hp := Block31744.hp375773, r := 72600, t := 96181, hrt := by decide, hc1 := Block31744.hc1375773, hpExp := Block31744.hpExp375773, ht := by decide },
  { original := ⟨31941, by norm_num⟩, p := 375773, hp := Block31744.hp375773, r := 223622, t := 295107, hrt := by decide, hc1 := Block31744.hc1375773, hpExp := Block31744.hpExp375773, ht := by decide },
  { original := ⟨31942, by norm_num⟩, p := 375773, hp := Block31744.hp375773, r := 346434, t := 360258, hrt := by decide, hc1 := Block31744.hc1375773, hpExp := Block31744.hpExp375773, ht := by decide },
  { original := ⟨31943, by norm_num⟩, p := 375779, hp := Block31744.hp375779, r := 46423, t := 277199, hrt := by decide, hc1 := Block31744.hc1375779, hpExp := Block31744.hpExp375779, ht := by decide },
  { original := ⟨31944, by norm_num⟩, p := 375787, hp := Block31744.hp375787, r := 132939, t := 196477, hrt := by decide, hc1 := Block31744.hc1375787, hpExp := Block31744.hpExp375787, ht := by decide },
  { original := ⟨31945, by norm_num⟩, p := 375799, hp := Block31744.hp375799, r := 94706, t := 182128, hrt := by decide, hc1 := Block31744.hc1375799, hpExp := Block31744.hpExp375799, ht := by decide },
  { original := ⟨31946, by norm_num⟩, p := 375833, hp := Block31744.hp375833, r := 58596, t := 87818, hrt := by decide, hc1 := Block31744.hc1375833, hpExp := Block31744.hpExp375833, ht := by decide },
  { original := ⟨31947, by norm_num⟩, p := 375833, hp := Block31744.hp375833, r := 133394, t := 177147, hrt := by decide, hc1 := Block31744.hc1375833, hpExp := Block31744.hpExp375833, ht := by decide },
  { original := ⟨31948, by norm_num⟩, p := 375833, hp := Block31744.hp375833, r := 309390, t := 110868, hrt := by decide, hc1 := Block31744.hc1375833, hpExp := Block31744.hpExp375833, ht := by decide },
  { original := ⟨31949, by norm_num⟩, p := 375899, hp := Block31744.hp375899, r := 245271, t := 323214, hrt := by decide, hc1 := Block31744.hc1375899, hpExp := Block31744.hpExp375899, ht := by decide },
  { original := ⟨31950, by norm_num⟩, p := 375901, hp := Block31744.hp375901, r := 198717, t := 218354, hrt := by decide, hc1 := Block31744.hc1375901, hpExp := Block31744.hpExp375901, ht := by decide },
  { original := ⟨31951, by norm_num⟩, p := 375923, hp := Block31744.hp375923, r := 69480, t := 298459, hrt := by decide, hc1 := Block31744.hc1375923, hpExp := Block31744.hpExp375923, ht := by decide },
  { original := ⟨31952, by norm_num⟩, p := 375923, hp := Block31744.hp375923, r := 73777, t := 91221, hrt := by decide, hc1 := Block31744.hc1375923, hpExp := Block31744.hpExp375923, ht := by decide },
  { original := ⟨31953, by norm_num⟩, p := 375923, hp := Block31744.hp375923, r := 87476, t := 362166, hrt := by decide, hc1 := Block31744.hc1375923, hpExp := Block31744.hpExp375923, ht := by decide },
  { original := ⟨31954, by norm_num⟩, p := 375931, hp := Block31744.hp375931, r := 287866, t := 358916, hrt := by decide, hc1 := Block31744.hc1375931, hpExp := Block31744.hpExp375931, ht := by decide },
  { original := ⟨31955, by norm_num⟩, p := 375967, hp := Block31744.hp375967, r := 52980, t := 177171, hrt := by decide, hc1 := Block31744.hc1375967, hpExp := Block31744.hpExp375967, ht := by decide },
  { original := ⟨31956, by norm_num⟩, p := 375983, hp := Block31744.hp375983, r := 68204, t := 239811, hrt := by decide, hc1 := Block31744.hc1375983, hpExp := Block31744.hpExp375983, ht := by decide },
  { original := ⟨31957, by norm_num⟩, p := 376001, hp := Block31744.hp376001, r := 147296, t := 219538, hrt := by decide, hc1 := Block31744.hc1376001, hpExp := Block31744.hpExp376001, ht := by decide },
  { original := ⟨31958, by norm_num⟩, p := 376039, hp := Block31744.hp376039, r := 155365, t := 288585, hrt := by decide, hc1 := Block31744.hc1376039, hpExp := Block31744.hpExp376039, ht := by decide },
  { original := ⟨31959, by norm_num⟩, p := 376049, hp := Block31744.hp376049, r := 25131, t := 215363, hrt := by decide, hc1 := Block31744.hc1376049, hpExp := Block31744.hpExp376049, ht := by decide },
  { original := ⟨31960, by norm_num⟩, p := 376049, hp := Block31744.hp376049, r := 250252, t := 233184, hrt := by decide, hc1 := Block31744.hc1376049, hpExp := Block31744.hpExp376049, ht := by decide },
  { original := ⟨31961, by norm_num⟩, p := 376049, hp := Block31744.hp376049, r := 258694, t := 303551, hrt := by decide, hc1 := Block31744.hc1376049, hpExp := Block31744.hpExp376049, ht := by decide },
  { original := ⟨31962, by norm_num⟩, p := 376063, hp := Block31744.hp376063, r := 283294, t := 77861, hrt := by decide, hc1 := Block31744.hc1376063, hpExp := Block31744.hpExp376063, ht := by decide },
  { original := ⟨31963, by norm_num⟩, p := 376097, hp := Block31744.hp376097, r := 289195, t := 219016, hrt := by decide, hc1 := Block31744.hc1376097, hpExp := Block31744.hpExp376097, ht := by decide },
  { original := ⟨31964, by norm_num⟩, p := 376099, hp := Block31744.hp376099, r := 254357, t := 32258, hrt := by decide, hc1 := Block31744.hc1376099, hpExp := Block31744.hpExp376099, ht := by decide },
  { original := ⟨31965, by norm_num⟩, p := 376133, hp := Block31744.hp376133, r := 283812, t := 261397, hrt := by decide, hc1 := Block31744.hc1376133, hpExp := Block31744.hpExp376133, ht := by decide },
  { original := ⟨31966, by norm_num⟩, p := 376153, hp := Block31744.hp376153, r := 4273, t := 249068, hrt := by decide, hc1 := Block31744.hc1376153, hpExp := Block31744.hpExp376153, ht := by decide },
  { original := ⟨31967, by norm_num⟩, p := 376171, hp := Block31744.hp376171, r := 25638, t := 241860, hrt := by decide, hc1 := Block31744.hc1376171, hpExp := Block31744.hpExp376171, ht := by decide },
  { original := ⟨31968, by norm_num⟩, p := 376171, hp := Block31744.hp376171, r := 119877, t := 79087, hrt := by decide, hc1 := Block31744.hc1376171, hpExp := Block31744.hpExp376171, ht := by decide },
  { original := ⟨31969, by norm_num⟩, p := 376171, hp := Block31744.hp376171, r := 308632, t := 55224, hrt := by decide, hc1 := Block31744.hc1376171, hpExp := Block31744.hpExp376171, ht := by decide },
  { original := ⟨31970, by norm_num⟩, p := 376183, hp := Block31744.hp376183, r := 292802, t := 224556, hrt := by decide, hc1 := Block31744.hc1376183, hpExp := Block31744.hpExp376183, ht := by decide },
  { original := ⟨31971, by norm_num⟩, p := 376199, hp := Block31744.hp376199, r := 159204, t := 279160, hrt := by decide, hc1 := Block31744.hc1376199, hpExp := Block31744.hpExp376199, ht := by decide },
  { original := ⟨31972, by norm_num⟩, p := 376199, hp := Block31744.hp376199, r := 224431, t := 325245, hrt := by decide, hc1 := Block31744.hc1376199, hpExp := Block31744.hpExp376199, ht := by decide },
  { original := ⟨31973, by norm_num⟩, p := 376199, hp := Block31744.hp376199, r := 327885, t := 147993, hrt := by decide, hc1 := Block31744.hc1376199, hpExp := Block31744.hpExp376199, ht := by decide },
  { original := ⟨31974, by norm_num⟩, p := 376237, hp := Block31744.hp376237, r := 44627, t := 316593, hrt := by decide, hc1 := Block31744.hc1376237, hpExp := Block31744.hpExp376237, ht := by decide },
  { original := ⟨31975, by norm_num⟩, p := 376291, hp := Block31744.hp376291, r := 33528, t := 215985, hrt := by decide, hc1 := Block31744.hc1376291, hpExp := Block31744.hpExp376291, ht := by decide },
  { original := ⟨31976, by norm_num⟩, p := 376291, hp := Block31744.hp376291, r := 126469, t := 10735, hrt := by decide, hc1 := Block31744.hc1376291, hpExp := Block31744.hpExp376291, ht := by decide },
  { original := ⟨31977, by norm_num⟩, p := 376291, hp := Block31744.hp376291, r := 339492, t := 149571, hrt := by decide, hc1 := Block31744.hc1376291, hpExp := Block31744.hpExp376291, ht := by decide },
  { original := ⟨31978, by norm_num⟩, p := 376297, hp := Block31744.hp376297, r := 241387, t := 222193, hrt := by decide, hc1 := Block31744.hc1376297, hpExp := Block31744.hpExp376297, ht := by decide },
  { original := ⟨31979, by norm_num⟩, p := 376307, hp := Block31744.hp376307, r := 98323, t := 259056, hrt := by decide, hc1 := Block31744.hc1376307, hpExp := Block31744.hpExp376307, ht := by decide },
  { original := ⟨31980, by norm_num⟩, p := 376373, hp := Block31744.hp376373, r := 219983, t := 251265, hrt := by decide, hc1 := Block31744.hc1376373, hpExp := Block31744.hpExp376373, ht := by decide },
  { original := ⟨31981, by norm_num⟩, p := 376373, hp := Block31744.hp376373, r := 235991, t := 221479, hrt := by decide, hc1 := Block31744.hc1376373, hpExp := Block31744.hpExp376373, ht := by decide },
  { original := ⟨31982, by norm_num⟩, p := 376373, hp := Block31744.hp376373, r := 280430, t := 280002, hrt := by decide, hc1 := Block31744.hc1376373, hpExp := Block31744.hpExp376373, ht := by decide },
  { original := ⟨31983, by norm_num⟩, p := 376393, hp := Block31744.hp376393, r := 280767, t := 100823, hrt := by decide, hc1 := Block31744.hc1376393, hpExp := Block31744.hpExp376393, ht := by decide },
  { original := ⟨31984, by norm_num⟩, p := 376399, hp := Block31744.hp376399, r := 352811, t := 239681, hrt := by decide, hc1 := Block31744.hc1376399, hpExp := Block31744.hpExp376399, ht := by decide },
  { original := ⟨31985, by norm_num⟩, p := 376417, hp := Block31744.hp376417, r := 367421, t := 112307, hrt := by decide, hc1 := Block31744.hc1376417, hpExp := Block31744.hpExp376417, ht := by decide },
  { original := ⟨31986, by norm_num⟩, p := 376463, hp := Block31744.hp376463, r := 23790, t := 271405, hrt := by decide, hc1 := Block31744.hc1376463, hpExp := Block31744.hpExp376463, ht := by decide },
  { original := ⟨31987, by norm_num⟩, p := 376463, hp := Block31744.hp376463, r := 46064, t := 126127, hrt := by decide, hc1 := Block31744.hc1376463, hpExp := Block31744.hpExp376463, ht := by decide },
  { original := ⟨31988, by norm_num⟩, p := 376463, hp := Block31744.hp376463, r := 186211, t := 355394, hrt := by decide, hc1 := Block31744.hc1376463, hpExp := Block31744.hpExp376463, ht := by decide },
  { original := ⟨31989, by norm_num⟩, p := 376469, hp := Block31744.hp376469, r := 254781, t := 9387, hrt := by decide, hc1 := Block31744.hc1376469, hpExp := Block31744.hpExp376469, ht := by decide },
  { original := ⟨31990, by norm_num⟩, p := 376471, hp := Block31744.hp376471, r := 46104, t := 148136, hrt := by decide, hc1 := Block31744.hc1376471, hpExp := Block31744.hpExp376471, ht := by decide },
  { original := ⟨31991, by norm_num⟩, p := 376483, hp := Block31744.hp376483, r := 296006, t := 97568, hrt := by decide, hc1 := Block31744.hc1376483, hpExp := Block31744.hpExp376483, ht := by decide },
  { original := ⟨31992, by norm_num⟩, p := 376501, hp := Block31744.hp376501, r := 184015, t := 172687, hrt := by decide, hc1 := Block31744.hc1376501, hpExp := Block31744.hpExp376501, ht := by decide },
  { original := ⟨31993, by norm_num⟩, p := 376511, hp := Block31744.hp376511, r := 5092, t := 228221, hrt := by decide, hc1 := Block31744.hc1376511, hpExp := Block31744.hpExp376511, ht := by decide },
  { original := ⟨31994, by norm_num⟩, p := 376529, hp := Block31744.hp376529, r := 96352, t := 131973, hrt := by decide, hc1 := Block31744.hc1376529, hpExp := Block31744.hpExp376529, ht := by decide },
  { original := ⟨31995, by norm_num⟩, p := 376529, hp := Block31744.hp376529, r := 103872, t := 179517, hrt := by decide, hc1 := Block31744.hc1376529, hpExp := Block31744.hpExp376529, ht := by decide },
  { original := ⟨31996, by norm_num⟩, p := 376529, hp := Block31744.hp376529, r := 175795, t := 65039, hrt := by decide, hc1 := Block31744.hc1376529, hpExp := Block31744.hpExp376529, ht := by decide },
  { original := ⟨31997, by norm_num⟩, p := 376531, hp := Block31744.hp376531, r := 181638, t := 202887, hrt := by decide, hc1 := Block31744.hc1376531, hpExp := Block31744.hpExp376531, ht := by decide },
  { original := ⟨31998, by norm_num⟩, p := 376531, hp := Block31744.hp376531, r := 279190, t := 152453, hrt := by decide, hc1 := Block31744.hc1376531, hpExp := Block31744.hpExp376531, ht := by decide },
  { original := ⟨31999, by norm_num⟩, p := 376531, hp := Block31744.hp376531, r := 303674, t := 21191, hrt := by decide, hc1 := Block31744.hc1376531, hpExp := Block31744.hpExp376531, ht := by decide },
  { original := ⟨32000, by norm_num⟩, p := 376547, hp := Block31744.hp376547, r := 207373, t := 239016, hrt := by decide, hc1 := Block31744.hc1376547, hpExp := Block31744.hpExp376547, ht := by decide },
  { original := ⟨32001, by norm_num⟩, p := 376573, hp := Block31744.hp376573, r := 212469, t := 187086, hrt := by decide, hc1 := Block31744.hc1376573, hpExp := Block31744.hpExp376573, ht := by decide },
  { original := ⟨32002, by norm_num⟩, p := 376577, hp := Block31744.hp376577, r := 88568, t := 233777, hrt := by decide, hc1 := Block31744.hc1376577, hpExp := Block31744.hpExp376577, ht := by decide },
  { original := ⟨32003, by norm_num⟩, p := 376589, hp := Block31744.hp376589, r := 199826, t := 117628, hrt := by decide, hc1 := Block31744.hc1376589, hpExp := Block31744.hpExp376589, ht := by decide },
  { original := ⟨32004, by norm_num⟩, p := 376603, hp := Block31744.hp376603, r := 49993, t := 225309, hrt := by decide, hc1 := Block31744.hc1376603, hpExp := Block31744.hpExp376603, ht := by decide },
  { original := ⟨32005, by norm_num⟩, p := 376603, hp := Block31744.hp376603, r := 97929, t := 341625, hrt := by decide, hc1 := Block31744.hc1376603, hpExp := Block31744.hpExp376603, ht := by decide },
  { original := ⟨32006, by norm_num⟩, p := 376603, hp := Block31744.hp376603, r := 112220, t := 186272, hrt := by decide, hc1 := Block31744.hc1376603, hpExp := Block31744.hpExp376603, ht := by decide },
  { original := ⟨32007, by norm_num⟩, p := 376609, hp := Block31744.hp376609, r := 329326, t := 68849, hrt := by decide, hc1 := Block31744.hc1376609, hpExp := Block31744.hpExp376609, ht := by decide },
  { original := ⟨32008, by norm_num⟩, p := 376699, hp := Block31744.hp376699, r := 43896, t := 333141, hrt := by decide, hc1 := Block31744.hc1376699, hpExp := Block31744.hpExp376699, ht := by decide },
  { original := ⟨32009, by norm_num⟩, p := 376709, hp := Block31744.hp376709, r := 51095, t := 263308, hrt := by decide, hc1 := Block31744.hc1376709, hpExp := Block31744.hpExp376709, ht := by decide },
  { original := ⟨32010, by norm_num⟩, p := 376721, hp := Block31744.hp376721, r := 203548, t := 280432, hrt := by decide, hc1 := Block31744.hc1376721, hpExp := Block31744.hpExp376721, ht := by decide },
  { original := ⟨32011, by norm_num⟩, p := 376729, hp := Block31744.hp376729, r := 292384, t := 173831, hrt := by decide, hc1 := Block31744.hc1376729, hpExp := Block31744.hpExp376729, ht := by decide },
  { original := ⟨32012, by norm_num⟩, p := 376757, hp := Block31744.hp376757, r := 299691, t := 6550, hrt := by decide, hc1 := Block31744.hc1376757, hpExp := Block31744.hpExp376757, ht := by decide },
  { original := ⟨32013, by norm_num⟩, p := 376769, hp := Block31744.hp376769, r := 330047, t := 307365, hrt := by decide, hc1 := Block31744.hc1376769, hpExp := Block31744.hpExp376769, ht := by decide },
  { original := ⟨32014, by norm_num⟩, p := 376787, hp := Block31744.hp376787, r := 240917, t := 356577, hrt := by decide, hc1 := Block31744.hc1376787, hpExp := Block31744.hpExp376787, ht := by decide },
  { original := ⟨32015, by norm_num⟩, p := 376793, hp := Block31744.hp376793, r := 28965, t := 83727, hrt := by decide, hc1 := Block31744.hc1376793, hpExp := Block31744.hpExp376793, ht := by decide },
  { original := ⟨32016, by norm_num⟩, p := 376793, hp := Block31744.hp376793, r := 159575, t := 215997, hrt := by decide, hc1 := Block31744.hc1376793, hpExp := Block31744.hpExp376793, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime31744 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert31744 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert31744_original : CertSeq 31744 cert31744 := by intro i; fin_cases i <;> rfl

theorem cert31744_rawRoot (i : Fin 256) : rawEval (cert31744 i).p (cert31744 i).r = 0 := by
  exact cert_rawRoot (cert31744 i)

@[simp] theorem prime31744_absNorm (i : Fin 256) :
    (prime31744 i).asIdeal.absNorm = (cert31744 i).p := by
  simp [prime31744]

@[simp] theorem prime31744_inertiaDeg (i : Fin 256) :
    (prime31744 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime31744]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert31744_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert31744_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime31744_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime31744_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
