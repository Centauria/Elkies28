import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block22272
theorem hp253003 : Nat.Prime 253003 := by norm_num
theorem hc1253003 : (K28Cubic.c1 : ZMod 253003) ≠ 0 := by decide
theorem hpExp253003 : ¬ 253003 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 253003 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp253013 : Nat.Prime 253013 := by norm_num
theorem hc1253013 : (K28Cubic.c1 : ZMod 253013) ≠ 0 := by decide
theorem hpExp253013 : ¬ 253013 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 253013 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp253049 : Nat.Prime 253049 := by norm_num
theorem hc1253049 : (K28Cubic.c1 : ZMod 253049) ≠ 0 := by decide
theorem hpExp253049 : ¬ 253049 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 253049 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp253081 : Nat.Prime 253081 := by norm_num
theorem hc1253081 : (K28Cubic.c1 : ZMod 253081) ≠ 0 := by decide
theorem hpExp253081 : ¬ 253081 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 253081 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp253109 : Nat.Prime 253109 := by norm_num
theorem hc1253109 : (K28Cubic.c1 : ZMod 253109) ≠ 0 := by decide
theorem hpExp253109 : ¬ 253109 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 253109 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp253133 : Nat.Prime 253133 := by norm_num
theorem hc1253133 : (K28Cubic.c1 : ZMod 253133) ≠ 0 := by decide
theorem hpExp253133 : ¬ 253133 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 253133 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp253159 : Nat.Prime 253159 := by norm_num
theorem hc1253159 : (K28Cubic.c1 : ZMod 253159) ≠ 0 := by decide
theorem hpExp253159 : ¬ 253159 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 253159 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp253229 : Nat.Prime 253229 := by norm_num
theorem hc1253229 : (K28Cubic.c1 : ZMod 253229) ≠ 0 := by decide
theorem hpExp253229 : ¬ 253229 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 253229 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp253307 : Nat.Prime 253307 := by norm_num
theorem hc1253307 : (K28Cubic.c1 : ZMod 253307) ≠ 0 := by decide
theorem hpExp253307 : ¬ 253307 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 253307 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp253343 : Nat.Prime 253343 := by norm_num
theorem hc1253343 : (K28Cubic.c1 : ZMod 253343) ≠ 0 := by decide
theorem hpExp253343 : ¬ 253343 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 253343 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp253349 : Nat.Prime 253349 := by norm_num
theorem hc1253349 : (K28Cubic.c1 : ZMod 253349) ≠ 0 := by decide
theorem hpExp253349 : ¬ 253349 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 253349 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp253369 : Nat.Prime 253369 := by norm_num
theorem hc1253369 : (K28Cubic.c1 : ZMod 253369) ≠ 0 := by decide
theorem hpExp253369 : ¬ 253369 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 253369 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp253433 : Nat.Prime 253433 := by norm_num
theorem hc1253433 : (K28Cubic.c1 : ZMod 253433) ≠ 0 := by decide
theorem hpExp253433 : ¬ 253433 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 253433 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp253447 : Nat.Prime 253447 := by norm_num
theorem hc1253447 : (K28Cubic.c1 : ZMod 253447) ≠ 0 := by decide
theorem hpExp253447 : ¬ 253447 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 253447 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp253481 : Nat.Prime 253481 := by norm_num
theorem hc1253481 : (K28Cubic.c1 : ZMod 253481) ≠ 0 := by decide
theorem hpExp253481 : ¬ 253481 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 253481 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp253493 : Nat.Prime 253493 := by norm_num
theorem hc1253493 : (K28Cubic.c1 : ZMod 253493) ≠ 0 := by decide
theorem hpExp253493 : ¬ 253493 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 253493 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp253507 : Nat.Prime 253507 := by norm_num
theorem hc1253507 : (K28Cubic.c1 : ZMod 253507) ≠ 0 := by decide
theorem hpExp253507 : ¬ 253507 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 253507 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp253537 : Nat.Prime 253537 := by norm_num
theorem hc1253537 : (K28Cubic.c1 : ZMod 253537) ≠ 0 := by decide
theorem hpExp253537 : ¬ 253537 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 253537 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp253543 : Nat.Prime 253543 := by norm_num
theorem hc1253543 : (K28Cubic.c1 : ZMod 253543) ≠ 0 := by decide
theorem hpExp253543 : ¬ 253543 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 253543 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp253553 : Nat.Prime 253553 := by norm_num
theorem hc1253553 : (K28Cubic.c1 : ZMod 253553) ≠ 0 := by decide
theorem hpExp253553 : ¬ 253553 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 253553 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp253573 : Nat.Prime 253573 := by norm_num
theorem hc1253573 : (K28Cubic.c1 : ZMod 253573) ≠ 0 := by decide
theorem hpExp253573 : ¬ 253573 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 253573 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp253607 : Nat.Prime 253607 := by norm_num
theorem hc1253607 : (K28Cubic.c1 : ZMod 253607) ≠ 0 := by decide
theorem hpExp253607 : ¬ 253607 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 253607 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp253609 : Nat.Prime 253609 := by norm_num
theorem hc1253609 : (K28Cubic.c1 : ZMod 253609) ≠ 0 := by decide
theorem hpExp253609 : ¬ 253609 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 253609 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp253613 : Nat.Prime 253613 := by norm_num
theorem hc1253613 : (K28Cubic.c1 : ZMod 253613) ≠ 0 := by decide
theorem hpExp253613 : ¬ 253613 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 253613 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp253633 : Nat.Prime 253633 := by norm_num
theorem hc1253633 : (K28Cubic.c1 : ZMod 253633) ≠ 0 := by decide
theorem hpExp253633 : ¬ 253633 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 253633 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp253637 : Nat.Prime 253637 := by norm_num
theorem hc1253637 : (K28Cubic.c1 : ZMod 253637) ≠ 0 := by decide
theorem hpExp253637 : ¬ 253637 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 253637 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp253661 : Nat.Prime 253661 := by norm_num
theorem hc1253661 : (K28Cubic.c1 : ZMod 253661) ≠ 0 := by decide
theorem hpExp253661 : ¬ 253661 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 253661 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp253681 : Nat.Prime 253681 := by norm_num
theorem hc1253681 : (K28Cubic.c1 : ZMod 253681) ≠ 0 := by decide
theorem hpExp253681 : ¬ 253681 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 253681 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp253703 : Nat.Prime 253703 := by norm_num
theorem hc1253703 : (K28Cubic.c1 : ZMod 253703) ≠ 0 := by decide
theorem hpExp253703 : ¬ 253703 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 253703 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp253717 : Nat.Prime 253717 := by norm_num
theorem hc1253717 : (K28Cubic.c1 : ZMod 253717) ≠ 0 := by decide
theorem hpExp253717 : ¬ 253717 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 253717 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp253733 : Nat.Prime 253733 := by norm_num
theorem hc1253733 : (K28Cubic.c1 : ZMod 253733) ≠ 0 := by decide
theorem hpExp253733 : ¬ 253733 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 253733 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp253741 : Nat.Prime 253741 := by norm_num
theorem hc1253741 : (K28Cubic.c1 : ZMod 253741) ≠ 0 := by decide
theorem hpExp253741 : ¬ 253741 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 253741 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp253751 : Nat.Prime 253751 := by norm_num
theorem hc1253751 : (K28Cubic.c1 : ZMod 253751) ≠ 0 := by decide
theorem hpExp253751 : ¬ 253751 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 253751 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp253763 : Nat.Prime 253763 := by norm_num
theorem hc1253763 : (K28Cubic.c1 : ZMod 253763) ≠ 0 := by decide
theorem hpExp253763 : ¬ 253763 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 253763 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp253777 : Nat.Prime 253777 := by norm_num
theorem hc1253777 : (K28Cubic.c1 : ZMod 253777) ≠ 0 := by decide
theorem hpExp253777 : ¬ 253777 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 253777 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp253789 : Nat.Prime 253789 := by norm_num
theorem hc1253789 : (K28Cubic.c1 : ZMod 253789) ≠ 0 := by decide
theorem hpExp253789 : ¬ 253789 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 253789 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp253801 : Nat.Prime 253801 := by norm_num
theorem hc1253801 : (K28Cubic.c1 : ZMod 253801) ≠ 0 := by decide
theorem hpExp253801 : ¬ 253801 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 253801 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp253811 : Nat.Prime 253811 := by norm_num
theorem hc1253811 : (K28Cubic.c1 : ZMod 253811) ≠ 0 := by decide
theorem hpExp253811 : ¬ 253811 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 253811 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp253823 : Nat.Prime 253823 := by norm_num
theorem hc1253823 : (K28Cubic.c1 : ZMod 253823) ≠ 0 := by decide
theorem hpExp253823 : ¬ 253823 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 253823 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp253853 : Nat.Prime 253853 := by norm_num
theorem hc1253853 : (K28Cubic.c1 : ZMod 253853) ≠ 0 := by decide
theorem hpExp253853 : ¬ 253853 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 253853 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp253867 : Nat.Prime 253867 := by norm_num
theorem hc1253867 : (K28Cubic.c1 : ZMod 253867) ≠ 0 := by decide
theorem hpExp253867 : ¬ 253867 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 253867 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp253871 : Nat.Prime 253871 := by norm_num
theorem hc1253871 : (K28Cubic.c1 : ZMod 253871) ≠ 0 := by decide
theorem hpExp253871 : ¬ 253871 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 253871 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp253879 : Nat.Prime 253879 := by norm_num
theorem hc1253879 : (K28Cubic.c1 : ZMod 253879) ≠ 0 := by decide
theorem hpExp253879 : ¬ 253879 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 253879 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp253907 : Nat.Prime 253907 := by norm_num
theorem hc1253907 : (K28Cubic.c1 : ZMod 253907) ≠ 0 := by decide
theorem hpExp253907 : ¬ 253907 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 253907 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp253909 : Nat.Prime 253909 := by norm_num
theorem hc1253909 : (K28Cubic.c1 : ZMod 253909) ≠ 0 := by decide
theorem hpExp253909 : ¬ 253909 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 253909 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp253949 : Nat.Prime 253949 := by norm_num
theorem hc1253949 : (K28Cubic.c1 : ZMod 253949) ≠ 0 := by decide
theorem hpExp253949 : ¬ 253949 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 253949 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp253969 : Nat.Prime 253969 := by norm_num
theorem hc1253969 : (K28Cubic.c1 : ZMod 253969) ≠ 0 := by decide
theorem hpExp253969 : ¬ 253969 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 253969 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp253987 : Nat.Prime 253987 := by norm_num
theorem hc1253987 : (K28Cubic.c1 : ZMod 253987) ≠ 0 := by decide
theorem hpExp253987 : ¬ 253987 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 253987 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp253993 : Nat.Prime 253993 := by norm_num
theorem hc1253993 : (K28Cubic.c1 : ZMod 253993) ≠ 0 := by decide
theorem hpExp253993 : ¬ 253993 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 253993 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp253999 : Nat.Prime 253999 := by norm_num
theorem hc1253999 : (K28Cubic.c1 : ZMod 253999) ≠ 0 := by decide
theorem hpExp253999 : ¬ 253999 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 253999 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp254003 : Nat.Prime 254003 := by norm_num
theorem hc1254003 : (K28Cubic.c1 : ZMod 254003) ≠ 0 := by decide
theorem hpExp254003 : ¬ 254003 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 254003 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp254039 : Nat.Prime 254039 := by norm_num
theorem hc1254039 : (K28Cubic.c1 : ZMod 254039) ≠ 0 := by decide
theorem hpExp254039 : ¬ 254039 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 254039 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp254047 : Nat.Prime 254047 := by norm_num
theorem hc1254047 : (K28Cubic.c1 : ZMod 254047) ≠ 0 := by decide
theorem hpExp254047 : ¬ 254047 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 254047 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp254053 : Nat.Prime 254053 := by norm_num
theorem hc1254053 : (K28Cubic.c1 : ZMod 254053) ≠ 0 := by decide
theorem hpExp254053 : ¬ 254053 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 254053 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp254083 : Nat.Prime 254083 := by norm_num
theorem hc1254083 : (K28Cubic.c1 : ZMod 254083) ≠ 0 := by decide
theorem hpExp254083 : ¬ 254083 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 254083 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp254119 : Nat.Prime 254119 := by norm_num
theorem hc1254119 : (K28Cubic.c1 : ZMod 254119) ≠ 0 := by decide
theorem hpExp254119 : ¬ 254119 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 254119 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp254147 : Nat.Prime 254147 := by norm_num
theorem hc1254147 : (K28Cubic.c1 : ZMod 254147) ≠ 0 := by decide
theorem hpExp254147 : ¬ 254147 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 254147 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp254179 : Nat.Prime 254179 := by norm_num
theorem hc1254179 : (K28Cubic.c1 : ZMod 254179) ≠ 0 := by decide
theorem hpExp254179 : ¬ 254179 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 254179 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp254197 : Nat.Prime 254197 := by norm_num
theorem hc1254197 : (K28Cubic.c1 : ZMod 254197) ≠ 0 := by decide
theorem hpExp254197 : ¬ 254197 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 254197 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp254207 : Nat.Prime 254207 := by norm_num
theorem hc1254207 : (K28Cubic.c1 : ZMod 254207) ≠ 0 := by decide
theorem hpExp254207 : ¬ 254207 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 254207 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp254209 : Nat.Prime 254209 := by norm_num
theorem hc1254209 : (K28Cubic.c1 : ZMod 254209) ≠ 0 := by decide
theorem hpExp254209 : ¬ 254209 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 254209 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp254213 : Nat.Prime 254213 := by norm_num
theorem hc1254213 : (K28Cubic.c1 : ZMod 254213) ≠ 0 := by decide
theorem hpExp254213 : ¬ 254213 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 254213 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp254281 : Nat.Prime 254281 := by norm_num
theorem hc1254281 : (K28Cubic.c1 : ZMod 254281) ≠ 0 := by decide
theorem hpExp254281 : ¬ 254281 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 254281 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp254291 : Nat.Prime 254291 := by norm_num
theorem hc1254291 : (K28Cubic.c1 : ZMod 254291) ≠ 0 := by decide
theorem hpExp254291 : ¬ 254291 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 254291 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp254329 : Nat.Prime 254329 := by norm_num
theorem hc1254329 : (K28Cubic.c1 : ZMod 254329) ≠ 0 := by decide
theorem hpExp254329 : ¬ 254329 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 254329 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp254369 : Nat.Prime 254369 := by norm_num
theorem hc1254369 : (K28Cubic.c1 : ZMod 254369) ≠ 0 := by decide
theorem hpExp254369 : ¬ 254369 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 254369 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp254377 : Nat.Prime 254377 := by norm_num
theorem hc1254377 : (K28Cubic.c1 : ZMod 254377) ≠ 0 := by decide
theorem hpExp254377 : ¬ 254377 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 254377 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp254383 : Nat.Prime 254383 := by norm_num
theorem hc1254383 : (K28Cubic.c1 : ZMod 254383) ≠ 0 := by decide
theorem hpExp254383 : ¬ 254383 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 254383 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp254389 : Nat.Prime 254389 := by norm_num
theorem hc1254389 : (K28Cubic.c1 : ZMod 254389) ≠ 0 := by decide
theorem hpExp254389 : ¬ 254389 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 254389 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp254407 : Nat.Prime 254407 := by norm_num
theorem hc1254407 : (K28Cubic.c1 : ZMod 254407) ≠ 0 := by decide
theorem hpExp254407 : ¬ 254407 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 254407 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp254413 : Nat.Prime 254413 := by norm_num
theorem hc1254413 : (K28Cubic.c1 : ZMod 254413) ≠ 0 := by decide
theorem hpExp254413 : ¬ 254413 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 254413 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp254437 : Nat.Prime 254437 := by norm_num
theorem hc1254437 : (K28Cubic.c1 : ZMod 254437) ≠ 0 := by decide
theorem hpExp254437 : ¬ 254437 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 254437 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp254461 : Nat.Prime 254461 := by norm_num
theorem hc1254461 : (K28Cubic.c1 : ZMod 254461) ≠ 0 := by decide
theorem hpExp254461 : ¬ 254461 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 254461 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp254489 : Nat.Prime 254489 := by norm_num
theorem hc1254489 : (K28Cubic.c1 : ZMod 254489) ≠ 0 := by decide
theorem hpExp254489 : ¬ 254489 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 254489 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp254491 : Nat.Prime 254491 := by norm_num
theorem hc1254491 : (K28Cubic.c1 : ZMod 254491) ≠ 0 := by decide
theorem hpExp254491 : ¬ 254491 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 254491 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp254537 : Nat.Prime 254537 := by norm_num
theorem hc1254537 : (K28Cubic.c1 : ZMod 254537) ≠ 0 := by decide
theorem hpExp254537 : ¬ 254537 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 254537 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp254557 : Nat.Prime 254557 := by norm_num
theorem hc1254557 : (K28Cubic.c1 : ZMod 254557) ≠ 0 := by decide
theorem hpExp254557 : ¬ 254557 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 254557 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp254593 : Nat.Prime 254593 := by norm_num
theorem hc1254593 : (K28Cubic.c1 : ZMod 254593) ≠ 0 := by decide
theorem hpExp254593 : ¬ 254593 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 254593 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp254623 : Nat.Prime 254623 := by norm_num
theorem hc1254623 : (K28Cubic.c1 : ZMod 254623) ≠ 0 := by decide
theorem hpExp254623 : ¬ 254623 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 254623 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp254627 : Nat.Prime 254627 := by norm_num
theorem hc1254627 : (K28Cubic.c1 : ZMod 254627) ≠ 0 := by decide
theorem hpExp254627 : ¬ 254627 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 254627 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp254663 : Nat.Prime 254663 := by norm_num
theorem hc1254663 : (K28Cubic.c1 : ZMod 254663) ≠ 0 := by decide
theorem hpExp254663 : ¬ 254663 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 254663 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp254699 : Nat.Prime 254699 := by norm_num
theorem hc1254699 : (K28Cubic.c1 : ZMod 254699) ≠ 0 := by decide
theorem hpExp254699 : ¬ 254699 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 254699 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp254729 : Nat.Prime 254729 := by norm_num
theorem hc1254729 : (K28Cubic.c1 : ZMod 254729) ≠ 0 := by decide
theorem hpExp254729 : ¬ 254729 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 254729 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp254731 : Nat.Prime 254731 := by norm_num
theorem hc1254731 : (K28Cubic.c1 : ZMod 254731) ≠ 0 := by decide
theorem hpExp254731 : ¬ 254731 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 254731 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp254773 : Nat.Prime 254773 := by norm_num
theorem hc1254773 : (K28Cubic.c1 : ZMod 254773) ≠ 0 := by decide
theorem hpExp254773 : ¬ 254773 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 254773 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp254783 : Nat.Prime 254783 := by norm_num
theorem hc1254783 : (K28Cubic.c1 : ZMod 254783) ≠ 0 := by decide
theorem hpExp254783 : ¬ 254783 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 254783 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp254827 : Nat.Prime 254827 := by norm_num
theorem hc1254827 : (K28Cubic.c1 : ZMod 254827) ≠ 0 := by decide
theorem hpExp254827 : ¬ 254827 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 254827 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp254857 : Nat.Prime 254857 := by norm_num
theorem hc1254857 : (K28Cubic.c1 : ZMod 254857) ≠ 0 := by decide
theorem hpExp254857 : ¬ 254857 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 254857 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp254869 : Nat.Prime 254869 := by norm_num
theorem hc1254869 : (K28Cubic.c1 : ZMod 254869) ≠ 0 := by decide
theorem hpExp254869 : ¬ 254869 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 254869 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp254873 : Nat.Prime 254873 := by norm_num
theorem hc1254873 : (K28Cubic.c1 : ZMod 254873) ≠ 0 := by decide
theorem hpExp254873 : ¬ 254873 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 254873 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp254879 : Nat.Prime 254879 := by norm_num
theorem hc1254879 : (K28Cubic.c1 : ZMod 254879) ≠ 0 := by decide
theorem hpExp254879 : ¬ 254879 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 254879 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp254887 : Nat.Prime 254887 := by norm_num
theorem hc1254887 : (K28Cubic.c1 : ZMod 254887) ≠ 0 := by decide
theorem hpExp254887 : ¬ 254887 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 254887 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp254899 : Nat.Prime 254899 := by norm_num
theorem hc1254899 : (K28Cubic.c1 : ZMod 254899) ≠ 0 := by decide
theorem hpExp254899 : ¬ 254899 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 254899 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp254911 : Nat.Prime 254911 := by norm_num
theorem hc1254911 : (K28Cubic.c1 : ZMod 254911) ≠ 0 := by decide
theorem hpExp254911 : ¬ 254911 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 254911 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp254929 : Nat.Prime 254929 := by norm_num
theorem hc1254929 : (K28Cubic.c1 : ZMod 254929) ≠ 0 := by decide
theorem hpExp254929 : ¬ 254929 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 254929 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp254941 : Nat.Prime 254941 := by norm_num
theorem hc1254941 : (K28Cubic.c1 : ZMod 254941) ≠ 0 := by decide
theorem hpExp254941 : ¬ 254941 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 254941 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp254959 : Nat.Prime 254959 := by norm_num
theorem hc1254959 : (K28Cubic.c1 : ZMod 254959) ≠ 0 := by decide
theorem hpExp254959 : ¬ 254959 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 254959 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp254963 : Nat.Prime 254963 := by norm_num
theorem hc1254963 : (K28Cubic.c1 : ZMod 254963) ≠ 0 := by decide
theorem hpExp254963 : ¬ 254963 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 254963 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp254971 : Nat.Prime 254971 := by norm_num
theorem hc1254971 : (K28Cubic.c1 : ZMod 254971) ≠ 0 := by decide
theorem hpExp254971 : ¬ 254971 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 254971 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp254977 : Nat.Prime 254977 := by norm_num
theorem hc1254977 : (K28Cubic.c1 : ZMod 254977) ≠ 0 := by decide
theorem hpExp254977 : ¬ 254977 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 254977 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp254987 : Nat.Prime 254987 := by norm_num
theorem hc1254987 : (K28Cubic.c1 : ZMod 254987) ≠ 0 := by decide
theorem hpExp254987 : ¬ 254987 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 254987 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp254993 : Nat.Prime 254993 := by norm_num
theorem hc1254993 : (K28Cubic.c1 : ZMod 254993) ≠ 0 := by decide
theorem hpExp254993 : ¬ 254993 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 254993 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp255023 : Nat.Prime 255023 := by norm_num
theorem hc1255023 : (K28Cubic.c1 : ZMod 255023) ≠ 0 := by decide
theorem hpExp255023 : ¬ 255023 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 255023 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp255043 : Nat.Prime 255043 := by norm_num
theorem hc1255043 : (K28Cubic.c1 : ZMod 255043) ≠ 0 := by decide
theorem hpExp255043 : ¬ 255043 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 255043 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp255049 : Nat.Prime 255049 := by norm_num
theorem hc1255049 : (K28Cubic.c1 : ZMod 255049) ≠ 0 := by decide
theorem hpExp255049 : ¬ 255049 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 255049 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp255053 : Nat.Prime 255053 := by norm_num
theorem hc1255053 : (K28Cubic.c1 : ZMod 255053) ≠ 0 := by decide
theorem hpExp255053 : ¬ 255053 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 255053 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp255071 : Nat.Prime 255071 := by norm_num
theorem hc1255071 : (K28Cubic.c1 : ZMod 255071) ≠ 0 := by decide
theorem hpExp255071 : ¬ 255071 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 255071 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp255083 : Nat.Prime 255083 := by norm_num
theorem hc1255083 : (K28Cubic.c1 : ZMod 255083) ≠ 0 := by decide
theorem hpExp255083 : ¬ 255083 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 255083 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp255097 : Nat.Prime 255097 := by norm_num
theorem hc1255097 : (K28Cubic.c1 : ZMod 255097) ≠ 0 := by decide
theorem hpExp255097 : ¬ 255097 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 255097 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp255107 : Nat.Prime 255107 := by norm_num
theorem hc1255107 : (K28Cubic.c1 : ZMod 255107) ≠ 0 := by decide
theorem hpExp255107 : ¬ 255107 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 255107 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp255121 : Nat.Prime 255121 := by norm_num
theorem hc1255121 : (K28Cubic.c1 : ZMod 255121) ≠ 0 := by decide
theorem hpExp255121 : ¬ 255121 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 255121 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp255127 : Nat.Prime 255127 := by norm_num
theorem hc1255127 : (K28Cubic.c1 : ZMod 255127) ≠ 0 := by decide
theorem hpExp255127 : ¬ 255127 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 255127 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp255133 : Nat.Prime 255133 := by norm_num
theorem hc1255133 : (K28Cubic.c1 : ZMod 255133) ≠ 0 := by decide
theorem hpExp255133 : ¬ 255133 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 255133 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp255137 : Nat.Prime 255137 := by norm_num
theorem hc1255137 : (K28Cubic.c1 : ZMod 255137) ≠ 0 := by decide
theorem hpExp255137 : ¬ 255137 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 255137 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp255149 : Nat.Prime 255149 := by norm_num
theorem hc1255149 : (K28Cubic.c1 : ZMod 255149) ≠ 0 := by decide
theorem hpExp255149 : ¬ 255149 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 255149 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp255191 : Nat.Prime 255191 := by norm_num
theorem hc1255191 : (K28Cubic.c1 : ZMod 255191) ≠ 0 := by decide
theorem hpExp255191 : ¬ 255191 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 255191 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp255193 : Nat.Prime 255193 := by norm_num
theorem hc1255193 : (K28Cubic.c1 : ZMod 255193) ≠ 0 := by decide
theorem hpExp255193 : ¬ 255193 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 255193 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp255197 : Nat.Prime 255197 := by norm_num
theorem hc1255197 : (K28Cubic.c1 : ZMod 255197) ≠ 0 := by decide
theorem hpExp255197 : ¬ 255197 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 255197 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp255209 : Nat.Prime 255209 := by norm_num
theorem hc1255209 : (K28Cubic.c1 : ZMod 255209) ≠ 0 := by decide
theorem hpExp255209 : ¬ 255209 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 255209 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp255217 : Nat.Prime 255217 := by norm_num
theorem hc1255217 : (K28Cubic.c1 : ZMod 255217) ≠ 0 := by decide
theorem hpExp255217 : ¬ 255217 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 255217 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp255239 : Nat.Prime 255239 := by norm_num
theorem hc1255239 : (K28Cubic.c1 : ZMod 255239) ≠ 0 := by decide
theorem hpExp255239 : ¬ 255239 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 255239 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp255247 : Nat.Prime 255247 := by norm_num
theorem hc1255247 : (K28Cubic.c1 : ZMod 255247) ≠ 0 := by decide
theorem hpExp255247 : ¬ 255247 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 255247 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp255253 : Nat.Prime 255253 := by norm_num
theorem hc1255253 : (K28Cubic.c1 : ZMod 255253) ≠ 0 := by decide
theorem hpExp255253 : ¬ 255253 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 255253 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp255313 : Nat.Prime 255313 := by norm_num
theorem hc1255313 : (K28Cubic.c1 : ZMod 255313) ≠ 0 := by decide
theorem hpExp255313 : ¬ 255313 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 255313 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp255329 : Nat.Prime 255329 := by norm_num
theorem hc1255329 : (K28Cubic.c1 : ZMod 255329) ≠ 0 := by decide
theorem hpExp255329 : ¬ 255329 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 255329 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp255383 : Nat.Prime 255383 := by norm_num
theorem hc1255383 : (K28Cubic.c1 : ZMod 255383) ≠ 0 := by decide
theorem hpExp255383 : ¬ 255383 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 255383 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp255413 : Nat.Prime 255413 := by norm_num
theorem hc1255413 : (K28Cubic.c1 : ZMod 255413) ≠ 0 := by decide
theorem hpExp255413 : ¬ 255413 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 255413 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp255419 : Nat.Prime 255419 := by norm_num
theorem hc1255419 : (K28Cubic.c1 : ZMod 255419) ≠ 0 := by decide
theorem hpExp255419 : ¬ 255419 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 255419 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp255443 : Nat.Prime 255443 := by norm_num
theorem hc1255443 : (K28Cubic.c1 : ZMod 255443) ≠ 0 := by decide
theorem hpExp255443 : ¬ 255443 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 255443 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp255457 : Nat.Prime 255457 := by norm_num
theorem hc1255457 : (K28Cubic.c1 : ZMod 255457) ≠ 0 := by decide
theorem hpExp255457 : ¬ 255457 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 255457 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp255467 : Nat.Prime 255467 := by norm_num
theorem hc1255467 : (K28Cubic.c1 : ZMod 255467) ≠ 0 := by decide
theorem hpExp255467 : ¬ 255467 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 255467 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp255469 : Nat.Prime 255469 := by norm_num
theorem hc1255469 : (K28Cubic.c1 : ZMod 255469) ≠ 0 := by decide
theorem hpExp255469 : ¬ 255469 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 255469 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp255473 : Nat.Prime 255473 := by norm_num
theorem hc1255473 : (K28Cubic.c1 : ZMod 255473) ≠ 0 := by decide
theorem hpExp255473 : ¬ 255473 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 255473 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp255499 : Nat.Prime 255499 := by norm_num
theorem hc1255499 : (K28Cubic.c1 : ZMod 255499) ≠ 0 := by decide
theorem hpExp255499 : ¬ 255499 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 255499 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp255503 : Nat.Prime 255503 := by norm_num
theorem hc1255503 : (K28Cubic.c1 : ZMod 255503) ≠ 0 := by decide
theorem hpExp255503 : ¬ 255503 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 255503 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp255551 : Nat.Prime 255551 := by norm_num
theorem hc1255551 : (K28Cubic.c1 : ZMod 255551) ≠ 0 := by decide
theorem hpExp255551 : ¬ 255551 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 255551 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp255589 : Nat.Prime 255589 := by norm_num
theorem hc1255589 : (K28Cubic.c1 : ZMod 255589) ≠ 0 := by decide
theorem hpExp255589 : ¬ 255589 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 255589 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp255617 : Nat.Prime 255617 := by norm_num
theorem hc1255617 : (K28Cubic.c1 : ZMod 255617) ≠ 0 := by decide
theorem hpExp255617 : ¬ 255617 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 255617 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp255637 : Nat.Prime 255637 := by norm_num
theorem hc1255637 : (K28Cubic.c1 : ZMod 255637) ≠ 0 := by decide
theorem hpExp255637 : ¬ 255637 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 255637 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp255649 : Nat.Prime 255649 := by norm_num
theorem hc1255649 : (K28Cubic.c1 : ZMod 255649) ≠ 0 := by decide
theorem hpExp255649 : ¬ 255649 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 255649 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp255653 : Nat.Prime 255653 := by norm_num
theorem hc1255653 : (K28Cubic.c1 : ZMod 255653) ≠ 0 := by decide
theorem hpExp255653 : ¬ 255653 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 255653 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp255667 : Nat.Prime 255667 := by norm_num
theorem hc1255667 : (K28Cubic.c1 : ZMod 255667) ≠ 0 := by decide
theorem hpExp255667 : ¬ 255667 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 255667 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp255679 : Nat.Prime 255679 := by norm_num
theorem hc1255679 : (K28Cubic.c1 : ZMod 255679) ≠ 0 := by decide
theorem hpExp255679 : ¬ 255679 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 255679 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp255733 : Nat.Prime 255733 := by norm_num
theorem hc1255733 : (K28Cubic.c1 : ZMod 255733) ≠ 0 := by decide
theorem hpExp255733 : ¬ 255733 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 255733 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp255743 : Nat.Prime 255743 := by norm_num
theorem hc1255743 : (K28Cubic.c1 : ZMod 255743) ≠ 0 := by decide
theorem hpExp255743 : ¬ 255743 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 255743 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp255763 : Nat.Prime 255763 := by norm_num
theorem hc1255763 : (K28Cubic.c1 : ZMod 255763) ≠ 0 := by decide
theorem hpExp255763 : ¬ 255763 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 255763 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp255767 : Nat.Prime 255767 := by norm_num
theorem hc1255767 : (K28Cubic.c1 : ZMod 255767) ≠ 0 := by decide
theorem hpExp255767 : ¬ 255767 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 255767 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp255803 : Nat.Prime 255803 := by norm_num
theorem hc1255803 : (K28Cubic.c1 : ZMod 255803) ≠ 0 := by decide
theorem hpExp255803 : ¬ 255803 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 255803 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp255839 : Nat.Prime 255839 := by norm_num
theorem hc1255839 : (K28Cubic.c1 : ZMod 255839) ≠ 0 := by decide
theorem hpExp255839 : ¬ 255839 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 255839 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp255851 : Nat.Prime 255851 := by norm_num
theorem hc1255851 : (K28Cubic.c1 : ZMod 255851) ≠ 0 := by decide
theorem hpExp255851 : ¬ 255851 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 255851 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp255859 : Nat.Prime 255859 := by norm_num
theorem hc1255859 : (K28Cubic.c1 : ZMod 255859) ≠ 0 := by decide
theorem hpExp255859 : ¬ 255859 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 255859 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp255869 : Nat.Prime 255869 := by norm_num
theorem hc1255869 : (K28Cubic.c1 : ZMod 255869) ≠ 0 := by decide
theorem hpExp255869 : ¬ 255869 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 255869 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp255877 : Nat.Prime 255877 := by norm_num
theorem hc1255877 : (K28Cubic.c1 : ZMod 255877) ≠ 0 := by decide
theorem hpExp255877 : ¬ 255877 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 255877 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp255887 : Nat.Prime 255887 := by norm_num
theorem hc1255887 : (K28Cubic.c1 : ZMod 255887) ≠ 0 := by decide
theorem hpExp255887 : ¬ 255887 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 255887 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp255917 : Nat.Prime 255917 := by norm_num
theorem hc1255917 : (K28Cubic.c1 : ZMod 255917) ≠ 0 := by decide
theorem hpExp255917 : ¬ 255917 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 255917 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp255919 : Nat.Prime 255919 := by norm_num
theorem hc1255919 : (K28Cubic.c1 : ZMod 255919) ≠ 0 := by decide
theorem hpExp255919 : ¬ 255919 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 255919 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp255923 : Nat.Prime 255923 := by norm_num
theorem hc1255923 : (K28Cubic.c1 : ZMod 255923) ≠ 0 := by decide
theorem hpExp255923 : ¬ 255923 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 255923 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp255947 : Nat.Prime 255947 := by norm_num
theorem hc1255947 : (K28Cubic.c1 : ZMod 255947) ≠ 0 := by decide
theorem hpExp255947 : ¬ 255947 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 255947 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp255973 : Nat.Prime 255973 := by norm_num
theorem hc1255973 : (K28Cubic.c1 : ZMod 255973) ≠ 0 := by decide
theorem hpExp255973 : ¬ 255973 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 255973 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp255977 : Nat.Prime 255977 := by norm_num
theorem hc1255977 : (K28Cubic.c1 : ZMod 255977) ≠ 0 := by decide
theorem hpExp255977 : ¬ 255977 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 255977 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp255989 : Nat.Prime 255989 := by norm_num
theorem hc1255989 : (K28Cubic.c1 : ZMod 255989) ≠ 0 := by decide
theorem hpExp255989 : ¬ 255989 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 255989 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block22272

/-- Raw-root certificates 22272 through 22527; original columns are stored explicitly. -/
def cert22272 : Fin 256 → RootCert := ![
  { original := ⟨22289, by norm_num⟩, p := 253003, hp := Block22272.hp253003, r := 230647, t := 78364, hrt := by decide, hc1 := Block22272.hc1253003, hpExp := Block22272.hpExp253003, ht := by decide },
  { original := ⟨22290, by norm_num⟩, p := 253013, hp := Block22272.hp253013, r := 28919, t := 12299, hrt := by decide, hc1 := Block22272.hc1253013, hpExp := Block22272.hpExp253013, ht := by decide },
  { original := ⟨22291, by norm_num⟩, p := 253049, hp := Block22272.hp253049, r := 160147, t := 161879, hrt := by decide, hc1 := Block22272.hc1253049, hpExp := Block22272.hpExp253049, ht := by decide },
  { original := ⟨22292, by norm_num⟩, p := 253081, hp := Block22272.hp253081, r := 158056, t := 74138, hrt := by decide, hc1 := Block22272.hc1253081, hpExp := Block22272.hpExp253081, ht := by decide },
  { original := ⟨22293, by norm_num⟩, p := 253109, hp := Block22272.hp253109, r := 113860, t := 101271, hrt := by decide, hc1 := Block22272.hc1253109, hpExp := Block22272.hpExp253109, ht := by decide },
  { original := ⟨22294, by norm_num⟩, p := 253109, hp := Block22272.hp253109, r := 200479, t := 193828, hrt := by decide, hc1 := Block22272.hc1253109, hpExp := Block22272.hpExp253109, ht := by decide },
  { original := ⟨22295, by norm_num⟩, p := 253109, hp := Block22272.hp253109, r := 237154, t := 211119, hrt := by decide, hc1 := Block22272.hc1253109, hpExp := Block22272.hpExp253109, ht := by decide },
  { original := ⟨22296, by norm_num⟩, p := 253133, hp := Block22272.hp253133, r := 72949, t := 133877, hrt := by decide, hc1 := Block22272.hc1253133, hpExp := Block22272.hpExp253133, ht := by decide },
  { original := ⟨22297, by norm_num⟩, p := 253159, hp := Block22272.hp253159, r := 49134, t := 139411, hrt := by decide, hc1 := Block22272.hc1253159, hpExp := Block22272.hpExp253159, ht := by decide },
  { original := ⟨22298, by norm_num⟩, p := 253229, hp := Block22272.hp253229, r := 122811, t := 229138, hrt := by decide, hc1 := Block22272.hc1253229, hpExp := Block22272.hpExp253229, ht := by decide },
  { original := ⟨22299, by norm_num⟩, p := 253307, hp := Block22272.hp253307, r := 38495, t := 211489, hrt := by decide, hc1 := Block22272.hc1253307, hpExp := Block22272.hpExp253307, ht := by decide },
  { original := ⟨22300, by norm_num⟩, p := 253343, hp := Block22272.hp253343, r := 75856, t := 87406, hrt := by decide, hc1 := Block22272.hc1253343, hpExp := Block22272.hpExp253343, ht := by decide },
  { original := ⟨22301, by norm_num⟩, p := 253343, hp := Block22272.hp253343, r := 157963, t := 221598, hrt := by decide, hc1 := Block22272.hc1253343, hpExp := Block22272.hpExp253343, ht := by decide },
  { original := ⟨22302, by norm_num⟩, p := 253343, hp := Block22272.hp253343, r := 176338, t := 197682, hrt := by decide, hc1 := Block22272.hc1253343, hpExp := Block22272.hpExp253343, ht := by decide },
  { original := ⟨22303, by norm_num⟩, p := 253349, hp := Block22272.hp253349, r := 106478, t := 216526, hrt := by decide, hc1 := Block22272.hc1253349, hpExp := Block22272.hpExp253349, ht := by decide },
  { original := ⟨22304, by norm_num⟩, p := 253369, hp := Block22272.hp253369, r := 72237, t := 98402, hrt := by decide, hc1 := Block22272.hc1253369, hpExp := Block22272.hpExp253369, ht := by decide },
  { original := ⟨22305, by norm_num⟩, p := 253369, hp := Block22272.hp253369, r := 129256, t := 45373, hrt := by decide, hc1 := Block22272.hc1253369, hpExp := Block22272.hpExp253369, ht := by decide },
  { original := ⟨22306, by norm_num⟩, p := 253369, hp := Block22272.hp253369, r := 138819, t := 109594, hrt := by decide, hc1 := Block22272.hc1253369, hpExp := Block22272.hpExp253369, ht := by decide },
  { original := ⟨22307, by norm_num⟩, p := 253433, hp := Block22272.hp253433, r := 77555, t := 23038, hrt := by decide, hc1 := Block22272.hc1253433, hpExp := Block22272.hpExp253433, ht := by decide },
  { original := ⟨22308, by norm_num⟩, p := 253447, hp := Block22272.hp253447, r := 36581, t := 127592, hrt := by decide, hc1 := Block22272.hc1253447, hpExp := Block22272.hpExp253447, ht := by decide },
  { original := ⟨22309, by norm_num⟩, p := 253447, hp := Block22272.hp253447, r := 103938, t := 75856, hrt := by decide, hc1 := Block22272.hc1253447, hpExp := Block22272.hpExp253447, ht := by decide },
  { original := ⟨22310, by norm_num⟩, p := 253447, hp := Block22272.hp253447, r := 236074, t := 49999, hrt := by decide, hc1 := Block22272.hc1253447, hpExp := Block22272.hpExp253447, ht := by decide },
  { original := ⟨22311, by norm_num⟩, p := 253481, hp := Block22272.hp253481, r := 79680, t := 72767, hrt := by decide, hc1 := Block22272.hc1253481, hpExp := Block22272.hpExp253481, ht := by decide },
  { original := ⟨22312, by norm_num⟩, p := 253493, hp := Block22272.hp253493, r := 77982, t := 97840, hrt := by decide, hc1 := Block22272.hc1253493, hpExp := Block22272.hpExp253493, ht := by decide },
  { original := ⟨22313, by norm_num⟩, p := 253493, hp := Block22272.hp253493, r := 230951, t := 207243, hrt := by decide, hc1 := Block22272.hc1253493, hpExp := Block22272.hpExp253493, ht := by decide },
  { original := ⟨22314, by norm_num⟩, p := 253493, hp := Block22272.hp253493, r := 246859, t := 201903, hrt := by decide, hc1 := Block22272.hc1253493, hpExp := Block22272.hpExp253493, ht := by decide },
  { original := ⟨22315, by norm_num⟩, p := 253507, hp := Block22272.hp253507, r := 85367, t := 182647, hrt := by decide, hc1 := Block22272.hc1253507, hpExp := Block22272.hpExp253507, ht := by decide },
  { original := ⟨22316, by norm_num⟩, p := 253537, hp := Block22272.hp253537, r := 86108, t := 128302, hrt := by decide, hc1 := Block22272.hc1253537, hpExp := Block22272.hpExp253537, ht := by decide },
  { original := ⟨22317, by norm_num⟩, p := 253537, hp := Block22272.hp253537, r := 122779, t := 102612, hrt := by decide, hc1 := Block22272.hc1253537, hpExp := Block22272.hpExp253537, ht := by decide },
  { original := ⟨22318, by norm_num⟩, p := 253537, hp := Block22272.hp253537, r := 138100, t := 22623, hrt := by decide, hc1 := Block22272.hc1253537, hpExp := Block22272.hpExp253537, ht := by decide },
  { original := ⟨22319, by norm_num⟩, p := 253543, hp := Block22272.hp253543, r := 33883, t := 138531, hrt := by decide, hc1 := Block22272.hc1253543, hpExp := Block22272.hpExp253543, ht := by decide },
  { original := ⟨22320, by norm_num⟩, p := 253553, hp := Block22272.hp253553, r := 98422, t := 246944, hrt := by decide, hc1 := Block22272.hc1253553, hpExp := Block22272.hpExp253553, ht := by decide },
  { original := ⟨22321, by norm_num⟩, p := 253553, hp := Block22272.hp253553, r := 198786, t := 110561, hrt := by decide, hc1 := Block22272.hc1253553, hpExp := Block22272.hpExp253553, ht := by decide },
  { original := ⟨22322, by norm_num⟩, p := 253553, hp := Block22272.hp253553, r := 238437, t := 149601, hrt := by decide, hc1 := Block22272.hc1253553, hpExp := Block22272.hpExp253553, ht := by decide },
  { original := ⟨22323, by norm_num⟩, p := 253573, hp := Block22272.hp253573, r := 202153, t := 156084, hrt := by decide, hc1 := Block22272.hc1253573, hpExp := Block22272.hpExp253573, ht := by decide },
  { original := ⟨22324, by norm_num⟩, p := 253607, hp := Block22272.hp253607, r := 49784, t := 167886, hrt := by decide, hc1 := Block22272.hc1253607, hpExp := Block22272.hpExp253607, ht := by decide },
  { original := ⟨22325, by norm_num⟩, p := 253609, hp := Block22272.hp253609, r := 25301, t := 213696, hrt := by decide, hc1 := Block22272.hc1253609, hpExp := Block22272.hpExp253609, ht := by decide },
  { original := ⟨22326, by norm_num⟩, p := 253609, hp := Block22272.hp253609, r := 125792, t := 76898, hrt := by decide, hc1 := Block22272.hc1253609, hpExp := Block22272.hpExp253609, ht := by decide },
  { original := ⟨22327, by norm_num⟩, p := 253609, hp := Block22272.hp253609, r := 227909, t := 216624, hrt := by decide, hc1 := Block22272.hc1253609, hpExp := Block22272.hpExp253609, ht := by decide },
  { original := ⟨22328, by norm_num⟩, p := 253613, hp := Block22272.hp253613, r := 136465, t := 3007, hrt := by decide, hc1 := Block22272.hc1253613, hpExp := Block22272.hpExp253613, ht := by decide },
  { original := ⟨22329, by norm_num⟩, p := 253633, hp := Block22272.hp253633, r := 2003, t := 9966, hrt := by decide, hc1 := Block22272.hc1253633, hpExp := Block22272.hpExp253633, ht := by decide },
  { original := ⟨22330, by norm_num⟩, p := 253633, hp := Block22272.hp253633, r := 191177, t := 160036, hrt := by decide, hc1 := Block22272.hc1253633, hpExp := Block22272.hpExp253633, ht := by decide },
  { original := ⟨22331, by norm_num⟩, p := 253633, hp := Block22272.hp253633, r := 232606, t := 83631, hrt := by decide, hc1 := Block22272.hc1253633, hpExp := Block22272.hpExp253633, ht := by decide },
  { original := ⟨22332, by norm_num⟩, p := 253637, hp := Block22272.hp253637, r := 225142, t := 129010, hrt := by decide, hc1 := Block22272.hc1253637, hpExp := Block22272.hpExp253637, ht := by decide },
  { original := ⟨22333, by norm_num⟩, p := 253661, hp := Block22272.hp253661, r := 228924, t := 28619, hrt := by decide, hc1 := Block22272.hc1253661, hpExp := Block22272.hpExp253661, ht := by decide },
  { original := ⟨22334, by norm_num⟩, p := 253681, hp := Block22272.hp253681, r := 9793, t := 68976, hrt := by decide, hc1 := Block22272.hc1253681, hpExp := Block22272.hpExp253681, ht := by decide },
  { original := ⟨22335, by norm_num⟩, p := 253681, hp := Block22272.hp253681, r := 53342, t := 226518, hrt := by decide, hc1 := Block22272.hc1253681, hpExp := Block22272.hpExp253681, ht := by decide },
  { original := ⟨22336, by norm_num⟩, p := 253681, hp := Block22272.hp253681, r := 253059, t := 211868, hrt := by decide, hc1 := Block22272.hc1253681, hpExp := Block22272.hpExp253681, ht := by decide },
  { original := ⟨22337, by norm_num⟩, p := 253703, hp := Block22272.hp253703, r := 166375, t := 184168, hrt := by decide, hc1 := Block22272.hc1253703, hpExp := Block22272.hpExp253703, ht := by decide },
  { original := ⟨22338, by norm_num⟩, p := 253717, hp := Block22272.hp253717, r := 92540, t := 178457, hrt := by decide, hc1 := Block22272.hc1253717, hpExp := Block22272.hpExp253717, ht := by decide },
  { original := ⟨22339, by norm_num⟩, p := 253733, hp := Block22272.hp253733, r := 139785, t := 175987, hrt := by decide, hc1 := Block22272.hc1253733, hpExp := Block22272.hpExp253733, ht := by decide },
  { original := ⟨22340, by norm_num⟩, p := 253741, hp := Block22272.hp253741, r := 64443, t := 203497, hrt := by decide, hc1 := Block22272.hc1253741, hpExp := Block22272.hpExp253741, ht := by decide },
  { original := ⟨22341, by norm_num⟩, p := 253751, hp := Block22272.hp253751, r := 64118, t := 205132, hrt := by decide, hc1 := Block22272.hc1253751, hpExp := Block22272.hpExp253751, ht := by decide },
  { original := ⟨22342, by norm_num⟩, p := 253763, hp := Block22272.hp253763, r := 134325, t := 239101, hrt := by decide, hc1 := Block22272.hc1253763, hpExp := Block22272.hpExp253763, ht := by decide },
  { original := ⟨22343, by norm_num⟩, p := 253777, hp := Block22272.hp253777, r := 128874, t := 126159, hrt := by decide, hc1 := Block22272.hc1253777, hpExp := Block22272.hpExp253777, ht := by decide },
  { original := ⟨22344, by norm_num⟩, p := 253789, hp := Block22272.hp253789, r := 251829, t := 85048, hrt := by decide, hc1 := Block22272.hc1253789, hpExp := Block22272.hpExp253789, ht := by decide },
  { original := ⟨22345, by norm_num⟩, p := 253801, hp := Block22272.hp253801, r := 208674, t := 52078, hrt := by decide, hc1 := Block22272.hc1253801, hpExp := Block22272.hpExp253801, ht := by decide },
  { original := ⟨22346, by norm_num⟩, p := 253811, hp := Block22272.hp253811, r := 35243, t := 242421, hrt := by decide, hc1 := Block22272.hc1253811, hpExp := Block22272.hpExp253811, ht := by decide },
  { original := ⟨22347, by norm_num⟩, p := 253823, hp := Block22272.hp253823, r := 99441, t := 142092, hrt := by decide, hc1 := Block22272.hc1253823, hpExp := Block22272.hpExp253823, ht := by decide },
  { original := ⟨22348, by norm_num⟩, p := 253853, hp := Block22272.hp253853, r := 57045, t := 169245, hrt := by decide, hc1 := Block22272.hc1253853, hpExp := Block22272.hpExp253853, ht := by decide },
  { original := ⟨22349, by norm_num⟩, p := 253853, hp := Block22272.hp253853, r := 177900, t := 26220, hrt := by decide, hc1 := Block22272.hc1253853, hpExp := Block22272.hpExp253853, ht := by decide },
  { original := ⟨22350, by norm_num⟩, p := 253853, hp := Block22272.hp253853, r := 215333, t := 58388, hrt := by decide, hc1 := Block22272.hc1253853, hpExp := Block22272.hpExp253853, ht := by decide },
  { original := ⟨22351, by norm_num⟩, p := 253867, hp := Block22272.hp253867, r := 26659, t := 184217, hrt := by decide, hc1 := Block22272.hc1253867, hpExp := Block22272.hpExp253867, ht := by decide },
  { original := ⟨22352, by norm_num⟩, p := 253871, hp := Block22272.hp253871, r := 130357, t := 215954, hrt := by decide, hc1 := Block22272.hc1253871, hpExp := Block22272.hpExp253871, ht := by decide },
  { original := ⟨22353, by norm_num⟩, p := 253879, hp := Block22272.hp253879, r := 52160, t := 86340, hrt := by decide, hc1 := Block22272.hc1253879, hpExp := Block22272.hpExp253879, ht := by decide },
  { original := ⟨22354, by norm_num⟩, p := 253907, hp := Block22272.hp253907, r := 71644, t := 225839, hrt := by decide, hc1 := Block22272.hc1253907, hpExp := Block22272.hpExp253907, ht := by decide },
  { original := ⟨22355, by norm_num⟩, p := 253909, hp := Block22272.hp253909, r := 20200, t := 227834, hrt := by decide, hc1 := Block22272.hc1253909, hpExp := Block22272.hpExp253909, ht := by decide },
  { original := ⟨22356, by norm_num⟩, p := 253909, hp := Block22272.hp253909, r := 42853, t := 119661, hrt := by decide, hc1 := Block22272.hc1253909, hpExp := Block22272.hpExp253909, ht := by decide },
  { original := ⟨22357, by norm_num⟩, p := 253909, hp := Block22272.hp253909, r := 167232, t := 160323, hrt := by decide, hc1 := Block22272.hc1253909, hpExp := Block22272.hpExp253909, ht := by decide },
  { original := ⟨22358, by norm_num⟩, p := 253949, hp := Block22272.hp253949, r := 153446, t := 147026, hrt := by decide, hc1 := Block22272.hc1253949, hpExp := Block22272.hpExp253949, ht := by decide },
  { original := ⟨22359, by norm_num⟩, p := 253949, hp := Block22272.hp253949, r := 204948, t := 170846, hrt := by decide, hc1 := Block22272.hc1253949, hpExp := Block22272.hpExp253949, ht := by decide },
  { original := ⟨22360, by norm_num⟩, p := 253949, hp := Block22272.hp253949, r := 218059, t := 190026, hrt := by decide, hc1 := Block22272.hc1253949, hpExp := Block22272.hpExp253949, ht := by decide },
  { original := ⟨22361, by norm_num⟩, p := 253969, hp := Block22272.hp253969, r := 56683, t := 177957, hrt := by decide, hc1 := Block22272.hc1253969, hpExp := Block22272.hpExp253969, ht := by decide },
  { original := ⟨22362, by norm_num⟩, p := 253987, hp := Block22272.hp253987, r := 67502, t := 106639, hrt := by decide, hc1 := Block22272.hc1253987, hpExp := Block22272.hpExp253987, ht := by decide },
  { original := ⟨22363, by norm_num⟩, p := 253993, hp := Block22272.hp253993, r := 68575, t := 240309, hrt := by decide, hc1 := Block22272.hc1253993, hpExp := Block22272.hpExp253993, ht := by decide },
  { original := ⟨22364, by norm_num⟩, p := 253999, hp := Block22272.hp253999, r := 11497, t := 13878, hrt := by decide, hc1 := Block22272.hc1253999, hpExp := Block22272.hpExp253999, ht := by decide },
  { original := ⟨22365, by norm_num⟩, p := 254003, hp := Block22272.hp254003, r := 79714, t := 75618, hrt := by decide, hc1 := Block22272.hc1254003, hpExp := Block22272.hpExp254003, ht := by decide },
  { original := ⟨22366, by norm_num⟩, p := 254039, hp := Block22272.hp254039, r := 47159, t := 84288, hrt := by decide, hc1 := Block22272.hc1254039, hpExp := Block22272.hpExp254039, ht := by decide },
  { original := ⟨22367, by norm_num⟩, p := 254047, hp := Block22272.hp254047, r := 211045, t := 174809, hrt := by decide, hc1 := Block22272.hc1254047, hpExp := Block22272.hpExp254047, ht := by decide },
  { original := ⟨22368, by norm_num⟩, p := 254053, hp := Block22272.hp254053, r := 188372, t := 30314, hrt := by decide, hc1 := Block22272.hc1254053, hpExp := Block22272.hpExp254053, ht := by decide },
  { original := ⟨22369, by norm_num⟩, p := 254083, hp := Block22272.hp254083, r := 204164, t := 155909, hrt := by decide, hc1 := Block22272.hc1254083, hpExp := Block22272.hpExp254083, ht := by decide },
  { original := ⟨22370, by norm_num⟩, p := 254119, hp := Block22272.hp254119, r := 87145, t := 54473, hrt := by decide, hc1 := Block22272.hc1254119, hpExp := Block22272.hpExp254119, ht := by decide },
  { original := ⟨22371, by norm_num⟩, p := 254147, hp := Block22272.hp254147, r := 45778, t := 16186, hrt := by decide, hc1 := Block22272.hc1254147, hpExp := Block22272.hpExp254147, ht := by decide },
  { original := ⟨22372, by norm_num⟩, p := 254179, hp := Block22272.hp254179, r := 127414, t := 34341, hrt := by decide, hc1 := Block22272.hc1254179, hpExp := Block22272.hpExp254179, ht := by decide },
  { original := ⟨22373, by norm_num⟩, p := 254197, hp := Block22272.hp254197, r := 219385, t := 73741, hrt := by decide, hc1 := Block22272.hc1254197, hpExp := Block22272.hpExp254197, ht := by decide },
  { original := ⟨22374, by norm_num⟩, p := 254207, hp := Block22272.hp254207, r := 234743, t := 166079, hrt := by decide, hc1 := Block22272.hc1254207, hpExp := Block22272.hpExp254207, ht := by decide },
  { original := ⟨22375, by norm_num⟩, p := 254209, hp := Block22272.hp254209, r := 157058, t := 15963, hrt := by decide, hc1 := Block22272.hc1254209, hpExp := Block22272.hpExp254209, ht := by decide },
  { original := ⟨22376, by norm_num⟩, p := 254213, hp := Block22272.hp254213, r := 223162, t := 167887, hrt := by decide, hc1 := Block22272.hc1254213, hpExp := Block22272.hpExp254213, ht := by decide },
  { original := ⟨22377, by norm_num⟩, p := 254281, hp := Block22272.hp254281, r := 98276, t := 188154, hrt := by decide, hc1 := Block22272.hc1254281, hpExp := Block22272.hpExp254281, ht := by decide },
  { original := ⟨22378, by norm_num⟩, p := 254281, hp := Block22272.hp254281, r := 130544, t := 49869, hrt := by decide, hc1 := Block22272.hc1254281, hpExp := Block22272.hpExp254281, ht := by decide },
  { original := ⟨22379, by norm_num⟩, p := 254281, hp := Block22272.hp254281, r := 236133, t := 16258, hrt := by decide, hc1 := Block22272.hc1254281, hpExp := Block22272.hpExp254281, ht := by decide },
  { original := ⟨22380, by norm_num⟩, p := 254291, hp := Block22272.hp254291, r := 81820, t := 206702, hrt := by decide, hc1 := Block22272.hc1254291, hpExp := Block22272.hpExp254291, ht := by decide },
  { original := ⟨22381, by norm_num⟩, p := 254329, hp := Block22272.hp254329, r := 104194, t := 142309, hrt := by decide, hc1 := Block22272.hc1254329, hpExp := Block22272.hpExp254329, ht := by decide },
  { original := ⟨22382, by norm_num⟩, p := 254369, hp := Block22272.hp254369, r := 41709, t := 74919, hrt := by decide, hc1 := Block22272.hc1254369, hpExp := Block22272.hpExp254369, ht := by decide },
  { original := ⟨22383, by norm_num⟩, p := 254377, hp := Block22272.hp254377, r := 120253, t := 36696, hrt := by decide, hc1 := Block22272.hc1254377, hpExp := Block22272.hpExp254377, ht := by decide },
  { original := ⟨22384, by norm_num⟩, p := 254383, hp := Block22272.hp254383, r := 61398, t := 130207, hrt := by decide, hc1 := Block22272.hc1254383, hpExp := Block22272.hpExp254383, ht := by decide },
  { original := ⟨22385, by norm_num⟩, p := 254389, hp := Block22272.hp254389, r := 183984, t := 92562, hrt := by decide, hc1 := Block22272.hc1254389, hpExp := Block22272.hpExp254389, ht := by decide },
  { original := ⟨22386, by norm_num⟩, p := 254407, hp := Block22272.hp254407, r := 143372, t := 177135, hrt := by decide, hc1 := Block22272.hc1254407, hpExp := Block22272.hpExp254407, ht := by decide },
  { original := ⟨22387, by norm_num⟩, p := 254413, hp := Block22272.hp254413, r := 5252, t := 191449, hrt := by decide, hc1 := Block22272.hc1254413, hpExp := Block22272.hpExp254413, ht := by decide },
  { original := ⟨22388, by norm_num⟩, p := 254413, hp := Block22272.hp254413, r := 62361, t := 116768, hrt := by decide, hc1 := Block22272.hc1254413, hpExp := Block22272.hpExp254413, ht := by decide },
  { original := ⟨22389, by norm_num⟩, p := 254413, hp := Block22272.hp254413, r := 147902, t := 200609, hrt := by decide, hc1 := Block22272.hc1254413, hpExp := Block22272.hpExp254413, ht := by decide },
  { original := ⟨22390, by norm_num⟩, p := 254437, hp := Block22272.hp254437, r := 45631, t := 185172, hrt := by decide, hc1 := Block22272.hc1254437, hpExp := Block22272.hpExp254437, ht := by decide },
  { original := ⟨22391, by norm_num⟩, p := 254437, hp := Block22272.hp254437, r := 106630, t := 107441, hrt := by decide, hc1 := Block22272.hc1254437, hpExp := Block22272.hpExp254437, ht := by decide },
  { original := ⟨22392, by norm_num⟩, p := 254437, hp := Block22272.hp254437, r := 116713, t := 216261, hrt := by decide, hc1 := Block22272.hc1254437, hpExp := Block22272.hpExp254437, ht := by decide },
  { original := ⟨22393, by norm_num⟩, p := 254461, hp := Block22272.hp254461, r := 124080, t := 164104, hrt := by decide, hc1 := Block22272.hc1254461, hpExp := Block22272.hpExp254461, ht := by decide },
  { original := ⟨22394, by norm_num⟩, p := 254489, hp := Block22272.hp254489, r := 208093, t := 82451, hrt := by decide, hc1 := Block22272.hc1254489, hpExp := Block22272.hpExp254489, ht := by decide },
  { original := ⟨22395, by norm_num⟩, p := 254491, hp := Block22272.hp254491, r := 23811, t := 138001, hrt := by decide, hc1 := Block22272.hc1254491, hpExp := Block22272.hpExp254491, ht := by decide },
  { original := ⟨22396, by norm_num⟩, p := 254537, hp := Block22272.hp254537, r := 140927, t := 44716, hrt := by decide, hc1 := Block22272.hc1254537, hpExp := Block22272.hpExp254537, ht := by decide },
  { original := ⟨22397, by norm_num⟩, p := 254557, hp := Block22272.hp254557, r := 133254, t := 43546, hrt := by decide, hc1 := Block22272.hc1254557, hpExp := Block22272.hpExp254557, ht := by decide },
  { original := ⟨22398, by norm_num⟩, p := 254593, hp := Block22272.hp254593, r := 23106, t := 66156, hrt := by decide, hc1 := Block22272.hc1254593, hpExp := Block22272.hpExp254593, ht := by decide },
  { original := ⟨22399, by norm_num⟩, p := 254593, hp := Block22272.hp254593, r := 67244, t := 174337, hrt := by decide, hc1 := Block22272.hc1254593, hpExp := Block22272.hpExp254593, ht := by decide },
  { original := ⟨22400, by norm_num⟩, p := 254593, hp := Block22272.hp254593, r := 172199, t := 14100, hrt := by decide, hc1 := Block22272.hc1254593, hpExp := Block22272.hpExp254593, ht := by decide },
  { original := ⟨22401, by norm_num⟩, p := 254623, hp := Block22272.hp254623, r := 118857, t := 69767, hrt := by decide, hc1 := Block22272.hc1254623, hpExp := Block22272.hpExp254623, ht := by decide },
  { original := ⟨22402, by norm_num⟩, p := 254627, hp := Block22272.hp254627, r := 17236, t := 170511, hrt := by decide, hc1 := Block22272.hc1254627, hpExp := Block22272.hpExp254627, ht := by decide },
  { original := ⟨22403, by norm_num⟩, p := 254627, hp := Block22272.hp254627, r := 48824, t := 142951, hrt := by decide, hc1 := Block22272.hc1254627, hpExp := Block22272.hpExp254627, ht := by decide },
  { original := ⟨22404, by norm_num⟩, p := 254627, hp := Block22272.hp254627, r := 178251, t := 195792, hrt := by decide, hc1 := Block22272.hc1254627, hpExp := Block22272.hpExp254627, ht := by decide },
  { original := ⟨22405, by norm_num⟩, p := 254663, hp := Block22272.hp254663, r := 199429, t := 74934, hrt := by decide, hc1 := Block22272.hc1254663, hpExp := Block22272.hpExp254663, ht := by decide },
  { original := ⟨22406, by norm_num⟩, p := 254699, hp := Block22272.hp254699, r := 202101, t := 246817, hrt := by decide, hc1 := Block22272.hc1254699, hpExp := Block22272.hpExp254699, ht := by decide },
  { original := ⟨22407, by norm_num⟩, p := 254729, hp := Block22272.hp254729, r := 91884, t := 250033, hrt := by decide, hc1 := Block22272.hc1254729, hpExp := Block22272.hpExp254729, ht := by decide },
  { original := ⟨22408, by norm_num⟩, p := 254729, hp := Block22272.hp254729, r := 102062, t := 74644, hrt := by decide, hc1 := Block22272.hc1254729, hpExp := Block22272.hpExp254729, ht := by decide },
  { original := ⟨22409, by norm_num⟩, p := 254729, hp := Block22272.hp254729, r := 214647, t := 184781, hrt := by decide, hc1 := Block22272.hc1254729, hpExp := Block22272.hpExp254729, ht := by decide },
  { original := ⟨22410, by norm_num⟩, p := 254731, hp := Block22272.hp254731, r := 52633, t := 90600, hrt := by decide, hc1 := Block22272.hc1254731, hpExp := Block22272.hpExp254731, ht := by decide },
  { original := ⟨22411, by norm_num⟩, p := 254773, hp := Block22272.hp254773, r := 175855, t := 125850, hrt := by decide, hc1 := Block22272.hc1254773, hpExp := Block22272.hpExp254773, ht := by decide },
  { original := ⟨22412, by norm_num⟩, p := 254783, hp := Block22272.hp254783, r := 69372, t := 137657, hrt := by decide, hc1 := Block22272.hc1254783, hpExp := Block22272.hpExp254783, ht := by decide },
  { original := ⟨22413, by norm_num⟩, p := 254827, hp := Block22272.hp254827, r := 230444, t := 83602, hrt := by decide, hc1 := Block22272.hc1254827, hpExp := Block22272.hpExp254827, ht := by decide },
  { original := ⟨22414, by norm_num⟩, p := 254857, hp := Block22272.hp254857, r := 205326, t := 88194, hrt := by decide, hc1 := Block22272.hc1254857, hpExp := Block22272.hpExp254857, ht := by decide },
  { original := ⟨22415, by norm_num⟩, p := 254869, hp := Block22272.hp254869, r := 43755, t := 141921, hrt := by decide, hc1 := Block22272.hc1254869, hpExp := Block22272.hpExp254869, ht := by decide },
  { original := ⟨22416, by norm_num⟩, p := 254869, hp := Block22272.hp254869, r := 208540, t := 149085, hrt := by decide, hc1 := Block22272.hc1254869, hpExp := Block22272.hpExp254869, ht := by decide },
  { original := ⟨22417, by norm_num⟩, p := 254869, hp := Block22272.hp254869, r := 240385, t := 218732, hrt := by decide, hc1 := Block22272.hc1254869, hpExp := Block22272.hpExp254869, ht := by decide },
  { original := ⟨22418, by norm_num⟩, p := 254873, hp := Block22272.hp254873, r := 138883, t := 222413, hrt := by decide, hc1 := Block22272.hc1254873, hpExp := Block22272.hpExp254873, ht := by decide },
  { original := ⟨22419, by norm_num⟩, p := 254879, hp := Block22272.hp254879, r := 51320, t := 193142, hrt := by decide, hc1 := Block22272.hc1254879, hpExp := Block22272.hpExp254879, ht := by decide },
  { original := ⟨22420, by norm_num⟩, p := 254879, hp := Block22272.hp254879, r := 210644, t := 220517, hrt := by decide, hc1 := Block22272.hc1254879, hpExp := Block22272.hpExp254879, ht := by decide },
  { original := ⟨22421, by norm_num⟩, p := 254879, hp := Block22272.hp254879, r := 238201, t := 96099, hrt := by decide, hc1 := Block22272.hc1254879, hpExp := Block22272.hpExp254879, ht := by decide },
  { original := ⟨22422, by norm_num⟩, p := 254887, hp := Block22272.hp254887, r := 161824, t := 17647, hrt := by decide, hc1 := Block22272.hc1254887, hpExp := Block22272.hpExp254887, ht := by decide },
  { original := ⟨22423, by norm_num⟩, p := 254899, hp := Block22272.hp254899, r := 103446, t := 113215, hrt := by decide, hc1 := Block22272.hc1254899, hpExp := Block22272.hpExp254899, ht := by decide },
  { original := ⟨22424, by norm_num⟩, p := 254899, hp := Block22272.hp254899, r := 164182, t := 67037, hrt := by decide, hc1 := Block22272.hc1254899, hpExp := Block22272.hpExp254899, ht := by decide },
  { original := ⟨22425, by norm_num⟩, p := 254899, hp := Block22272.hp254899, r := 223194, t := 74647, hrt := by decide, hc1 := Block22272.hc1254899, hpExp := Block22272.hpExp254899, ht := by decide },
  { original := ⟨22426, by norm_num⟩, p := 254911, hp := Block22272.hp254911, r := 126401, t := 218640, hrt := by decide, hc1 := Block22272.hc1254911, hpExp := Block22272.hpExp254911, ht := by decide },
  { original := ⟨22427, by norm_num⟩, p := 254929, hp := Block22272.hp254929, r := 35559, t := 212767, hrt := by decide, hc1 := Block22272.hc1254929, hpExp := Block22272.hpExp254929, ht := by decide },
  { original := ⟨22428, by norm_num⟩, p := 254929, hp := Block22272.hp254929, r := 150660, t := 100692, hrt := by decide, hc1 := Block22272.hc1254929, hpExp := Block22272.hpExp254929, ht := by decide },
  { original := ⟨22429, by norm_num⟩, p := 254929, hp := Block22272.hp254929, r := 235381, t := 196399, hrt := by decide, hc1 := Block22272.hc1254929, hpExp := Block22272.hpExp254929, ht := by decide },
  { original := ⟨22430, by norm_num⟩, p := 254941, hp := Block22272.hp254941, r := 61446, t := 69592, hrt := by decide, hc1 := Block22272.hc1254941, hpExp := Block22272.hpExp254941, ht := by decide },
  { original := ⟨22431, by norm_num⟩, p := 254941, hp := Block22272.hp254941, r := 75988, t := 120818, hrt := by decide, hc1 := Block22272.hc1254941, hpExp := Block22272.hpExp254941, ht := by decide },
  { original := ⟨22432, by norm_num⟩, p := 254941, hp := Block22272.hp254941, r := 151841, t := 64531, hrt := by decide, hc1 := Block22272.hc1254941, hpExp := Block22272.hpExp254941, ht := by decide },
  { original := ⟨22433, by norm_num⟩, p := 254959, hp := Block22272.hp254959, r := 157055, t := 112792, hrt := by decide, hc1 := Block22272.hc1254959, hpExp := Block22272.hpExp254959, ht := by decide },
  { original := ⟨22434, by norm_num⟩, p := 254963, hp := Block22272.hp254963, r := 10503, t := 88897, hrt := by decide, hc1 := Block22272.hc1254963, hpExp := Block22272.hpExp254963, ht := by decide },
  { original := ⟨22435, by norm_num⟩, p := 254963, hp := Block22272.hp254963, r := 159453, t := 158642, hrt := by decide, hc1 := Block22272.hc1254963, hpExp := Block22272.hpExp254963, ht := by decide },
  { original := ⟨22436, by norm_num⟩, p := 254963, hp := Block22272.hp254963, r := 167068, t := 7424, hrt := by decide, hc1 := Block22272.hc1254963, hpExp := Block22272.hpExp254963, ht := by decide },
  { original := ⟨22437, by norm_num⟩, p := 254971, hp := Block22272.hp254971, r := 111817, t := 239575, hrt := by decide, hc1 := Block22272.hc1254971, hpExp := Block22272.hpExp254971, ht := by decide },
  { original := ⟨22438, by norm_num⟩, p := 254977, hp := Block22272.hp254977, r := 224695, t := 181569, hrt := by decide, hc1 := Block22272.hc1254977, hpExp := Block22272.hpExp254977, ht := by decide },
  { original := ⟨22439, by norm_num⟩, p := 254987, hp := Block22272.hp254987, r := 253329, t := 238064, hrt := by decide, hc1 := Block22272.hc1254987, hpExp := Block22272.hpExp254987, ht := by decide },
  { original := ⟨22440, by norm_num⟩, p := 254993, hp := Block22272.hp254993, r := 23536, t := 10421, hrt := by decide, hc1 := Block22272.hc1254993, hpExp := Block22272.hpExp254993, ht := by decide },
  { original := ⟨22441, by norm_num⟩, p := 255023, hp := Block22272.hp255023, r := 64050, t := 234723, hrt := by decide, hc1 := Block22272.hc1255023, hpExp := Block22272.hpExp255023, ht := by decide },
  { original := ⟨22442, by norm_num⟩, p := 255023, hp := Block22272.hp255023, r := 88539, t := 178288, hrt := by decide, hc1 := Block22272.hc1255023, hpExp := Block22272.hpExp255023, ht := by decide },
  { original := ⟨22443, by norm_num⟩, p := 255023, hp := Block22272.hp255023, r := 174097, t := 97035, hrt := by decide, hc1 := Block22272.hc1255023, hpExp := Block22272.hpExp255023, ht := by decide },
  { original := ⟨22444, by norm_num⟩, p := 255043, hp := Block22272.hp255043, r := 29384, t := 27763, hrt := by decide, hc1 := Block22272.hc1255043, hpExp := Block22272.hpExp255043, ht := by decide },
  { original := ⟨22445, by norm_num⟩, p := 255049, hp := Block22272.hp255049, r := 1757, t := 134819, hrt := by decide, hc1 := Block22272.hc1255049, hpExp := Block22272.hpExp255049, ht := by decide },
  { original := ⟨22446, by norm_num⟩, p := 255053, hp := Block22272.hp255053, r := 159690, t := 212523, hrt := by decide, hc1 := Block22272.hc1255053, hpExp := Block22272.hpExp255053, ht := by decide },
  { original := ⟨22447, by norm_num⟩, p := 255071, hp := Block22272.hp255071, r := 102611, t := 158371, hrt := by decide, hc1 := Block22272.hc1255071, hpExp := Block22272.hpExp255071, ht := by decide },
  { original := ⟨22448, by norm_num⟩, p := 255083, hp := Block22272.hp255083, r := 101383, t := 74934, hrt := by decide, hc1 := Block22272.hc1255083, hpExp := Block22272.hpExp255083, ht := by decide },
  { original := ⟨22449, by norm_num⟩, p := 255083, hp := Block22272.hp255083, r := 118024, t := 29503, hrt := by decide, hc1 := Block22272.hc1255083, hpExp := Block22272.hpExp255083, ht := by decide },
  { original := ⟨22450, by norm_num⟩, p := 255083, hp := Block22272.hp255083, r := 235175, t := 150646, hrt := by decide, hc1 := Block22272.hc1255083, hpExp := Block22272.hpExp255083, ht := by decide },
  { original := ⟨22451, by norm_num⟩, p := 255097, hp := Block22272.hp255097, r := 216236, t := 65654, hrt := by decide, hc1 := Block22272.hc1255097, hpExp := Block22272.hpExp255097, ht := by decide },
  { original := ⟨22452, by norm_num⟩, p := 255107, hp := Block22272.hp255107, r := 235836, t := 57375, hrt := by decide, hc1 := Block22272.hc1255107, hpExp := Block22272.hpExp255107, ht := by decide },
  { original := ⟨22453, by norm_num⟩, p := 255121, hp := Block22272.hp255121, r := 17910, t := 44001, hrt := by decide, hc1 := Block22272.hc1255121, hpExp := Block22272.hpExp255121, ht := by decide },
  { original := ⟨22454, by norm_num⟩, p := 255121, hp := Block22272.hp255121, r := 191787, t := 237299, hrt := by decide, hc1 := Block22272.hc1255121, hpExp := Block22272.hpExp255121, ht := by decide },
  { original := ⟨22455, by norm_num⟩, p := 255121, hp := Block22272.hp255121, r := 210467, t := 228942, hrt := by decide, hc1 := Block22272.hc1255121, hpExp := Block22272.hpExp255121, ht := by decide },
  { original := ⟨22456, by norm_num⟩, p := 255127, hp := Block22272.hp255127, r := 36998, t := 6649, hrt := by decide, hc1 := Block22272.hc1255127, hpExp := Block22272.hpExp255127, ht := by decide },
  { original := ⟨22457, by norm_num⟩, p := 255133, hp := Block22272.hp255133, r := 175792, t := 118483, hrt := by decide, hc1 := Block22272.hc1255133, hpExp := Block22272.hpExp255133, ht := by decide },
  { original := ⟨22458, by norm_num⟩, p := 255137, hp := Block22272.hp255137, r := 55517, t := 15076, hrt := by decide, hc1 := Block22272.hc1255137, hpExp := Block22272.hpExp255137, ht := by decide },
  { original := ⟨22459, by norm_num⟩, p := 255149, hp := Block22272.hp255149, r := 10239, t := 67456, hrt := by decide, hc1 := Block22272.hc1255149, hpExp := Block22272.hpExp255149, ht := by decide },
  { original := ⟨22460, by norm_num⟩, p := 255191, hp := Block22272.hp255191, r := 18173, t := 170682, hrt := by decide, hc1 := Block22272.hc1255191, hpExp := Block22272.hpExp255191, ht := by decide },
  { original := ⟨22461, by norm_num⟩, p := 255191, hp := Block22272.hp255191, r := 20175, t := 244262, hrt := by decide, hc1 := Block22272.hc1255191, hpExp := Block22272.hpExp255191, ht := by decide },
  { original := ⟨22462, by norm_num⟩, p := 255191, hp := Block22272.hp255191, r := 173749, t := 95438, hrt := by decide, hc1 := Block22272.hc1255191, hpExp := Block22272.hpExp255191, ht := by decide },
  { original := ⟨22463, by norm_num⟩, p := 255193, hp := Block22272.hp255193, r := 189355, t := 5759, hrt := by decide, hc1 := Block22272.hc1255193, hpExp := Block22272.hpExp255193, ht := by decide },
  { original := ⟨22464, by norm_num⟩, p := 255197, hp := Block22272.hp255197, r := 192433, t := 12587, hrt := by decide, hc1 := Block22272.hc1255197, hpExp := Block22272.hpExp255197, ht := by decide },
  { original := ⟨22465, by norm_num⟩, p := 255209, hp := Block22272.hp255209, r := 89139, t := 43274, hrt := by decide, hc1 := Block22272.hc1255209, hpExp := Block22272.hpExp255209, ht := by decide },
  { original := ⟨22466, by norm_num⟩, p := 255217, hp := Block22272.hp255217, r := 189753, t := 13522, hrt := by decide, hc1 := Block22272.hc1255217, hpExp := Block22272.hpExp255217, ht := by decide },
  { original := ⟨22467, by norm_num⟩, p := 255239, hp := Block22272.hp255239, r := 82886, t := 97219, hrt := by decide, hc1 := Block22272.hc1255239, hpExp := Block22272.hpExp255239, ht := by decide },
  { original := ⟨22468, by norm_num⟩, p := 255239, hp := Block22272.hp255239, r := 132107, t := 246632, hrt := by decide, hc1 := Block22272.hc1255239, hpExp := Block22272.hpExp255239, ht := by decide },
  { original := ⟨22469, by norm_num⟩, p := 255239, hp := Block22272.hp255239, r := 153002, t := 166627, hrt := by decide, hc1 := Block22272.hc1255239, hpExp := Block22272.hpExp255239, ht := by decide },
  { original := ⟨22470, by norm_num⟩, p := 255247, hp := Block22272.hp255247, r := 146825, t := 90931, hrt := by decide, hc1 := Block22272.hc1255247, hpExp := Block22272.hpExp255247, ht := by decide },
  { original := ⟨22471, by norm_num⟩, p := 255247, hp := Block22272.hp255247, r := 163501, t := 235940, hrt := by decide, hc1 := Block22272.hc1255247, hpExp := Block22272.hpExp255247, ht := by decide },
  { original := ⟨22472, by norm_num⟩, p := 255247, hp := Block22272.hp255247, r := 252853, t := 183623, hrt := by decide, hc1 := Block22272.hc1255247, hpExp := Block22272.hpExp255247, ht := by decide },
  { original := ⟨22473, by norm_num⟩, p := 255253, hp := Block22272.hp255253, r := 12426, t := 194150, hrt := by decide, hc1 := Block22272.hc1255253, hpExp := Block22272.hpExp255253, ht := by decide },
  { original := ⟨22474, by norm_num⟩, p := 255313, hp := Block22272.hp255313, r := 136786, t := 106687, hrt := by decide, hc1 := Block22272.hc1255313, hpExp := Block22272.hpExp255313, ht := by decide },
  { original := ⟨22475, by norm_num⟩, p := 255313, hp := Block22272.hp255313, r := 177429, t := 136611, hrt := by decide, hc1 := Block22272.hc1255313, hpExp := Block22272.hpExp255313, ht := by decide },
  { original := ⟨22476, by norm_num⟩, p := 255313, hp := Block22272.hp255313, r := 235086, t := 12015, hrt := by decide, hc1 := Block22272.hc1255313, hpExp := Block22272.hpExp255313, ht := by decide },
  { original := ⟨22477, by norm_num⟩, p := 255329, hp := Block22272.hp255329, r := 154332, t := 237268, hrt := by decide, hc1 := Block22272.hc1255329, hpExp := Block22272.hpExp255329, ht := by decide },
  { original := ⟨22478, by norm_num⟩, p := 255329, hp := Block22272.hp255329, r := 176739, t := 12432, hrt := by decide, hc1 := Block22272.hc1255329, hpExp := Block22272.hpExp255329, ht := by decide },
  { original := ⟨22479, by norm_num⟩, p := 255329, hp := Block22272.hp255329, r := 206883, t := 5629, hrt := by decide, hc1 := Block22272.hc1255329, hpExp := Block22272.hpExp255329, ht := by decide },
  { original := ⟨22480, by norm_num⟩, p := 255383, hp := Block22272.hp255383, r := 190398, t := 117918, hrt := by decide, hc1 := Block22272.hc1255383, hpExp := Block22272.hpExp255383, ht := by decide },
  { original := ⟨22481, by norm_num⟩, p := 255413, hp := Block22272.hp255413, r := 220408, t := 202463, hrt := by decide, hc1 := Block22272.hc1255413, hpExp := Block22272.hpExp255413, ht := by decide },
  { original := ⟨22482, by norm_num⟩, p := 255419, hp := Block22272.hp255419, r := 140926, t := 167876, hrt := by decide, hc1 := Block22272.hc1255419, hpExp := Block22272.hpExp255419, ht := by decide },
  { original := ⟨22483, by norm_num⟩, p := 255443, hp := Block22272.hp255443, r := 41730, t := 93248, hrt := by decide, hc1 := Block22272.hc1255443, hpExp := Block22272.hpExp255443, ht := by decide },
  { original := ⟨22484, by norm_num⟩, p := 255443, hp := Block22272.hp255443, r := 196643, t := 124390, hrt := by decide, hc1 := Block22272.hc1255443, hpExp := Block22272.hpExp255443, ht := by decide },
  { original := ⟨22485, by norm_num⟩, p := 255443, hp := Block22272.hp255443, r := 247824, t := 37805, hrt := by decide, hc1 := Block22272.hc1255443, hpExp := Block22272.hpExp255443, ht := by decide },
  { original := ⟨22486, by norm_num⟩, p := 255457, hp := Block22272.hp255457, r := 181351, t := 167056, hrt := by decide, hc1 := Block22272.hc1255457, hpExp := Block22272.hpExp255457, ht := by decide },
  { original := ⟨22487, by norm_num⟩, p := 255467, hp := Block22272.hp255467, r := 74146, t := 158342, hrt := by decide, hc1 := Block22272.hc1255467, hpExp := Block22272.hpExp255467, ht := by decide },
  { original := ⟨22488, by norm_num⟩, p := 255469, hp := Block22272.hp255469, r := 75022, t := 247589, hrt := by decide, hc1 := Block22272.hc1255469, hpExp := Block22272.hpExp255469, ht := by decide },
  { original := ⟨22489, by norm_num⟩, p := 255473, hp := Block22272.hp255473, r := 129735, t := 24754, hrt := by decide, hc1 := Block22272.hc1255473, hpExp := Block22272.hpExp255473, ht := by decide },
  { original := ⟨22490, by norm_num⟩, p := 255499, hp := Block22272.hp255499, r := 103348, t := 117393, hrt := by decide, hc1 := Block22272.hc1255499, hpExp := Block22272.hpExp255499, ht := by decide },
  { original := ⟨22491, by norm_num⟩, p := 255499, hp := Block22272.hp255499, r := 118305, t := 122060, hrt := by decide, hc1 := Block22272.hc1255499, hpExp := Block22272.hpExp255499, ht := by decide },
  { original := ⟨22492, by norm_num⟩, p := 255499, hp := Block22272.hp255499, r := 217554, t := 16046, hrt := by decide, hc1 := Block22272.hc1255499, hpExp := Block22272.hpExp255499, ht := by decide },
  { original := ⟨22493, by norm_num⟩, p := 255503, hp := Block22272.hp255503, r := 24649, t := 174610, hrt := by decide, hc1 := Block22272.hc1255503, hpExp := Block22272.hpExp255503, ht := by decide },
  { original := ⟨22494, by norm_num⟩, p := 255503, hp := Block22272.hp255503, r := 93586, t := 248126, hrt := by decide, hc1 := Block22272.hc1255503, hpExp := Block22272.hpExp255503, ht := by decide },
  { original := ⟨22495, by norm_num⟩, p := 255503, hp := Block22272.hp255503, r := 244927, t := 88270, hrt := by decide, hc1 := Block22272.hc1255503, hpExp := Block22272.hpExp255503, ht := by decide },
  { original := ⟨22496, by norm_num⟩, p := 255551, hp := Block22272.hp255551, r := 131600, t := 224899, hrt := by decide, hc1 := Block22272.hc1255551, hpExp := Block22272.hpExp255551, ht := by decide },
  { original := ⟨22497, by norm_num⟩, p := 255589, hp := Block22272.hp255589, r := 203098, t := 164628, hrt := by decide, hc1 := Block22272.hc1255589, hpExp := Block22272.hpExp255589, ht := by decide },
  { original := ⟨22498, by norm_num⟩, p := 255617, hp := Block22272.hp255617, r := 221305, t := 89553, hrt := by decide, hc1 := Block22272.hc1255617, hpExp := Block22272.hpExp255617, ht := by decide },
  { original := ⟨22499, by norm_num⟩, p := 255637, hp := Block22272.hp255637, r := 79017, t := 155967, hrt := by decide, hc1 := Block22272.hc1255637, hpExp := Block22272.hpExp255637, ht := by decide },
  { original := ⟨22500, by norm_num⟩, p := 255637, hp := Block22272.hp255637, r := 141051, t := 249508, hrt := by decide, hc1 := Block22272.hc1255637, hpExp := Block22272.hpExp255637, ht := by decide },
  { original := ⟨22501, by norm_num⟩, p := 255637, hp := Block22272.hp255637, r := 145377, t := 105799, hrt := by decide, hc1 := Block22272.hc1255637, hpExp := Block22272.hpExp255637, ht := by decide },
  { original := ⟨22502, by norm_num⟩, p := 255649, hp := Block22272.hp255649, r := 249732, t := 103882, hrt := by decide, hc1 := Block22272.hc1255649, hpExp := Block22272.hpExp255649, ht := by decide },
  { original := ⟨22503, by norm_num⟩, p := 255653, hp := Block22272.hp255653, r := 170801, t := 33886, hrt := by decide, hc1 := Block22272.hc1255653, hpExp := Block22272.hpExp255653, ht := by decide },
  { original := ⟨22504, by norm_num⟩, p := 255653, hp := Block22272.hp255653, r := 201992, t := 238447, hrt := by decide, hc1 := Block22272.hc1255653, hpExp := Block22272.hpExp255653, ht := by decide },
  { original := ⟨22505, by norm_num⟩, p := 255653, hp := Block22272.hp255653, r := 215071, t := 238973, hrt := by decide, hc1 := Block22272.hc1255653, hpExp := Block22272.hpExp255653, ht := by decide },
  { original := ⟨22506, by norm_num⟩, p := 255667, hp := Block22272.hp255667, r := 45436, t := 231858, hrt := by decide, hc1 := Block22272.hc1255667, hpExp := Block22272.hpExp255667, ht := by decide },
  { original := ⟨22507, by norm_num⟩, p := 255667, hp := Block22272.hp255667, r := 116388, t := 92851, hrt := by decide, hc1 := Block22272.hc1255667, hpExp := Block22272.hpExp255667, ht := by decide },
  { original := ⟨22508, by norm_num⟩, p := 255667, hp := Block22272.hp255667, r := 138654, t := 186625, hrt := by decide, hc1 := Block22272.hc1255667, hpExp := Block22272.hpExp255667, ht := by decide },
  { original := ⟨22509, by norm_num⟩, p := 255679, hp := Block22272.hp255679, r := 174813, t := 84232, hrt := by decide, hc1 := Block22272.hc1255679, hpExp := Block22272.hpExp255679, ht := by decide },
  { original := ⟨22510, by norm_num⟩, p := 255733, hp := Block22272.hp255733, r := 35228, t := 54034, hrt := by decide, hc1 := Block22272.hc1255733, hpExp := Block22272.hpExp255733, ht := by decide },
  { original := ⟨22511, by norm_num⟩, p := 255743, hp := Block22272.hp255743, r := 155091, t := 171388, hrt := by decide, hc1 := Block22272.hc1255743, hpExp := Block22272.hpExp255743, ht := by decide },
  { original := ⟨22512, by norm_num⟩, p := 255763, hp := Block22272.hp255763, r := 104644, t := 161753, hrt := by decide, hc1 := Block22272.hc1255763, hpExp := Block22272.hpExp255763, ht := by decide },
  { original := ⟨22513, by norm_num⟩, p := 255763, hp := Block22272.hp255763, r := 129160, t := 40862, hrt := by decide, hc1 := Block22272.hc1255763, hpExp := Block22272.hpExp255763, ht := by decide },
  { original := ⟨22514, by norm_num⟩, p := 255763, hp := Block22272.hp255763, r := 139191, t := 53148, hrt := by decide, hc1 := Block22272.hc1255763, hpExp := Block22272.hpExp255763, ht := by decide },
  { original := ⟨22515, by norm_num⟩, p := 255767, hp := Block22272.hp255767, r := 39056, t := 217840, hrt := by decide, hc1 := Block22272.hc1255767, hpExp := Block22272.hpExp255767, ht := by decide },
  { original := ⟨22516, by norm_num⟩, p := 255767, hp := Block22272.hp255767, r := 42551, t := 26395, hrt := by decide, hc1 := Block22272.hc1255767, hpExp := Block22272.hpExp255767, ht := by decide },
  { original := ⟨22517, by norm_num⟩, p := 255767, hp := Block22272.hp255767, r := 212659, t := 11532, hrt := by decide, hc1 := Block22272.hc1255767, hpExp := Block22272.hpExp255767, ht := by decide },
  { original := ⟨22518, by norm_num⟩, p := 255803, hp := Block22272.hp255803, r := 80785, t := 46773, hrt := by decide, hc1 := Block22272.hc1255803, hpExp := Block22272.hpExp255803, ht := by decide },
  { original := ⟨22519, by norm_num⟩, p := 255839, hp := Block22272.hp255839, r := 153537, t := 238840, hrt := by decide, hc1 := Block22272.hc1255839, hpExp := Block22272.hpExp255839, ht := by decide },
  { original := ⟨22520, by norm_num⟩, p := 255851, hp := Block22272.hp255851, r := 117660, t := 163967, hrt := by decide, hc1 := Block22272.hc1255851, hpExp := Block22272.hpExp255851, ht := by decide },
  { original := ⟨22521, by norm_num⟩, p := 255851, hp := Block22272.hp255851, r := 175179, t := 4347, hrt := by decide, hc1 := Block22272.hc1255851, hpExp := Block22272.hpExp255851, ht := by decide },
  { original := ⟨22522, by norm_num⟩, p := 255851, hp := Block22272.hp255851, r := 194522, t := 87537, hrt := by decide, hc1 := Block22272.hc1255851, hpExp := Block22272.hpExp255851, ht := by decide },
  { original := ⟨22523, by norm_num⟩, p := 255859, hp := Block22272.hp255859, r := 56842, t := 139540, hrt := by decide, hc1 := Block22272.hc1255859, hpExp := Block22272.hpExp255859, ht := by decide },
  { original := ⟨22524, by norm_num⟩, p := 255859, hp := Block22272.hp255859, r := 79393, t := 224374, hrt := by decide, hc1 := Block22272.hc1255859, hpExp := Block22272.hpExp255859, ht := by decide },
  { original := ⟨22525, by norm_num⟩, p := 255859, hp := Block22272.hp255859, r := 149772, t := 147804, hrt := by decide, hc1 := Block22272.hc1255859, hpExp := Block22272.hpExp255859, ht := by decide },
  { original := ⟨22526, by norm_num⟩, p := 255869, hp := Block22272.hp255869, r := 247439, t := 160145, hrt := by decide, hc1 := Block22272.hc1255869, hpExp := Block22272.hpExp255869, ht := by decide },
  { original := ⟨22527, by norm_num⟩, p := 255877, hp := Block22272.hp255877, r := 23433, t := 24544, hrt := by decide, hc1 := Block22272.hc1255877, hpExp := Block22272.hpExp255877, ht := by decide },
  { original := ⟨22528, by norm_num⟩, p := 255877, hp := Block22272.hp255877, r := 108846, t := 253916, hrt := by decide, hc1 := Block22272.hc1255877, hpExp := Block22272.hpExp255877, ht := by decide },
  { original := ⟨22529, by norm_num⟩, p := 255877, hp := Block22272.hp255877, r := 119955, t := 233294, hrt := by decide, hc1 := Block22272.hc1255877, hpExp := Block22272.hpExp255877, ht := by decide },
  { original := ⟨22530, by norm_num⟩, p := 255887, hp := Block22272.hp255887, r := 133094, t := 116329, hrt := by decide, hc1 := Block22272.hc1255887, hpExp := Block22272.hpExp255887, ht := by decide },
  { original := ⟨22531, by norm_num⟩, p := 255917, hp := Block22272.hp255917, r := 186396, t := 96327, hrt := by decide, hc1 := Block22272.hc1255917, hpExp := Block22272.hpExp255917, ht := by decide },
  { original := ⟨22532, by norm_num⟩, p := 255919, hp := Block22272.hp255919, r := 53970, t := 148810, hrt := by decide, hc1 := Block22272.hc1255919, hpExp := Block22272.hpExp255919, ht := by decide },
  { original := ⟨22533, by norm_num⟩, p := 255923, hp := Block22272.hp255923, r := 3217, t := 70096, hrt := by decide, hc1 := Block22272.hc1255923, hpExp := Block22272.hpExp255923, ht := by decide },
  { original := ⟨22534, by norm_num⟩, p := 255923, hp := Block22272.hp255923, r := 116824, t := 97615, hrt := by decide, hc1 := Block22272.hc1255923, hpExp := Block22272.hpExp255923, ht := by decide },
  { original := ⟨22535, by norm_num⟩, p := 255923, hp := Block22272.hp255923, r := 180955, t := 88212, hrt := by decide, hc1 := Block22272.hc1255923, hpExp := Block22272.hpExp255923, ht := by decide },
  { original := ⟨22536, by norm_num⟩, p := 255947, hp := Block22272.hp255947, r := 65900, t := 102317, hrt := by decide, hc1 := Block22272.hc1255947, hpExp := Block22272.hpExp255947, ht := by decide },
  { original := ⟨22537, by norm_num⟩, p := 255947, hp := Block22272.hp255947, r := 249338, t := 80147, hrt := by decide, hc1 := Block22272.hc1255947, hpExp := Block22272.hpExp255947, ht := by decide },
  { original := ⟨22538, by norm_num⟩, p := 255947, hp := Block22272.hp255947, r := 252110, t := 73483, hrt := by decide, hc1 := Block22272.hc1255947, hpExp := Block22272.hpExp255947, ht := by decide },
  { original := ⟨22539, by norm_num⟩, p := 255973, hp := Block22272.hp255973, r := 509, t := 238649, hrt := by decide, hc1 := Block22272.hc1255973, hpExp := Block22272.hpExp255973, ht := by decide },
  { original := ⟨22540, by norm_num⟩, p := 255973, hp := Block22272.hp255973, r := 37288, t := 101076, hrt := by decide, hc1 := Block22272.hc1255973, hpExp := Block22272.hpExp255973, ht := by decide },
  { original := ⟨22541, by norm_num⟩, p := 255973, hp := Block22272.hp255973, r := 254535, t := 172221, hrt := by decide, hc1 := Block22272.hc1255973, hpExp := Block22272.hpExp255973, ht := by decide },
  { original := ⟨22542, by norm_num⟩, p := 255977, hp := Block22272.hp255977, r := 96555, t := 250866, hrt := by decide, hc1 := Block22272.hc1255977, hpExp := Block22272.hpExp255977, ht := by decide },
  { original := ⟨22543, by norm_num⟩, p := 255989, hp := Block22272.hp255989, r := 50655, t := 165664, hrt := by decide, hc1 := Block22272.hc1255989, hpExp := Block22272.hpExp255989, ht := by decide },
  { original := ⟨22544, by norm_num⟩, p := 255989, hp := Block22272.hp255989, r := 143210, t := 185882, hrt := by decide, hc1 := Block22272.hc1255989, hpExp := Block22272.hpExp255989, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime22272 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert22272 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert22272_original : CertSeq 22272 cert22272 := by intro i; fin_cases i <;> rfl

theorem cert22272_rawRoot (i : Fin 256) : rawEval (cert22272 i).p (cert22272 i).r = 0 := by
  exact cert_rawRoot (cert22272 i)

@[simp] theorem prime22272_absNorm (i : Fin 256) :
    (prime22272 i).asIdeal.absNorm = (cert22272 i).p := by
  simp [prime22272]

@[simp] theorem prime22272_inertiaDeg (i : Fin 256) :
    (prime22272 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime22272]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert22272_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert22272_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime22272_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime22272_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
