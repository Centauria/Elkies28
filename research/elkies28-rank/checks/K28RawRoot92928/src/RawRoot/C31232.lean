import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block31232
theorem hp366791 : Nat.Prime 366791 := by norm_num
theorem hc1366791 : (K28Cubic.c1 : ZMod 366791) ≠ 0 := by decide
theorem hpExp366791 : ¬ 366791 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 366791 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp366829 : Nat.Prime 366829 := by norm_num
theorem hc1366829 : (K28Cubic.c1 : ZMod 366829) ≠ 0 := by decide
theorem hpExp366829 : ¬ 366829 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 366829 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp366841 : Nat.Prime 366841 := by norm_num
theorem hc1366841 : (K28Cubic.c1 : ZMod 366841) ≠ 0 := by decide
theorem hpExp366841 : ¬ 366841 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 366841 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp366853 : Nat.Prime 366853 := by norm_num
theorem hc1366853 : (K28Cubic.c1 : ZMod 366853) ≠ 0 := by decide
theorem hpExp366853 : ¬ 366853 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 366853 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp366859 : Nat.Prime 366859 := by norm_num
theorem hc1366859 : (K28Cubic.c1 : ZMod 366859) ≠ 0 := by decide
theorem hpExp366859 : ¬ 366859 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 366859 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp366869 : Nat.Prime 366869 := by norm_num
theorem hc1366869 : (K28Cubic.c1 : ZMod 366869) ≠ 0 := by decide
theorem hpExp366869 : ¬ 366869 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 366869 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp366881 : Nat.Prime 366881 := by norm_num
theorem hc1366881 : (K28Cubic.c1 : ZMod 366881) ≠ 0 := by decide
theorem hpExp366881 : ¬ 366881 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 366881 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp366889 : Nat.Prime 366889 := by norm_num
theorem hc1366889 : (K28Cubic.c1 : ZMod 366889) ≠ 0 := by decide
theorem hpExp366889 : ¬ 366889 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 366889 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp366901 : Nat.Prime 366901 := by norm_num
theorem hc1366901 : (K28Cubic.c1 : ZMod 366901) ≠ 0 := by decide
theorem hpExp366901 : ¬ 366901 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 366901 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp366907 : Nat.Prime 366907 := by norm_num
theorem hc1366907 : (K28Cubic.c1 : ZMod 366907) ≠ 0 := by decide
theorem hpExp366907 : ¬ 366907 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 366907 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp366917 : Nat.Prime 366917 := by norm_num
theorem hc1366917 : (K28Cubic.c1 : ZMod 366917) ≠ 0 := by decide
theorem hpExp366917 : ¬ 366917 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 366917 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp366923 : Nat.Prime 366923 := by norm_num
theorem hc1366923 : (K28Cubic.c1 : ZMod 366923) ≠ 0 := by decide
theorem hpExp366923 : ¬ 366923 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 366923 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp366941 : Nat.Prime 366941 := by norm_num
theorem hc1366941 : (K28Cubic.c1 : ZMod 366941) ≠ 0 := by decide
theorem hpExp366941 : ¬ 366941 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 366941 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp366967 : Nat.Prime 366967 := by norm_num
theorem hc1366967 : (K28Cubic.c1 : ZMod 366967) ≠ 0 := by decide
theorem hpExp366967 : ¬ 366967 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 366967 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp366973 : Nat.Prime 366973 := by norm_num
theorem hc1366973 : (K28Cubic.c1 : ZMod 366973) ≠ 0 := by decide
theorem hpExp366973 : ¬ 366973 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 366973 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp367001 : Nat.Prime 367001 := by norm_num
theorem hc1367001 : (K28Cubic.c1 : ZMod 367001) ≠ 0 := by decide
theorem hpExp367001 : ¬ 367001 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 367001 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp367007 : Nat.Prime 367007 := by norm_num
theorem hc1367007 : (K28Cubic.c1 : ZMod 367007) ≠ 0 := by decide
theorem hpExp367007 : ¬ 367007 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 367007 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp367019 : Nat.Prime 367019 := by norm_num
theorem hc1367019 : (K28Cubic.c1 : ZMod 367019) ≠ 0 := by decide
theorem hpExp367019 : ¬ 367019 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 367019 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp367021 : Nat.Prime 367021 := by norm_num
theorem hc1367021 : (K28Cubic.c1 : ZMod 367021) ≠ 0 := by decide
theorem hpExp367021 : ¬ 367021 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 367021 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp367027 : Nat.Prime 367027 := by norm_num
theorem hc1367027 : (K28Cubic.c1 : ZMod 367027) ≠ 0 := by decide
theorem hpExp367027 : ¬ 367027 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 367027 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp367033 : Nat.Prime 367033 := by norm_num
theorem hc1367033 : (K28Cubic.c1 : ZMod 367033) ≠ 0 := by decide
theorem hpExp367033 : ¬ 367033 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 367033 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp367069 : Nat.Prime 367069 := by norm_num
theorem hc1367069 : (K28Cubic.c1 : ZMod 367069) ≠ 0 := by decide
theorem hpExp367069 : ¬ 367069 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 367069 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp367097 : Nat.Prime 367097 := by norm_num
theorem hc1367097 : (K28Cubic.c1 : ZMod 367097) ≠ 0 := by decide
theorem hpExp367097 : ¬ 367097 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 367097 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp367121 : Nat.Prime 367121 := by norm_num
theorem hc1367121 : (K28Cubic.c1 : ZMod 367121) ≠ 0 := by decide
theorem hpExp367121 : ¬ 367121 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 367121 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp367139 : Nat.Prime 367139 := by norm_num
theorem hc1367139 : (K28Cubic.c1 : ZMod 367139) ≠ 0 := by decide
theorem hpExp367139 : ¬ 367139 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 367139 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp367163 : Nat.Prime 367163 := by norm_num
theorem hc1367163 : (K28Cubic.c1 : ZMod 367163) ≠ 0 := by decide
theorem hpExp367163 : ¬ 367163 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 367163 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp367201 : Nat.Prime 367201 := by norm_num
theorem hc1367201 : (K28Cubic.c1 : ZMod 367201) ≠ 0 := by decide
theorem hpExp367201 : ¬ 367201 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 367201 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp367207 : Nat.Prime 367207 := by norm_num
theorem hc1367207 : (K28Cubic.c1 : ZMod 367207) ≠ 0 := by decide
theorem hpExp367207 : ¬ 367207 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 367207 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp367229 : Nat.Prime 367229 := by norm_num
theorem hc1367229 : (K28Cubic.c1 : ZMod 367229) ≠ 0 := by decide
theorem hpExp367229 : ¬ 367229 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 367229 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp367231 : Nat.Prime 367231 := by norm_num
theorem hc1367231 : (K28Cubic.c1 : ZMod 367231) ≠ 0 := by decide
theorem hpExp367231 : ¬ 367231 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 367231 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp367261 : Nat.Prime 367261 := by norm_num
theorem hc1367261 : (K28Cubic.c1 : ZMod 367261) ≠ 0 := by decide
theorem hpExp367261 : ¬ 367261 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 367261 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp367273 : Nat.Prime 367273 := by norm_num
theorem hc1367273 : (K28Cubic.c1 : ZMod 367273) ≠ 0 := by decide
theorem hpExp367273 : ¬ 367273 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 367273 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp367277 : Nat.Prime 367277 := by norm_num
theorem hc1367277 : (K28Cubic.c1 : ZMod 367277) ≠ 0 := by decide
theorem hpExp367277 : ¬ 367277 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 367277 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp367309 : Nat.Prime 367309 := by norm_num
theorem hc1367309 : (K28Cubic.c1 : ZMod 367309) ≠ 0 := by decide
theorem hpExp367309 : ¬ 367309 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 367309 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp367357 : Nat.Prime 367357 := by norm_num
theorem hc1367357 : (K28Cubic.c1 : ZMod 367357) ≠ 0 := by decide
theorem hpExp367357 : ¬ 367357 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 367357 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp367369 : Nat.Prime 367369 := by norm_num
theorem hc1367369 : (K28Cubic.c1 : ZMod 367369) ≠ 0 := by decide
theorem hpExp367369 : ¬ 367369 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 367369 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp367453 : Nat.Prime 367453 := by norm_num
theorem hc1367453 : (K28Cubic.c1 : ZMod 367453) ≠ 0 := by decide
theorem hpExp367453 : ¬ 367453 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 367453 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp367457 : Nat.Prime 367457 := by norm_num
theorem hc1367457 : (K28Cubic.c1 : ZMod 367457) ≠ 0 := by decide
theorem hpExp367457 : ¬ 367457 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 367457 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp367469 : Nat.Prime 367469 := by norm_num
theorem hc1367469 : (K28Cubic.c1 : ZMod 367469) ≠ 0 := by decide
theorem hpExp367469 : ¬ 367469 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 367469 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp367501 : Nat.Prime 367501 := by norm_num
theorem hc1367501 : (K28Cubic.c1 : ZMod 367501) ≠ 0 := by decide
theorem hpExp367501 : ¬ 367501 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 367501 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp367519 : Nat.Prime 367519 := by norm_num
theorem hc1367519 : (K28Cubic.c1 : ZMod 367519) ≠ 0 := by decide
theorem hpExp367519 : ¬ 367519 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 367519 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp367531 : Nat.Prime 367531 := by norm_num
theorem hc1367531 : (K28Cubic.c1 : ZMod 367531) ≠ 0 := by decide
theorem hpExp367531 : ¬ 367531 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 367531 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp367541 : Nat.Prime 367541 := by norm_num
theorem hc1367541 : (K28Cubic.c1 : ZMod 367541) ≠ 0 := by decide
theorem hpExp367541 : ¬ 367541 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 367541 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp367559 : Nat.Prime 367559 := by norm_num
theorem hc1367559 : (K28Cubic.c1 : ZMod 367559) ≠ 0 := by decide
theorem hpExp367559 : ¬ 367559 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 367559 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp367561 : Nat.Prime 367561 := by norm_num
theorem hc1367561 : (K28Cubic.c1 : ZMod 367561) ≠ 0 := by decide
theorem hpExp367561 : ¬ 367561 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 367561 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp367573 : Nat.Prime 367573 := by norm_num
theorem hc1367573 : (K28Cubic.c1 : ZMod 367573) ≠ 0 := by decide
theorem hpExp367573 : ¬ 367573 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 367573 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp367603 : Nat.Prime 367603 := by norm_num
theorem hc1367603 : (K28Cubic.c1 : ZMod 367603) ≠ 0 := by decide
theorem hpExp367603 : ¬ 367603 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 367603 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp367613 : Nat.Prime 367613 := by norm_num
theorem hc1367613 : (K28Cubic.c1 : ZMod 367613) ≠ 0 := by decide
theorem hpExp367613 : ¬ 367613 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 367613 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp367637 : Nat.Prime 367637 := by norm_num
theorem hc1367637 : (K28Cubic.c1 : ZMod 367637) ≠ 0 := by decide
theorem hpExp367637 : ¬ 367637 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 367637 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp367663 : Nat.Prime 367663 := by norm_num
theorem hc1367663 : (K28Cubic.c1 : ZMod 367663) ≠ 0 := by decide
theorem hpExp367663 : ¬ 367663 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 367663 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp367673 : Nat.Prime 367673 := by norm_num
theorem hc1367673 : (K28Cubic.c1 : ZMod 367673) ≠ 0 := by decide
theorem hpExp367673 : ¬ 367673 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 367673 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp367687 : Nat.Prime 367687 := by norm_num
theorem hc1367687 : (K28Cubic.c1 : ZMod 367687) ≠ 0 := by decide
theorem hpExp367687 : ¬ 367687 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 367687 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp367751 : Nat.Prime 367751 := by norm_num
theorem hc1367751 : (K28Cubic.c1 : ZMod 367751) ≠ 0 := by decide
theorem hpExp367751 : ¬ 367751 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 367751 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp367771 : Nat.Prime 367771 := by norm_num
theorem hc1367771 : (K28Cubic.c1 : ZMod 367771) ≠ 0 := by decide
theorem hpExp367771 : ¬ 367771 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 367771 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp367789 : Nat.Prime 367789 := by norm_num
theorem hc1367789 : (K28Cubic.c1 : ZMod 367789) ≠ 0 := by decide
theorem hpExp367789 : ¬ 367789 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 367789 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp367819 : Nat.Prime 367819 := by norm_num
theorem hc1367819 : (K28Cubic.c1 : ZMod 367819) ≠ 0 := by decide
theorem hpExp367819 : ¬ 367819 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 367819 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp367823 : Nat.Prime 367823 := by norm_num
theorem hc1367823 : (K28Cubic.c1 : ZMod 367823) ≠ 0 := by decide
theorem hpExp367823 : ¬ 367823 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 367823 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp367831 : Nat.Prime 367831 := by norm_num
theorem hc1367831 : (K28Cubic.c1 : ZMod 367831) ≠ 0 := by decide
theorem hpExp367831 : ¬ 367831 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 367831 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp367841 : Nat.Prime 367841 := by norm_num
theorem hc1367841 : (K28Cubic.c1 : ZMod 367841) ≠ 0 := by decide
theorem hpExp367841 : ¬ 367841 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 367841 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp367849 : Nat.Prime 367849 := by norm_num
theorem hc1367849 : (K28Cubic.c1 : ZMod 367849) ≠ 0 := by decide
theorem hpExp367849 : ¬ 367849 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 367849 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp367853 : Nat.Prime 367853 := by norm_num
theorem hc1367853 : (K28Cubic.c1 : ZMod 367853) ≠ 0 := by decide
theorem hpExp367853 : ¬ 367853 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 367853 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp367867 : Nat.Prime 367867 := by norm_num
theorem hc1367867 : (K28Cubic.c1 : ZMod 367867) ≠ 0 := by decide
theorem hpExp367867 : ¬ 367867 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 367867 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp367879 : Nat.Prime 367879 := by norm_num
theorem hc1367879 : (K28Cubic.c1 : ZMod 367879) ≠ 0 := by decide
theorem hpExp367879 : ¬ 367879 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 367879 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp367883 : Nat.Prime 367883 := by norm_num
theorem hc1367883 : (K28Cubic.c1 : ZMod 367883) ≠ 0 := by decide
theorem hpExp367883 : ¬ 367883 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 367883 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp367909 : Nat.Prime 367909 := by norm_num
theorem hc1367909 : (K28Cubic.c1 : ZMod 367909) ≠ 0 := by decide
theorem hpExp367909 : ¬ 367909 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 367909 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp367957 : Nat.Prime 367957 := by norm_num
theorem hc1367957 : (K28Cubic.c1 : ZMod 367957) ≠ 0 := by decide
theorem hpExp367957 : ¬ 367957 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 367957 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp368021 : Nat.Prime 368021 := by norm_num
theorem hc1368021 : (K28Cubic.c1 : ZMod 368021) ≠ 0 := by decide
theorem hpExp368021 : ¬ 368021 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 368021 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp368029 : Nat.Prime 368029 := by norm_num
theorem hc1368029 : (K28Cubic.c1 : ZMod 368029) ≠ 0 := by decide
theorem hpExp368029 : ¬ 368029 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 368029 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp368047 : Nat.Prime 368047 := by norm_num
theorem hc1368047 : (K28Cubic.c1 : ZMod 368047) ≠ 0 := by decide
theorem hpExp368047 : ¬ 368047 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 368047 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp368059 : Nat.Prime 368059 := by norm_num
theorem hc1368059 : (K28Cubic.c1 : ZMod 368059) ≠ 0 := by decide
theorem hpExp368059 : ¬ 368059 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 368059 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp368077 : Nat.Prime 368077 := by norm_num
theorem hc1368077 : (K28Cubic.c1 : ZMod 368077) ≠ 0 := by decide
theorem hpExp368077 : ¬ 368077 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 368077 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp368083 : Nat.Prime 368083 := by norm_num
theorem hc1368083 : (K28Cubic.c1 : ZMod 368083) ≠ 0 := by decide
theorem hpExp368083 : ¬ 368083 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 368083 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp368089 : Nat.Prime 368089 := by norm_num
theorem hc1368089 : (K28Cubic.c1 : ZMod 368089) ≠ 0 := by decide
theorem hpExp368089 : ¬ 368089 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 368089 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp368099 : Nat.Prime 368099 := by norm_num
theorem hc1368099 : (K28Cubic.c1 : ZMod 368099) ≠ 0 := by decide
theorem hpExp368099 : ¬ 368099 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 368099 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp368107 : Nat.Prime 368107 := by norm_num
theorem hc1368107 : (K28Cubic.c1 : ZMod 368107) ≠ 0 := by decide
theorem hpExp368107 : ¬ 368107 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 368107 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp368111 : Nat.Prime 368111 := by norm_num
theorem hc1368111 : (K28Cubic.c1 : ZMod 368111) ≠ 0 := by decide
theorem hpExp368111 : ¬ 368111 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 368111 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp368129 : Nat.Prime 368129 := by norm_num
theorem hc1368129 : (K28Cubic.c1 : ZMod 368129) ≠ 0 := by decide
theorem hpExp368129 : ¬ 368129 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 368129 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp368149 : Nat.Prime 368149 := by norm_num
theorem hc1368149 : (K28Cubic.c1 : ZMod 368149) ≠ 0 := by decide
theorem hpExp368149 : ¬ 368149 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 368149 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp368153 : Nat.Prime 368153 := by norm_num
theorem hc1368153 : (K28Cubic.c1 : ZMod 368153) ≠ 0 := by decide
theorem hpExp368153 : ¬ 368153 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 368153 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp368171 : Nat.Prime 368171 := by norm_num
theorem hc1368171 : (K28Cubic.c1 : ZMod 368171) ≠ 0 := by decide
theorem hpExp368171 : ¬ 368171 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 368171 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp368227 : Nat.Prime 368227 := by norm_num
theorem hc1368227 : (K28Cubic.c1 : ZMod 368227) ≠ 0 := by decide
theorem hpExp368227 : ¬ 368227 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 368227 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp368231 : Nat.Prime 368231 := by norm_num
theorem hc1368231 : (K28Cubic.c1 : ZMod 368231) ≠ 0 := by decide
theorem hpExp368231 : ¬ 368231 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 368231 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp368233 : Nat.Prime 368233 := by norm_num
theorem hc1368233 : (K28Cubic.c1 : ZMod 368233) ≠ 0 := by decide
theorem hpExp368233 : ¬ 368233 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 368233 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp368243 : Nat.Prime 368243 := by norm_num
theorem hc1368243 : (K28Cubic.c1 : ZMod 368243) ≠ 0 := by decide
theorem hpExp368243 : ¬ 368243 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 368243 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp368273 : Nat.Prime 368273 := by norm_num
theorem hc1368273 : (K28Cubic.c1 : ZMod 368273) ≠ 0 := by decide
theorem hpExp368273 : ¬ 368273 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 368273 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp368279 : Nat.Prime 368279 := by norm_num
theorem hc1368279 : (K28Cubic.c1 : ZMod 368279) ≠ 0 := by decide
theorem hpExp368279 : ¬ 368279 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 368279 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp368293 : Nat.Prime 368293 := by norm_num
theorem hc1368293 : (K28Cubic.c1 : ZMod 368293) ≠ 0 := by decide
theorem hpExp368293 : ¬ 368293 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 368293 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp368323 : Nat.Prime 368323 := by norm_num
theorem hc1368323 : (K28Cubic.c1 : ZMod 368323) ≠ 0 := by decide
theorem hpExp368323 : ¬ 368323 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 368323 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp368327 : Nat.Prime 368327 := by norm_num
theorem hc1368327 : (K28Cubic.c1 : ZMod 368327) ≠ 0 := by decide
theorem hpExp368327 : ¬ 368327 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 368327 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp368359 : Nat.Prime 368359 := by norm_num
theorem hc1368359 : (K28Cubic.c1 : ZMod 368359) ≠ 0 := by decide
theorem hpExp368359 : ¬ 368359 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 368359 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp368369 : Nat.Prime 368369 := by norm_num
theorem hc1368369 : (K28Cubic.c1 : ZMod 368369) ≠ 0 := by decide
theorem hpExp368369 : ¬ 368369 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 368369 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp368411 : Nat.Prime 368411 := by norm_num
theorem hc1368411 : (K28Cubic.c1 : ZMod 368411) ≠ 0 := by decide
theorem hpExp368411 : ¬ 368411 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 368411 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp368447 : Nat.Prime 368447 := by norm_num
theorem hc1368447 : (K28Cubic.c1 : ZMod 368447) ≠ 0 := by decide
theorem hpExp368447 : ¬ 368447 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 368447 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp368453 : Nat.Prime 368453 := by norm_num
theorem hc1368453 : (K28Cubic.c1 : ZMod 368453) ≠ 0 := by decide
theorem hpExp368453 : ¬ 368453 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 368453 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp368471 : Nat.Prime 368471 := by norm_num
theorem hc1368471 : (K28Cubic.c1 : ZMod 368471) ≠ 0 := by decide
theorem hpExp368471 : ¬ 368471 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 368471 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp368491 : Nat.Prime 368491 := by norm_num
theorem hc1368491 : (K28Cubic.c1 : ZMod 368491) ≠ 0 := by decide
theorem hpExp368491 : ¬ 368491 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 368491 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp368507 : Nat.Prime 368507 := by norm_num
theorem hc1368507 : (K28Cubic.c1 : ZMod 368507) ≠ 0 := by decide
theorem hpExp368507 : ¬ 368507 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 368507 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp368539 : Nat.Prime 368539 := by norm_num
theorem hc1368539 : (K28Cubic.c1 : ZMod 368539) ≠ 0 := by decide
theorem hpExp368539 : ¬ 368539 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 368539 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp368551 : Nat.Prime 368551 := by norm_num
theorem hc1368551 : (K28Cubic.c1 : ZMod 368551) ≠ 0 := by decide
theorem hpExp368551 : ¬ 368551 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 368551 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp368593 : Nat.Prime 368593 := by norm_num
theorem hc1368593 : (K28Cubic.c1 : ZMod 368593) ≠ 0 := by decide
theorem hpExp368593 : ¬ 368593 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 368593 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp368597 : Nat.Prime 368597 := by norm_num
theorem hc1368597 : (K28Cubic.c1 : ZMod 368597) ≠ 0 := by decide
theorem hpExp368597 : ¬ 368597 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 368597 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp368647 : Nat.Prime 368647 := by norm_num
theorem hc1368647 : (K28Cubic.c1 : ZMod 368647) ≠ 0 := by decide
theorem hpExp368647 : ¬ 368647 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 368647 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp368653 : Nat.Prime 368653 := by norm_num
theorem hc1368653 : (K28Cubic.c1 : ZMod 368653) ≠ 0 := by decide
theorem hpExp368653 : ¬ 368653 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 368653 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp368689 : Nat.Prime 368689 := by norm_num
theorem hc1368689 : (K28Cubic.c1 : ZMod 368689) ≠ 0 := by decide
theorem hpExp368689 : ¬ 368689 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 368689 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp368737 : Nat.Prime 368737 := by norm_num
theorem hc1368737 : (K28Cubic.c1 : ZMod 368737) ≠ 0 := by decide
theorem hpExp368737 : ¬ 368737 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 368737 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp368743 : Nat.Prime 368743 := by norm_num
theorem hc1368743 : (K28Cubic.c1 : ZMod 368743) ≠ 0 := by decide
theorem hpExp368743 : ¬ 368743 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 368743 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp368773 : Nat.Prime 368773 := by norm_num
theorem hc1368773 : (K28Cubic.c1 : ZMod 368773) ≠ 0 := by decide
theorem hpExp368773 : ¬ 368773 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 368773 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp368833 : Nat.Prime 368833 := by norm_num
theorem hc1368833 : (K28Cubic.c1 : ZMod 368833) ≠ 0 := by decide
theorem hpExp368833 : ¬ 368833 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 368833 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp368911 : Nat.Prime 368911 := by norm_num
theorem hc1368911 : (K28Cubic.c1 : ZMod 368911) ≠ 0 := by decide
theorem hpExp368911 : ¬ 368911 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 368911 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp368939 : Nat.Prime 368939 := by norm_num
theorem hc1368939 : (K28Cubic.c1 : ZMod 368939) ≠ 0 := by decide
theorem hpExp368939 : ¬ 368939 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 368939 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp368957 : Nat.Prime 368957 := by norm_num
theorem hc1368957 : (K28Cubic.c1 : ZMod 368957) ≠ 0 := by decide
theorem hpExp368957 : ¬ 368957 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 368957 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp369007 : Nat.Prime 369007 := by norm_num
theorem hc1369007 : (K28Cubic.c1 : ZMod 369007) ≠ 0 := by decide
theorem hpExp369007 : ¬ 369007 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 369007 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp369013 : Nat.Prime 369013 := by norm_num
theorem hc1369013 : (K28Cubic.c1 : ZMod 369013) ≠ 0 := by decide
theorem hpExp369013 : ¬ 369013 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 369013 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp369029 : Nat.Prime 369029 := by norm_num
theorem hc1369029 : (K28Cubic.c1 : ZMod 369029) ≠ 0 := by decide
theorem hpExp369029 : ¬ 369029 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 369029 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp369067 : Nat.Prime 369067 := by norm_num
theorem hc1369067 : (K28Cubic.c1 : ZMod 369067) ≠ 0 := by decide
theorem hpExp369067 : ¬ 369067 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 369067 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp369071 : Nat.Prime 369071 := by norm_num
theorem hc1369071 : (K28Cubic.c1 : ZMod 369071) ≠ 0 := by decide
theorem hpExp369071 : ¬ 369071 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 369071 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp369077 : Nat.Prime 369077 := by norm_num
theorem hc1369077 : (K28Cubic.c1 : ZMod 369077) ≠ 0 := by decide
theorem hpExp369077 : ¬ 369077 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 369077 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp369119 : Nat.Prime 369119 := by norm_num
theorem hc1369119 : (K28Cubic.c1 : ZMod 369119) ≠ 0 := by decide
theorem hpExp369119 : ¬ 369119 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 369119 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp369169 : Nat.Prime 369169 := by norm_num
theorem hc1369169 : (K28Cubic.c1 : ZMod 369169) ≠ 0 := by decide
theorem hpExp369169 : ¬ 369169 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 369169 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp369181 : Nat.Prime 369181 := by norm_num
theorem hc1369181 : (K28Cubic.c1 : ZMod 369181) ≠ 0 := by decide
theorem hpExp369181 : ¬ 369181 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 369181 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp369191 : Nat.Prime 369191 := by norm_num
theorem hc1369191 : (K28Cubic.c1 : ZMod 369191) ≠ 0 := by decide
theorem hpExp369191 : ¬ 369191 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 369191 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp369211 : Nat.Prime 369211 := by norm_num
theorem hc1369211 : (K28Cubic.c1 : ZMod 369211) ≠ 0 := by decide
theorem hpExp369211 : ¬ 369211 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 369211 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp369253 : Nat.Prime 369253 := by norm_num
theorem hc1369253 : (K28Cubic.c1 : ZMod 369253) ≠ 0 := by decide
theorem hpExp369253 : ¬ 369253 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 369253 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp369263 : Nat.Prime 369263 := by norm_num
theorem hc1369263 : (K28Cubic.c1 : ZMod 369263) ≠ 0 := by decide
theorem hpExp369263 : ¬ 369263 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 369263 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp369269 : Nat.Prime 369269 := by norm_num
theorem hc1369269 : (K28Cubic.c1 : ZMod 369269) ≠ 0 := by decide
theorem hpExp369269 : ¬ 369269 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 369269 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp369293 : Nat.Prime 369293 := by norm_num
theorem hc1369293 : (K28Cubic.c1 : ZMod 369293) ≠ 0 := by decide
theorem hpExp369293 : ¬ 369293 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 369293 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp369301 : Nat.Prime 369301 := by norm_num
theorem hc1369301 : (K28Cubic.c1 : ZMod 369301) ≠ 0 := by decide
theorem hpExp369301 : ¬ 369301 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 369301 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp369319 : Nat.Prime 369319 := by norm_num
theorem hc1369319 : (K28Cubic.c1 : ZMod 369319) ≠ 0 := by decide
theorem hpExp369319 : ¬ 369319 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 369319 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp369331 : Nat.Prime 369331 := by norm_num
theorem hc1369331 : (K28Cubic.c1 : ZMod 369331) ≠ 0 := by decide
theorem hpExp369331 : ¬ 369331 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 369331 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp369353 : Nat.Prime 369353 := by norm_num
theorem hc1369353 : (K28Cubic.c1 : ZMod 369353) ≠ 0 := by decide
theorem hpExp369353 : ¬ 369353 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 369353 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp369361 : Nat.Prime 369361 := by norm_num
theorem hc1369361 : (K28Cubic.c1 : ZMod 369361) ≠ 0 := by decide
theorem hpExp369361 : ¬ 369361 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 369361 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp369407 : Nat.Prime 369407 := by norm_num
theorem hc1369407 : (K28Cubic.c1 : ZMod 369407) ≠ 0 := by decide
theorem hpExp369407 : ¬ 369407 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 369407 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp369409 : Nat.Prime 369409 := by norm_num
theorem hc1369409 : (K28Cubic.c1 : ZMod 369409) ≠ 0 := by decide
theorem hpExp369409 : ¬ 369409 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 369409 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp369487 : Nat.Prime 369487 := by norm_num
theorem hc1369487 : (K28Cubic.c1 : ZMod 369487) ≠ 0 := by decide
theorem hpExp369487 : ¬ 369487 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 369487 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp369491 : Nat.Prime 369491 := by norm_num
theorem hc1369491 : (K28Cubic.c1 : ZMod 369491) ≠ 0 := by decide
theorem hpExp369491 : ¬ 369491 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 369491 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp369553 : Nat.Prime 369553 := by norm_num
theorem hc1369553 : (K28Cubic.c1 : ZMod 369553) ≠ 0 := by decide
theorem hpExp369553 : ¬ 369553 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 369553 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp369581 : Nat.Prime 369581 := by norm_num
theorem hc1369581 : (K28Cubic.c1 : ZMod 369581) ≠ 0 := by decide
theorem hpExp369581 : ¬ 369581 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 369581 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp369637 : Nat.Prime 369637 := by norm_num
theorem hc1369637 : (K28Cubic.c1 : ZMod 369637) ≠ 0 := by decide
theorem hpExp369637 : ¬ 369637 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 369637 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp369673 : Nat.Prime 369673 := by norm_num
theorem hc1369673 : (K28Cubic.c1 : ZMod 369673) ≠ 0 := by decide
theorem hpExp369673 : ¬ 369673 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 369673 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp369703 : Nat.Prime 369703 := by norm_num
theorem hc1369703 : (K28Cubic.c1 : ZMod 369703) ≠ 0 := by decide
theorem hpExp369703 : ¬ 369703 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 369703 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp369709 : Nat.Prime 369709 := by norm_num
theorem hc1369709 : (K28Cubic.c1 : ZMod 369709) ≠ 0 := by decide
theorem hpExp369709 : ¬ 369709 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 369709 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp369731 : Nat.Prime 369731 := by norm_num
theorem hc1369731 : (K28Cubic.c1 : ZMod 369731) ≠ 0 := by decide
theorem hpExp369731 : ¬ 369731 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 369731 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp369739 : Nat.Prime 369739 := by norm_num
theorem hc1369739 : (K28Cubic.c1 : ZMod 369739) ≠ 0 := by decide
theorem hpExp369739 : ¬ 369739 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 369739 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp369791 : Nat.Prime 369791 := by norm_num
theorem hc1369791 : (K28Cubic.c1 : ZMod 369791) ≠ 0 := by decide
theorem hpExp369791 : ¬ 369791 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 369791 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp369793 : Nat.Prime 369793 := by norm_num
theorem hc1369793 : (K28Cubic.c1 : ZMod 369793) ≠ 0 := by decide
theorem hpExp369793 : ¬ 369793 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 369793 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp369821 : Nat.Prime 369821 := by norm_num
theorem hc1369821 : (K28Cubic.c1 : ZMod 369821) ≠ 0 := by decide
theorem hpExp369821 : ¬ 369821 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 369821 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp369851 : Nat.Prime 369851 := by norm_num
theorem hc1369851 : (K28Cubic.c1 : ZMod 369851) ≠ 0 := by decide
theorem hpExp369851 : ¬ 369851 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 369851 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp369877 : Nat.Prime 369877 := by norm_num
theorem hc1369877 : (K28Cubic.c1 : ZMod 369877) ≠ 0 := by decide
theorem hpExp369877 : ¬ 369877 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 369877 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp369913 : Nat.Prime 369913 := by norm_num
theorem hc1369913 : (K28Cubic.c1 : ZMod 369913) ≠ 0 := by decide
theorem hpExp369913 : ¬ 369913 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 369913 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp369947 : Nat.Prime 369947 := by norm_num
theorem hc1369947 : (K28Cubic.c1 : ZMod 369947) ≠ 0 := by decide
theorem hpExp369947 : ¬ 369947 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 369947 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp369959 : Nat.Prime 369959 := by norm_num
theorem hc1369959 : (K28Cubic.c1 : ZMod 369959) ≠ 0 := by decide
theorem hpExp369959 : ¬ 369959 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 369959 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp369961 : Nat.Prime 369961 := by norm_num
theorem hc1369961 : (K28Cubic.c1 : ZMod 369961) ≠ 0 := by decide
theorem hpExp369961 : ¬ 369961 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 369961 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp369979 : Nat.Prime 369979 := by norm_num
theorem hc1369979 : (K28Cubic.c1 : ZMod 369979) ≠ 0 := by decide
theorem hpExp369979 : ¬ 369979 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 369979 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp369983 : Nat.Prime 369983 := by norm_num
theorem hc1369983 : (K28Cubic.c1 : ZMod 369983) ≠ 0 := by decide
theorem hpExp369983 : ¬ 369983 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 369983 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp369991 : Nat.Prime 369991 := by norm_num
theorem hc1369991 : (K28Cubic.c1 : ZMod 369991) ≠ 0 := by decide
theorem hpExp369991 : ¬ 369991 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 369991 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp370003 : Nat.Prime 370003 := by norm_num
theorem hc1370003 : (K28Cubic.c1 : ZMod 370003) ≠ 0 := by decide
theorem hpExp370003 : ¬ 370003 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 370003 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp370009 : Nat.Prime 370009 := by norm_num
theorem hc1370009 : (K28Cubic.c1 : ZMod 370009) ≠ 0 := by decide
theorem hpExp370009 : ¬ 370009 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 370009 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp370021 : Nat.Prime 370021 := by norm_num
theorem hc1370021 : (K28Cubic.c1 : ZMod 370021) ≠ 0 := by decide
theorem hpExp370021 : ¬ 370021 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 370021 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp370033 : Nat.Prime 370033 := by norm_num
theorem hc1370033 : (K28Cubic.c1 : ZMod 370033) ≠ 0 := by decide
theorem hpExp370033 : ¬ 370033 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 370033 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp370057 : Nat.Prime 370057 := by norm_num
theorem hc1370057 : (K28Cubic.c1 : ZMod 370057) ≠ 0 := by decide
theorem hpExp370057 : ¬ 370057 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 370057 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp370061 : Nat.Prime 370061 := by norm_num
theorem hc1370061 : (K28Cubic.c1 : ZMod 370061) ≠ 0 := by decide
theorem hpExp370061 : ¬ 370061 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 370061 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp370067 : Nat.Prime 370067 := by norm_num
theorem hc1370067 : (K28Cubic.c1 : ZMod 370067) ≠ 0 := by decide
theorem hpExp370067 : ¬ 370067 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 370067 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp370091 : Nat.Prime 370091 := by norm_num
theorem hc1370091 : (K28Cubic.c1 : ZMod 370091) ≠ 0 := by decide
theorem hpExp370091 : ¬ 370091 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 370091 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp370121 : Nat.Prime 370121 := by norm_num
theorem hc1370121 : (K28Cubic.c1 : ZMod 370121) ≠ 0 := by decide
theorem hpExp370121 : ¬ 370121 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 370121 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp370133 : Nat.Prime 370133 := by norm_num
theorem hc1370133 : (K28Cubic.c1 : ZMod 370133) ≠ 0 := by decide
theorem hpExp370133 : ¬ 370133 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 370133 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp370147 : Nat.Prime 370147 := by norm_num
theorem hc1370147 : (K28Cubic.c1 : ZMod 370147) ≠ 0 := by decide
theorem hpExp370147 : ¬ 370147 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 370147 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp370159 : Nat.Prime 370159 := by norm_num
theorem hc1370159 : (K28Cubic.c1 : ZMod 370159) ≠ 0 := by decide
theorem hpExp370159 : ¬ 370159 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 370159 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp370169 : Nat.Prime 370169 := by norm_num
theorem hc1370169 : (K28Cubic.c1 : ZMod 370169) ≠ 0 := by decide
theorem hpExp370169 : ¬ 370169 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 370169 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp370213 : Nat.Prime 370213 := by norm_num
theorem hc1370213 : (K28Cubic.c1 : ZMod 370213) ≠ 0 := by decide
theorem hpExp370213 : ¬ 370213 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 370213 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp370217 : Nat.Prime 370217 := by norm_num
theorem hc1370217 : (K28Cubic.c1 : ZMod 370217) ≠ 0 := by decide
theorem hpExp370217 : ¬ 370217 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 370217 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block31232

/-- Raw-root certificates 31232 through 31487; original columns are stored explicitly. -/
def cert31232 : Fin 256 → RootCert := ![
  { original := ⟨31249, by norm_num⟩, p := 366791, hp := Block31232.hp366791, r := 86236, t := 34747, hrt := by decide, hc1 := Block31232.hc1366791, hpExp := Block31232.hpExp366791, ht := by decide },
  { original := ⟨31250, by norm_num⟩, p := 366829, hp := Block31232.hp366829, r := 344755, t := 99048, hrt := by decide, hc1 := Block31232.hc1366829, hpExp := Block31232.hpExp366829, ht := by decide },
  { original := ⟨31251, by norm_num⟩, p := 366841, hp := Block31232.hp366841, r := 257272, t := 64944, hrt := by decide, hc1 := Block31232.hc1366841, hpExp := Block31232.hpExp366841, ht := by decide },
  { original := ⟨31252, by norm_num⟩, p := 366853, hp := Block31232.hp366853, r := 57424, t := 280869, hrt := by decide, hc1 := Block31232.hc1366853, hpExp := Block31232.hpExp366853, ht := by decide },
  { original := ⟨31253, by norm_num⟩, p := 366853, hp := Block31232.hp366853, r := 66542, t := 8880, hrt := by decide, hc1 := Block31232.hc1366853, hpExp := Block31232.hpExp366853, ht := by decide },
  { original := ⟨31254, by norm_num⟩, p := 366853, hp := Block31232.hp366853, r := 92528, t := 77104, hrt := by decide, hc1 := Block31232.hc1366853, hpExp := Block31232.hpExp366853, ht := by decide },
  { original := ⟨31255, by norm_num⟩, p := 366859, hp := Block31232.hp366859, r := 144016, t := 196448, hrt := by decide, hc1 := Block31232.hc1366859, hpExp := Block31232.hpExp366859, ht := by decide },
  { original := ⟨31256, by norm_num⟩, p := 366869, hp := Block31232.hp366869, r := 3599, t := 134204, hrt := by decide, hc1 := Block31232.hc1366869, hpExp := Block31232.hpExp366869, ht := by decide },
  { original := ⟨31257, by norm_num⟩, p := 366881, hp := Block31232.hp366881, r := 129611, t := 172862, hrt := by decide, hc1 := Block31232.hc1366881, hpExp := Block31232.hpExp366881, ht := by decide },
  { original := ⟨31258, by norm_num⟩, p := 366889, hp := Block31232.hp366889, r := 214180, t := 304215, hrt := by decide, hc1 := Block31232.hc1366889, hpExp := Block31232.hpExp366889, ht := by decide },
  { original := ⟨31259, by norm_num⟩, p := 366901, hp := Block31232.hp366901, r := 230762, t := 135587, hrt := by decide, hc1 := Block31232.hc1366901, hpExp := Block31232.hpExp366901, ht := by decide },
  { original := ⟨31260, by norm_num⟩, p := 366907, hp := Block31232.hp366907, r := 56440, t := 234780, hrt := by decide, hc1 := Block31232.hc1366907, hpExp := Block31232.hpExp366907, ht := by decide },
  { original := ⟨31261, by norm_num⟩, p := 366907, hp := Block31232.hp366907, r := 64764, t := 16237, hrt := by decide, hc1 := Block31232.hc1366907, hpExp := Block31232.hpExp366907, ht := by decide },
  { original := ⟨31262, by norm_num⟩, p := 366907, hp := Block31232.hp366907, r := 210872, t := 115890, hrt := by decide, hc1 := Block31232.hc1366907, hpExp := Block31232.hpExp366907, ht := by decide },
  { original := ⟨31263, by norm_num⟩, p := 366917, hp := Block31232.hp366917, r := 18244, t := 91902, hrt := by decide, hc1 := Block31232.hc1366917, hpExp := Block31232.hpExp366917, ht := by decide },
  { original := ⟨31264, by norm_num⟩, p := 366917, hp := Block31232.hp366917, r := 110189, t := 69333, hrt := by decide, hc1 := Block31232.hc1366917, hpExp := Block31232.hpExp366917, ht := by decide },
  { original := ⟨31265, by norm_num⟩, p := 366917, hp := Block31232.hp366917, r := 324847, t := 205682, hrt := by decide, hc1 := Block31232.hc1366917, hpExp := Block31232.hpExp366917, ht := by decide },
  { original := ⟨31266, by norm_num⟩, p := 366923, hp := Block31232.hp366923, r := 169608, t := 7715, hrt := by decide, hc1 := Block31232.hc1366923, hpExp := Block31232.hpExp366923, ht := by decide },
  { original := ⟨31267, by norm_num⟩, p := 366941, hp := Block31232.hp366941, r := 134522, t := 128846, hrt := by decide, hc1 := Block31232.hc1366941, hpExp := Block31232.hpExp366941, ht := by decide },
  { original := ⟨31268, by norm_num⟩, p := 366941, hp := Block31232.hp366941, r := 165967, t := 32158, hrt := by decide, hc1 := Block31232.hc1366941, hpExp := Block31232.hpExp366941, ht := by decide },
  { original := ⟨31269, by norm_num⟩, p := 366941, hp := Block31232.hp366941, r := 343817, t := 205937, hrt := by decide, hc1 := Block31232.hc1366941, hpExp := Block31232.hpExp366941, ht := by decide },
  { original := ⟨31270, by norm_num⟩, p := 366967, hp := Block31232.hp366967, r := 93652, t := 258176, hrt := by decide, hc1 := Block31232.hc1366967, hpExp := Block31232.hpExp366967, ht := by decide },
  { original := ⟨31271, by norm_num⟩, p := 366967, hp := Block31232.hp366967, r := 106198, t := 210967, hrt := by decide, hc1 := Block31232.hc1366967, hpExp := Block31232.hpExp366967, ht := by decide },
  { original := ⟨31272, by norm_num⟩, p := 366967, hp := Block31232.hp366967, r := 256679, t := 264791, hrt := by decide, hc1 := Block31232.hc1366967, hpExp := Block31232.hpExp366967, ht := by decide },
  { original := ⟨31273, by norm_num⟩, p := 366973, hp := Block31232.hp366973, r := 115493, t := 78378, hrt := by decide, hc1 := Block31232.hc1366973, hpExp := Block31232.hpExp366973, ht := by decide },
  { original := ⟨31274, by norm_num⟩, p := 367001, hp := Block31232.hp367001, r := 353410, t := 360831, hrt := by decide, hc1 := Block31232.hc1367001, hpExp := Block31232.hpExp367001, ht := by decide },
  { original := ⟨31275, by norm_num⟩, p := 367007, hp := Block31232.hp367007, r := 339525, t := 265555, hrt := by decide, hc1 := Block31232.hc1367007, hpExp := Block31232.hpExp367007, ht := by decide },
  { original := ⟨31276, by norm_num⟩, p := 367019, hp := Block31232.hp367019, r := 60151, t := 363782, hrt := by decide, hc1 := Block31232.hc1367019, hpExp := Block31232.hpExp367019, ht := by decide },
  { original := ⟨31277, by norm_num⟩, p := 367021, hp := Block31232.hp367021, r := 3554, t := 240313, hrt := by decide, hc1 := Block31232.hc1367021, hpExp := Block31232.hpExp367021, ht := by decide },
  { original := ⟨31278, by norm_num⟩, p := 367021, hp := Block31232.hp367021, r := 132412, t := 103668, hrt := by decide, hc1 := Block31232.hc1367021, hpExp := Block31232.hpExp367021, ht := by decide },
  { original := ⟨31279, by norm_num⟩, p := 367021, hp := Block31232.hp367021, r := 132852, t := 23040, hrt := by decide, hc1 := Block31232.hc1367021, hpExp := Block31232.hpExp367021, ht := by decide },
  { original := ⟨31280, by norm_num⟩, p := 367027, hp := Block31232.hp367027, r := 239485, t := 39379, hrt := by decide, hc1 := Block31232.hc1367027, hpExp := Block31232.hpExp367027, ht := by decide },
  { original := ⟨31281, by norm_num⟩, p := 367033, hp := Block31232.hp367033, r := 83009, t := 103656, hrt := by decide, hc1 := Block31232.hc1367033, hpExp := Block31232.hpExp367033, ht := by decide },
  { original := ⟨31282, by norm_num⟩, p := 367033, hp := Block31232.hp367033, r := 187018, t := 33958, hrt := by decide, hc1 := Block31232.hc1367033, hpExp := Block31232.hpExp367033, ht := by decide },
  { original := ⟨31283, by norm_num⟩, p := 367033, hp := Block31232.hp367033, r := 256128, t := 229419, hrt := by decide, hc1 := Block31232.hc1367033, hpExp := Block31232.hpExp367033, ht := by decide },
  { original := ⟨31284, by norm_num⟩, p := 367069, hp := Block31232.hp367069, r := 174213, t := 21719, hrt := by decide, hc1 := Block31232.hc1367069, hpExp := Block31232.hpExp367069, ht := by decide },
  { original := ⟨31285, by norm_num⟩, p := 367069, hp := Block31232.hp367069, r := 231098, t := 288949, hrt := by decide, hc1 := Block31232.hc1367069, hpExp := Block31232.hpExp367069, ht := by decide },
  { original := ⟨31286, by norm_num⟩, p := 367069, hp := Block31232.hp367069, r := 326525, t := 56401, hrt := by decide, hc1 := Block31232.hc1367069, hpExp := Block31232.hpExp367069, ht := by decide },
  { original := ⟨31287, by norm_num⟩, p := 367097, hp := Block31232.hp367097, r := 176463, t := 287506, hrt := by decide, hc1 := Block31232.hc1367097, hpExp := Block31232.hpExp367097, ht := by decide },
  { original := ⟨31288, by norm_num⟩, p := 367121, hp := Block31232.hp367121, r := 83333, t := 184802, hrt := by decide, hc1 := Block31232.hc1367121, hpExp := Block31232.hpExp367121, ht := by decide },
  { original := ⟨31289, by norm_num⟩, p := 367139, hp := Block31232.hp367139, r := 10486, t := 332628, hrt := by decide, hc1 := Block31232.hc1367139, hpExp := Block31232.hpExp367139, ht := by decide },
  { original := ⟨31290, by norm_num⟩, p := 367139, hp := Block31232.hp367139, r := 37342, t := 90940, hrt := by decide, hc1 := Block31232.hc1367139, hpExp := Block31232.hpExp367139, ht := by decide },
  { original := ⟨31291, by norm_num⟩, p := 367139, hp := Block31232.hp367139, r := 192985, t := 310710, hrt := by decide, hc1 := Block31232.hc1367139, hpExp := Block31232.hpExp367139, ht := by decide },
  { original := ⟨31292, by norm_num⟩, p := 367163, hp := Block31232.hp367163, r := 39860, t := 20483, hrt := by decide, hc1 := Block31232.hc1367163, hpExp := Block31232.hpExp367163, ht := by decide },
  { original := ⟨31293, by norm_num⟩, p := 367163, hp := Block31232.hp367163, r := 278852, t := 53025, hrt := by decide, hc1 := Block31232.hc1367163, hpExp := Block31232.hpExp367163, ht := by decide },
  { original := ⟨31294, by norm_num⟩, p := 367163, hp := Block31232.hp367163, r := 362048, t := 293655, hrt := by decide, hc1 := Block31232.hc1367163, hpExp := Block31232.hpExp367163, ht := by decide },
  { original := ⟨31295, by norm_num⟩, p := 367201, hp := Block31232.hp367201, r := 71267, t := 165613, hrt := by decide, hc1 := Block31232.hc1367201, hpExp := Block31232.hpExp367201, ht := by decide },
  { original := ⟨31296, by norm_num⟩, p := 367207, hp := Block31232.hp367207, r := 158287, t := 319197, hrt := by decide, hc1 := Block31232.hc1367207, hpExp := Block31232.hpExp367207, ht := by decide },
  { original := ⟨31297, by norm_num⟩, p := 367207, hp := Block31232.hp367207, r := 231167, t := 227018, hrt := by decide, hc1 := Block31232.hc1367207, hpExp := Block31232.hpExp367207, ht := by decide },
  { original := ⟨31298, by norm_num⟩, p := 367207, hp := Block31232.hp367207, r := 310694, t := 188199, hrt := by decide, hc1 := Block31232.hc1367207, hpExp := Block31232.hpExp367207, ht := by decide },
  { original := ⟨31299, by norm_num⟩, p := 367229, hp := Block31232.hp367229, r := 237294, t := 147735, hrt := by decide, hc1 := Block31232.hc1367229, hpExp := Block31232.hpExp367229, ht := by decide },
  { original := ⟨31300, by norm_num⟩, p := 367231, hp := Block31232.hp367231, r := 329113, t := 358809, hrt := by decide, hc1 := Block31232.hc1367231, hpExp := Block31232.hpExp367231, ht := by decide },
  { original := ⟨31301, by norm_num⟩, p := 367261, hp := Block31232.hp367261, r := 122359, t := 204072, hrt := by decide, hc1 := Block31232.hc1367261, hpExp := Block31232.hpExp367261, ht := by decide },
  { original := ⟨31302, by norm_num⟩, p := 367261, hp := Block31232.hp367261, r := 123863, t := 100855, hrt := by decide, hc1 := Block31232.hc1367261, hpExp := Block31232.hpExp367261, ht := by decide },
  { original := ⟨31303, by norm_num⟩, p := 367261, hp := Block31232.hp367261, r := 126915, t := 62334, hrt := by decide, hc1 := Block31232.hc1367261, hpExp := Block31232.hpExp367261, ht := by decide },
  { original := ⟨31304, by norm_num⟩, p := 367273, hp := Block31232.hp367273, r := 188806, t := 229018, hrt := by decide, hc1 := Block31232.hc1367273, hpExp := Block31232.hpExp367273, ht := by decide },
  { original := ⟨31305, by norm_num⟩, p := 367277, hp := Block31232.hp367277, r := 63141, t := 107564, hrt := by decide, hc1 := Block31232.hc1367277, hpExp := Block31232.hpExp367277, ht := by decide },
  { original := ⟨31306, by norm_num⟩, p := 367309, hp := Block31232.hp367309, r := 73425, t := 286564, hrt := by decide, hc1 := Block31232.hc1367309, hpExp := Block31232.hpExp367309, ht := by decide },
  { original := ⟨31307, by norm_num⟩, p := 367357, hp := Block31232.hp367357, r := 142672, t := 341042, hrt := by decide, hc1 := Block31232.hc1367357, hpExp := Block31232.hpExp367357, ht := by decide },
  { original := ⟨31308, by norm_num⟩, p := 367357, hp := Block31232.hp367357, r := 307783, t := 4398, hrt := by decide, hc1 := Block31232.hc1367357, hpExp := Block31232.hpExp367357, ht := by decide },
  { original := ⟨31309, by norm_num⟩, p := 367357, hp := Block31232.hp367357, r := 338834, t := 21917, hrt := by decide, hc1 := Block31232.hc1367357, hpExp := Block31232.hpExp367357, ht := by decide },
  { original := ⟨31310, by norm_num⟩, p := 367369, hp := Block31232.hp367369, r := 47565, t := 199189, hrt := by decide, hc1 := Block31232.hc1367369, hpExp := Block31232.hpExp367369, ht := by decide },
  { original := ⟨31311, by norm_num⟩, p := 367369, hp := Block31232.hp367369, r := 75491, t := 308798, hrt := by decide, hc1 := Block31232.hc1367369, hpExp := Block31232.hpExp367369, ht := by decide },
  { original := ⟨31312, by norm_num⟩, p := 367369, hp := Block31232.hp367369, r := 148148, t := 226751, hrt := by decide, hc1 := Block31232.hc1367369, hpExp := Block31232.hpExp367369, ht := by decide },
  { original := ⟨31313, by norm_num⟩, p := 367453, hp := Block31232.hp367453, r := 178800, t := 256498, hrt := by decide, hc1 := Block31232.hc1367453, hpExp := Block31232.hpExp367453, ht := by decide },
  { original := ⟨31314, by norm_num⟩, p := 367457, hp := Block31232.hp367457, r := 367085, t := 56480, hrt := by decide, hc1 := Block31232.hc1367457, hpExp := Block31232.hpExp367457, ht := by decide },
  { original := ⟨31315, by norm_num⟩, p := 367469, hp := Block31232.hp367469, r := 124678, t := 352070, hrt := by decide, hc1 := Block31232.hc1367469, hpExp := Block31232.hpExp367469, ht := by decide },
  { original := ⟨31316, by norm_num⟩, p := 367501, hp := Block31232.hp367501, r := 71252, t := 103804, hrt := by decide, hc1 := Block31232.hc1367501, hpExp := Block31232.hpExp367501, ht := by decide },
  { original := ⟨31317, by norm_num⟩, p := 367519, hp := Block31232.hp367519, r := 180194, t := 322080, hrt := by decide, hc1 := Block31232.hc1367519, hpExp := Block31232.hpExp367519, ht := by decide },
  { original := ⟨31318, by norm_num⟩, p := 367531, hp := Block31232.hp367531, r := 310447, t := 137232, hrt := by decide, hc1 := Block31232.hc1367531, hpExp := Block31232.hpExp367531, ht := by decide },
  { original := ⟨31319, by norm_num⟩, p := 367541, hp := Block31232.hp367541, r := 51234, t := 242309, hrt := by decide, hc1 := Block31232.hc1367541, hpExp := Block31232.hpExp367541, ht := by decide },
  { original := ⟨31320, by norm_num⟩, p := 367541, hp := Block31232.hp367541, r := 231888, t := 51125, hrt := by decide, hc1 := Block31232.hc1367541, hpExp := Block31232.hpExp367541, ht := by decide },
  { original := ⟨31321, by norm_num⟩, p := 367541, hp := Block31232.hp367541, r := 329648, t := 74107, hrt := by decide, hc1 := Block31232.hc1367541, hpExp := Block31232.hpExp367541, ht := by decide },
  { original := ⟨31322, by norm_num⟩, p := 367559, hp := Block31232.hp367559, r := 102306, t := 107876, hrt := by decide, hc1 := Block31232.hc1367559, hpExp := Block31232.hpExp367559, ht := by decide },
  { original := ⟨31323, by norm_num⟩, p := 367561, hp := Block31232.hp367561, r := 290595, t := 91924, hrt := by decide, hc1 := Block31232.hc1367561, hpExp := Block31232.hpExp367561, ht := by decide },
  { original := ⟨31324, by norm_num⟩, p := 367573, hp := Block31232.hp367573, r := 220539, t := 87496, hrt := by decide, hc1 := Block31232.hc1367573, hpExp := Block31232.hpExp367573, ht := by decide },
  { original := ⟨31325, by norm_num⟩, p := 367603, hp := Block31232.hp367603, r := 163685, t := 27602, hrt := by decide, hc1 := Block31232.hc1367603, hpExp := Block31232.hpExp367603, ht := by decide },
  { original := ⟨31326, by norm_num⟩, p := 367613, hp := Block31232.hp367613, r := 84970, t := 324122, hrt := by decide, hc1 := Block31232.hc1367613, hpExp := Block31232.hpExp367613, ht := by decide },
  { original := ⟨31327, by norm_num⟩, p := 367613, hp := Block31232.hp367613, r := 159160, t := 100079, hrt := by decide, hc1 := Block31232.hc1367613, hpExp := Block31232.hpExp367613, ht := by decide },
  { original := ⟨31328, by norm_num⟩, p := 367613, hp := Block31232.hp367613, r := 188253, t := 311025, hrt := by decide, hc1 := Block31232.hc1367613, hpExp := Block31232.hpExp367613, ht := by decide },
  { original := ⟨31329, by norm_num⟩, p := 367637, hp := Block31232.hp367637, r := 207147, t := 282530, hrt := by decide, hc1 := Block31232.hc1367637, hpExp := Block31232.hpExp367637, ht := by decide },
  { original := ⟨31330, by norm_num⟩, p := 367663, hp := Block31232.hp367663, r := 352838, t := 185550, hrt := by decide, hc1 := Block31232.hc1367663, hpExp := Block31232.hpExp367663, ht := by decide },
  { original := ⟨31331, by norm_num⟩, p := 367673, hp := Block31232.hp367673, r := 80107, t := 194334, hrt := by decide, hc1 := Block31232.hc1367673, hpExp := Block31232.hpExp367673, ht := by decide },
  { original := ⟨31332, by norm_num⟩, p := 367687, hp := Block31232.hp367687, r := 95957, t := 137228, hrt := by decide, hc1 := Block31232.hc1367687, hpExp := Block31232.hpExp367687, ht := by decide },
  { original := ⟨31333, by norm_num⟩, p := 367687, hp := Block31232.hp367687, r := 207466, t := 343491, hrt := by decide, hc1 := Block31232.hc1367687, hpExp := Block31232.hpExp367687, ht := by decide },
  { original := ⟨31334, by norm_num⟩, p := 367687, hp := Block31232.hp367687, r := 301933, t := 254655, hrt := by decide, hc1 := Block31232.hc1367687, hpExp := Block31232.hpExp367687, ht := by decide },
  { original := ⟨31335, by norm_num⟩, p := 367751, hp := Block31232.hp367751, r := 57481, t := 333604, hrt := by decide, hc1 := Block31232.hc1367751, hpExp := Block31232.hpExp367751, ht := by decide },
  { original := ⟨31336, by norm_num⟩, p := 367771, hp := Block31232.hp367771, r := 220966, t := 250699, hrt := by decide, hc1 := Block31232.hc1367771, hpExp := Block31232.hpExp367771, ht := by decide },
  { original := ⟨31337, by norm_num⟩, p := 367789, hp := Block31232.hp367789, r := 41100, t := 96008, hrt := by decide, hc1 := Block31232.hc1367789, hpExp := Block31232.hpExp367789, ht := by decide },
  { original := ⟨31338, by norm_num⟩, p := 367789, hp := Block31232.hp367789, r := 159785, t := 269873, hrt := by decide, hc1 := Block31232.hc1367789, hpExp := Block31232.hpExp367789, ht := by decide },
  { original := ⟨31339, by norm_num⟩, p := 367789, hp := Block31232.hp367789, r := 187799, t := 1908, hrt := by decide, hc1 := Block31232.hc1367789, hpExp := Block31232.hpExp367789, ht := by decide },
  { original := ⟨31340, by norm_num⟩, p := 367819, hp := Block31232.hp367819, r := 81824, t := 159928, hrt := by decide, hc1 := Block31232.hc1367819, hpExp := Block31232.hpExp367819, ht := by decide },
  { original := ⟨31341, by norm_num⟩, p := 367819, hp := Block31232.hp367819, r := 218512, t := 358628, hrt := by decide, hc1 := Block31232.hc1367819, hpExp := Block31232.hpExp367819, ht := by decide },
  { original := ⟨31342, by norm_num⟩, p := 367819, hp := Block31232.hp367819, r := 226085, t := 217082, hrt := by decide, hc1 := Block31232.hc1367819, hpExp := Block31232.hpExp367819, ht := by decide },
  { original := ⟨31343, by norm_num⟩, p := 367823, hp := Block31232.hp367823, r := 280794, t := 98673, hrt := by decide, hc1 := Block31232.hc1367823, hpExp := Block31232.hpExp367823, ht := by decide },
  { original := ⟨31344, by norm_num⟩, p := 367831, hp := Block31232.hp367831, r := 182772, t := 112111, hrt := by decide, hc1 := Block31232.hc1367831, hpExp := Block31232.hpExp367831, ht := by decide },
  { original := ⟨31345, by norm_num⟩, p := 367841, hp := Block31232.hp367841, r := 57287, t := 217885, hrt := by decide, hc1 := Block31232.hc1367841, hpExp := Block31232.hpExp367841, ht := by decide },
  { original := ⟨31346, by norm_num⟩, p := 367849, hp := Block31232.hp367849, r := 246155, t := 147062, hrt := by decide, hc1 := Block31232.hc1367849, hpExp := Block31232.hpExp367849, ht := by decide },
  { original := ⟨31347, by norm_num⟩, p := 367849, hp := Block31232.hp367849, r := 251157, t := 72086, hrt := by decide, hc1 := Block31232.hc1367849, hpExp := Block31232.hpExp367849, ht := by decide },
  { original := ⟨31348, by norm_num⟩, p := 367849, hp := Block31232.hp367849, r := 354954, t := 148701, hrt := by decide, hc1 := Block31232.hc1367849, hpExp := Block31232.hpExp367849, ht := by decide },
  { original := ⟨31349, by norm_num⟩, p := 367853, hp := Block31232.hp367853, r := 40903, t := 9432, hrt := by decide, hc1 := Block31232.hc1367853, hpExp := Block31232.hpExp367853, ht := by decide },
  { original := ⟨31350, by norm_num⟩, p := 367867, hp := Block31232.hp367867, r := 187652, t := 349510, hrt := by decide, hc1 := Block31232.hc1367867, hpExp := Block31232.hpExp367867, ht := by decide },
  { original := ⟨31351, by norm_num⟩, p := 367879, hp := Block31232.hp367879, r := 185936, t := 353105, hrt := by decide, hc1 := Block31232.hc1367879, hpExp := Block31232.hpExp367879, ht := by decide },
  { original := ⟨31352, by norm_num⟩, p := 367883, hp := Block31232.hp367883, r := 19022, t := 13434, hrt := by decide, hc1 := Block31232.hc1367883, hpExp := Block31232.hpExp367883, ht := by decide },
  { original := ⟨31353, by norm_num⟩, p := 367883, hp := Block31232.hp367883, r := 128379, t := 184586, hrt := by decide, hc1 := Block31232.hc1367883, hpExp := Block31232.hpExp367883, ht := by decide },
  { original := ⟨31354, by norm_num⟩, p := 367883, hp := Block31232.hp367883, r := 288944, t := 169863, hrt := by decide, hc1 := Block31232.hc1367883, hpExp := Block31232.hpExp367883, ht := by decide },
  { original := ⟨31355, by norm_num⟩, p := 367909, hp := Block31232.hp367909, r := 40799, t := 353134, hrt := by decide, hc1 := Block31232.hc1367909, hpExp := Block31232.hpExp367909, ht := by decide },
  { original := ⟨31356, by norm_num⟩, p := 367957, hp := Block31232.hp367957, r := 335867, t := 26, hrt := by decide, hc1 := Block31232.hc1367957, hpExp := Block31232.hpExp367957, ht := by decide },
  { original := ⟨31357, by norm_num⟩, p := 368021, hp := Block31232.hp368021, r := 21545, t := 248349, hrt := by decide, hc1 := Block31232.hc1368021, hpExp := Block31232.hpExp368021, ht := by decide },
  { original := ⟨31358, by norm_num⟩, p := 368021, hp := Block31232.hp368021, r := 55111, t := 219552, hrt := by decide, hc1 := Block31232.hc1368021, hpExp := Block31232.hpExp368021, ht := by decide },
  { original := ⟨31359, by norm_num⟩, p := 368021, hp := Block31232.hp368021, r := 246123, t := 268141, hrt := by decide, hc1 := Block31232.hc1368021, hpExp := Block31232.hpExp368021, ht := by decide },
  { original := ⟨31360, by norm_num⟩, p := 368029, hp := Block31232.hp368029, r := 157980, t := 175054, hrt := by decide, hc1 := Block31232.hc1368029, hpExp := Block31232.hpExp368029, ht := by decide },
  { original := ⟨31361, by norm_num⟩, p := 368047, hp := Block31232.hp368047, r := 195001, t := 358164, hrt := by decide, hc1 := Block31232.hc1368047, hpExp := Block31232.hpExp368047, ht := by decide },
  { original := ⟨31362, by norm_num⟩, p := 368059, hp := Block31232.hp368059, r := 275614, t := 287022, hrt := by decide, hc1 := Block31232.hc1368059, hpExp := Block31232.hpExp368059, ht := by decide },
  { original := ⟨31363, by norm_num⟩, p := 368077, hp := Block31232.hp368077, r := 91728, t := 9451, hrt := by decide, hc1 := Block31232.hc1368077, hpExp := Block31232.hpExp368077, ht := by decide },
  { original := ⟨31364, by norm_num⟩, p := 368077, hp := Block31232.hp368077, r := 239438, t := 260818, hrt := by decide, hc1 := Block31232.hc1368077, hpExp := Block31232.hpExp368077, ht := by decide },
  { original := ⟨31365, by norm_num⟩, p := 368077, hp := Block31232.hp368077, r := 307453, t := 97808, hrt := by decide, hc1 := Block31232.hc1368077, hpExp := Block31232.hpExp368077, ht := by decide },
  { original := ⟨31366, by norm_num⟩, p := 368083, hp := Block31232.hp368083, r := 36244, t := 208434, hrt := by decide, hc1 := Block31232.hc1368083, hpExp := Block31232.hpExp368083, ht := by decide },
  { original := ⟨31367, by norm_num⟩, p := 368089, hp := Block31232.hp368089, r := 8974, t := 83296, hrt := by decide, hc1 := Block31232.hc1368089, hpExp := Block31232.hpExp368089, ht := by decide },
  { original := ⟨31368, by norm_num⟩, p := 368089, hp := Block31232.hp368089, r := 237813, t := 1024, hrt := by decide, hc1 := Block31232.hc1368089, hpExp := Block31232.hpExp368089, ht := by decide },
  { original := ⟨31369, by norm_num⟩, p := 368089, hp := Block31232.hp368089, r := 315849, t := 283769, hrt := by decide, hc1 := Block31232.hc1368089, hpExp := Block31232.hpExp368089, ht := by decide },
  { original := ⟨31370, by norm_num⟩, p := 368099, hp := Block31232.hp368099, r := 305014, t := 203637, hrt := by decide, hc1 := Block31232.hc1368099, hpExp := Block31232.hpExp368099, ht := by decide },
  { original := ⟨31371, by norm_num⟩, p := 368107, hp := Block31232.hp368107, r := 28109, t := 282703, hrt := by decide, hc1 := Block31232.hc1368107, hpExp := Block31232.hpExp368107, ht := by decide },
  { original := ⟨31372, by norm_num⟩, p := 368111, hp := Block31232.hp368111, r := 4817, t := 360064, hrt := by decide, hc1 := Block31232.hc1368111, hpExp := Block31232.hpExp368111, ht := by decide },
  { original := ⟨31373, by norm_num⟩, p := 368129, hp := Block31232.hp368129, r := 113743, t := 299456, hrt := by decide, hc1 := Block31232.hc1368129, hpExp := Block31232.hpExp368129, ht := by decide },
  { original := ⟨31374, by norm_num⟩, p := 368149, hp := Block31232.hp368149, r := 104359, t := 34984, hrt := by decide, hc1 := Block31232.hc1368149, hpExp := Block31232.hpExp368149, ht := by decide },
  { original := ⟨31375, by norm_num⟩, p := 368149, hp := Block31232.hp368149, r := 247512, t := 198613, hrt := by decide, hc1 := Block31232.hc1368149, hpExp := Block31232.hpExp368149, ht := by decide },
  { original := ⟨31376, by norm_num⟩, p := 368149, hp := Block31232.hp368149, r := 273816, t := 134552, hrt := by decide, hc1 := Block31232.hc1368149, hpExp := Block31232.hpExp368149, ht := by decide },
  { original := ⟨31377, by norm_num⟩, p := 368153, hp := Block31232.hp368153, r := 83406, t := 91064, hrt := by decide, hc1 := Block31232.hc1368153, hpExp := Block31232.hpExp368153, ht := by decide },
  { original := ⟨31378, by norm_num⟩, p := 368171, hp := Block31232.hp368171, r := 281260, t := 17318, hrt := by decide, hc1 := Block31232.hc1368171, hpExp := Block31232.hpExp368171, ht := by decide },
  { original := ⟨31379, by norm_num⟩, p := 368227, hp := Block31232.hp368227, r := 181252, t := 135960, hrt := by decide, hc1 := Block31232.hc1368227, hpExp := Block31232.hpExp368227, ht := by decide },
  { original := ⟨31380, by norm_num⟩, p := 368231, hp := Block31232.hp368231, r := 236904, t := 181733, hrt := by decide, hc1 := Block31232.hc1368231, hpExp := Block31232.hpExp368231, ht := by decide },
  { original := ⟨31381, by norm_num⟩, p := 368233, hp := Block31232.hp368233, r := 243906, t := 14728, hrt := by decide, hc1 := Block31232.hc1368233, hpExp := Block31232.hpExp368233, ht := by decide },
  { original := ⟨31382, by norm_num⟩, p := 368243, hp := Block31232.hp368243, r := 365677, t := 309396, hrt := by decide, hc1 := Block31232.hc1368243, hpExp := Block31232.hpExp368243, ht := by decide },
  { original := ⟨31383, by norm_num⟩, p := 368273, hp := Block31232.hp368273, r := 49718, t := 322401, hrt := by decide, hc1 := Block31232.hc1368273, hpExp := Block31232.hpExp368273, ht := by decide },
  { original := ⟨31384, by norm_num⟩, p := 368279, hp := Block31232.hp368279, r := 171289, t := 362671, hrt := by decide, hc1 := Block31232.hc1368279, hpExp := Block31232.hpExp368279, ht := by decide },
  { original := ⟨31385, by norm_num⟩, p := 368279, hp := Block31232.hp368279, r := 218568, t := 160931, hrt := by decide, hc1 := Block31232.hc1368279, hpExp := Block31232.hpExp368279, ht := by decide },
  { original := ⟨31386, by norm_num⟩, p := 368279, hp := Block31232.hp368279, r := 314017, t := 212956, hrt := by decide, hc1 := Block31232.hc1368279, hpExp := Block31232.hpExp368279, ht := by decide },
  { original := ⟨31387, by norm_num⟩, p := 368293, hp := Block31232.hp368293, r := 137545, t := 56703, hrt := by decide, hc1 := Block31232.hc1368293, hpExp := Block31232.hpExp368293, ht := by decide },
  { original := ⟨31388, by norm_num⟩, p := 368323, hp := Block31232.hp368323, r := 147596, t := 288543, hrt := by decide, hc1 := Block31232.hc1368323, hpExp := Block31232.hpExp368323, ht := by decide },
  { original := ⟨31389, by norm_num⟩, p := 368327, hp := Block31232.hp368327, r := 329446, t := 37416, hrt := by decide, hc1 := Block31232.hc1368327, hpExp := Block31232.hpExp368327, ht := by decide },
  { original := ⟨31390, by norm_num⟩, p := 368359, hp := Block31232.hp368359, r := 152805, t := 168, hrt := by decide, hc1 := Block31232.hc1368359, hpExp := Block31232.hpExp368359, ht := by decide },
  { original := ⟨31391, by norm_num⟩, p := 368369, hp := Block31232.hp368369, r := 204151, t := 198296, hrt := by decide, hc1 := Block31232.hc1368369, hpExp := Block31232.hpExp368369, ht := by decide },
  { original := ⟨31392, by norm_num⟩, p := 368411, hp := Block31232.hp368411, r := 22756, t := 342360, hrt := by decide, hc1 := Block31232.hc1368411, hpExp := Block31232.hpExp368411, ht := by decide },
  { original := ⟨31393, by norm_num⟩, p := 368447, hp := Block31232.hp368447, r := 251045, t := 301199, hrt := by decide, hc1 := Block31232.hc1368447, hpExp := Block31232.hpExp368447, ht := by decide },
  { original := ⟨31394, by norm_num⟩, p := 368453, hp := Block31232.hp368453, r := 173897, t := 56062, hrt := by decide, hc1 := Block31232.hc1368453, hpExp := Block31232.hpExp368453, ht := by decide },
  { original := ⟨31395, by norm_num⟩, p := 368453, hp := Block31232.hp368453, r := 186558, t := 167244, hrt := by decide, hc1 := Block31232.hc1368453, hpExp := Block31232.hpExp368453, ht := by decide },
  { original := ⟨31396, by norm_num⟩, p := 368453, hp := Block31232.hp368453, r := 280362, t := 145147, hrt := by decide, hc1 := Block31232.hc1368453, hpExp := Block31232.hpExp368453, ht := by decide },
  { original := ⟨31397, by norm_num⟩, p := 368471, hp := Block31232.hp368471, r := 213301, t := 64965, hrt := by decide, hc1 := Block31232.hc1368471, hpExp := Block31232.hpExp368471, ht := by decide },
  { original := ⟨31398, by norm_num⟩, p := 368491, hp := Block31232.hp368491, r := 172060, t := 108755, hrt := by decide, hc1 := Block31232.hc1368491, hpExp := Block31232.hpExp368491, ht := by decide },
  { original := ⟨31399, by norm_num⟩, p := 368507, hp := Block31232.hp368507, r := 4178, t := 258929, hrt := by decide, hc1 := Block31232.hc1368507, hpExp := Block31232.hpExp368507, ht := by decide },
  { original := ⟨31400, by norm_num⟩, p := 368507, hp := Block31232.hp368507, r := 51476, t := 48519, hrt := by decide, hc1 := Block31232.hc1368507, hpExp := Block31232.hpExp368507, ht := by decide },
  { original := ⟨31401, by norm_num⟩, p := 368507, hp := Block31232.hp368507, r := 291608, t := 61059, hrt := by decide, hc1 := Block31232.hc1368507, hpExp := Block31232.hpExp368507, ht := by decide },
  { original := ⟨31402, by norm_num⟩, p := 368539, hp := Block31232.hp368539, r := 259593, t := 265332, hrt := by decide, hc1 := Block31232.hc1368539, hpExp := Block31232.hpExp368539, ht := by decide },
  { original := ⟨31403, by norm_num⟩, p := 368551, hp := Block31232.hp368551, r := 102716, t := 308230, hrt := by decide, hc1 := Block31232.hc1368551, hpExp := Block31232.hpExp368551, ht := by decide },
  { original := ⟨31404, by norm_num⟩, p := 368593, hp := Block31232.hp368593, r := 179539, t := 210065, hrt := by decide, hc1 := Block31232.hc1368593, hpExp := Block31232.hpExp368593, ht := by decide },
  { original := ⟨31405, by norm_num⟩, p := 368597, hp := Block31232.hp368597, r := 101373, t := 165182, hrt := by decide, hc1 := Block31232.hc1368597, hpExp := Block31232.hpExp368597, ht := by decide },
  { original := ⟨31406, by norm_num⟩, p := 368647, hp := Block31232.hp368647, r := 170350, t := 186744, hrt := by decide, hc1 := Block31232.hc1368647, hpExp := Block31232.hpExp368647, ht := by decide },
  { original := ⟨31407, by norm_num⟩, p := 368653, hp := Block31232.hp368653, r := 267019, t := 93672, hrt := by decide, hc1 := Block31232.hc1368653, hpExp := Block31232.hpExp368653, ht := by decide },
  { original := ⟨31408, by norm_num⟩, p := 368689, hp := Block31232.hp368689, r := 354848, t := 141990, hrt := by decide, hc1 := Block31232.hc1368689, hpExp := Block31232.hpExp368689, ht := by decide },
  { original := ⟨31409, by norm_num⟩, p := 368737, hp := Block31232.hp368737, r := 7400, t := 124027, hrt := by decide, hc1 := Block31232.hc1368737, hpExp := Block31232.hpExp368737, ht := by decide },
  { original := ⟨31410, by norm_num⟩, p := 368737, hp := Block31232.hp368737, r := 199580, t := 9856, hrt := by decide, hc1 := Block31232.hc1368737, hpExp := Block31232.hpExp368737, ht := by decide },
  { original := ⟨31411, by norm_num⟩, p := 368737, hp := Block31232.hp368737, r := 221802, t := 234854, hrt := by decide, hc1 := Block31232.hc1368737, hpExp := Block31232.hpExp368737, ht := by decide },
  { original := ⟨31412, by norm_num⟩, p := 368743, hp := Block31232.hp368743, r := 183026, t := 153117, hrt := by decide, hc1 := Block31232.hc1368743, hpExp := Block31232.hpExp368743, ht := by decide },
  { original := ⟨31413, by norm_num⟩, p := 368773, hp := Block31232.hp368773, r := 250307, t := 48096, hrt := by decide, hc1 := Block31232.hc1368773, hpExp := Block31232.hpExp368773, ht := by decide },
  { original := ⟨31414, by norm_num⟩, p := 368833, hp := Block31232.hp368833, r := 39222, t := 102260, hrt := by decide, hc1 := Block31232.hc1368833, hpExp := Block31232.hpExp368833, ht := by decide },
  { original := ⟨31415, by norm_num⟩, p := 368833, hp := Block31232.hp368833, r := 263789, t := 294664, hrt := by decide, hc1 := Block31232.hc1368833, hpExp := Block31232.hpExp368833, ht := by decide },
  { original := ⟨31416, by norm_num⟩, p := 368833, hp := Block31232.hp368833, r := 338039, t := 340742, hrt := by decide, hc1 := Block31232.hc1368833, hpExp := Block31232.hpExp368833, ht := by decide },
  { original := ⟨31417, by norm_num⟩, p := 368911, hp := Block31232.hp368911, r := 6952, t := 44348, hrt := by decide, hc1 := Block31232.hc1368911, hpExp := Block31232.hpExp368911, ht := by decide },
  { original := ⟨31418, by norm_num⟩, p := 368939, hp := Block31232.hp368939, r := 358031, t := 164411, hrt := by decide, hc1 := Block31232.hc1368939, hpExp := Block31232.hpExp368939, ht := by decide },
  { original := ⟨31419, by norm_num⟩, p := 368957, hp := Block31232.hp368957, r := 14348, t := 67087, hrt := by decide, hc1 := Block31232.hc1368957, hpExp := Block31232.hpExp368957, ht := by decide },
  { original := ⟨31420, by norm_num⟩, p := 369007, hp := Block31232.hp369007, r := 224012, t := 235754, hrt := by decide, hc1 := Block31232.hc1369007, hpExp := Block31232.hpExp369007, ht := by decide },
  { original := ⟨31421, by norm_num⟩, p := 369007, hp := Block31232.hp369007, r := 236957, t := 7339, hrt := by decide, hc1 := Block31232.hc1369007, hpExp := Block31232.hpExp369007, ht := by decide },
  { original := ⟨31422, by norm_num⟩, p := 369007, hp := Block31232.hp369007, r := 280544, t := 125914, hrt := by decide, hc1 := Block31232.hc1369007, hpExp := Block31232.hpExp369007, ht := by decide },
  { original := ⟨31423, by norm_num⟩, p := 369013, hp := Block31232.hp369013, r := 198806, t := 211147, hrt := by decide, hc1 := Block31232.hc1369013, hpExp := Block31232.hpExp369013, ht := by decide },
  { original := ⟨31424, by norm_num⟩, p := 369029, hp := Block31232.hp369029, r := 168366, t := 238402, hrt := by decide, hc1 := Block31232.hc1369029, hpExp := Block31232.hpExp369029, ht := by decide },
  { original := ⟨31425, by norm_num⟩, p := 369067, hp := Block31232.hp369067, r := 299326, t := 169019, hrt := by decide, hc1 := Block31232.hc1369067, hpExp := Block31232.hpExp369067, ht := by decide },
  { original := ⟨31426, by norm_num⟩, p := 369071, hp := Block31232.hp369071, r := 36371, t := 266635, hrt := by decide, hc1 := Block31232.hc1369071, hpExp := Block31232.hpExp369071, ht := by decide },
  { original := ⟨31427, by norm_num⟩, p := 369071, hp := Block31232.hp369071, r := 50618, t := 79554, hrt := by decide, hc1 := Block31232.hc1369071, hpExp := Block31232.hpExp369071, ht := by decide },
  { original := ⟨31428, by norm_num⟩, p := 369071, hp := Block31232.hp369071, r := 68984, t := 22882, hrt := by decide, hc1 := Block31232.hc1369071, hpExp := Block31232.hpExp369071, ht := by decide },
  { original := ⟨31429, by norm_num⟩, p := 369077, hp := Block31232.hp369077, r := 189214, t := 266254, hrt := by decide, hc1 := Block31232.hc1369077, hpExp := Block31232.hpExp369077, ht := by decide },
  { original := ⟨31430, by norm_num⟩, p := 369077, hp := Block31232.hp369077, r := 214582, t := 57969, hrt := by decide, hc1 := Block31232.hc1369077, hpExp := Block31232.hpExp369077, ht := by decide },
  { original := ⟨31431, by norm_num⟩, p := 369077, hp := Block31232.hp369077, r := 311379, t := 44854, hrt := by decide, hc1 := Block31232.hc1369077, hpExp := Block31232.hpExp369077, ht := by decide },
  { original := ⟨31432, by norm_num⟩, p := 369119, hp := Block31232.hp369119, r := 158193, t := 193950, hrt := by decide, hc1 := Block31232.hc1369119, hpExp := Block31232.hpExp369119, ht := by decide },
  { original := ⟨31433, by norm_num⟩, p := 369169, hp := Block31232.hp369169, r := 51103, t := 170495, hrt := by decide, hc1 := Block31232.hc1369169, hpExp := Block31232.hpExp369169, ht := by decide },
  { original := ⟨31434, by norm_num⟩, p := 369181, hp := Block31232.hp369181, r := 123635, t := 30861, hrt := by decide, hc1 := Block31232.hc1369181, hpExp := Block31232.hpExp369181, ht := by decide },
  { original := ⟨31435, by norm_num⟩, p := 369191, hp := Block31232.hp369191, r := 99308, t := 155931, hrt := by decide, hc1 := Block31232.hc1369191, hpExp := Block31232.hpExp369191, ht := by decide },
  { original := ⟨31436, by norm_num⟩, p := 369211, hp := Block31232.hp369211, r := 12864, t := 363814, hrt := by decide, hc1 := Block31232.hc1369211, hpExp := Block31232.hpExp369211, ht := by decide },
  { original := ⟨31437, by norm_num⟩, p := 369253, hp := Block31232.hp369253, r := 39355, t := 255947, hrt := by decide, hc1 := Block31232.hc1369253, hpExp := Block31232.hpExp369253, ht := by decide },
  { original := ⟨31438, by norm_num⟩, p := 369263, hp := Block31232.hp369263, r := 284559, t := 276308, hrt := by decide, hc1 := Block31232.hc1369263, hpExp := Block31232.hpExp369263, ht := by decide },
  { original := ⟨31439, by norm_num⟩, p := 369269, hp := Block31232.hp369269, r := 192991, t := 342626, hrt := by decide, hc1 := Block31232.hc1369269, hpExp := Block31232.hpExp369269, ht := by decide },
  { original := ⟨31440, by norm_num⟩, p := 369293, hp := Block31232.hp369293, r := 98328, t := 74584, hrt := by decide, hc1 := Block31232.hc1369293, hpExp := Block31232.hpExp369293, ht := by decide },
  { original := ⟨31441, by norm_num⟩, p := 369293, hp := Block31232.hp369293, r := 146332, t := 96653, hrt := by decide, hc1 := Block31232.hc1369293, hpExp := Block31232.hpExp369293, ht := by decide },
  { original := ⟨31442, by norm_num⟩, p := 369293, hp := Block31232.hp369293, r := 194914, t := 198056, hrt := by decide, hc1 := Block31232.hc1369293, hpExp := Block31232.hpExp369293, ht := by decide },
  { original := ⟨31443, by norm_num⟩, p := 369301, hp := Block31232.hp369301, r := 153328, t := 149990, hrt := by decide, hc1 := Block31232.hc1369301, hpExp := Block31232.hpExp369301, ht := by decide },
  { original := ⟨31444, by norm_num⟩, p := 369319, hp := Block31232.hp369319, r := 86179, t := 116267, hrt := by decide, hc1 := Block31232.hc1369319, hpExp := Block31232.hpExp369319, ht := by decide },
  { original := ⟨31445, by norm_num⟩, p := 369331, hp := Block31232.hp369331, r := 121508, t := 169982, hrt := by decide, hc1 := Block31232.hc1369331, hpExp := Block31232.hpExp369331, ht := by decide },
  { original := ⟨31446, by norm_num⟩, p := 369353, hp := Block31232.hp369353, r := 176245, t := 172814, hrt := by decide, hc1 := Block31232.hc1369353, hpExp := Block31232.hpExp369353, ht := by decide },
  { original := ⟨31447, by norm_num⟩, p := 369361, hp := Block31232.hp369361, r := 175382, t := 31157, hrt := by decide, hc1 := Block31232.hc1369361, hpExp := Block31232.hpExp369361, ht := by decide },
  { original := ⟨31448, by norm_num⟩, p := 369407, hp := Block31232.hp369407, r := 129640, t := 169115, hrt := by decide, hc1 := Block31232.hc1369407, hpExp := Block31232.hpExp369407, ht := by decide },
  { original := ⟨31449, by norm_num⟩, p := 369409, hp := Block31232.hp369409, r := 325677, t := 176334, hrt := by decide, hc1 := Block31232.hc1369409, hpExp := Block31232.hpExp369409, ht := by decide },
  { original := ⟨31450, by norm_num⟩, p := 369487, hp := Block31232.hp369487, r := 46257, t := 199250, hrt := by decide, hc1 := Block31232.hc1369487, hpExp := Block31232.hpExp369487, ht := by decide },
  { original := ⟨31451, by norm_num⟩, p := 369487, hp := Block31232.hp369487, r := 284834, t := 61896, hrt := by decide, hc1 := Block31232.hc1369487, hpExp := Block31232.hpExp369487, ht := by decide },
  { original := ⟨31452, by norm_num⟩, p := 369487, hp := Block31232.hp369487, r := 335314, t := 108341, hrt := by decide, hc1 := Block31232.hc1369487, hpExp := Block31232.hpExp369487, ht := by decide },
  { original := ⟨31453, by norm_num⟩, p := 369491, hp := Block31232.hp369491, r := 94361, t := 324034, hrt := by decide, hc1 := Block31232.hc1369491, hpExp := Block31232.hpExp369491, ht := by decide },
  { original := ⟨31454, by norm_num⟩, p := 369553, hp := Block31232.hp369553, r := 205897, t := 108907, hrt := by decide, hc1 := Block31232.hc1369553, hpExp := Block31232.hpExp369553, ht := by decide },
  { original := ⟨31455, by norm_num⟩, p := 369581, hp := Block31232.hp369581, r := 103393, t := 150776, hrt := by decide, hc1 := Block31232.hc1369581, hpExp := Block31232.hpExp369581, ht := by decide },
  { original := ⟨31456, by norm_num⟩, p := 369581, hp := Block31232.hp369581, r := 241047, t := 362850, hrt := by decide, hc1 := Block31232.hc1369581, hpExp := Block31232.hpExp369581, ht := by decide },
  { original := ⟨31457, by norm_num⟩, p := 369581, hp := Block31232.hp369581, r := 298361, t := 225536, hrt := by decide, hc1 := Block31232.hc1369581, hpExp := Block31232.hpExp369581, ht := by decide },
  { original := ⟨31458, by norm_num⟩, p := 369637, hp := Block31232.hp369637, r := 26398, t := 15209, hrt := by decide, hc1 := Block31232.hc1369637, hpExp := Block31232.hpExp369637, ht := by decide },
  { original := ⟨31459, by norm_num⟩, p := 369673, hp := Block31232.hp369673, r := 311791, t := 48535, hrt := by decide, hc1 := Block31232.hc1369673, hpExp := Block31232.hpExp369673, ht := by decide },
  { original := ⟨31460, by norm_num⟩, p := 369703, hp := Block31232.hp369703, r := 3095, t := 270583, hrt := by decide, hc1 := Block31232.hc1369703, hpExp := Block31232.hpExp369703, ht := by decide },
  { original := ⟨31461, by norm_num⟩, p := 369709, hp := Block31232.hp369709, r := 142750, t := 97162, hrt := by decide, hc1 := Block31232.hc1369709, hpExp := Block31232.hpExp369709, ht := by decide },
  { original := ⟨31462, by norm_num⟩, p := 369709, hp := Block31232.hp369709, r := 162314, t := 291165, hrt := by decide, hc1 := Block31232.hc1369709, hpExp := Block31232.hpExp369709, ht := by decide },
  { original := ⟨31463, by norm_num⟩, p := 369709, hp := Block31232.hp369709, r := 287394, t := 351091, hrt := by decide, hc1 := Block31232.hc1369709, hpExp := Block31232.hpExp369709, ht := by decide },
  { original := ⟨31464, by norm_num⟩, p := 369731, hp := Block31232.hp369731, r := 79553, t := 351791, hrt := by decide, hc1 := Block31232.hc1369731, hpExp := Block31232.hpExp369731, ht := by decide },
  { original := ⟨31465, by norm_num⟩, p := 369731, hp := Block31232.hp369731, r := 306392, t := 100098, hrt := by decide, hc1 := Block31232.hc1369731, hpExp := Block31232.hpExp369731, ht := by decide },
  { original := ⟨31466, by norm_num⟩, p := 369731, hp := Block31232.hp369731, r := 333015, t := 287573, hrt := by decide, hc1 := Block31232.hc1369731, hpExp := Block31232.hpExp369731, ht := by decide },
  { original := ⟨31467, by norm_num⟩, p := 369739, hp := Block31232.hp369739, r := 88122, t := 299205, hrt := by decide, hc1 := Block31232.hc1369739, hpExp := Block31232.hpExp369739, ht := by decide },
  { original := ⟨31468, by norm_num⟩, p := 369791, hp := Block31232.hp369791, r := 332911, t := 295247, hrt := by decide, hc1 := Block31232.hc1369791, hpExp := Block31232.hpExp369791, ht := by decide },
  { original := ⟨31469, by norm_num⟩, p := 369793, hp := Block31232.hp369793, r := 271389, t := 29472, hrt := by decide, hc1 := Block31232.hc1369793, hpExp := Block31232.hpExp369793, ht := by decide },
  { original := ⟨31470, by norm_num⟩, p := 369821, hp := Block31232.hp369821, r := 236284, t := 363238, hrt := by decide, hc1 := Block31232.hc1369821, hpExp := Block31232.hpExp369821, ht := by decide },
  { original := ⟨31471, by norm_num⟩, p := 369851, hp := Block31232.hp369851, r := 111678, t := 259563, hrt := by decide, hc1 := Block31232.hc1369851, hpExp := Block31232.hpExp369851, ht := by decide },
  { original := ⟨31472, by norm_num⟩, p := 369851, hp := Block31232.hp369851, r := 224341, t := 220058, hrt := by decide, hc1 := Block31232.hc1369851, hpExp := Block31232.hpExp369851, ht := by decide },
  { original := ⟨31473, by norm_num⟩, p := 369851, hp := Block31232.hp369851, r := 264058, t := 260081, hrt := by decide, hc1 := Block31232.hc1369851, hpExp := Block31232.hpExp369851, ht := by decide },
  { original := ⟨31474, by norm_num⟩, p := 369877, hp := Block31232.hp369877, r := 39861, t := 107142, hrt := by decide, hc1 := Block31232.hc1369877, hpExp := Block31232.hpExp369877, ht := by decide },
  { original := ⟨31475, by norm_num⟩, p := 369877, hp := Block31232.hp369877, r := 225988, t := 91153, hrt := by decide, hc1 := Block31232.hc1369877, hpExp := Block31232.hpExp369877, ht := by decide },
  { original := ⟨31476, by norm_num⟩, p := 369877, hp := Block31232.hp369877, r := 330274, t := 171582, hrt := by decide, hc1 := Block31232.hc1369877, hpExp := Block31232.hpExp369877, ht := by decide },
  { original := ⟨31477, by norm_num⟩, p := 369913, hp := Block31232.hp369913, r := 53933, t := 242335, hrt := by decide, hc1 := Block31232.hc1369913, hpExp := Block31232.hpExp369913, ht := by decide },
  { original := ⟨31478, by norm_num⟩, p := 369947, hp := Block31232.hp369947, r := 144490, t := 195548, hrt := by decide, hc1 := Block31232.hc1369947, hpExp := Block31232.hpExp369947, ht := by decide },
  { original := ⟨31479, by norm_num⟩, p := 369947, hp := Block31232.hp369947, r := 146489, t := 341823, hrt := by decide, hc1 := Block31232.hc1369947, hpExp := Block31232.hpExp369947, ht := by decide },
  { original := ⟨31480, by norm_num⟩, p := 369947, hp := Block31232.hp369947, r := 311444, t := 202523, hrt := by decide, hc1 := Block31232.hc1369947, hpExp := Block31232.hpExp369947, ht := by decide },
  { original := ⟨31481, by norm_num⟩, p := 369959, hp := Block31232.hp369959, r := 315560, t := 230274, hrt := by decide, hc1 := Block31232.hc1369959, hpExp := Block31232.hpExp369959, ht := by decide },
  { original := ⟨31482, by norm_num⟩, p := 369961, hp := Block31232.hp369961, r := 261836, t := 356668, hrt := by decide, hc1 := Block31232.hc1369961, hpExp := Block31232.hpExp369961, ht := by decide },
  { original := ⟨31483, by norm_num⟩, p := 369979, hp := Block31232.hp369979, r := 4469, t := 4076, hrt := by decide, hc1 := Block31232.hc1369979, hpExp := Block31232.hpExp369979, ht := by decide },
  { original := ⟨31484, by norm_num⟩, p := 369983, hp := Block31232.hp369983, r := 134694, t := 255751, hrt := by decide, hc1 := Block31232.hc1369983, hpExp := Block31232.hpExp369983, ht := by decide },
  { original := ⟨31485, by norm_num⟩, p := 369991, hp := Block31232.hp369991, r := 254851, t := 196866, hrt := by decide, hc1 := Block31232.hc1369991, hpExp := Block31232.hpExp369991, ht := by decide },
  { original := ⟨31486, by norm_num⟩, p := 369991, hp := Block31232.hp369991, r := 317832, t := 242839, hrt := by decide, hc1 := Block31232.hc1369991, hpExp := Block31232.hpExp369991, ht := by decide },
  { original := ⟨31487, by norm_num⟩, p := 369991, hp := Block31232.hp369991, r := 340602, t := 300277, hrt := by decide, hc1 := Block31232.hc1369991, hpExp := Block31232.hpExp369991, ht := by decide },
  { original := ⟨31488, by norm_num⟩, p := 370003, hp := Block31232.hp370003, r := 305903, t := 368445, hrt := by decide, hc1 := Block31232.hc1370003, hpExp := Block31232.hpExp370003, ht := by decide },
  { original := ⟨31489, by norm_num⟩, p := 370009, hp := Block31232.hp370009, r := 299062, t := 290501, hrt := by decide, hc1 := Block31232.hc1370009, hpExp := Block31232.hpExp370009, ht := by decide },
  { original := ⟨31490, by norm_num⟩, p := 370021, hp := Block31232.hp370021, r := 292546, t := 222903, hrt := by decide, hc1 := Block31232.hc1370021, hpExp := Block31232.hpExp370021, ht := by decide },
  { original := ⟨31491, by norm_num⟩, p := 370033, hp := Block31232.hp370033, r := 130922, t := 183070, hrt := by decide, hc1 := Block31232.hc1370033, hpExp := Block31232.hpExp370033, ht := by decide },
  { original := ⟨31492, by norm_num⟩, p := 370057, hp := Block31232.hp370057, r := 369186, t := 56405, hrt := by decide, hc1 := Block31232.hc1370057, hpExp := Block31232.hpExp370057, ht := by decide },
  { original := ⟨31493, by norm_num⟩, p := 370061, hp := Block31232.hp370061, r := 145225, t := 84281, hrt := by decide, hc1 := Block31232.hc1370061, hpExp := Block31232.hpExp370061, ht := by decide },
  { original := ⟨31494, by norm_num⟩, p := 370067, hp := Block31232.hp370067, r := 156893, t := 187523, hrt := by decide, hc1 := Block31232.hc1370067, hpExp := Block31232.hpExp370067, ht := by decide },
  { original := ⟨31495, by norm_num⟩, p := 370091, hp := Block31232.hp370091, r := 278927, t := 255899, hrt := by decide, hc1 := Block31232.hc1370091, hpExp := Block31232.hpExp370091, ht := by decide },
  { original := ⟨31496, by norm_num⟩, p := 370121, hp := Block31232.hp370121, r := 239484, t := 270383, hrt := by decide, hc1 := Block31232.hc1370121, hpExp := Block31232.hpExp370121, ht := by decide },
  { original := ⟨31497, by norm_num⟩, p := 370133, hp := Block31232.hp370133, r := 88283, t := 240503, hrt := by decide, hc1 := Block31232.hc1370133, hpExp := Block31232.hpExp370133, ht := by decide },
  { original := ⟨31498, by norm_num⟩, p := 370147, hp := Block31232.hp370147, r := 180934, t := 76002, hrt := by decide, hc1 := Block31232.hc1370147, hpExp := Block31232.hpExp370147, ht := by decide },
  { original := ⟨31499, by norm_num⟩, p := 370159, hp := Block31232.hp370159, r := 329604, t := 3829, hrt := by decide, hc1 := Block31232.hc1370159, hpExp := Block31232.hpExp370159, ht := by decide },
  { original := ⟨31500, by norm_num⟩, p := 370169, hp := Block31232.hp370169, r := 171765, t := 56356, hrt := by decide, hc1 := Block31232.hc1370169, hpExp := Block31232.hpExp370169, ht := by decide },
  { original := ⟨31501, by norm_num⟩, p := 370169, hp := Block31232.hp370169, r := 181521, t := 255668, hrt := by decide, hc1 := Block31232.hc1370169, hpExp := Block31232.hpExp370169, ht := by decide },
  { original := ⟨31502, by norm_num⟩, p := 370169, hp := Block31232.hp370169, r := 183568, t := 58145, hrt := by decide, hc1 := Block31232.hc1370169, hpExp := Block31232.hpExp370169, ht := by decide },
  { original := ⟨31503, by norm_num⟩, p := 370213, hp := Block31232.hp370213, r := 316391, t := 213511, hrt := by decide, hc1 := Block31232.hc1370213, hpExp := Block31232.hpExp370213, ht := by decide },
  { original := ⟨31504, by norm_num⟩, p := 370217, hp := Block31232.hp370217, r := 161736, t := 208565, hrt := by decide, hc1 := Block31232.hc1370217, hpExp := Block31232.hpExp370217, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime31232 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert31232 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert31232_original : CertSeq 31232 cert31232 := by intro i; fin_cases i <;> rfl

theorem cert31232_rawRoot (i : Fin 256) : rawEval (cert31232 i).p (cert31232 i).r = 0 := by
  exact cert_rawRoot (cert31232 i)

@[simp] theorem prime31232_absNorm (i : Fin 256) :
    (prime31232 i).asIdeal.absNorm = (cert31232 i).p := by
  simp [prime31232]

@[simp] theorem prime31232_inertiaDeg (i : Fin 256) :
    (prime31232 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime31232]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert31232_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert31232_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime31232_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime31232_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
