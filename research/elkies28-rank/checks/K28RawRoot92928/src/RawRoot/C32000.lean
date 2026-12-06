import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block32000
theorem hp376793 : Nat.Prime 376793 := by norm_num
theorem hc1376793 : (K28Cubic.c1 : ZMod 376793) ≠ 0 := by decide
theorem hpExp376793 : ¬ 376793 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 376793 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp376801 : Nat.Prime 376801 := by norm_num
theorem hc1376801 : (K28Cubic.c1 : ZMod 376801) ≠ 0 := by decide
theorem hpExp376801 : ¬ 376801 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 376801 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp376807 : Nat.Prime 376807 := by norm_num
theorem hc1376807 : (K28Cubic.c1 : ZMod 376807) ≠ 0 := by decide
theorem hpExp376807 : ¬ 376807 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 376807 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp376811 : Nat.Prime 376811 := by norm_num
theorem hc1376811 : (K28Cubic.c1 : ZMod 376811) ≠ 0 := by decide
theorem hpExp376811 : ¬ 376811 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 376811 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp376823 : Nat.Prime 376823 := by norm_num
theorem hc1376823 : (K28Cubic.c1 : ZMod 376823) ≠ 0 := by decide
theorem hpExp376823 : ¬ 376823 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 376823 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp376837 : Nat.Prime 376837 := by norm_num
theorem hc1376837 : (K28Cubic.c1 : ZMod 376837) ≠ 0 := by decide
theorem hpExp376837 : ¬ 376837 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 376837 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp376853 : Nat.Prime 376853 := by norm_num
theorem hc1376853 : (K28Cubic.c1 : ZMod 376853) ≠ 0 := by decide
theorem hpExp376853 : ¬ 376853 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 376853 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp376889 : Nat.Prime 376889 := by norm_num
theorem hc1376889 : (K28Cubic.c1 : ZMod 376889) ≠ 0 := by decide
theorem hpExp376889 : ¬ 376889 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 376889 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp376897 : Nat.Prime 376897 := by norm_num
theorem hc1376897 : (K28Cubic.c1 : ZMod 376897) ≠ 0 := by decide
theorem hpExp376897 : ¬ 376897 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 376897 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp376921 : Nat.Prime 376921 := by norm_num
theorem hc1376921 : (K28Cubic.c1 : ZMod 376921) ≠ 0 := by decide
theorem hpExp376921 : ¬ 376921 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 376921 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp376933 : Nat.Prime 376933 := by norm_num
theorem hc1376933 : (K28Cubic.c1 : ZMod 376933) ≠ 0 := by decide
theorem hpExp376933 : ¬ 376933 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 376933 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp376963 : Nat.Prime 376963 := by norm_num
theorem hc1376963 : (K28Cubic.c1 : ZMod 376963) ≠ 0 := by decide
theorem hpExp376963 : ¬ 376963 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 376963 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp377021 : Nat.Prime 377021 := by norm_num
theorem hc1377021 : (K28Cubic.c1 : ZMod 377021) ≠ 0 := by decide
theorem hpExp377021 : ¬ 377021 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 377021 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp377051 : Nat.Prime 377051 := by norm_num
theorem hc1377051 : (K28Cubic.c1 : ZMod 377051) ≠ 0 := by decide
theorem hpExp377051 : ¬ 377051 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 377051 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp377071 : Nat.Prime 377071 := by norm_num
theorem hc1377071 : (K28Cubic.c1 : ZMod 377071) ≠ 0 := by decide
theorem hpExp377071 : ¬ 377071 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 377071 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp377137 : Nat.Prime 377137 := by norm_num
theorem hc1377137 : (K28Cubic.c1 : ZMod 377137) ≠ 0 := by decide
theorem hpExp377137 : ¬ 377137 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 377137 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp377197 : Nat.Prime 377197 := by norm_num
theorem hc1377197 : (K28Cubic.c1 : ZMod 377197) ≠ 0 := by decide
theorem hpExp377197 : ¬ 377197 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 377197 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp377219 : Nat.Prime 377219 := by norm_num
theorem hc1377219 : (K28Cubic.c1 : ZMod 377219) ≠ 0 := by decide
theorem hpExp377219 : ¬ 377219 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 377219 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp377231 : Nat.Prime 377231 := by norm_num
theorem hc1377231 : (K28Cubic.c1 : ZMod 377231) ≠ 0 := by decide
theorem hpExp377231 : ¬ 377231 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 377231 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp377257 : Nat.Prime 377257 := by norm_num
theorem hc1377257 : (K28Cubic.c1 : ZMod 377257) ≠ 0 := by decide
theorem hpExp377257 : ¬ 377257 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 377257 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp377263 : Nat.Prime 377263 := by norm_num
theorem hc1377263 : (K28Cubic.c1 : ZMod 377263) ≠ 0 := by decide
theorem hpExp377263 : ¬ 377263 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 377263 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp377287 : Nat.Prime 377287 := by norm_num
theorem hc1377287 : (K28Cubic.c1 : ZMod 377287) ≠ 0 := by decide
theorem hpExp377287 : ¬ 377287 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 377287 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp377297 : Nat.Prime 377297 := by norm_num
theorem hc1377297 : (K28Cubic.c1 : ZMod 377297) ≠ 0 := by decide
theorem hpExp377297 : ¬ 377297 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 377297 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp377327 : Nat.Prime 377327 := by norm_num
theorem hc1377327 : (K28Cubic.c1 : ZMod 377327) ≠ 0 := by decide
theorem hpExp377327 : ¬ 377327 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 377327 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp377339 : Nat.Prime 377339 := by norm_num
theorem hc1377339 : (K28Cubic.c1 : ZMod 377339) ≠ 0 := by decide
theorem hpExp377339 : ¬ 377339 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 377339 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp377347 : Nat.Prime 377347 := by norm_num
theorem hc1377347 : (K28Cubic.c1 : ZMod 377347) ≠ 0 := by decide
theorem hpExp377347 : ¬ 377347 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 377347 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp377353 : Nat.Prime 377353 := by norm_num
theorem hc1377353 : (K28Cubic.c1 : ZMod 377353) ≠ 0 := by decide
theorem hpExp377353 : ¬ 377353 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 377353 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp377369 : Nat.Prime 377369 := by norm_num
theorem hc1377369 : (K28Cubic.c1 : ZMod 377369) ≠ 0 := by decide
theorem hpExp377369 : ¬ 377369 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 377369 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp377387 : Nat.Prime 377387 := by norm_num
theorem hc1377387 : (K28Cubic.c1 : ZMod 377387) ≠ 0 := by decide
theorem hpExp377387 : ¬ 377387 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 377387 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp377459 : Nat.Prime 377459 := by norm_num
theorem hc1377459 : (K28Cubic.c1 : ZMod 377459) ≠ 0 := by decide
theorem hpExp377459 : ¬ 377459 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 377459 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp377477 : Nat.Prime 377477 := by norm_num
theorem hc1377477 : (K28Cubic.c1 : ZMod 377477) ≠ 0 := by decide
theorem hpExp377477 : ¬ 377477 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 377477 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp377521 : Nat.Prime 377521 := by norm_num
theorem hc1377521 : (K28Cubic.c1 : ZMod 377521) ≠ 0 := by decide
theorem hpExp377521 : ¬ 377521 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 377521 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp377557 : Nat.Prime 377557 := by norm_num
theorem hc1377557 : (K28Cubic.c1 : ZMod 377557) ≠ 0 := by decide
theorem hpExp377557 : ¬ 377557 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 377557 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp377563 : Nat.Prime 377563 := by norm_num
theorem hc1377563 : (K28Cubic.c1 : ZMod 377563) ≠ 0 := by decide
theorem hpExp377563 : ¬ 377563 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 377563 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp377599 : Nat.Prime 377599 := by norm_num
theorem hc1377599 : (K28Cubic.c1 : ZMod 377599) ≠ 0 := by decide
theorem hpExp377599 : ¬ 377599 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 377599 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp377623 : Nat.Prime 377623 := by norm_num
theorem hc1377623 : (K28Cubic.c1 : ZMod 377623) ≠ 0 := by decide
theorem hpExp377623 : ¬ 377623 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 377623 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp377633 : Nat.Prime 377633 := by norm_num
theorem hc1377633 : (K28Cubic.c1 : ZMod 377633) ≠ 0 := by decide
theorem hpExp377633 : ¬ 377633 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 377633 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp377653 : Nat.Prime 377653 := by norm_num
theorem hc1377653 : (K28Cubic.c1 : ZMod 377653) ≠ 0 := by decide
theorem hpExp377653 : ¬ 377653 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 377653 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp377681 : Nat.Prime 377681 := by norm_num
theorem hc1377681 : (K28Cubic.c1 : ZMod 377681) ≠ 0 := by decide
theorem hpExp377681 : ¬ 377681 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 377681 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp377711 : Nat.Prime 377711 := by norm_num
theorem hc1377711 : (K28Cubic.c1 : ZMod 377711) ≠ 0 := by decide
theorem hpExp377711 : ¬ 377711 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 377711 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp377717 : Nat.Prime 377717 := by norm_num
theorem hc1377717 : (K28Cubic.c1 : ZMod 377717) ≠ 0 := by decide
theorem hpExp377717 : ¬ 377717 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 377717 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp377749 : Nat.Prime 377749 := by norm_num
theorem hc1377749 : (K28Cubic.c1 : ZMod 377749) ≠ 0 := by decide
theorem hpExp377749 : ¬ 377749 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 377749 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp377779 : Nat.Prime 377779 := by norm_num
theorem hc1377779 : (K28Cubic.c1 : ZMod 377779) ≠ 0 := by decide
theorem hpExp377779 : ¬ 377779 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 377779 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp377789 : Nat.Prime 377789 := by norm_num
theorem hc1377789 : (K28Cubic.c1 : ZMod 377789) ≠ 0 := by decide
theorem hpExp377789 : ¬ 377789 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 377789 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp377801 : Nat.Prime 377801 := by norm_num
theorem hc1377801 : (K28Cubic.c1 : ZMod 377801) ≠ 0 := by decide
theorem hpExp377801 : ¬ 377801 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 377801 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp377831 : Nat.Prime 377831 := by norm_num
theorem hc1377831 : (K28Cubic.c1 : ZMod 377831) ≠ 0 := by decide
theorem hpExp377831 : ¬ 377831 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 377831 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp377873 : Nat.Prime 377873 := by norm_num
theorem hc1377873 : (K28Cubic.c1 : ZMod 377873) ≠ 0 := by decide
theorem hpExp377873 : ¬ 377873 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 377873 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp377887 : Nat.Prime 377887 := by norm_num
theorem hc1377887 : (K28Cubic.c1 : ZMod 377887) ≠ 0 := by decide
theorem hpExp377887 : ¬ 377887 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 377887 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp377911 : Nat.Prime 377911 := by norm_num
theorem hc1377911 : (K28Cubic.c1 : ZMod 377911) ≠ 0 := by decide
theorem hpExp377911 : ¬ 377911 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 377911 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp377963 : Nat.Prime 377963 := by norm_num
theorem hc1377963 : (K28Cubic.c1 : ZMod 377963) ≠ 0 := by decide
theorem hpExp377963 : ¬ 377963 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 377963 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp377981 : Nat.Prime 377981 := by norm_num
theorem hc1377981 : (K28Cubic.c1 : ZMod 377981) ≠ 0 := by decide
theorem hpExp377981 : ¬ 377981 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 377981 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp377999 : Nat.Prime 377999 := by norm_num
theorem hc1377999 : (K28Cubic.c1 : ZMod 377999) ≠ 0 := by decide
theorem hpExp377999 : ¬ 377999 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 377999 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp378011 : Nat.Prime 378011 := by norm_num
theorem hc1378011 : (K28Cubic.c1 : ZMod 378011) ≠ 0 := by decide
theorem hpExp378011 : ¬ 378011 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 378011 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp378019 : Nat.Prime 378019 := by norm_num
theorem hc1378019 : (K28Cubic.c1 : ZMod 378019) ≠ 0 := by decide
theorem hpExp378019 : ¬ 378019 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 378019 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp378071 : Nat.Prime 378071 := by norm_num
theorem hc1378071 : (K28Cubic.c1 : ZMod 378071) ≠ 0 := by decide
theorem hpExp378071 : ¬ 378071 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 378071 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp378083 : Nat.Prime 378083 := by norm_num
theorem hc1378083 : (K28Cubic.c1 : ZMod 378083) ≠ 0 := by decide
theorem hpExp378083 : ¬ 378083 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 378083 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp378101 : Nat.Prime 378101 := by norm_num
theorem hc1378101 : (K28Cubic.c1 : ZMod 378101) ≠ 0 := by decide
theorem hpExp378101 : ¬ 378101 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 378101 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp378127 : Nat.Prime 378127 := by norm_num
theorem hc1378127 : (K28Cubic.c1 : ZMod 378127) ≠ 0 := by decide
theorem hpExp378127 : ¬ 378127 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 378127 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp378137 : Nat.Prime 378137 := by norm_num
theorem hc1378137 : (K28Cubic.c1 : ZMod 378137) ≠ 0 := by decide
theorem hpExp378137 : ¬ 378137 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 378137 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp378149 : Nat.Prime 378149 := by norm_num
theorem hc1378149 : (K28Cubic.c1 : ZMod 378149) ≠ 0 := by decide
theorem hpExp378149 : ¬ 378149 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 378149 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp378167 : Nat.Prime 378167 := by norm_num
theorem hc1378167 : (K28Cubic.c1 : ZMod 378167) ≠ 0 := by decide
theorem hpExp378167 : ¬ 378167 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 378167 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp378193 : Nat.Prime 378193 := by norm_num
theorem hc1378193 : (K28Cubic.c1 : ZMod 378193) ≠ 0 := by decide
theorem hpExp378193 : ¬ 378193 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 378193 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp378229 : Nat.Prime 378229 := by norm_num
theorem hc1378229 : (K28Cubic.c1 : ZMod 378229) ≠ 0 := by decide
theorem hpExp378229 : ¬ 378229 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 378229 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp378241 : Nat.Prime 378241 := by norm_num
theorem hc1378241 : (K28Cubic.c1 : ZMod 378241) ≠ 0 := by decide
theorem hpExp378241 : ¬ 378241 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 378241 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp378253 : Nat.Prime 378253 := by norm_num
theorem hc1378253 : (K28Cubic.c1 : ZMod 378253) ≠ 0 := by decide
theorem hpExp378253 : ¬ 378253 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 378253 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp378269 : Nat.Prime 378269 := by norm_num
theorem hc1378269 : (K28Cubic.c1 : ZMod 378269) ≠ 0 := by decide
theorem hpExp378269 : ¬ 378269 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 378269 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp378283 : Nat.Prime 378283 := by norm_num
theorem hc1378283 : (K28Cubic.c1 : ZMod 378283) ≠ 0 := by decide
theorem hpExp378283 : ¬ 378283 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 378283 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp378289 : Nat.Prime 378289 := by norm_num
theorem hc1378289 : (K28Cubic.c1 : ZMod 378289) ≠ 0 := by decide
theorem hpExp378289 : ¬ 378289 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 378289 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp378353 : Nat.Prime 378353 := by norm_num
theorem hc1378353 : (K28Cubic.c1 : ZMod 378353) ≠ 0 := by decide
theorem hpExp378353 : ¬ 378353 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 378353 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp378379 : Nat.Prime 378379 := by norm_num
theorem hc1378379 : (K28Cubic.c1 : ZMod 378379) ≠ 0 := by decide
theorem hpExp378379 : ¬ 378379 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 378379 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp378407 : Nat.Prime 378407 := by norm_num
theorem hc1378407 : (K28Cubic.c1 : ZMod 378407) ≠ 0 := by decide
theorem hpExp378407 : ¬ 378407 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 378407 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp378467 : Nat.Prime 378467 := by norm_num
theorem hc1378467 : (K28Cubic.c1 : ZMod 378467) ≠ 0 := by decide
theorem hpExp378467 : ¬ 378467 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 378467 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp378493 : Nat.Prime 378493 := by norm_num
theorem hc1378493 : (K28Cubic.c1 : ZMod 378493) ≠ 0 := by decide
theorem hpExp378493 : ¬ 378493 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 378493 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp378503 : Nat.Prime 378503 := by norm_num
theorem hc1378503 : (K28Cubic.c1 : ZMod 378503) ≠ 0 := by decide
theorem hpExp378503 : ¬ 378503 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 378503 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp378509 : Nat.Prime 378509 := by norm_num
theorem hc1378509 : (K28Cubic.c1 : ZMod 378509) ≠ 0 := by decide
theorem hpExp378509 : ¬ 378509 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 378509 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp378533 : Nat.Prime 378533 := by norm_num
theorem hc1378533 : (K28Cubic.c1 : ZMod 378533) ≠ 0 := by decide
theorem hpExp378533 : ¬ 378533 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 378533 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp378569 : Nat.Prime 378569 := by norm_num
theorem hc1378569 : (K28Cubic.c1 : ZMod 378569) ≠ 0 := by decide
theorem hpExp378569 : ¬ 378569 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 378569 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp378571 : Nat.Prime 378571 := by norm_num
theorem hc1378571 : (K28Cubic.c1 : ZMod 378571) ≠ 0 := by decide
theorem hpExp378571 : ¬ 378571 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 378571 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp378583 : Nat.Prime 378583 := by norm_num
theorem hc1378583 : (K28Cubic.c1 : ZMod 378583) ≠ 0 := by decide
theorem hpExp378583 : ¬ 378583 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 378583 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp378593 : Nat.Prime 378593 := by norm_num
theorem hc1378593 : (K28Cubic.c1 : ZMod 378593) ≠ 0 := by decide
theorem hpExp378593 : ¬ 378593 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 378593 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp378629 : Nat.Prime 378629 := by norm_num
theorem hc1378629 : (K28Cubic.c1 : ZMod 378629) ≠ 0 := by decide
theorem hpExp378629 : ¬ 378629 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 378629 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp378667 : Nat.Prime 378667 := by norm_num
theorem hc1378667 : (K28Cubic.c1 : ZMod 378667) ≠ 0 := by decide
theorem hpExp378667 : ¬ 378667 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 378667 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp378683 : Nat.Prime 378683 := by norm_num
theorem hc1378683 : (K28Cubic.c1 : ZMod 378683) ≠ 0 := by decide
theorem hpExp378683 : ¬ 378683 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 378683 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp378713 : Nat.Prime 378713 := by norm_num
theorem hc1378713 : (K28Cubic.c1 : ZMod 378713) ≠ 0 := by decide
theorem hpExp378713 : ¬ 378713 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 378713 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp378757 : Nat.Prime 378757 := by norm_num
theorem hc1378757 : (K28Cubic.c1 : ZMod 378757) ≠ 0 := by decide
theorem hpExp378757 : ¬ 378757 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 378757 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp378761 : Nat.Prime 378761 := by norm_num
theorem hc1378761 : (K28Cubic.c1 : ZMod 378761) ≠ 0 := by decide
theorem hpExp378761 : ¬ 378761 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 378761 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp378793 : Nat.Prime 378793 := by norm_num
theorem hc1378793 : (K28Cubic.c1 : ZMod 378793) ≠ 0 := by decide
theorem hpExp378793 : ¬ 378793 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 378793 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp378809 : Nat.Prime 378809 := by norm_num
theorem hc1378809 : (K28Cubic.c1 : ZMod 378809) ≠ 0 := by decide
theorem hpExp378809 : ¬ 378809 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 378809 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp378817 : Nat.Prime 378817 := by norm_num
theorem hc1378817 : (K28Cubic.c1 : ZMod 378817) ≠ 0 := by decide
theorem hpExp378817 : ¬ 378817 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 378817 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp378821 : Nat.Prime 378821 := by norm_num
theorem hc1378821 : (K28Cubic.c1 : ZMod 378821) ≠ 0 := by decide
theorem hpExp378821 : ¬ 378821 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 378821 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp378919 : Nat.Prime 378919 := by norm_num
theorem hc1378919 : (K28Cubic.c1 : ZMod 378919) ≠ 0 := by decide
theorem hpExp378919 : ¬ 378919 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 378919 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp378929 : Nat.Prime 378929 := by norm_num
theorem hc1378929 : (K28Cubic.c1 : ZMod 378929) ≠ 0 := by decide
theorem hpExp378929 : ¬ 378929 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 378929 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp378953 : Nat.Prime 378953 := by norm_num
theorem hc1378953 : (K28Cubic.c1 : ZMod 378953) ≠ 0 := by decide
theorem hpExp378953 : ¬ 378953 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 378953 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp378977 : Nat.Prime 378977 := by norm_num
theorem hc1378977 : (K28Cubic.c1 : ZMod 378977) ≠ 0 := by decide
theorem hpExp378977 : ¬ 378977 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 378977 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp378997 : Nat.Prime 378997 := by norm_num
theorem hc1378997 : (K28Cubic.c1 : ZMod 378997) ≠ 0 := by decide
theorem hpExp378997 : ¬ 378997 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 378997 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp379007 : Nat.Prime 379007 := by norm_num
theorem hc1379007 : (K28Cubic.c1 : ZMod 379007) ≠ 0 := by decide
theorem hpExp379007 : ¬ 379007 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 379007 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp379009 : Nat.Prime 379009 := by norm_num
theorem hc1379009 : (K28Cubic.c1 : ZMod 379009) ≠ 0 := by decide
theorem hpExp379009 : ¬ 379009 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 379009 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp379013 : Nat.Prime 379013 := by norm_num
theorem hc1379013 : (K28Cubic.c1 : ZMod 379013) ≠ 0 := by decide
theorem hpExp379013 : ¬ 379013 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 379013 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp379033 : Nat.Prime 379033 := by norm_num
theorem hc1379033 : (K28Cubic.c1 : ZMod 379033) ≠ 0 := by decide
theorem hpExp379033 : ¬ 379033 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 379033 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp379039 : Nat.Prime 379039 := by norm_num
theorem hc1379039 : (K28Cubic.c1 : ZMod 379039) ≠ 0 := by decide
theorem hpExp379039 : ¬ 379039 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 379039 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp379073 : Nat.Prime 379073 := by norm_num
theorem hc1379073 : (K28Cubic.c1 : ZMod 379073) ≠ 0 := by decide
theorem hpExp379073 : ¬ 379073 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 379073 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp379081 : Nat.Prime 379081 := by norm_num
theorem hc1379081 : (K28Cubic.c1 : ZMod 379081) ≠ 0 := by decide
theorem hpExp379081 : ¬ 379081 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 379081 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp379087 : Nat.Prime 379087 := by norm_num
theorem hc1379087 : (K28Cubic.c1 : ZMod 379087) ≠ 0 := by decide
theorem hpExp379087 : ¬ 379087 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 379087 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp379097 : Nat.Prime 379097 := by norm_num
theorem hc1379097 : (K28Cubic.c1 : ZMod 379097) ≠ 0 := by decide
theorem hpExp379097 : ¬ 379097 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 379097 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp379123 : Nat.Prime 379123 := by norm_num
theorem hc1379123 : (K28Cubic.c1 : ZMod 379123) ≠ 0 := by decide
theorem hpExp379123 : ¬ 379123 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 379123 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp379147 : Nat.Prime 379147 := by norm_num
theorem hc1379147 : (K28Cubic.c1 : ZMod 379147) ≠ 0 := by decide
theorem hpExp379147 : ¬ 379147 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 379147 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp379157 : Nat.Prime 379157 := by norm_num
theorem hc1379157 : (K28Cubic.c1 : ZMod 379157) ≠ 0 := by decide
theorem hpExp379157 : ¬ 379157 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 379157 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp379163 : Nat.Prime 379163 := by norm_num
theorem hc1379163 : (K28Cubic.c1 : ZMod 379163) ≠ 0 := by decide
theorem hpExp379163 : ¬ 379163 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 379163 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp379177 : Nat.Prime 379177 := by norm_num
theorem hc1379177 : (K28Cubic.c1 : ZMod 379177) ≠ 0 := by decide
theorem hpExp379177 : ¬ 379177 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 379177 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp379199 : Nat.Prime 379199 := by norm_num
theorem hc1379199 : (K28Cubic.c1 : ZMod 379199) ≠ 0 := by decide
theorem hpExp379199 : ¬ 379199 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 379199 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp379207 : Nat.Prime 379207 := by norm_num
theorem hc1379207 : (K28Cubic.c1 : ZMod 379207) ≠ 0 := by decide
theorem hpExp379207 : ¬ 379207 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 379207 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp379277 : Nat.Prime 379277 := by norm_num
theorem hc1379277 : (K28Cubic.c1 : ZMod 379277) ≠ 0 := by decide
theorem hpExp379277 : ¬ 379277 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 379277 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp379343 : Nat.Prime 379343 := by norm_num
theorem hc1379343 : (K28Cubic.c1 : ZMod 379343) ≠ 0 := by decide
theorem hpExp379343 : ¬ 379343 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 379343 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp379387 : Nat.Prime 379387 := by norm_num
theorem hc1379387 : (K28Cubic.c1 : ZMod 379387) ≠ 0 := by decide
theorem hpExp379387 : ¬ 379387 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 379387 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp379433 : Nat.Prime 379433 := by norm_num
theorem hc1379433 : (K28Cubic.c1 : ZMod 379433) ≠ 0 := by decide
theorem hpExp379433 : ¬ 379433 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 379433 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp379439 : Nat.Prime 379439 := by norm_num
theorem hc1379439 : (K28Cubic.c1 : ZMod 379439) ≠ 0 := by decide
theorem hpExp379439 : ¬ 379439 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 379439 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp379441 : Nat.Prime 379441 := by norm_num
theorem hc1379441 : (K28Cubic.c1 : ZMod 379441) ≠ 0 := by decide
theorem hpExp379441 : ¬ 379441 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 379441 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp379459 : Nat.Prime 379459 := by norm_num
theorem hc1379459 : (K28Cubic.c1 : ZMod 379459) ≠ 0 := by decide
theorem hpExp379459 : ¬ 379459 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 379459 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp379513 : Nat.Prime 379513 := by norm_num
theorem hc1379513 : (K28Cubic.c1 : ZMod 379513) ≠ 0 := by decide
theorem hpExp379513 : ¬ 379513 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 379513 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp379531 : Nat.Prime 379531 := by norm_num
theorem hc1379531 : (K28Cubic.c1 : ZMod 379531) ≠ 0 := by decide
theorem hpExp379531 : ¬ 379531 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 379531 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp379541 : Nat.Prime 379541 := by norm_num
theorem hc1379541 : (K28Cubic.c1 : ZMod 379541) ≠ 0 := by decide
theorem hpExp379541 : ¬ 379541 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 379541 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp379571 : Nat.Prime 379571 := by norm_num
theorem hc1379571 : (K28Cubic.c1 : ZMod 379571) ≠ 0 := by decide
theorem hpExp379571 : ¬ 379571 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 379571 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp379597 : Nat.Prime 379597 := by norm_num
theorem hc1379597 : (K28Cubic.c1 : ZMod 379597) ≠ 0 := by decide
theorem hpExp379597 : ¬ 379597 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 379597 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp379607 : Nat.Prime 379607 := by norm_num
theorem hc1379607 : (K28Cubic.c1 : ZMod 379607) ≠ 0 := by decide
theorem hpExp379607 : ¬ 379607 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 379607 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp379633 : Nat.Prime 379633 := by norm_num
theorem hc1379633 : (K28Cubic.c1 : ZMod 379633) ≠ 0 := by decide
theorem hpExp379633 : ¬ 379633 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 379633 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp379649 : Nat.Prime 379649 := by norm_num
theorem hc1379649 : (K28Cubic.c1 : ZMod 379649) ≠ 0 := by decide
theorem hpExp379649 : ¬ 379649 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 379649 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp379663 : Nat.Prime 379663 := by norm_num
theorem hc1379663 : (K28Cubic.c1 : ZMod 379663) ≠ 0 := by decide
theorem hpExp379663 : ¬ 379663 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 379663 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp379667 : Nat.Prime 379667 := by norm_num
theorem hc1379667 : (K28Cubic.c1 : ZMod 379667) ≠ 0 := by decide
theorem hpExp379667 : ¬ 379667 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 379667 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp379679 : Nat.Prime 379679 := by norm_num
theorem hc1379679 : (K28Cubic.c1 : ZMod 379679) ≠ 0 := by decide
theorem hpExp379679 : ¬ 379679 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 379679 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp379681 : Nat.Prime 379681 := by norm_num
theorem hc1379681 : (K28Cubic.c1 : ZMod 379681) ≠ 0 := by decide
theorem hpExp379681 : ¬ 379681 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 379681 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp379693 : Nat.Prime 379693 := by norm_num
theorem hc1379693 : (K28Cubic.c1 : ZMod 379693) ≠ 0 := by decide
theorem hpExp379693 : ¬ 379693 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 379693 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp379703 : Nat.Prime 379703 := by norm_num
theorem hc1379703 : (K28Cubic.c1 : ZMod 379703) ≠ 0 := by decide
theorem hpExp379703 : ¬ 379703 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 379703 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp379721 : Nat.Prime 379721 := by norm_num
theorem hc1379721 : (K28Cubic.c1 : ZMod 379721) ≠ 0 := by decide
theorem hpExp379721 : ¬ 379721 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 379721 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp379723 : Nat.Prime 379723 := by norm_num
theorem hc1379723 : (K28Cubic.c1 : ZMod 379723) ≠ 0 := by decide
theorem hpExp379723 : ¬ 379723 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 379723 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp379727 : Nat.Prime 379727 := by norm_num
theorem hc1379727 : (K28Cubic.c1 : ZMod 379727) ≠ 0 := by decide
theorem hpExp379727 : ¬ 379727 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 379727 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp379777 : Nat.Prime 379777 := by norm_num
theorem hc1379777 : (K28Cubic.c1 : ZMod 379777) ≠ 0 := by decide
theorem hpExp379777 : ¬ 379777 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 379777 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp379787 : Nat.Prime 379787 := by norm_num
theorem hc1379787 : (K28Cubic.c1 : ZMod 379787) ≠ 0 := by decide
theorem hpExp379787 : ¬ 379787 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 379787 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp379837 : Nat.Prime 379837 := by norm_num
theorem hc1379837 : (K28Cubic.c1 : ZMod 379837) ≠ 0 := by decide
theorem hpExp379837 : ¬ 379837 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 379837 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp379849 : Nat.Prime 379849 := by norm_num
theorem hc1379849 : (K28Cubic.c1 : ZMod 379849) ≠ 0 := by decide
theorem hpExp379849 : ¬ 379849 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 379849 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp379853 : Nat.Prime 379853 := by norm_num
theorem hc1379853 : (K28Cubic.c1 : ZMod 379853) ≠ 0 := by decide
theorem hpExp379853 : ¬ 379853 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 379853 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp379877 : Nat.Prime 379877 := by norm_num
theorem hc1379877 : (K28Cubic.c1 : ZMod 379877) ≠ 0 := by decide
theorem hpExp379877 : ¬ 379877 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 379877 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp379889 : Nat.Prime 379889 := by norm_num
theorem hc1379889 : (K28Cubic.c1 : ZMod 379889) ≠ 0 := by decide
theorem hpExp379889 : ¬ 379889 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 379889 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp379903 : Nat.Prime 379903 := by norm_num
theorem hc1379903 : (K28Cubic.c1 : ZMod 379903) ≠ 0 := by decide
theorem hpExp379903 : ¬ 379903 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 379903 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp379909 : Nat.Prime 379909 := by norm_num
theorem hc1379909 : (K28Cubic.c1 : ZMod 379909) ≠ 0 := by decide
theorem hpExp379909 : ¬ 379909 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 379909 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp379927 : Nat.Prime 379927 := by norm_num
theorem hc1379927 : (K28Cubic.c1 : ZMod 379927) ≠ 0 := by decide
theorem hpExp379927 : ¬ 379927 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 379927 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp379931 : Nat.Prime 379931 := by norm_num
theorem hc1379931 : (K28Cubic.c1 : ZMod 379931) ≠ 0 := by decide
theorem hpExp379931 : ¬ 379931 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 379931 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp379993 : Nat.Prime 379993 := by norm_num
theorem hc1379993 : (K28Cubic.c1 : ZMod 379993) ≠ 0 := by decide
theorem hpExp379993 : ¬ 379993 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 379993 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp379997 : Nat.Prime 379997 := by norm_num
theorem hc1379997 : (K28Cubic.c1 : ZMod 379997) ≠ 0 := by decide
theorem hpExp379997 : ¬ 379997 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 379997 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp379999 : Nat.Prime 379999 := by norm_num
theorem hc1379999 : (K28Cubic.c1 : ZMod 379999) ≠ 0 := by decide
theorem hpExp379999 : ¬ 379999 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 379999 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp380041 : Nat.Prime 380041 := by norm_num
theorem hc1380041 : (K28Cubic.c1 : ZMod 380041) ≠ 0 := by decide
theorem hpExp380041 : ¬ 380041 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 380041 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp380047 : Nat.Prime 380047 := by norm_num
theorem hc1380047 : (K28Cubic.c1 : ZMod 380047) ≠ 0 := by decide
theorem hpExp380047 : ¬ 380047 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 380047 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp380117 : Nat.Prime 380117 := by norm_num
theorem hc1380117 : (K28Cubic.c1 : ZMod 380117) ≠ 0 := by decide
theorem hpExp380117 : ¬ 380117 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 380117 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp380179 : Nat.Prime 380179 := by norm_num
theorem hc1380179 : (K28Cubic.c1 : ZMod 380179) ≠ 0 := by decide
theorem hpExp380179 : ¬ 380179 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 380179 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp380189 : Nat.Prime 380189 := by norm_num
theorem hc1380189 : (K28Cubic.c1 : ZMod 380189) ≠ 0 := by decide
theorem hpExp380189 : ¬ 380189 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 380189 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp380197 : Nat.Prime 380197 := by norm_num
theorem hc1380197 : (K28Cubic.c1 : ZMod 380197) ≠ 0 := by decide
theorem hpExp380197 : ¬ 380197 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 380197 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp380203 : Nat.Prime 380203 := by norm_num
theorem hc1380203 : (K28Cubic.c1 : ZMod 380203) ≠ 0 := by decide
theorem hpExp380203 : ¬ 380203 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 380203 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp380207 : Nat.Prime 380207 := by norm_num
theorem hc1380207 : (K28Cubic.c1 : ZMod 380207) ≠ 0 := by decide
theorem hpExp380207 : ¬ 380207 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 380207 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp380231 : Nat.Prime 380231 := by norm_num
theorem hc1380231 : (K28Cubic.c1 : ZMod 380231) ≠ 0 := by decide
theorem hpExp380231 : ¬ 380231 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 380231 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp380251 : Nat.Prime 380251 := by norm_num
theorem hc1380251 : (K28Cubic.c1 : ZMod 380251) ≠ 0 := by decide
theorem hpExp380251 : ¬ 380251 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 380251 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp380267 : Nat.Prime 380267 := by norm_num
theorem hc1380267 : (K28Cubic.c1 : ZMod 380267) ≠ 0 := by decide
theorem hpExp380267 : ¬ 380267 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 380267 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp380269 : Nat.Prime 380269 := by norm_num
theorem hc1380269 : (K28Cubic.c1 : ZMod 380269) ≠ 0 := by decide
theorem hpExp380269 : ¬ 380269 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 380269 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp380291 : Nat.Prime 380291 := by norm_num
theorem hc1380291 : (K28Cubic.c1 : ZMod 380291) ≠ 0 := by decide
theorem hpExp380291 : ¬ 380291 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 380291 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp380299 : Nat.Prime 380299 := by norm_num
theorem hc1380299 : (K28Cubic.c1 : ZMod 380299) ≠ 0 := by decide
theorem hpExp380299 : ¬ 380299 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 380299 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp380309 : Nat.Prime 380309 := by norm_num
theorem hc1380309 : (K28Cubic.c1 : ZMod 380309) ≠ 0 := by decide
theorem hpExp380309 : ¬ 380309 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 380309 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp380327 : Nat.Prime 380327 := by norm_num
theorem hc1380327 : (K28Cubic.c1 : ZMod 380327) ≠ 0 := by decide
theorem hpExp380327 : ¬ 380327 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 380327 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp380377 : Nat.Prime 380377 := by norm_num
theorem hc1380377 : (K28Cubic.c1 : ZMod 380377) ≠ 0 := by decide
theorem hpExp380377 : ¬ 380377 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 380377 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp380447 : Nat.Prime 380447 := by norm_num
theorem hc1380447 : (K28Cubic.c1 : ZMod 380447) ≠ 0 := by decide
theorem hpExp380447 : ¬ 380447 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 380447 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block32000

/-- Raw-root certificates 32000 through 32255; original columns are stored explicitly. -/
def cert32000 : Fin 256 → RootCert := ![
  { original := ⟨32017, by norm_num⟩, p := 376793, hp := Block32000.hp376793, r := 305377, t := 77069, hrt := by decide, hc1 := Block32000.hc1376793, hpExp := Block32000.hpExp376793, ht := by decide },
  { original := ⟨32018, by norm_num⟩, p := 376801, hp := Block32000.hp376801, r := 272500, t := 290476, hrt := by decide, hc1 := Block32000.hc1376801, hpExp := Block32000.hpExp376801, ht := by decide },
  { original := ⟨32019, by norm_num⟩, p := 376807, hp := Block32000.hp376807, r := 290884, t := 195358, hrt := by decide, hc1 := Block32000.hc1376807, hpExp := Block32000.hpExp376807, ht := by decide },
  { original := ⟨32020, by norm_num⟩, p := 376811, hp := Block32000.hp376811, r := 325556, t := 265362, hrt := by decide, hc1 := Block32000.hc1376811, hpExp := Block32000.hpExp376811, ht := by decide },
  { original := ⟨32021, by norm_num⟩, p := 376823, hp := Block32000.hp376823, r := 305339, t := 146748, hrt := by decide, hc1 := Block32000.hc1376823, hpExp := Block32000.hpExp376823, ht := by decide },
  { original := ⟨32022, by norm_num⟩, p := 376837, hp := Block32000.hp376837, r := 289430, t := 70154, hrt := by decide, hc1 := Block32000.hc1376837, hpExp := Block32000.hpExp376837, ht := by decide },
  { original := ⟨32023, by norm_num⟩, p := 376853, hp := Block32000.hp376853, r := 195869, t := 10559, hrt := by decide, hc1 := Block32000.hc1376853, hpExp := Block32000.hpExp376853, ht := by decide },
  { original := ⟨32024, by norm_num⟩, p := 376889, hp := Block32000.hp376889, r := 345446, t := 39684, hrt := by decide, hc1 := Block32000.hc1376889, hpExp := Block32000.hpExp376889, ht := by decide },
  { original := ⟨32025, by norm_num⟩, p := 376897, hp := Block32000.hp376897, r := 355631, t := 151269, hrt := by decide, hc1 := Block32000.hc1376897, hpExp := Block32000.hpExp376897, ht := by decide },
  { original := ⟨32026, by norm_num⟩, p := 376921, hp := Block32000.hp376921, r := 48548, t := 180376, hrt := by decide, hc1 := Block32000.hc1376921, hpExp := Block32000.hpExp376921, ht := by decide },
  { original := ⟨32027, by norm_num⟩, p := 376933, hp := Block32000.hp376933, r := 60877, t := 85921, hrt := by decide, hc1 := Block32000.hc1376933, hpExp := Block32000.hpExp376933, ht := by decide },
  { original := ⟨32028, by norm_num⟩, p := 376933, hp := Block32000.hp376933, r := 193929, t := 238170, hrt := by decide, hc1 := Block32000.hc1376933, hpExp := Block32000.hpExp376933, ht := by decide },
  { original := ⟨32029, by norm_num⟩, p := 376933, hp := Block32000.hp376933, r := 371961, t := 52842, hrt := by decide, hc1 := Block32000.hc1376933, hpExp := Block32000.hpExp376933, ht := by decide },
  { original := ⟨32030, by norm_num⟩, p := 376963, hp := Block32000.hp376963, r := 68960, t := 88965, hrt := by decide, hc1 := Block32000.hc1376963, hpExp := Block32000.hpExp376963, ht := by decide },
  { original := ⟨32031, by norm_num⟩, p := 377021, hp := Block32000.hp377021, r := 111760, t := 197882, hrt := by decide, hc1 := Block32000.hc1377021, hpExp := Block32000.hpExp377021, ht := by decide },
  { original := ⟨32032, by norm_num⟩, p := 377051, hp := Block32000.hp377051, r := 89190, t := 33596, hrt := by decide, hc1 := Block32000.hc1377051, hpExp := Block32000.hpExp377051, ht := by decide },
  { original := ⟨32033, by norm_num⟩, p := 377051, hp := Block32000.hp377051, r := 172201, t := 146128, hrt := by decide, hc1 := Block32000.hc1377051, hpExp := Block32000.hpExp377051, ht := by decide },
  { original := ⟨32034, by norm_num⟩, p := 377051, hp := Block32000.hp377051, r := 208337, t := 197327, hrt := by decide, hc1 := Block32000.hc1377051, hpExp := Block32000.hpExp377051, ht := by decide },
  { original := ⟨32035, by norm_num⟩, p := 377071, hp := Block32000.hp377071, r := 4915, t := 158815, hrt := by decide, hc1 := Block32000.hc1377071, hpExp := Block32000.hpExp377071, ht := by decide },
  { original := ⟨32036, by norm_num⟩, p := 377137, hp := Block32000.hp377137, r := 50823, t := 287893, hrt := by decide, hc1 := Block32000.hc1377137, hpExp := Block32000.hpExp377137, ht := by decide },
  { original := ⟨32037, by norm_num⟩, p := 377197, hp := Block32000.hp377197, r := 8006, t := 144761, hrt := by decide, hc1 := Block32000.hc1377197, hpExp := Block32000.hpExp377197, ht := by decide },
  { original := ⟨32038, by norm_num⟩, p := 377219, hp := Block32000.hp377219, r := 15034, t := 223704, hrt := by decide, hc1 := Block32000.hc1377219, hpExp := Block32000.hpExp377219, ht := by decide },
  { original := ⟨32039, by norm_num⟩, p := 377219, hp := Block32000.hp377219, r := 39379, t := 118164, hrt := by decide, hc1 := Block32000.hc1377219, hpExp := Block32000.hpExp377219, ht := by decide },
  { original := ⟨32040, by norm_num⟩, p := 377219, hp := Block32000.hp377219, r := 206399, t := 35351, hrt := by decide, hc1 := Block32000.hc1377219, hpExp := Block32000.hpExp377219, ht := by decide },
  { original := ⟨32041, by norm_num⟩, p := 377231, hp := Block32000.hp377231, r := 364560, t := 170686, hrt := by decide, hc1 := Block32000.hc1377231, hpExp := Block32000.hpExp377231, ht := by decide },
  { original := ⟨32042, by norm_num⟩, p := 377257, hp := Block32000.hp377257, r := 205267, t := 330152, hrt := by decide, hc1 := Block32000.hc1377257, hpExp := Block32000.hpExp377257, ht := by decide },
  { original := ⟨32043, by norm_num⟩, p := 377263, hp := Block32000.hp377263, r := 86237, t := 24543, hrt := by decide, hc1 := Block32000.hc1377263, hpExp := Block32000.hpExp377263, ht := by decide },
  { original := ⟨32044, by norm_num⟩, p := 377287, hp := Block32000.hp377287, r := 284186, t := 27825, hrt := by decide, hc1 := Block32000.hc1377287, hpExp := Block32000.hpExp377287, ht := by decide },
  { original := ⟨32045, by norm_num⟩, p := 377297, hp := Block32000.hp377297, r := 9474, t := 200399, hrt := by decide, hc1 := Block32000.hc1377297, hpExp := Block32000.hpExp377297, ht := by decide },
  { original := ⟨32046, by norm_num⟩, p := 377327, hp := Block32000.hp377327, r := 14057, t := 126454, hrt := by decide, hc1 := Block32000.hc1377327, hpExp := Block32000.hpExp377327, ht := by decide },
  { original := ⟨32047, by norm_num⟩, p := 377327, hp := Block32000.hp377327, r := 119080, t := 211642, hrt := by decide, hc1 := Block32000.hc1377327, hpExp := Block32000.hpExp377327, ht := by decide },
  { original := ⟨32048, by norm_num⟩, p := 377327, hp := Block32000.hp377327, r := 263207, t := 39231, hrt := by decide, hc1 := Block32000.hc1377327, hpExp := Block32000.hpExp377327, ht := by decide },
  { original := ⟨32049, by norm_num⟩, p := 377339, hp := Block32000.hp377339, r := 126447, t := 310666, hrt := by decide, hc1 := Block32000.hc1377339, hpExp := Block32000.hpExp377339, ht := by decide },
  { original := ⟨32050, by norm_num⟩, p := 377339, hp := Block32000.hp377339, r := 221139, t := 143302, hrt := by decide, hc1 := Block32000.hc1377339, hpExp := Block32000.hpExp377339, ht := by decide },
  { original := ⟨32051, by norm_num⟩, p := 377339, hp := Block32000.hp377339, r := 345275, t := 300710, hrt := by decide, hc1 := Block32000.hc1377339, hpExp := Block32000.hpExp377339, ht := by decide },
  { original := ⟨32052, by norm_num⟩, p := 377347, hp := Block32000.hp377347, r := 327799, t := 337749, hrt := by decide, hc1 := Block32000.hc1377347, hpExp := Block32000.hpExp377347, ht := by decide },
  { original := ⟨32053, by norm_num⟩, p := 377353, hp := Block32000.hp377353, r := 131777, t := 77444, hrt := by decide, hc1 := Block32000.hc1377353, hpExp := Block32000.hpExp377353, ht := by decide },
  { original := ⟨32054, by norm_num⟩, p := 377353, hp := Block32000.hp377353, r := 177951, t := 183162, hrt := by decide, hc1 := Block32000.hc1377353, hpExp := Block32000.hpExp377353, ht := by decide },
  { original := ⟨32055, by norm_num⟩, p := 377353, hp := Block32000.hp377353, r := 247281, t := 116747, hrt := by decide, hc1 := Block32000.hc1377353, hpExp := Block32000.hpExp377353, ht := by decide },
  { original := ⟨32056, by norm_num⟩, p := 377369, hp := Block32000.hp377369, r := 232764, t := 168043, hrt := by decide, hc1 := Block32000.hc1377369, hpExp := Block32000.hpExp377369, ht := by decide },
  { original := ⟨32057, by norm_num⟩, p := 377387, hp := Block32000.hp377387, r := 8284, t := 249715, hrt := by decide, hc1 := Block32000.hc1377387, hpExp := Block32000.hpExp377387, ht := by decide },
  { original := ⟨32058, by norm_num⟩, p := 377387, hp := Block32000.hp377387, r := 46089, t := 48583, hrt := by decide, hc1 := Block32000.hc1377387, hpExp := Block32000.hpExp377387, ht := by decide },
  { original := ⟨32059, by norm_num⟩, p := 377387, hp := Block32000.hp377387, r := 174035, t := 79089, hrt := by decide, hc1 := Block32000.hc1377387, hpExp := Block32000.hpExp377387, ht := by decide },
  { original := ⟨32060, by norm_num⟩, p := 377459, hp := Block32000.hp377459, r := 63319, t := 200322, hrt := by decide, hc1 := Block32000.hc1377459, hpExp := Block32000.hpExp377459, ht := by decide },
  { original := ⟨32061, by norm_num⟩, p := 377477, hp := Block32000.hp377477, r := 322259, t := 169083, hrt := by decide, hc1 := Block32000.hc1377477, hpExp := Block32000.hpExp377477, ht := by decide },
  { original := ⟨32062, by norm_num⟩, p := 377521, hp := Block32000.hp377521, r := 346278, t := 127479, hrt := by decide, hc1 := Block32000.hc1377521, hpExp := Block32000.hpExp377521, ht := by decide },
  { original := ⟨32063, by norm_num⟩, p := 377557, hp := Block32000.hp377557, r := 265051, t := 169630, hrt := by decide, hc1 := Block32000.hc1377557, hpExp := Block32000.hpExp377557, ht := by decide },
  { original := ⟨32064, by norm_num⟩, p := 377563, hp := Block32000.hp377563, r := 167965, t := 11452, hrt := by decide, hc1 := Block32000.hc1377563, hpExp := Block32000.hpExp377563, ht := by decide },
  { original := ⟨32065, by norm_num⟩, p := 377599, hp := Block32000.hp377599, r := 127383, t := 372977, hrt := by decide, hc1 := Block32000.hc1377599, hpExp := Block32000.hpExp377599, ht := by decide },
  { original := ⟨32066, by norm_num⟩, p := 377623, hp := Block32000.hp377623, r := 252347, t := 372670, hrt := by decide, hc1 := Block32000.hc1377623, hpExp := Block32000.hpExp377623, ht := by decide },
  { original := ⟨32067, by norm_num⟩, p := 377633, hp := Block32000.hp377633, r := 116472, t := 152431, hrt := by decide, hc1 := Block32000.hc1377633, hpExp := Block32000.hpExp377633, ht := by decide },
  { original := ⟨32068, by norm_num⟩, p := 377653, hp := Block32000.hp377653, r := 196645, t := 202610, hrt := by decide, hc1 := Block32000.hc1377653, hpExp := Block32000.hpExp377653, ht := by decide },
  { original := ⟨32069, by norm_num⟩, p := 377681, hp := Block32000.hp377681, r := 94016, t := 195259, hrt := by decide, hc1 := Block32000.hc1377681, hpExp := Block32000.hpExp377681, ht := by decide },
  { original := ⟨32070, by norm_num⟩, p := 377681, hp := Block32000.hp377681, r := 112936, t := 138351, hrt := by decide, hc1 := Block32000.hc1377681, hpExp := Block32000.hpExp377681, ht := by decide },
  { original := ⟨32071, by norm_num⟩, p := 377681, hp := Block32000.hp377681, r := 156519, t := 44071, hrt := by decide, hc1 := Block32000.hc1377681, hpExp := Block32000.hpExp377681, ht := by decide },
  { original := ⟨32072, by norm_num⟩, p := 377711, hp := Block32000.hp377711, r := 87652, t := 234450, hrt := by decide, hc1 := Block32000.hc1377711, hpExp := Block32000.hpExp377711, ht := by decide },
  { original := ⟨32073, by norm_num⟩, p := 377717, hp := Block32000.hp377717, r := 194047, t := 204092, hrt := by decide, hc1 := Block32000.hc1377717, hpExp := Block32000.hpExp377717, ht := by decide },
  { original := ⟨32074, by norm_num⟩, p := 377717, hp := Block32000.hp377717, r := 199045, t := 90939, hrt := by decide, hc1 := Block32000.hc1377717, hpExp := Block32000.hpExp377717, ht := by decide },
  { original := ⟨32075, by norm_num⟩, p := 377717, hp := Block32000.hp377717, r := 373562, t := 82686, hrt := by decide, hc1 := Block32000.hc1377717, hpExp := Block32000.hpExp377717, ht := by decide },
  { original := ⟨32076, by norm_num⟩, p := 377749, hp := Block32000.hp377749, r := 79532, t := 262977, hrt := by decide, hc1 := Block32000.hc1377749, hpExp := Block32000.hpExp377749, ht := by decide },
  { original := ⟨32077, by norm_num⟩, p := 377749, hp := Block32000.hp377749, r := 150215, t := 110064, hrt := by decide, hc1 := Block32000.hc1377749, hpExp := Block32000.hpExp377749, ht := by decide },
  { original := ⟨32078, by norm_num⟩, p := 377749, hp := Block32000.hp377749, r := 154345, t := 4708, hrt := by decide, hc1 := Block32000.hc1377749, hpExp := Block32000.hpExp377749, ht := by decide },
  { original := ⟨32079, by norm_num⟩, p := 377779, hp := Block32000.hp377779, r := 66700, t := 261007, hrt := by decide, hc1 := Block32000.hc1377779, hpExp := Block32000.hpExp377779, ht := by decide },
  { original := ⟨32080, by norm_num⟩, p := 377789, hp := Block32000.hp377789, r := 276215, t := 201064, hrt := by decide, hc1 := Block32000.hc1377789, hpExp := Block32000.hpExp377789, ht := by decide },
  { original := ⟨32081, by norm_num⟩, p := 377801, hp := Block32000.hp377801, r := 51548, t := 218900, hrt := by decide, hc1 := Block32000.hc1377801, hpExp := Block32000.hpExp377801, ht := by decide },
  { original := ⟨32082, by norm_num⟩, p := 377831, hp := Block32000.hp377831, r := 223494, t := 63319, hrt := by decide, hc1 := Block32000.hc1377831, hpExp := Block32000.hpExp377831, ht := by decide },
  { original := ⟨32083, by norm_num⟩, p := 377873, hp := Block32000.hp377873, r := 153380, t := 338589, hrt := by decide, hc1 := Block32000.hc1377873, hpExp := Block32000.hpExp377873, ht := by decide },
  { original := ⟨32084, by norm_num⟩, p := 377873, hp := Block32000.hp377873, r := 281883, t := 230656, hrt := by decide, hc1 := Block32000.hc1377873, hpExp := Block32000.hpExp377873, ht := by decide },
  { original := ⟨32085, by norm_num⟩, p := 377873, hp := Block32000.hp377873, r := 342845, t := 186501, hrt := by decide, hc1 := Block32000.hc1377873, hpExp := Block32000.hpExp377873, ht := by decide },
  { original := ⟨32086, by norm_num⟩, p := 377887, hp := Block32000.hp377887, r := 115455, t := 362852, hrt := by decide, hc1 := Block32000.hc1377887, hpExp := Block32000.hpExp377887, ht := by decide },
  { original := ⟨32087, by norm_num⟩, p := 377887, hp := Block32000.hp377887, r := 357927, t := 298336, hrt := by decide, hc1 := Block32000.hc1377887, hpExp := Block32000.hpExp377887, ht := by decide },
  { original := ⟨32088, by norm_num⟩, p := 377887, hp := Block32000.hp377887, r := 375643, t := 94586, hrt := by decide, hc1 := Block32000.hc1377887, hpExp := Block32000.hpExp377887, ht := by decide },
  { original := ⟨32089, by norm_num⟩, p := 377911, hp := Block32000.hp377911, r := 113002, t := 349832, hrt := by decide, hc1 := Block32000.hc1377911, hpExp := Block32000.hpExp377911, ht := by decide },
  { original := ⟨32090, by norm_num⟩, p := 377911, hp := Block32000.hp377911, r := 253334, t := 107417, hrt := by decide, hc1 := Block32000.hc1377911, hpExp := Block32000.hpExp377911, ht := by decide },
  { original := ⟨32091, by norm_num⟩, p := 377911, hp := Block32000.hp377911, r := 355100, t := 298573, hrt := by decide, hc1 := Block32000.hc1377911, hpExp := Block32000.hpExp377911, ht := by decide },
  { original := ⟨32092, by norm_num⟩, p := 377963, hp := Block32000.hp377963, r := 174111, t := 266855, hrt := by decide, hc1 := Block32000.hc1377963, hpExp := Block32000.hpExp377963, ht := by decide },
  { original := ⟨32093, by norm_num⟩, p := 377981, hp := Block32000.hp377981, r := 72176, t := 179948, hrt := by decide, hc1 := Block32000.hc1377981, hpExp := Block32000.hpExp377981, ht := by decide },
  { original := ⟨32094, by norm_num⟩, p := 377999, hp := Block32000.hp377999, r := 360411, t := 350376, hrt := by decide, hc1 := Block32000.hc1377999, hpExp := Block32000.hpExp377999, ht := by decide },
  { original := ⟨32095, by norm_num⟩, p := 378011, hp := Block32000.hp378011, r := 335859, t := 270170, hrt := by decide, hc1 := Block32000.hc1378011, hpExp := Block32000.hpExp378011, ht := by decide },
  { original := ⟨32096, by norm_num⟩, p := 378019, hp := Block32000.hp378019, r := 11130, t := 248537, hrt := by decide, hc1 := Block32000.hc1378019, hpExp := Block32000.hpExp378019, ht := by decide },
  { original := ⟨32097, by norm_num⟩, p := 378071, hp := Block32000.hp378071, r := 240259, t := 115546, hrt := by decide, hc1 := Block32000.hc1378071, hpExp := Block32000.hpExp378071, ht := by decide },
  { original := ⟨32098, by norm_num⟩, p := 378083, hp := Block32000.hp378083, r := 59251, t := 349750, hrt := by decide, hc1 := Block32000.hc1378083, hpExp := Block32000.hpExp378083, ht := by decide },
  { original := ⟨32099, by norm_num⟩, p := 378083, hp := Block32000.hp378083, r := 119260, t := 26262, hrt := by decide, hc1 := Block32000.hc1378083, hpExp := Block32000.hpExp378083, ht := by decide },
  { original := ⟨32100, by norm_num⟩, p := 378083, hp := Block32000.hp378083, r := 295981, t := 2071, hrt := by decide, hc1 := Block32000.hc1378083, hpExp := Block32000.hpExp378083, ht := by decide },
  { original := ⟨32101, by norm_num⟩, p := 378101, hp := Block32000.hp378101, r := 9792, t := 74349, hrt := by decide, hc1 := Block32000.hc1378101, hpExp := Block32000.hpExp378101, ht := by decide },
  { original := ⟨32102, by norm_num⟩, p := 378101, hp := Block32000.hp378101, r := 96719, t := 260417, hrt := by decide, hc1 := Block32000.hc1378101, hpExp := Block32000.hpExp378101, ht := by decide },
  { original := ⟨32103, by norm_num⟩, p := 378101, hp := Block32000.hp378101, r := 128293, t := 43335, hrt := by decide, hc1 := Block32000.hc1378101, hpExp := Block32000.hpExp378101, ht := by decide },
  { original := ⟨32104, by norm_num⟩, p := 378127, hp := Block32000.hp378127, r := 186469, t := 132953, hrt := by decide, hc1 := Block32000.hc1378127, hpExp := Block32000.hpExp378127, ht := by decide },
  { original := ⟨32105, by norm_num⟩, p := 378127, hp := Block32000.hp378127, r := 258163, t := 365349, hrt := by decide, hc1 := Block32000.hc1378127, hpExp := Block32000.hpExp378127, ht := by decide },
  { original := ⟨32106, by norm_num⟩, p := 378127, hp := Block32000.hp378127, r := 266987, t := 257952, hrt := by decide, hc1 := Block32000.hc1378127, hpExp := Block32000.hpExp378127, ht := by decide },
  { original := ⟨32107, by norm_num⟩, p := 378137, hp := Block32000.hp378137, r := 14655, t := 168984, hrt := by decide, hc1 := Block32000.hc1378137, hpExp := Block32000.hpExp378137, ht := by decide },
  { original := ⟨32108, by norm_num⟩, p := 378149, hp := Block32000.hp378149, r := 344605, t := 49461, hrt := by decide, hc1 := Block32000.hc1378149, hpExp := Block32000.hpExp378149, ht := by decide },
  { original := ⟨32109, by norm_num⟩, p := 378167, hp := Block32000.hp378167, r := 165300, t := 226331, hrt := by decide, hc1 := Block32000.hc1378167, hpExp := Block32000.hpExp378167, ht := by decide },
  { original := ⟨32110, by norm_num⟩, p := 378193, hp := Block32000.hp378193, r := 363912, t := 229037, hrt := by decide, hc1 := Block32000.hc1378193, hpExp := Block32000.hpExp378193, ht := by decide },
  { original := ⟨32111, by norm_num⟩, p := 378229, hp := Block32000.hp378229, r := 9026, t := 14778, hrt := by decide, hc1 := Block32000.hc1378229, hpExp := Block32000.hpExp378229, ht := by decide },
  { original := ⟨32112, by norm_num⟩, p := 378229, hp := Block32000.hp378229, r := 164816, t := 239917, hrt := by decide, hc1 := Block32000.hc1378229, hpExp := Block32000.hpExp378229, ht := by decide },
  { original := ⟨32113, by norm_num⟩, p := 378229, hp := Block32000.hp378229, r := 258570, t := 123534, hrt := by decide, hc1 := Block32000.hc1378229, hpExp := Block32000.hpExp378229, ht := by decide },
  { original := ⟨32114, by norm_num⟩, p := 378241, hp := Block32000.hp378241, r := 155712, t := 224596, hrt := by decide, hc1 := Block32000.hc1378241, hpExp := Block32000.hpExp378241, ht := by decide },
  { original := ⟨32115, by norm_num⟩, p := 378253, hp := Block32000.hp378253, r := 253138, t := 374130, hrt := by decide, hc1 := Block32000.hc1378253, hpExp := Block32000.hpExp378253, ht := by decide },
  { original := ⟨32116, by norm_num⟩, p := 378269, hp := Block32000.hp378269, r := 164787, t := 29873, hrt := by decide, hc1 := Block32000.hc1378269, hpExp := Block32000.hpExp378269, ht := by decide },
  { original := ⟨32117, by norm_num⟩, p := 378283, hp := Block32000.hp378283, r := 315080, t := 93617, hrt := by decide, hc1 := Block32000.hc1378283, hpExp := Block32000.hpExp378283, ht := by decide },
  { original := ⟨32118, by norm_num⟩, p := 378289, hp := Block32000.hp378289, r := 149259, t := 145088, hrt := by decide, hc1 := Block32000.hc1378289, hpExp := Block32000.hpExp378289, ht := by decide },
  { original := ⟨32119, by norm_num⟩, p := 378289, hp := Block32000.hp378289, r := 280645, t := 11318, hrt := by decide, hc1 := Block32000.hc1378289, hpExp := Block32000.hpExp378289, ht := by decide },
  { original := ⟨32120, by norm_num⟩, p := 378289, hp := Block32000.hp378289, r := 325997, t := 221883, hrt := by decide, hc1 := Block32000.hc1378289, hpExp := Block32000.hpExp378289, ht := by decide },
  { original := ⟨32121, by norm_num⟩, p := 378353, hp := Block32000.hp378353, r := 203182, t := 165387, hrt := by decide, hc1 := Block32000.hc1378353, hpExp := Block32000.hpExp378353, ht := by decide },
  { original := ⟨32122, by norm_num⟩, p := 378379, hp := Block32000.hp378379, r := 358418, t := 221463, hrt := by decide, hc1 := Block32000.hc1378379, hpExp := Block32000.hpExp378379, ht := by decide },
  { original := ⟨32123, by norm_num⟩, p := 378407, hp := Block32000.hp378407, r := 103840, t := 349741, hrt := by decide, hc1 := Block32000.hc1378407, hpExp := Block32000.hpExp378407, ht := by decide },
  { original := ⟨32124, by norm_num⟩, p := 378407, hp := Block32000.hp378407, r := 148242, t := 206442, hrt := by decide, hc1 := Block32000.hc1378407, hpExp := Block32000.hpExp378407, ht := by decide },
  { original := ⟨32125, by norm_num⟩, p := 378407, hp := Block32000.hp378407, r := 353853, t := 200631, hrt := by decide, hc1 := Block32000.hc1378407, hpExp := Block32000.hpExp378407, ht := by decide },
  { original := ⟨32126, by norm_num⟩, p := 378467, hp := Block32000.hp378467, r := 65885, t := 241921, hrt := by decide, hc1 := Block32000.hc1378467, hpExp := Block32000.hpExp378467, ht := by decide },
  { original := ⟨32127, by norm_num⟩, p := 378493, hp := Block32000.hp378493, r := 347908, t := 150531, hrt := by decide, hc1 := Block32000.hc1378493, hpExp := Block32000.hpExp378493, ht := by decide },
  { original := ⟨32128, by norm_num⟩, p := 378503, hp := Block32000.hp378503, r := 159783, t := 275053, hrt := by decide, hc1 := Block32000.hc1378503, hpExp := Block32000.hpExp378503, ht := by decide },
  { original := ⟨32129, by norm_num⟩, p := 378509, hp := Block32000.hp378509, r := 169603, t := 184719, hrt := by decide, hc1 := Block32000.hc1378509, hpExp := Block32000.hpExp378509, ht := by decide },
  { original := ⟨32130, by norm_num⟩, p := 378509, hp := Block32000.hp378509, r := 236825, t := 269904, hrt := by decide, hc1 := Block32000.hc1378509, hpExp := Block32000.hpExp378509, ht := by decide },
  { original := ⟨32131, by norm_num⟩, p := 378509, hp := Block32000.hp378509, r := 261296, t := 302395, hrt := by decide, hc1 := Block32000.hc1378509, hpExp := Block32000.hpExp378509, ht := by decide },
  { original := ⟨32132, by norm_num⟩, p := 378533, hp := Block32000.hp378533, r := 265419, t := 186250, hrt := by decide, hc1 := Block32000.hc1378533, hpExp := Block32000.hpExp378533, ht := by decide },
  { original := ⟨32133, by norm_num⟩, p := 378569, hp := Block32000.hp378569, r := 342275, t := 179876, hrt := by decide, hc1 := Block32000.hc1378569, hpExp := Block32000.hpExp378569, ht := by decide },
  { original := ⟨32134, by norm_num⟩, p := 378571, hp := Block32000.hp378571, r := 364719, t := 356915, hrt := by decide, hc1 := Block32000.hc1378571, hpExp := Block32000.hpExp378571, ht := by decide },
  { original := ⟨32135, by norm_num⟩, p := 378583, hp := Block32000.hp378583, r := 250097, t := 98630, hrt := by decide, hc1 := Block32000.hc1378583, hpExp := Block32000.hpExp378583, ht := by decide },
  { original := ⟨32136, by norm_num⟩, p := 378593, hp := Block32000.hp378593, r := 345631, t := 39641, hrt := by decide, hc1 := Block32000.hc1378593, hpExp := Block32000.hpExp378593, ht := by decide },
  { original := ⟨32137, by norm_num⟩, p := 378629, hp := Block32000.hp378629, r := 75859, t := 251484, hrt := by decide, hc1 := Block32000.hc1378629, hpExp := Block32000.hpExp378629, ht := by decide },
  { original := ⟨32138, by norm_num⟩, p := 378629, hp := Block32000.hp378629, r := 185379, t := 160831, hrt := by decide, hc1 := Block32000.hc1378629, hpExp := Block32000.hpExp378629, ht := by decide },
  { original := ⟨32139, by norm_num⟩, p := 378629, hp := Block32000.hp378629, r := 215250, t := 344943, hrt := by decide, hc1 := Block32000.hc1378629, hpExp := Block32000.hpExp378629, ht := by decide },
  { original := ⟨32140, by norm_num⟩, p := 378667, hp := Block32000.hp378667, r := 197326, t := 130595, hrt := by decide, hc1 := Block32000.hc1378667, hpExp := Block32000.hpExp378667, ht := by decide },
  { original := ⟨32141, by norm_num⟩, p := 378683, hp := Block32000.hp378683, r := 110483, t := 336756, hrt := by decide, hc1 := Block32000.hc1378683, hpExp := Block32000.hpExp378683, ht := by decide },
  { original := ⟨32142, by norm_num⟩, p := 378713, hp := Block32000.hp378713, r := 188468, t := 371855, hrt := by decide, hc1 := Block32000.hc1378713, hpExp := Block32000.hpExp378713, ht := by decide },
  { original := ⟨32143, by norm_num⟩, p := 378713, hp := Block32000.hp378713, r := 204470, t := 306588, hrt := by decide, hc1 := Block32000.hc1378713, hpExp := Block32000.hpExp378713, ht := by decide },
  { original := ⟨32144, by norm_num⟩, p := 378713, hp := Block32000.hp378713, r := 315502, t := 78983, hrt := by decide, hc1 := Block32000.hc1378713, hpExp := Block32000.hpExp378713, ht := by decide },
  { original := ⟨32145, by norm_num⟩, p := 378757, hp := Block32000.hp378757, r := 22926, t := 127671, hrt := by decide, hc1 := Block32000.hc1378757, hpExp := Block32000.hpExp378757, ht := by decide },
  { original := ⟨32146, by norm_num⟩, p := 378757, hp := Block32000.hp378757, r := 71909, t := 345311, hrt := by decide, hc1 := Block32000.hc1378757, hpExp := Block32000.hpExp378757, ht := by decide },
  { original := ⟨32147, by norm_num⟩, p := 378757, hp := Block32000.hp378757, r := 351227, t := 284532, hrt := by decide, hc1 := Block32000.hc1378757, hpExp := Block32000.hpExp378757, ht := by decide },
  { original := ⟨32148, by norm_num⟩, p := 378761, hp := Block32000.hp378761, r := 93541, t := 111362, hrt := by decide, hc1 := Block32000.hc1378761, hpExp := Block32000.hpExp378761, ht := by decide },
  { original := ⟨32149, by norm_num⟩, p := 378761, hp := Block32000.hp378761, r := 98286, t := 68477, hrt := by decide, hc1 := Block32000.hc1378761, hpExp := Block32000.hpExp378761, ht := by decide },
  { original := ⟨32150, by norm_num⟩, p := 378761, hp := Block32000.hp378761, r := 225386, t := 198922, hrt := by decide, hc1 := Block32000.hc1378761, hpExp := Block32000.hpExp378761, ht := by decide },
  { original := ⟨32151, by norm_num⟩, p := 378793, hp := Block32000.hp378793, r := 63187, t := 144092, hrt := by decide, hc1 := Block32000.hc1378793, hpExp := Block32000.hpExp378793, ht := by decide },
  { original := ⟨32152, by norm_num⟩, p := 378793, hp := Block32000.hp378793, r := 268519, t := 209361, hrt := by decide, hc1 := Block32000.hc1378793, hpExp := Block32000.hpExp378793, ht := by decide },
  { original := ⟨32153, by norm_num⟩, p := 378793, hp := Block32000.hp378793, r := 360650, t := 25340, hrt := by decide, hc1 := Block32000.hc1378793, hpExp := Block32000.hpExp378793, ht := by decide },
  { original := ⟨32154, by norm_num⟩, p := 378809, hp := Block32000.hp378809, r := 142927, t := 112423, hrt := by decide, hc1 := Block32000.hc1378809, hpExp := Block32000.hpExp378809, ht := by decide },
  { original := ⟨32155, by norm_num⟩, p := 378817, hp := Block32000.hp378817, r := 90654, t := 236587, hrt := by decide, hc1 := Block32000.hc1378817, hpExp := Block32000.hpExp378817, ht := by decide },
  { original := ⟨32156, by norm_num⟩, p := 378821, hp := Block32000.hp378821, r := 2736, t := 226518, hrt := by decide, hc1 := Block32000.hc1378821, hpExp := Block32000.hpExp378821, ht := by decide },
  { original := ⟨32157, by norm_num⟩, p := 378919, hp := Block32000.hp378919, r := 354038, t := 170989, hrt := by decide, hc1 := Block32000.hc1378919, hpExp := Block32000.hpExp378919, ht := by decide },
  { original := ⟨32158, by norm_num⟩, p := 378929, hp := Block32000.hp378929, r := 206300, t := 131182, hrt := by decide, hc1 := Block32000.hc1378929, hpExp := Block32000.hpExp378929, ht := by decide },
  { original := ⟨32159, by norm_num⟩, p := 378953, hp := Block32000.hp378953, r := 344038, t := 99623, hrt := by decide, hc1 := Block32000.hc1378953, hpExp := Block32000.hpExp378953, ht := by decide },
  { original := ⟨32160, by norm_num⟩, p := 378977, hp := Block32000.hp378977, r := 48506, t := 216592, hrt := by decide, hc1 := Block32000.hc1378977, hpExp := Block32000.hpExp378977, ht := by decide },
  { original := ⟨32161, by norm_num⟩, p := 378977, hp := Block32000.hp378977, r := 155919, t := 49291, hrt := by decide, hc1 := Block32000.hc1378977, hpExp := Block32000.hpExp378977, ht := by decide },
  { original := ⟨32162, by norm_num⟩, p := 378977, hp := Block32000.hp378977, r := 378849, t := 113094, hrt := by decide, hc1 := Block32000.hc1378977, hpExp := Block32000.hpExp378977, ht := by decide },
  { original := ⟨32163, by norm_num⟩, p := 378997, hp := Block32000.hp378997, r := 18926, t := 333537, hrt := by decide, hc1 := Block32000.hc1378997, hpExp := Block32000.hpExp378997, ht := by decide },
  { original := ⟨32164, by norm_num⟩, p := 378997, hp := Block32000.hp378997, r := 87564, t := 34033, hrt := by decide, hc1 := Block32000.hc1378997, hpExp := Block32000.hpExp378997, ht := by decide },
  { original := ⟨32165, by norm_num⟩, p := 378997, hp := Block32000.hp378997, r := 199075, t := 11427, hrt := by decide, hc1 := Block32000.hc1378997, hpExp := Block32000.hpExp378997, ht := by decide },
  { original := ⟨32166, by norm_num⟩, p := 379007, hp := Block32000.hp379007, r := 133155, t := 125064, hrt := by decide, hc1 := Block32000.hc1379007, hpExp := Block32000.hpExp379007, ht := by decide },
  { original := ⟨32167, by norm_num⟩, p := 379009, hp := Block32000.hp379009, r := 101176, t := 73035, hrt := by decide, hc1 := Block32000.hc1379009, hpExp := Block32000.hpExp379009, ht := by decide },
  { original := ⟨32168, by norm_num⟩, p := 379013, hp := Block32000.hp379013, r := 260095, t := 7645, hrt := by decide, hc1 := Block32000.hc1379013, hpExp := Block32000.hpExp379013, ht := by decide },
  { original := ⟨32169, by norm_num⟩, p := 379033, hp := Block32000.hp379033, r := 197977, t := 75206, hrt := by decide, hc1 := Block32000.hc1379033, hpExp := Block32000.hpExp379033, ht := by decide },
  { original := ⟨32170, by norm_num⟩, p := 379033, hp := Block32000.hp379033, r := 246642, t := 313754, hrt := by decide, hc1 := Block32000.hc1379033, hpExp := Block32000.hpExp379033, ht := by decide },
  { original := ⟨32171, by norm_num⟩, p := 379033, hp := Block32000.hp379033, r := 280484, t := 369106, hrt := by decide, hc1 := Block32000.hc1379033, hpExp := Block32000.hpExp379033, ht := by decide },
  { original := ⟨32172, by norm_num⟩, p := 379039, hp := Block32000.hp379039, r := 231514, t := 77644, hrt := by decide, hc1 := Block32000.hc1379039, hpExp := Block32000.hpExp379039, ht := by decide },
  { original := ⟨32173, by norm_num⟩, p := 379073, hp := Block32000.hp379073, r := 3519, t := 192283, hrt := by decide, hc1 := Block32000.hc1379073, hpExp := Block32000.hpExp379073, ht := by decide },
  { original := ⟨32174, by norm_num⟩, p := 379073, hp := Block32000.hp379073, r := 225629, t := 351056, hrt := by decide, hc1 := Block32000.hc1379073, hpExp := Block32000.hpExp379073, ht := by decide },
  { original := ⟨32175, by norm_num⟩, p := 379073, hp := Block32000.hp379073, r := 312701, t := 214807, hrt := by decide, hc1 := Block32000.hc1379073, hpExp := Block32000.hpExp379073, ht := by decide },
  { original := ⟨32176, by norm_num⟩, p := 379081, hp := Block32000.hp379081, r := 132160, t := 284256, hrt := by decide, hc1 := Block32000.hc1379081, hpExp := Block32000.hpExp379081, ht := by decide },
  { original := ⟨32177, by norm_num⟩, p := 379087, hp := Block32000.hp379087, r := 359013, t := 128550, hrt := by decide, hc1 := Block32000.hc1379087, hpExp := Block32000.hpExp379087, ht := by decide },
  { original := ⟨32178, by norm_num⟩, p := 379097, hp := Block32000.hp379097, r := 122317, t := 225136, hrt := by decide, hc1 := Block32000.hc1379097, hpExp := Block32000.hpExp379097, ht := by decide },
  { original := ⟨32179, by norm_num⟩, p := 379123, hp := Block32000.hp379123, r := 69641, t := 61138, hrt := by decide, hc1 := Block32000.hc1379123, hpExp := Block32000.hpExp379123, ht := by decide },
  { original := ⟨32180, by norm_num⟩, p := 379123, hp := Block32000.hp379123, r := 136207, t := 55620, hrt := by decide, hc1 := Block32000.hc1379123, hpExp := Block32000.hpExp379123, ht := by decide },
  { original := ⟨32181, by norm_num⟩, p := 379123, hp := Block32000.hp379123, r := 352079, t := 262365, hrt := by decide, hc1 := Block32000.hc1379123, hpExp := Block32000.hpExp379123, ht := by decide },
  { original := ⟨32182, by norm_num⟩, p := 379147, hp := Block32000.hp379147, r := 60030, t := 245057, hrt := by decide, hc1 := Block32000.hc1379147, hpExp := Block32000.hpExp379147, ht := by decide },
  { original := ⟨32183, by norm_num⟩, p := 379147, hp := Block32000.hp379147, r := 68614, t := 97351, hrt := by decide, hc1 := Block32000.hc1379147, hpExp := Block32000.hpExp379147, ht := by decide },
  { original := ⟨32184, by norm_num⟩, p := 379147, hp := Block32000.hp379147, r := 163739, t := 36739, hrt := by decide, hc1 := Block32000.hc1379147, hpExp := Block32000.hpExp379147, ht := by decide },
  { original := ⟨32185, by norm_num⟩, p := 379157, hp := Block32000.hp379157, r := 20550, t := 279375, hrt := by decide, hc1 := Block32000.hc1379157, hpExp := Block32000.hpExp379157, ht := by decide },
  { original := ⟨32186, by norm_num⟩, p := 379163, hp := Block32000.hp379163, r := 227896, t := 297065, hrt := by decide, hc1 := Block32000.hc1379163, hpExp := Block32000.hpExp379163, ht := by decide },
  { original := ⟨32187, by norm_num⟩, p := 379177, hp := Block32000.hp379177, r := 31411, t := 201503, hrt := by decide, hc1 := Block32000.hc1379177, hpExp := Block32000.hpExp379177, ht := by decide },
  { original := ⟨32188, by norm_num⟩, p := 379199, hp := Block32000.hp379199, r := 367237, t := 256661, hrt := by decide, hc1 := Block32000.hc1379199, hpExp := Block32000.hpExp379199, ht := by decide },
  { original := ⟨32189, by norm_num⟩, p := 379207, hp := Block32000.hp379207, r := 64997, t := 59030, hrt := by decide, hc1 := Block32000.hc1379207, hpExp := Block32000.hpExp379207, ht := by decide },
  { original := ⟨32190, by norm_num⟩, p := 379207, hp := Block32000.hp379207, r := 120946, t := 355934, hrt := by decide, hc1 := Block32000.hc1379207, hpExp := Block32000.hpExp379207, ht := by decide },
  { original := ⟨32191, by norm_num⟩, p := 379207, hp := Block32000.hp379207, r := 352470, t := 343450, hrt := by decide, hc1 := Block32000.hc1379207, hpExp := Block32000.hpExp379207, ht := by decide },
  { original := ⟨32192, by norm_num⟩, p := 379277, hp := Block32000.hp379277, r := 375888, t := 270319, hrt := by decide, hc1 := Block32000.hc1379277, hpExp := Block32000.hpExp379277, ht := by decide },
  { original := ⟨32193, by norm_num⟩, p := 379343, hp := Block32000.hp379343, r := 80640, t := 256979, hrt := by decide, hc1 := Block32000.hc1379343, hpExp := Block32000.hpExp379343, ht := by decide },
  { original := ⟨32194, by norm_num⟩, p := 379343, hp := Block32000.hp379343, r := 200519, t := 229563, hrt := by decide, hc1 := Block32000.hc1379343, hpExp := Block32000.hpExp379343, ht := by decide },
  { original := ⟨32195, by norm_num⟩, p := 379343, hp := Block32000.hp379343, r := 355885, t := 272144, hrt := by decide, hc1 := Block32000.hc1379343, hpExp := Block32000.hpExp379343, ht := by decide },
  { original := ⟨32196, by norm_num⟩, p := 379387, hp := Block32000.hp379387, r := 374870, t := 282713, hrt := by decide, hc1 := Block32000.hc1379387, hpExp := Block32000.hpExp379387, ht := by decide },
  { original := ⟨32197, by norm_num⟩, p := 379433, hp := Block32000.hp379433, r := 173522, t := 315156, hrt := by decide, hc1 := Block32000.hc1379433, hpExp := Block32000.hpExp379433, ht := by decide },
  { original := ⟨32198, by norm_num⟩, p := 379439, hp := Block32000.hp379439, r := 246660, t := 266969, hrt := by decide, hc1 := Block32000.hc1379439, hpExp := Block32000.hpExp379439, ht := by decide },
  { original := ⟨32199, by norm_num⟩, p := 379441, hp := Block32000.hp379441, r := 29846, t := 378745, hrt := by decide, hc1 := Block32000.hc1379441, hpExp := Block32000.hpExp379441, ht := by decide },
  { original := ⟨32200, by norm_num⟩, p := 379441, hp := Block32000.hp379441, r := 59684, t := 30426, hrt := by decide, hc1 := Block32000.hc1379441, hpExp := Block32000.hpExp379441, ht := by decide },
  { original := ⟨32201, by norm_num⟩, p := 379441, hp := Block32000.hp379441, r := 352702, t := 349711, hrt := by decide, hc1 := Block32000.hc1379441, hpExp := Block32000.hpExp379441, ht := by decide },
  { original := ⟨32202, by norm_num⟩, p := 379459, hp := Block32000.hp379459, r := 137995, t := 312087, hrt := by decide, hc1 := Block32000.hc1379459, hpExp := Block32000.hpExp379459, ht := by decide },
  { original := ⟨32203, by norm_num⟩, p := 379459, hp := Block32000.hp379459, r := 184099, t := 79185, hrt := by decide, hc1 := Block32000.hc1379459, hpExp := Block32000.hpExp379459, ht := by decide },
  { original := ⟨32204, by norm_num⟩, p := 379459, hp := Block32000.hp379459, r := 366880, t := 367646, hrt := by decide, hc1 := Block32000.hc1379459, hpExp := Block32000.hpExp379459, ht := by decide },
  { original := ⟨32205, by norm_num⟩, p := 379513, hp := Block32000.hp379513, r := 13085, t := 307869, hrt := by decide, hc1 := Block32000.hc1379513, hpExp := Block32000.hpExp379513, ht := by decide },
  { original := ⟨32206, by norm_num⟩, p := 379513, hp := Block32000.hp379513, r := 117387, t := 219331, hrt := by decide, hc1 := Block32000.hc1379513, hpExp := Block32000.hpExp379513, ht := by decide },
  { original := ⟨32207, by norm_num⟩, p := 379513, hp := Block32000.hp379513, r := 334881, t := 231826, hrt := by decide, hc1 := Block32000.hc1379513, hpExp := Block32000.hpExp379513, ht := by decide },
  { original := ⟨32208, by norm_num⟩, p := 379531, hp := Block32000.hp379531, r := 308391, t := 234629, hrt := by decide, hc1 := Block32000.hc1379531, hpExp := Block32000.hpExp379531, ht := by decide },
  { original := ⟨32209, by norm_num⟩, p := 379541, hp := Block32000.hp379541, r := 152671, t := 379348, hrt := by decide, hc1 := Block32000.hc1379541, hpExp := Block32000.hpExp379541, ht := by decide },
  { original := ⟨32210, by norm_num⟩, p := 379571, hp := Block32000.hp379571, r := 129383, t := 241462, hrt := by decide, hc1 := Block32000.hc1379571, hpExp := Block32000.hpExp379571, ht := by decide },
  { original := ⟨32211, by norm_num⟩, p := 379597, hp := Block32000.hp379597, r := 26084, t := 290612, hrt := by decide, hc1 := Block32000.hc1379597, hpExp := Block32000.hpExp379597, ht := by decide },
  { original := ⟨32212, by norm_num⟩, p := 379597, hp := Block32000.hp379597, r := 158576, t := 270156, hrt := by decide, hc1 := Block32000.hc1379597, hpExp := Block32000.hpExp379597, ht := by decide },
  { original := ⟨32213, by norm_num⟩, p := 379597, hp := Block32000.hp379597, r := 243272, t := 198426, hrt := by decide, hc1 := Block32000.hc1379597, hpExp := Block32000.hpExp379597, ht := by decide },
  { original := ⟨32214, by norm_num⟩, p := 379607, hp := Block32000.hp379607, r := 208188, t := 248876, hrt := by decide, hc1 := Block32000.hc1379607, hpExp := Block32000.hpExp379607, ht := by decide },
  { original := ⟨32215, by norm_num⟩, p := 379633, hp := Block32000.hp379633, r := 151768, t := 25245, hrt := by decide, hc1 := Block32000.hc1379633, hpExp := Block32000.hpExp379633, ht := by decide },
  { original := ⟨32216, by norm_num⟩, p := 379649, hp := Block32000.hp379649, r := 150460, t := 307808, hrt := by decide, hc1 := Block32000.hc1379649, hpExp := Block32000.hpExp379649, ht := by decide },
  { original := ⟨32217, by norm_num⟩, p := 379663, hp := Block32000.hp379663, r := 20686, t := 162850, hrt := by decide, hc1 := Block32000.hc1379663, hpExp := Block32000.hpExp379663, ht := by decide },
  { original := ⟨32218, by norm_num⟩, p := 379663, hp := Block32000.hp379663, r := 177721, t := 184370, hrt := by decide, hc1 := Block32000.hc1379663, hpExp := Block32000.hpExp379663, ht := by decide },
  { original := ⟨32219, by norm_num⟩, p := 379663, hp := Block32000.hp379663, r := 296197, t := 32443, hrt := by decide, hc1 := Block32000.hc1379663, hpExp := Block32000.hpExp379663, ht := by decide },
  { original := ⟨32220, by norm_num⟩, p := 379667, hp := Block32000.hp379667, r := 333897, t := 254226, hrt := by decide, hc1 := Block32000.hc1379667, hpExp := Block32000.hpExp379667, ht := by decide },
  { original := ⟨32221, by norm_num⟩, p := 379679, hp := Block32000.hp379679, r := 197737, t := 237708, hrt := by decide, hc1 := Block32000.hc1379679, hpExp := Block32000.hpExp379679, ht := by decide },
  { original := ⟨32222, by norm_num⟩, p := 379681, hp := Block32000.hp379681, r := 316078, t := 294491, hrt := by decide, hc1 := Block32000.hc1379681, hpExp := Block32000.hpExp379681, ht := by decide },
  { original := ⟨32223, by norm_num⟩, p := 379693, hp := Block32000.hp379693, r := 86874, t := 320717, hrt := by decide, hc1 := Block32000.hc1379693, hpExp := Block32000.hpExp379693, ht := by decide },
  { original := ⟨32224, by norm_num⟩, p := 379703, hp := Block32000.hp379703, r := 281299, t := 259868, hrt := by decide, hc1 := Block32000.hc1379703, hpExp := Block32000.hpExp379703, ht := by decide },
  { original := ⟨32225, by norm_num⟩, p := 379721, hp := Block32000.hp379721, r := 317128, t := 19496, hrt := by decide, hc1 := Block32000.hc1379721, hpExp := Block32000.hpExp379721, ht := by decide },
  { original := ⟨32226, by norm_num⟩, p := 379723, hp := Block32000.hp379723, r := 247239, t := 308357, hrt := by decide, hc1 := Block32000.hc1379723, hpExp := Block32000.hpExp379723, ht := by decide },
  { original := ⟨32227, by norm_num⟩, p := 379727, hp := Block32000.hp379727, r := 4269, t := 80686, hrt := by decide, hc1 := Block32000.hc1379727, hpExp := Block32000.hpExp379727, ht := by decide },
  { original := ⟨32228, by norm_num⟩, p := 379777, hp := Block32000.hp379777, r := 6180, t := 107689, hrt := by decide, hc1 := Block32000.hc1379777, hpExp := Block32000.hpExp379777, ht := by decide },
  { original := ⟨32229, by norm_num⟩, p := 379777, hp := Block32000.hp379777, r := 21008, t := 23320, hrt := by decide, hc1 := Block32000.hc1379777, hpExp := Block32000.hpExp379777, ht := by decide },
  { original := ⟨32230, by norm_num⟩, p := 379777, hp := Block32000.hp379777, r := 300470, t := 248768, hrt := by decide, hc1 := Block32000.hc1379777, hpExp := Block32000.hpExp379777, ht := by decide },
  { original := ⟨32231, by norm_num⟩, p := 379787, hp := Block32000.hp379787, r := 71601, t := 64325, hrt := by decide, hc1 := Block32000.hc1379787, hpExp := Block32000.hpExp379787, ht := by decide },
  { original := ⟨32232, by norm_num⟩, p := 379837, hp := Block32000.hp379837, r := 247829, t := 105843, hrt := by decide, hc1 := Block32000.hc1379837, hpExp := Block32000.hpExp379837, ht := by decide },
  { original := ⟨32233, by norm_num⟩, p := 379849, hp := Block32000.hp379849, r := 305000, t := 88142, hrt := by decide, hc1 := Block32000.hc1379849, hpExp := Block32000.hpExp379849, ht := by decide },
  { original := ⟨32234, by norm_num⟩, p := 379853, hp := Block32000.hp379853, r := 183376, t := 340146, hrt := by decide, hc1 := Block32000.hc1379853, hpExp := Block32000.hpExp379853, ht := by decide },
  { original := ⟨32235, by norm_num⟩, p := 379877, hp := Block32000.hp379877, r := 279860, t := 34461, hrt := by decide, hc1 := Block32000.hc1379877, hpExp := Block32000.hpExp379877, ht := by decide },
  { original := ⟨32236, by norm_num⟩, p := 379889, hp := Block32000.hp379889, r := 304933, t := 93471, hrt := by decide, hc1 := Block32000.hc1379889, hpExp := Block32000.hpExp379889, ht := by decide },
  { original := ⟨32237, by norm_num⟩, p := 379903, hp := Block32000.hp379903, r := 40170, t := 235412, hrt := by decide, hc1 := Block32000.hc1379903, hpExp := Block32000.hpExp379903, ht := by decide },
  { original := ⟨32238, by norm_num⟩, p := 379903, hp := Block32000.hp379903, r := 90443, t := 251803, hrt := by decide, hc1 := Block32000.hc1379903, hpExp := Block32000.hpExp379903, ht := by decide },
  { original := ⟨32239, by norm_num⟩, p := 379903, hp := Block32000.hp379903, r := 224036, t := 272591, hrt := by decide, hc1 := Block32000.hc1379903, hpExp := Block32000.hpExp379903, ht := by decide },
  { original := ⟨32240, by norm_num⟩, p := 379909, hp := Block32000.hp379909, r := 276536, t := 223294, hrt := by decide, hc1 := Block32000.hc1379909, hpExp := Block32000.hpExp379909, ht := by decide },
  { original := ⟨32241, by norm_num⟩, p := 379909, hp := Block32000.hp379909, r := 337215, t := 335709, hrt := by decide, hc1 := Block32000.hc1379909, hpExp := Block32000.hpExp379909, ht := by decide },
  { original := ⟨32242, by norm_num⟩, p := 379909, hp := Block32000.hp379909, r := 357640, t := 200815, hrt := by decide, hc1 := Block32000.hc1379909, hpExp := Block32000.hpExp379909, ht := by decide },
  { original := ⟨32243, by norm_num⟩, p := 379927, hp := Block32000.hp379927, r := 2593, t := 256189, hrt := by decide, hc1 := Block32000.hc1379927, hpExp := Block32000.hpExp379927, ht := by decide },
  { original := ⟨32244, by norm_num⟩, p := 379927, hp := Block32000.hp379927, r := 12122, t := 83225, hrt := by decide, hc1 := Block32000.hc1379927, hpExp := Block32000.hpExp379927, ht := by decide },
  { original := ⟨32245, by norm_num⟩, p := 379927, hp := Block32000.hp379927, r := 155688, t := 40513, hrt := by decide, hc1 := Block32000.hc1379927, hpExp := Block32000.hpExp379927, ht := by decide },
  { original := ⟨32246, by norm_num⟩, p := 379931, hp := Block32000.hp379931, r := 216338, t := 251560, hrt := by decide, hc1 := Block32000.hc1379931, hpExp := Block32000.hpExp379931, ht := by decide },
  { original := ⟨32247, by norm_num⟩, p := 379993, hp := Block32000.hp379993, r := 62086, t := 4323, hrt := by decide, hc1 := Block32000.hc1379993, hpExp := Block32000.hpExp379993, ht := by decide },
  { original := ⟨32248, by norm_num⟩, p := 379997, hp := Block32000.hp379997, r := 216634, t := 188967, hrt := by decide, hc1 := Block32000.hc1379997, hpExp := Block32000.hpExp379997, ht := by decide },
  { original := ⟨32249, by norm_num⟩, p := 379999, hp := Block32000.hp379999, r := 253447, t := 247049, hrt := by decide, hc1 := Block32000.hc1379999, hpExp := Block32000.hpExp379999, ht := by decide },
  { original := ⟨32250, by norm_num⟩, p := 380041, hp := Block32000.hp380041, r := 27112, t := 361804, hrt := by decide, hc1 := Block32000.hc1380041, hpExp := Block32000.hpExp380041, ht := by decide },
  { original := ⟨32251, by norm_num⟩, p := 380047, hp := Block32000.hp380047, r := 176755, t := 260157, hrt := by decide, hc1 := Block32000.hc1380047, hpExp := Block32000.hpExp380047, ht := by decide },
  { original := ⟨32252, by norm_num⟩, p := 380117, hp := Block32000.hp380117, r := 350088, t := 342390, hrt := by decide, hc1 := Block32000.hc1380117, hpExp := Block32000.hpExp380117, ht := by decide },
  { original := ⟨32253, by norm_num⟩, p := 380179, hp := Block32000.hp380179, r := 261657, t := 289983, hrt := by decide, hc1 := Block32000.hc1380179, hpExp := Block32000.hpExp380179, ht := by decide },
  { original := ⟨32254, by norm_num⟩, p := 380189, hp := Block32000.hp380189, r := 59990, t := 252657, hrt := by decide, hc1 := Block32000.hc1380189, hpExp := Block32000.hpExp380189, ht := by decide },
  { original := ⟨32255, by norm_num⟩, p := 380197, hp := Block32000.hp380197, r := 341252, t := 193613, hrt := by decide, hc1 := Block32000.hc1380197, hpExp := Block32000.hpExp380197, ht := by decide },
  { original := ⟨32256, by norm_num⟩, p := 380203, hp := Block32000.hp380203, r := 302593, t := 41751, hrt := by decide, hc1 := Block32000.hc1380203, hpExp := Block32000.hpExp380203, ht := by decide },
  { original := ⟨32257, by norm_num⟩, p := 380207, hp := Block32000.hp380207, r := 143270, t := 306836, hrt := by decide, hc1 := Block32000.hc1380207, hpExp := Block32000.hpExp380207, ht := by decide },
  { original := ⟨32258, by norm_num⟩, p := 380231, hp := Block32000.hp380231, r := 76213, t := 267191, hrt := by decide, hc1 := Block32000.hc1380231, hpExp := Block32000.hpExp380231, ht := by decide },
  { original := ⟨32259, by norm_num⟩, p := 380231, hp := Block32000.hp380231, r := 279758, t := 275900, hrt := by decide, hc1 := Block32000.hc1380231, hpExp := Block32000.hpExp380231, ht := by decide },
  { original := ⟨32260, by norm_num⟩, p := 380231, hp := Block32000.hp380231, r := 332337, t := 217371, hrt := by decide, hc1 := Block32000.hc1380231, hpExp := Block32000.hpExp380231, ht := by decide },
  { original := ⟨32261, by norm_num⟩, p := 380251, hp := Block32000.hp380251, r := 76066, t := 138570, hrt := by decide, hc1 := Block32000.hc1380251, hpExp := Block32000.hpExp380251, ht := by decide },
  { original := ⟨32262, by norm_num⟩, p := 380267, hp := Block32000.hp380267, r := 177334, t := 46338, hrt := by decide, hc1 := Block32000.hc1380267, hpExp := Block32000.hpExp380267, ht := by decide },
  { original := ⟨32263, by norm_num⟩, p := 380269, hp := Block32000.hp380269, r := 7350, t := 147065, hrt := by decide, hc1 := Block32000.hc1380269, hpExp := Block32000.hpExp380269, ht := by decide },
  { original := ⟨32264, by norm_num⟩, p := 380291, hp := Block32000.hp380291, r := 291428, t := 265908, hrt := by decide, hc1 := Block32000.hc1380291, hpExp := Block32000.hpExp380291, ht := by decide },
  { original := ⟨32265, by norm_num⟩, p := 380291, hp := Block32000.hp380291, r := 322916, t := 309185, hrt := by decide, hc1 := Block32000.hc1380291, hpExp := Block32000.hpExp380291, ht := by decide },
  { original := ⟨32266, by norm_num⟩, p := 380291, hp := Block32000.hp380291, r := 330025, t := 185489, hrt := by decide, hc1 := Block32000.hc1380291, hpExp := Block32000.hpExp380291, ht := by decide },
  { original := ⟨32267, by norm_num⟩, p := 380299, hp := Block32000.hp380299, r := 98695, t := 108064, hrt := by decide, hc1 := Block32000.hc1380299, hpExp := Block32000.hpExp380299, ht := by decide },
  { original := ⟨32268, by norm_num⟩, p := 380309, hp := Block32000.hp380309, r := 350214, t := 376489, hrt := by decide, hc1 := Block32000.hc1380309, hpExp := Block32000.hpExp380309, ht := by decide },
  { original := ⟨32269, by norm_num⟩, p := 380327, hp := Block32000.hp380327, r := 188375, t := 200750, hrt := by decide, hc1 := Block32000.hc1380327, hpExp := Block32000.hpExp380327, ht := by decide },
  { original := ⟨32270, by norm_num⟩, p := 380377, hp := Block32000.hp380377, r := 297885, t := 349931, hrt := by decide, hc1 := Block32000.hc1380377, hpExp := Block32000.hpExp380377, ht := by decide },
  { original := ⟨32271, by norm_num⟩, p := 380447, hp := Block32000.hp380447, r := 60923, t := 261204, hrt := by decide, hc1 := Block32000.hc1380447, hpExp := Block32000.hpExp380447, ht := by decide },
  { original := ⟨32272, by norm_num⟩, p := 380447, hp := Block32000.hp380447, r := 70711, t := 267250, hrt := by decide, hc1 := Block32000.hc1380447, hpExp := Block32000.hpExp380447, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime32000 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert32000 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert32000_original : CertSeq 32000 cert32000 := by intro i; fin_cases i <;> rfl

theorem cert32000_rawRoot (i : Fin 256) : rawEval (cert32000 i).p (cert32000 i).r = 0 := by
  exact cert_rawRoot (cert32000 i)

@[simp] theorem prime32000_absNorm (i : Fin 256) :
    (prime32000 i).asIdeal.absNorm = (cert32000 i).p := by
  simp [prime32000]

@[simp] theorem prime32000_inertiaDeg (i : Fin 256) :
    (prime32000 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime32000]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert32000_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert32000_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime32000_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime32000_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
