import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block65280
theorem hp821057 : Nat.Prime 821057 := by norm_num
theorem hc1821057 : (K28Cubic.c1 : ZMod 821057) ≠ 0 := by decide
theorem hpExp821057 : ¬ 821057 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 821057 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp821069 : Nat.Prime 821069 := by norm_num
theorem hc1821069 : (K28Cubic.c1 : ZMod 821069) ≠ 0 := by decide
theorem hpExp821069 : ¬ 821069 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 821069 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp821081 : Nat.Prime 821081 := by norm_num
theorem hc1821081 : (K28Cubic.c1 : ZMod 821081) ≠ 0 := by decide
theorem hpExp821081 : ¬ 821081 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 821081 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp821099 : Nat.Prime 821099 := by norm_num
theorem hc1821099 : (K28Cubic.c1 : ZMod 821099) ≠ 0 := by decide
theorem hpExp821099 : ¬ 821099 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 821099 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp821101 : Nat.Prime 821101 := by norm_num
theorem hc1821101 : (K28Cubic.c1 : ZMod 821101) ≠ 0 := by decide
theorem hpExp821101 : ¬ 821101 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 821101 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp821113 : Nat.Prime 821113 := by norm_num
theorem hc1821113 : (K28Cubic.c1 : ZMod 821113) ≠ 0 := by decide
theorem hpExp821113 : ¬ 821113 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 821113 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp821131 : Nat.Prime 821131 := by norm_num
theorem hc1821131 : (K28Cubic.c1 : ZMod 821131) ≠ 0 := by decide
theorem hpExp821131 : ¬ 821131 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 821131 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp821147 : Nat.Prime 821147 := by norm_num
theorem hc1821147 : (K28Cubic.c1 : ZMod 821147) ≠ 0 := by decide
theorem hpExp821147 : ¬ 821147 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 821147 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp821153 : Nat.Prime 821153 := by norm_num
theorem hc1821153 : (K28Cubic.c1 : ZMod 821153) ≠ 0 := by decide
theorem hpExp821153 : ¬ 821153 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 821153 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp821167 : Nat.Prime 821167 := by norm_num
theorem hc1821167 : (K28Cubic.c1 : ZMod 821167) ≠ 0 := by decide
theorem hpExp821167 : ¬ 821167 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 821167 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp821173 : Nat.Prime 821173 := by norm_num
theorem hc1821173 : (K28Cubic.c1 : ZMod 821173) ≠ 0 := by decide
theorem hpExp821173 : ¬ 821173 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 821173 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp821207 : Nat.Prime 821207 := by norm_num
theorem hc1821207 : (K28Cubic.c1 : ZMod 821207) ≠ 0 := by decide
theorem hpExp821207 : ¬ 821207 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 821207 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp821209 : Nat.Prime 821209 := by norm_num
theorem hc1821209 : (K28Cubic.c1 : ZMod 821209) ≠ 0 := by decide
theorem hpExp821209 : ¬ 821209 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 821209 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp821263 : Nat.Prime 821263 := by norm_num
theorem hc1821263 : (K28Cubic.c1 : ZMod 821263) ≠ 0 := by decide
theorem hpExp821263 : ¬ 821263 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 821263 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp821281 : Nat.Prime 821281 := by norm_num
theorem hc1821281 : (K28Cubic.c1 : ZMod 821281) ≠ 0 := by decide
theorem hpExp821281 : ¬ 821281 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 821281 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp821291 : Nat.Prime 821291 := by norm_num
theorem hc1821291 : (K28Cubic.c1 : ZMod 821291) ≠ 0 := by decide
theorem hpExp821291 : ¬ 821291 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 821291 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp821297 : Nat.Prime 821297 := by norm_num
theorem hc1821297 : (K28Cubic.c1 : ZMod 821297) ≠ 0 := by decide
theorem hpExp821297 : ¬ 821297 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 821297 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp821333 : Nat.Prime 821333 := by norm_num
theorem hc1821333 : (K28Cubic.c1 : ZMod 821333) ≠ 0 := by decide
theorem hpExp821333 : ¬ 821333 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 821333 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp821383 : Nat.Prime 821383 := by norm_num
theorem hc1821383 : (K28Cubic.c1 : ZMod 821383) ≠ 0 := by decide
theorem hpExp821383 : ¬ 821383 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 821383 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp821449 : Nat.Prime 821449 := by norm_num
theorem hc1821449 : (K28Cubic.c1 : ZMod 821449) ≠ 0 := by decide
theorem hpExp821449 : ¬ 821449 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 821449 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp821459 : Nat.Prime 821459 := by norm_num
theorem hc1821459 : (K28Cubic.c1 : ZMod 821459) ≠ 0 := by decide
theorem hpExp821459 : ¬ 821459 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 821459 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp821461 : Nat.Prime 821461 := by norm_num
theorem hc1821461 : (K28Cubic.c1 : ZMod 821461) ≠ 0 := by decide
theorem hpExp821461 : ¬ 821461 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 821461 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp821467 : Nat.Prime 821467 := by norm_num
theorem hc1821467 : (K28Cubic.c1 : ZMod 821467) ≠ 0 := by decide
theorem hpExp821467 : ¬ 821467 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 821467 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp821477 : Nat.Prime 821477 := by norm_num
theorem hc1821477 : (K28Cubic.c1 : ZMod 821477) ≠ 0 := by decide
theorem hpExp821477 : ¬ 821477 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 821477 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp821479 : Nat.Prime 821479 := by norm_num
theorem hc1821479 : (K28Cubic.c1 : ZMod 821479) ≠ 0 := by decide
theorem hpExp821479 : ¬ 821479 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 821479 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp821489 : Nat.Prime 821489 := by norm_num
theorem hc1821489 : (K28Cubic.c1 : ZMod 821489) ≠ 0 := by decide
theorem hpExp821489 : ¬ 821489 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 821489 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp821507 : Nat.Prime 821507 := by norm_num
theorem hc1821507 : (K28Cubic.c1 : ZMod 821507) ≠ 0 := by decide
theorem hpExp821507 : ¬ 821507 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 821507 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp821519 : Nat.Prime 821519 := by norm_num
theorem hc1821519 : (K28Cubic.c1 : ZMod 821519) ≠ 0 := by decide
theorem hpExp821519 : ¬ 821519 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 821519 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp821551 : Nat.Prime 821551 := by norm_num
theorem hc1821551 : (K28Cubic.c1 : ZMod 821551) ≠ 0 := by decide
theorem hpExp821551 : ¬ 821551 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 821551 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp821573 : Nat.Prime 821573 := by norm_num
theorem hc1821573 : (K28Cubic.c1 : ZMod 821573) ≠ 0 := by decide
theorem hpExp821573 : ¬ 821573 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 821573 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp821641 : Nat.Prime 821641 := by norm_num
theorem hc1821641 : (K28Cubic.c1 : ZMod 821641) ≠ 0 := by decide
theorem hpExp821641 : ¬ 821641 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 821641 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp821647 : Nat.Prime 821647 := by norm_num
theorem hc1821647 : (K28Cubic.c1 : ZMod 821647) ≠ 0 := by decide
theorem hpExp821647 : ¬ 821647 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 821647 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp821651 : Nat.Prime 821651 := by norm_num
theorem hc1821651 : (K28Cubic.c1 : ZMod 821651) ≠ 0 := by decide
theorem hpExp821651 : ¬ 821651 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 821651 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp821663 : Nat.Prime 821663 := by norm_num
theorem hc1821663 : (K28Cubic.c1 : ZMod 821663) ≠ 0 := by decide
theorem hpExp821663 : ¬ 821663 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 821663 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp821741 : Nat.Prime 821741 := by norm_num
theorem hc1821741 : (K28Cubic.c1 : ZMod 821741) ≠ 0 := by decide
theorem hpExp821741 : ¬ 821741 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 821741 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp821753 : Nat.Prime 821753 := by norm_num
theorem hc1821753 : (K28Cubic.c1 : ZMod 821753) ≠ 0 := by decide
theorem hpExp821753 : ¬ 821753 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 821753 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp821759 : Nat.Prime 821759 := by norm_num
theorem hc1821759 : (K28Cubic.c1 : ZMod 821759) ≠ 0 := by decide
theorem hpExp821759 : ¬ 821759 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 821759 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp821801 : Nat.Prime 821801 := by norm_num
theorem hc1821801 : (K28Cubic.c1 : ZMod 821801) ≠ 0 := by decide
theorem hpExp821801 : ¬ 821801 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 821801 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp821803 : Nat.Prime 821803 := by norm_num
theorem hc1821803 : (K28Cubic.c1 : ZMod 821803) ≠ 0 := by decide
theorem hpExp821803 : ¬ 821803 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 821803 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp821809 : Nat.Prime 821809 := by norm_num
theorem hc1821809 : (K28Cubic.c1 : ZMod 821809) ≠ 0 := by decide
theorem hpExp821809 : ¬ 821809 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 821809 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp821819 : Nat.Prime 821819 := by norm_num
theorem hc1821819 : (K28Cubic.c1 : ZMod 821819) ≠ 0 := by decide
theorem hpExp821819 : ¬ 821819 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 821819 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp821827 : Nat.Prime 821827 := by norm_num
theorem hc1821827 : (K28Cubic.c1 : ZMod 821827) ≠ 0 := by decide
theorem hpExp821827 : ¬ 821827 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 821827 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp821833 : Nat.Prime 821833 := by norm_num
theorem hc1821833 : (K28Cubic.c1 : ZMod 821833) ≠ 0 := by decide
theorem hpExp821833 : ¬ 821833 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 821833 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp821857 : Nat.Prime 821857 := by norm_num
theorem hc1821857 : (K28Cubic.c1 : ZMod 821857) ≠ 0 := by decide
theorem hpExp821857 : ¬ 821857 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 821857 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp821861 : Nat.Prime 821861 := by norm_num
theorem hc1821861 : (K28Cubic.c1 : ZMod 821861) ≠ 0 := by decide
theorem hpExp821861 : ¬ 821861 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 821861 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp821879 : Nat.Prime 821879 := by norm_num
theorem hc1821879 : (K28Cubic.c1 : ZMod 821879) ≠ 0 := by decide
theorem hpExp821879 : ¬ 821879 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 821879 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp821911 : Nat.Prime 821911 := by norm_num
theorem hc1821911 : (K28Cubic.c1 : ZMod 821911) ≠ 0 := by decide
theorem hpExp821911 : ¬ 821911 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 821911 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp821941 : Nat.Prime 821941 := by norm_num
theorem hc1821941 : (K28Cubic.c1 : ZMod 821941) ≠ 0 := by decide
theorem hpExp821941 : ¬ 821941 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 821941 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp821971 : Nat.Prime 821971 := by norm_num
theorem hc1821971 : (K28Cubic.c1 : ZMod 821971) ≠ 0 := by decide
theorem hpExp821971 : ¬ 821971 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 821971 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp822007 : Nat.Prime 822007 := by norm_num
theorem hc1822007 : (K28Cubic.c1 : ZMod 822007) ≠ 0 := by decide
theorem hpExp822007 : ¬ 822007 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 822007 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp822011 : Nat.Prime 822011 := by norm_num
theorem hc1822011 : (K28Cubic.c1 : ZMod 822011) ≠ 0 := by decide
theorem hpExp822011 : ¬ 822011 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 822011 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp822013 : Nat.Prime 822013 := by norm_num
theorem hc1822013 : (K28Cubic.c1 : ZMod 822013) ≠ 0 := by decide
theorem hpExp822013 : ¬ 822013 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 822013 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp822037 : Nat.Prime 822037 := by norm_num
theorem hc1822037 : (K28Cubic.c1 : ZMod 822037) ≠ 0 := by decide
theorem hpExp822037 : ¬ 822037 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 822037 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp822049 : Nat.Prime 822049 := by norm_num
theorem hc1822049 : (K28Cubic.c1 : ZMod 822049) ≠ 0 := by decide
theorem hpExp822049 : ¬ 822049 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 822049 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp822067 : Nat.Prime 822067 := by norm_num
theorem hc1822067 : (K28Cubic.c1 : ZMod 822067) ≠ 0 := by decide
theorem hpExp822067 : ¬ 822067 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 822067 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp822079 : Nat.Prime 822079 := by norm_num
theorem hc1822079 : (K28Cubic.c1 : ZMod 822079) ≠ 0 := by decide
theorem hpExp822079 : ¬ 822079 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 822079 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp822131 : Nat.Prime 822131 := by norm_num
theorem hc1822131 : (K28Cubic.c1 : ZMod 822131) ≠ 0 := by decide
theorem hpExp822131 : ¬ 822131 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 822131 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp822161 : Nat.Prime 822161 := by norm_num
theorem hc1822161 : (K28Cubic.c1 : ZMod 822161) ≠ 0 := by decide
theorem hpExp822161 : ¬ 822161 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 822161 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp822169 : Nat.Prime 822169 := by norm_num
theorem hc1822169 : (K28Cubic.c1 : ZMod 822169) ≠ 0 := by decide
theorem hpExp822169 : ¬ 822169 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 822169 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp822191 : Nat.Prime 822191 := by norm_num
theorem hc1822191 : (K28Cubic.c1 : ZMod 822191) ≠ 0 := by decide
theorem hpExp822191 : ¬ 822191 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 822191 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp822223 : Nat.Prime 822223 := by norm_num
theorem hc1822223 : (K28Cubic.c1 : ZMod 822223) ≠ 0 := by decide
theorem hpExp822223 : ¬ 822223 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 822223 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp822229 : Nat.Prime 822229 := by norm_num
theorem hc1822229 : (K28Cubic.c1 : ZMod 822229) ≠ 0 := by decide
theorem hpExp822229 : ¬ 822229 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 822229 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp822233 : Nat.Prime 822233 := by norm_num
theorem hc1822233 : (K28Cubic.c1 : ZMod 822233) ≠ 0 := by decide
theorem hpExp822233 : ¬ 822233 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 822233 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp822253 : Nat.Prime 822253 := by norm_num
theorem hc1822253 : (K28Cubic.c1 : ZMod 822253) ≠ 0 := by decide
theorem hpExp822253 : ¬ 822253 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 822253 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp822259 : Nat.Prime 822259 := by norm_num
theorem hc1822259 : (K28Cubic.c1 : ZMod 822259) ≠ 0 := by decide
theorem hpExp822259 : ¬ 822259 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 822259 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp822277 : Nat.Prime 822277 := by norm_num
theorem hc1822277 : (K28Cubic.c1 : ZMod 822277) ≠ 0 := by decide
theorem hpExp822277 : ¬ 822277 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 822277 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp822313 : Nat.Prime 822313 := by norm_num
theorem hc1822313 : (K28Cubic.c1 : ZMod 822313) ≠ 0 := by decide
theorem hpExp822313 : ¬ 822313 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 822313 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp822329 : Nat.Prime 822329 := by norm_num
theorem hc1822329 : (K28Cubic.c1 : ZMod 822329) ≠ 0 := by decide
theorem hpExp822329 : ¬ 822329 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 822329 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp822347 : Nat.Prime 822347 := by norm_num
theorem hc1822347 : (K28Cubic.c1 : ZMod 822347) ≠ 0 := by decide
theorem hpExp822347 : ¬ 822347 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 822347 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp822361 : Nat.Prime 822361 := by norm_num
theorem hc1822361 : (K28Cubic.c1 : ZMod 822361) ≠ 0 := by decide
theorem hpExp822361 : ¬ 822361 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 822361 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp822379 : Nat.Prime 822379 := by norm_num
theorem hc1822379 : (K28Cubic.c1 : ZMod 822379) ≠ 0 := by decide
theorem hpExp822379 : ¬ 822379 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 822379 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp822383 : Nat.Prime 822383 := by norm_num
theorem hc1822383 : (K28Cubic.c1 : ZMod 822383) ≠ 0 := by decide
theorem hpExp822383 : ¬ 822383 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 822383 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp822391 : Nat.Prime 822391 := by norm_num
theorem hc1822391 : (K28Cubic.c1 : ZMod 822391) ≠ 0 := by decide
theorem hpExp822391 : ¬ 822391 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 822391 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp822433 : Nat.Prime 822433 := by norm_num
theorem hc1822433 : (K28Cubic.c1 : ZMod 822433) ≠ 0 := by decide
theorem hpExp822433 : ¬ 822433 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 822433 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp822517 : Nat.Prime 822517 := by norm_num
theorem hc1822517 : (K28Cubic.c1 : ZMod 822517) ≠ 0 := by decide
theorem hpExp822517 : ¬ 822517 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 822517 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp822541 : Nat.Prime 822541 := by norm_num
theorem hc1822541 : (K28Cubic.c1 : ZMod 822541) ≠ 0 := by decide
theorem hpExp822541 : ¬ 822541 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 822541 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp822551 : Nat.Prime 822551 := by norm_num
theorem hc1822551 : (K28Cubic.c1 : ZMod 822551) ≠ 0 := by decide
theorem hpExp822551 : ¬ 822551 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 822551 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp822571 : Nat.Prime 822571 := by norm_num
theorem hc1822571 : (K28Cubic.c1 : ZMod 822571) ≠ 0 := by decide
theorem hpExp822571 : ¬ 822571 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 822571 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp822587 : Nat.Prime 822587 := by norm_num
theorem hc1822587 : (K28Cubic.c1 : ZMod 822587) ≠ 0 := by decide
theorem hpExp822587 : ¬ 822587 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 822587 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp822589 : Nat.Prime 822589 := by norm_num
theorem hc1822589 : (K28Cubic.c1 : ZMod 822589) ≠ 0 := by decide
theorem hpExp822589 : ¬ 822589 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 822589 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp822599 : Nat.Prime 822599 := by norm_num
theorem hc1822599 : (K28Cubic.c1 : ZMod 822599) ≠ 0 := by decide
theorem hpExp822599 : ¬ 822599 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 822599 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp822607 : Nat.Prime 822607 := by norm_num
theorem hc1822607 : (K28Cubic.c1 : ZMod 822607) ≠ 0 := by decide
theorem hpExp822607 : ¬ 822607 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 822607 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp822611 : Nat.Prime 822611 := by norm_num
theorem hc1822611 : (K28Cubic.c1 : ZMod 822611) ≠ 0 := by decide
theorem hpExp822611 : ¬ 822611 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 822611 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp822631 : Nat.Prime 822631 := by norm_num
theorem hc1822631 : (K28Cubic.c1 : ZMod 822631) ≠ 0 := by decide
theorem hpExp822631 : ¬ 822631 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 822631 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp822667 : Nat.Prime 822667 := by norm_num
theorem hc1822667 : (K28Cubic.c1 : ZMod 822667) ≠ 0 := by decide
theorem hpExp822667 : ¬ 822667 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 822667 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp822671 : Nat.Prime 822671 := by norm_num
theorem hc1822671 : (K28Cubic.c1 : ZMod 822671) ≠ 0 := by decide
theorem hpExp822671 : ¬ 822671 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 822671 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp822673 : Nat.Prime 822673 := by norm_num
theorem hc1822673 : (K28Cubic.c1 : ZMod 822673) ≠ 0 := by decide
theorem hpExp822673 : ¬ 822673 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 822673 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp822683 : Nat.Prime 822683 := by norm_num
theorem hc1822683 : (K28Cubic.c1 : ZMod 822683) ≠ 0 := by decide
theorem hpExp822683 : ¬ 822683 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 822683 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp822697 : Nat.Prime 822697 := by norm_num
theorem hc1822697 : (K28Cubic.c1 : ZMod 822697) ≠ 0 := by decide
theorem hpExp822697 : ¬ 822697 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 822697 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp822721 : Nat.Prime 822721 := by norm_num
theorem hc1822721 : (K28Cubic.c1 : ZMod 822721) ≠ 0 := by decide
theorem hpExp822721 : ¬ 822721 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 822721 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp822727 : Nat.Prime 822727 := by norm_num
theorem hc1822727 : (K28Cubic.c1 : ZMod 822727) ≠ 0 := by decide
theorem hpExp822727 : ¬ 822727 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 822727 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp822761 : Nat.Prime 822761 := by norm_num
theorem hc1822761 : (K28Cubic.c1 : ZMod 822761) ≠ 0 := by decide
theorem hpExp822761 : ¬ 822761 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 822761 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp822791 : Nat.Prime 822791 := by norm_num
theorem hc1822791 : (K28Cubic.c1 : ZMod 822791) ≠ 0 := by decide
theorem hpExp822791 : ¬ 822791 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 822791 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp822803 : Nat.Prime 822803 := by norm_num
theorem hc1822803 : (K28Cubic.c1 : ZMod 822803) ≠ 0 := by decide
theorem hpExp822803 : ¬ 822803 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 822803 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp822823 : Nat.Prime 822823 := by norm_num
theorem hc1822823 : (K28Cubic.c1 : ZMod 822823) ≠ 0 := by decide
theorem hpExp822823 : ¬ 822823 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 822823 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp822839 : Nat.Prime 822839 := by norm_num
theorem hc1822839 : (K28Cubic.c1 : ZMod 822839) ≠ 0 := by decide
theorem hpExp822839 : ¬ 822839 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 822839 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp822853 : Nat.Prime 822853 := by norm_num
theorem hc1822853 : (K28Cubic.c1 : ZMod 822853) ≠ 0 := by decide
theorem hpExp822853 : ¬ 822853 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 822853 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp822881 : Nat.Prime 822881 := by norm_num
theorem hc1822881 : (K28Cubic.c1 : ZMod 822881) ≠ 0 := by decide
theorem hpExp822881 : ¬ 822881 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 822881 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp822907 : Nat.Prime 822907 := by norm_num
theorem hc1822907 : (K28Cubic.c1 : ZMod 822907) ≠ 0 := by decide
theorem hpExp822907 : ¬ 822907 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 822907 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp822949 : Nat.Prime 822949 := by norm_num
theorem hc1822949 : (K28Cubic.c1 : ZMod 822949) ≠ 0 := by decide
theorem hpExp822949 : ¬ 822949 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 822949 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp822971 : Nat.Prime 822971 := by norm_num
theorem hc1822971 : (K28Cubic.c1 : ZMod 822971) ≠ 0 := by decide
theorem hpExp822971 : ¬ 822971 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 822971 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp822973 : Nat.Prime 822973 := by norm_num
theorem hc1822973 : (K28Cubic.c1 : ZMod 822973) ≠ 0 := by decide
theorem hpExp822973 : ¬ 822973 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 822973 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp822989 : Nat.Prime 822989 := by norm_num
theorem hc1822989 : (K28Cubic.c1 : ZMod 822989) ≠ 0 := by decide
theorem hpExp822989 : ¬ 822989 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 822989 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp823001 : Nat.Prime 823001 := by norm_num
theorem hc1823001 : (K28Cubic.c1 : ZMod 823001) ≠ 0 := by decide
theorem hpExp823001 : ¬ 823001 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 823001 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp823013 : Nat.Prime 823013 := by norm_num
theorem hc1823013 : (K28Cubic.c1 : ZMod 823013) ≠ 0 := by decide
theorem hpExp823013 : ¬ 823013 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 823013 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp823033 : Nat.Prime 823033 := by norm_num
theorem hc1823033 : (K28Cubic.c1 : ZMod 823033) ≠ 0 := by decide
theorem hpExp823033 : ¬ 823033 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 823033 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp823051 : Nat.Prime 823051 := by norm_num
theorem hc1823051 : (K28Cubic.c1 : ZMod 823051) ≠ 0 := by decide
theorem hpExp823051 : ¬ 823051 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 823051 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp823127 : Nat.Prime 823127 := by norm_num
theorem hc1823127 : (K28Cubic.c1 : ZMod 823127) ≠ 0 := by decide
theorem hpExp823127 : ¬ 823127 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 823127 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp823169 : Nat.Prime 823169 := by norm_num
theorem hc1823169 : (K28Cubic.c1 : ZMod 823169) ≠ 0 := by decide
theorem hpExp823169 : ¬ 823169 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 823169 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp823177 : Nat.Prime 823177 := by norm_num
theorem hc1823177 : (K28Cubic.c1 : ZMod 823177) ≠ 0 := by decide
theorem hpExp823177 : ¬ 823177 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 823177 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp823183 : Nat.Prime 823183 := by norm_num
theorem hc1823183 : (K28Cubic.c1 : ZMod 823183) ≠ 0 := by decide
theorem hpExp823183 : ¬ 823183 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 823183 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp823201 : Nat.Prime 823201 := by norm_num
theorem hc1823201 : (K28Cubic.c1 : ZMod 823201) ≠ 0 := by decide
theorem hpExp823201 : ¬ 823201 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 823201 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp823231 : Nat.Prime 823231 := by norm_num
theorem hc1823231 : (K28Cubic.c1 : ZMod 823231) ≠ 0 := by decide
theorem hpExp823231 : ¬ 823231 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 823231 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp823237 : Nat.Prime 823237 := by norm_num
theorem hc1823237 : (K28Cubic.c1 : ZMod 823237) ≠ 0 := by decide
theorem hpExp823237 : ¬ 823237 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 823237 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp823243 : Nat.Prime 823243 := by norm_num
theorem hc1823243 : (K28Cubic.c1 : ZMod 823243) ≠ 0 := by decide
theorem hpExp823243 : ¬ 823243 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 823243 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp823261 : Nat.Prime 823261 := by norm_num
theorem hc1823261 : (K28Cubic.c1 : ZMod 823261) ≠ 0 := by decide
theorem hpExp823261 : ¬ 823261 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 823261 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp823271 : Nat.Prime 823271 := by norm_num
theorem hc1823271 : (K28Cubic.c1 : ZMod 823271) ≠ 0 := by decide
theorem hpExp823271 : ¬ 823271 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 823271 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp823283 : Nat.Prime 823283 := by norm_num
theorem hc1823283 : (K28Cubic.c1 : ZMod 823283) ≠ 0 := by decide
theorem hpExp823283 : ¬ 823283 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 823283 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp823309 : Nat.Prime 823309 := by norm_num
theorem hc1823309 : (K28Cubic.c1 : ZMod 823309) ≠ 0 := by decide
theorem hpExp823309 : ¬ 823309 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 823309 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp823337 : Nat.Prime 823337 := by norm_num
theorem hc1823337 : (K28Cubic.c1 : ZMod 823337) ≠ 0 := by decide
theorem hpExp823337 : ¬ 823337 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 823337 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp823349 : Nat.Prime 823349 := by norm_num
theorem hc1823349 : (K28Cubic.c1 : ZMod 823349) ≠ 0 := by decide
theorem hpExp823349 : ¬ 823349 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 823349 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp823351 : Nat.Prime 823351 := by norm_num
theorem hc1823351 : (K28Cubic.c1 : ZMod 823351) ≠ 0 := by decide
theorem hpExp823351 : ¬ 823351 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 823351 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp823357 : Nat.Prime 823357 := by norm_num
theorem hc1823357 : (K28Cubic.c1 : ZMod 823357) ≠ 0 := by decide
theorem hpExp823357 : ¬ 823357 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 823357 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp823373 : Nat.Prime 823373 := by norm_num
theorem hc1823373 : (K28Cubic.c1 : ZMod 823373) ≠ 0 := by decide
theorem hpExp823373 : ¬ 823373 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 823373 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp823399 : Nat.Prime 823399 := by norm_num
theorem hc1823399 : (K28Cubic.c1 : ZMod 823399) ≠ 0 := by decide
theorem hpExp823399 : ¬ 823399 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 823399 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp823481 : Nat.Prime 823481 := by norm_num
theorem hc1823481 : (K28Cubic.c1 : ZMod 823481) ≠ 0 := by decide
theorem hpExp823481 : ¬ 823481 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 823481 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp823483 : Nat.Prime 823483 := by norm_num
theorem hc1823483 : (K28Cubic.c1 : ZMod 823483) ≠ 0 := by decide
theorem hpExp823483 : ¬ 823483 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 823483 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp823489 : Nat.Prime 823489 := by norm_num
theorem hc1823489 : (K28Cubic.c1 : ZMod 823489) ≠ 0 := by decide
theorem hpExp823489 : ¬ 823489 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 823489 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp823499 : Nat.Prime 823499 := by norm_num
theorem hc1823499 : (K28Cubic.c1 : ZMod 823499) ≠ 0 := by decide
theorem hpExp823499 : ¬ 823499 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 823499 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp823519 : Nat.Prime 823519 := by norm_num
theorem hc1823519 : (K28Cubic.c1 : ZMod 823519) ≠ 0 := by decide
theorem hpExp823519 : ¬ 823519 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 823519 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp823541 : Nat.Prime 823541 := by norm_num
theorem hc1823541 : (K28Cubic.c1 : ZMod 823541) ≠ 0 := by decide
theorem hpExp823541 : ¬ 823541 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 823541 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp823547 : Nat.Prime 823547 := by norm_num
theorem hc1823547 : (K28Cubic.c1 : ZMod 823547) ≠ 0 := by decide
theorem hpExp823547 : ¬ 823547 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 823547 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp823553 : Nat.Prime 823553 := by norm_num
theorem hc1823553 : (K28Cubic.c1 : ZMod 823553) ≠ 0 := by decide
theorem hpExp823553 : ¬ 823553 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 823553 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp823573 : Nat.Prime 823573 := by norm_num
theorem hc1823573 : (K28Cubic.c1 : ZMod 823573) ≠ 0 := by decide
theorem hpExp823573 : ¬ 823573 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 823573 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp823591 : Nat.Prime 823591 := by norm_num
theorem hc1823591 : (K28Cubic.c1 : ZMod 823591) ≠ 0 := by decide
theorem hpExp823591 : ¬ 823591 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 823591 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp823601 : Nat.Prime 823601 := by norm_num
theorem hc1823601 : (K28Cubic.c1 : ZMod 823601) ≠ 0 := by decide
theorem hpExp823601 : ¬ 823601 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 823601 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp823637 : Nat.Prime 823637 := by norm_num
theorem hc1823637 : (K28Cubic.c1 : ZMod 823637) ≠ 0 := by decide
theorem hpExp823637 : ¬ 823637 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 823637 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp823651 : Nat.Prime 823651 := by norm_num
theorem hc1823651 : (K28Cubic.c1 : ZMod 823651) ≠ 0 := by decide
theorem hpExp823651 : ¬ 823651 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 823651 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp823663 : Nat.Prime 823663 := by norm_num
theorem hc1823663 : (K28Cubic.c1 : ZMod 823663) ≠ 0 := by decide
theorem hpExp823663 : ¬ 823663 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 823663 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp823679 : Nat.Prime 823679 := by norm_num
theorem hc1823679 : (K28Cubic.c1 : ZMod 823679) ≠ 0 := by decide
theorem hpExp823679 : ¬ 823679 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 823679 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp823709 : Nat.Prime 823709 := by norm_num
theorem hc1823709 : (K28Cubic.c1 : ZMod 823709) ≠ 0 := by decide
theorem hpExp823709 : ¬ 823709 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 823709 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp823721 : Nat.Prime 823721 := by norm_num
theorem hc1823721 : (K28Cubic.c1 : ZMod 823721) ≠ 0 := by decide
theorem hpExp823721 : ¬ 823721 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 823721 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp823723 : Nat.Prime 823723 := by norm_num
theorem hc1823723 : (K28Cubic.c1 : ZMod 823723) ≠ 0 := by decide
theorem hpExp823723 : ¬ 823723 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 823723 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp823747 : Nat.Prime 823747 := by norm_num
theorem hc1823747 : (K28Cubic.c1 : ZMod 823747) ≠ 0 := by decide
theorem hpExp823747 : ¬ 823747 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 823747 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp823759 : Nat.Prime 823759 := by norm_num
theorem hc1823759 : (K28Cubic.c1 : ZMod 823759) ≠ 0 := by decide
theorem hpExp823759 : ¬ 823759 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 823759 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp823777 : Nat.Prime 823777 := by norm_num
theorem hc1823777 : (K28Cubic.c1 : ZMod 823777) ≠ 0 := by decide
theorem hpExp823777 : ¬ 823777 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 823777 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp823787 : Nat.Prime 823787 := by norm_num
theorem hc1823787 : (K28Cubic.c1 : ZMod 823787) ≠ 0 := by decide
theorem hpExp823787 : ¬ 823787 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 823787 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp823789 : Nat.Prime 823789 := by norm_num
theorem hc1823789 : (K28Cubic.c1 : ZMod 823789) ≠ 0 := by decide
theorem hpExp823789 : ¬ 823789 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 823789 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp823819 : Nat.Prime 823819 := by norm_num
theorem hc1823819 : (K28Cubic.c1 : ZMod 823819) ≠ 0 := by decide
theorem hpExp823819 : ¬ 823819 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 823819 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp823831 : Nat.Prime 823831 := by norm_num
theorem hc1823831 : (K28Cubic.c1 : ZMod 823831) ≠ 0 := by decide
theorem hpExp823831 : ¬ 823831 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 823831 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp823841 : Nat.Prime 823841 := by norm_num
theorem hc1823841 : (K28Cubic.c1 : ZMod 823841) ≠ 0 := by decide
theorem hpExp823841 : ¬ 823841 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 823841 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp823843 : Nat.Prime 823843 := by norm_num
theorem hc1823843 : (K28Cubic.c1 : ZMod 823843) ≠ 0 := by decide
theorem hpExp823843 : ¬ 823843 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 823843 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp823903 : Nat.Prime 823903 := by norm_num
theorem hc1823903 : (K28Cubic.c1 : ZMod 823903) ≠ 0 := by decide
theorem hpExp823903 : ¬ 823903 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 823903 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp823913 : Nat.Prime 823913 := by norm_num
theorem hc1823913 : (K28Cubic.c1 : ZMod 823913) ≠ 0 := by decide
theorem hpExp823913 : ¬ 823913 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 823913 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp823967 : Nat.Prime 823967 := by norm_num
theorem hc1823967 : (K28Cubic.c1 : ZMod 823967) ≠ 0 := by decide
theorem hpExp823967 : ¬ 823967 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 823967 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp823969 : Nat.Prime 823969 := by norm_num
theorem hc1823969 : (K28Cubic.c1 : ZMod 823969) ≠ 0 := by decide
theorem hpExp823969 : ¬ 823969 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 823969 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp823981 : Nat.Prime 823981 := by norm_num
theorem hc1823981 : (K28Cubic.c1 : ZMod 823981) ≠ 0 := by decide
theorem hpExp823981 : ¬ 823981 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 823981 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp823993 : Nat.Prime 823993 := by norm_num
theorem hc1823993 : (K28Cubic.c1 : ZMod 823993) ≠ 0 := by decide
theorem hpExp823993 : ¬ 823993 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 823993 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp824017 : Nat.Prime 824017 := by norm_num
theorem hc1824017 : (K28Cubic.c1 : ZMod 824017) ≠ 0 := by decide
theorem hpExp824017 : ¬ 824017 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 824017 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp824029 : Nat.Prime 824029 := by norm_num
theorem hc1824029 : (K28Cubic.c1 : ZMod 824029) ≠ 0 := by decide
theorem hpExp824029 : ¬ 824029 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 824029 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block65280

/-- Raw-root certificates 65280 through 65535; original columns are stored explicitly. -/
def cert65280 : Fin 256 → RootCert := ![
  { original := ⟨65297, by norm_num⟩, p := 821057, hp := Block65280.hp821057, r := 408385, t := 693606, hrt := by decide, hc1 := Block65280.hc1821057, hpExp := Block65280.hpExp821057, ht := by decide },
  { original := ⟨65298, by norm_num⟩, p := 821069, hp := Block65280.hp821069, r := 785767, t := 400967, hrt := by decide, hc1 := Block65280.hc1821069, hpExp := Block65280.hpExp821069, ht := by decide },
  { original := ⟨65299, by norm_num⟩, p := 821081, hp := Block65280.hp821081, r := 83417, t := 358937, hrt := by decide, hc1 := Block65280.hc1821081, hpExp := Block65280.hpExp821081, ht := by decide },
  { original := ⟨65300, by norm_num⟩, p := 821099, hp := Block65280.hp821099, r := 389158, t := 43421, hrt := by decide, hc1 := Block65280.hc1821099, hpExp := Block65280.hpExp821099, ht := by decide },
  { original := ⟨65301, by norm_num⟩, p := 821101, hp := Block65280.hp821101, r := 152809, t := 668105, hrt := by decide, hc1 := Block65280.hc1821101, hpExp := Block65280.hpExp821101, ht := by decide },
  { original := ⟨65302, by norm_num⟩, p := 821101, hp := Block65280.hp821101, r := 323028, t := 775968, hrt := by decide, hc1 := Block65280.hc1821101, hpExp := Block65280.hpExp821101, ht := by decide },
  { original := ⟨65303, by norm_num⟩, p := 821101, hp := Block65280.hp821101, r := 396843, t := 198129, hrt := by decide, hc1 := Block65280.hc1821101, hpExp := Block65280.hpExp821101, ht := by decide },
  { original := ⟨65304, by norm_num⟩, p := 821113, hp := Block65280.hp821113, r := 145877, t := 546576, hrt := by decide, hc1 := Block65280.hc1821113, hpExp := Block65280.hpExp821113, ht := by decide },
  { original := ⟨65305, by norm_num⟩, p := 821113, hp := Block65280.hp821113, r := 617983, t := 142868, hrt := by decide, hc1 := Block65280.hc1821113, hpExp := Block65280.hpExp821113, ht := by decide },
  { original := ⟨65306, by norm_num⟩, p := 821113, hp := Block65280.hp821113, r := 638430, t := 131669, hrt := by decide, hc1 := Block65280.hc1821113, hpExp := Block65280.hpExp821113, ht := by decide },
  { original := ⟨65307, by norm_num⟩, p := 821131, hp := Block65280.hp821131, r := 342367, t := 461861, hrt := by decide, hc1 := Block65280.hc1821131, hpExp := Block65280.hpExp821131, ht := by decide },
  { original := ⟨65308, by norm_num⟩, p := 821147, hp := Block65280.hp821147, r := 510114, t := 106051, hrt := by decide, hc1 := Block65280.hc1821147, hpExp := Block65280.hpExp821147, ht := by decide },
  { original := ⟨65309, by norm_num⟩, p := 821153, hp := Block65280.hp821153, r := 786519, t := 597510, hrt := by decide, hc1 := Block65280.hc1821153, hpExp := Block65280.hpExp821153, ht := by decide },
  { original := ⟨65310, by norm_num⟩, p := 821167, hp := Block65280.hp821167, r := 102356, t := 88857, hrt := by decide, hc1 := Block65280.hc1821167, hpExp := Block65280.hpExp821167, ht := by decide },
  { original := ⟨65311, by norm_num⟩, p := 821167, hp := Block65280.hp821167, r := 409377, t := 318684, hrt := by decide, hc1 := Block65280.hc1821167, hpExp := Block65280.hpExp821167, ht := by decide },
  { original := ⟨65312, by norm_num⟩, p := 821167, hp := Block65280.hp821167, r := 732779, t := 413626, hrt := by decide, hc1 := Block65280.hc1821167, hpExp := Block65280.hpExp821167, ht := by decide },
  { original := ⟨65313, by norm_num⟩, p := 821173, hp := Block65280.hp821173, r := 652649, t := 367453, hrt := by decide, hc1 := Block65280.hc1821173, hpExp := Block65280.hpExp821173, ht := by decide },
  { original := ⟨65314, by norm_num⟩, p := 821207, hp := Block65280.hp821207, r := 35522, t := 297387, hrt := by decide, hc1 := Block65280.hc1821207, hpExp := Block65280.hpExp821207, ht := by decide },
  { original := ⟨65315, by norm_num⟩, p := 821207, hp := Block65280.hp821207, r := 292932, t := 740292, hrt := by decide, hc1 := Block65280.hc1821207, hpExp := Block65280.hpExp821207, ht := by decide },
  { original := ⟨65316, by norm_num⟩, p := 821207, hp := Block65280.hp821207, r := 494429, t := 604735, hrt := by decide, hc1 := Block65280.hc1821207, hpExp := Block65280.hpExp821207, ht := by decide },
  { original := ⟨65317, by norm_num⟩, p := 821209, hp := Block65280.hp821209, r := 161321, t := 655565, hrt := by decide, hc1 := Block65280.hc1821209, hpExp := Block65280.hpExp821209, ht := by decide },
  { original := ⟨65318, by norm_num⟩, p := 821209, hp := Block65280.hp821209, r := 216095, t := 45073, hrt := by decide, hc1 := Block65280.hc1821209, hpExp := Block65280.hpExp821209, ht := by decide },
  { original := ⟨65319, by norm_num⟩, p := 821209, hp := Block65280.hp821209, r := 674402, t := 120571, hrt := by decide, hc1 := Block65280.hc1821209, hpExp := Block65280.hpExp821209, ht := by decide },
  { original := ⟨65320, by norm_num⟩, p := 821263, hp := Block65280.hp821263, r := 219119, t := 792839, hrt := by decide, hc1 := Block65280.hc1821263, hpExp := Block65280.hpExp821263, ht := by decide },
  { original := ⟨65321, by norm_num⟩, p := 821281, hp := Block65280.hp821281, r := 191824, t := 627228, hrt := by decide, hc1 := Block65280.hc1821281, hpExp := Block65280.hpExp821281, ht := by decide },
  { original := ⟨65322, by norm_num⟩, p := 821291, hp := Block65280.hp821291, r := 71091, t := 171439, hrt := by decide, hc1 := Block65280.hc1821291, hpExp := Block65280.hpExp821291, ht := by decide },
  { original := ⟨65323, by norm_num⟩, p := 821291, hp := Block65280.hp821291, r := 330621, t := 137092, hrt := by decide, hc1 := Block65280.hc1821291, hpExp := Block65280.hpExp821291, ht := by decide },
  { original := ⟨65324, by norm_num⟩, p := 821291, hp := Block65280.hp821291, r := 611988, t := 512760, hrt := by decide, hc1 := Block65280.hc1821291, hpExp := Block65280.hpExp821291, ht := by decide },
  { original := ⟨65325, by norm_num⟩, p := 821297, hp := Block65280.hp821297, r := 514020, t := 602193, hrt := by decide, hc1 := Block65280.hc1821297, hpExp := Block65280.hpExp821297, ht := by decide },
  { original := ⟨65326, by norm_num⟩, p := 821333, hp := Block65280.hp821333, r := 641009, t := 405076, hrt := by decide, hc1 := Block65280.hc1821333, hpExp := Block65280.hpExp821333, ht := by decide },
  { original := ⟨65327, by norm_num⟩, p := 821383, hp := Block65280.hp821383, r := 353356, t := 718546, hrt := by decide, hc1 := Block65280.hc1821383, hpExp := Block65280.hpExp821383, ht := by decide },
  { original := ⟨65328, by norm_num⟩, p := 821449, hp := Block65280.hp821449, r := 595073, t := 544532, hrt := by decide, hc1 := Block65280.hc1821449, hpExp := Block65280.hpExp821449, ht := by decide },
  { original := ⟨65329, by norm_num⟩, p := 821459, hp := Block65280.hp821459, r := 573172, t := 109733, hrt := by decide, hc1 := Block65280.hc1821459, hpExp := Block65280.hpExp821459, ht := by decide },
  { original := ⟨65330, by norm_num⟩, p := 821461, hp := Block65280.hp821461, r := 532784, t := 2243, hrt := by decide, hc1 := Block65280.hc1821461, hpExp := Block65280.hpExp821461, ht := by decide },
  { original := ⟨65331, by norm_num⟩, p := 821467, hp := Block65280.hp821467, r := 127679, t := 367868, hrt := by decide, hc1 := Block65280.hc1821467, hpExp := Block65280.hpExp821467, ht := by decide },
  { original := ⟨65332, by norm_num⟩, p := 821477, hp := Block65280.hp821477, r := 51097, t := 689799, hrt := by decide, hc1 := Block65280.hc1821477, hpExp := Block65280.hpExp821477, ht := by decide },
  { original := ⟨65333, by norm_num⟩, p := 821477, hp := Block65280.hp821477, r := 548540, t := 533681, hrt := by decide, hc1 := Block65280.hc1821477, hpExp := Block65280.hpExp821477, ht := by decide },
  { original := ⟨65334, by norm_num⟩, p := 821477, hp := Block65280.hp821477, r := 588450, t := 419474, hrt := by decide, hc1 := Block65280.hc1821477, hpExp := Block65280.hpExp821477, ht := by decide },
  { original := ⟨65335, by norm_num⟩, p := 821479, hp := Block65280.hp821479, r := 91196, t := 658532, hrt := by decide, hc1 := Block65280.hc1821479, hpExp := Block65280.hpExp821479, ht := by decide },
  { original := ⟨65336, by norm_num⟩, p := 821489, hp := Block65280.hp821489, r := 507792, t := 593996, hrt := by decide, hc1 := Block65280.hc1821489, hpExp := Block65280.hpExp821489, ht := by decide },
  { original := ⟨65337, by norm_num⟩, p := 821507, hp := Block65280.hp821507, r := 57036, t := 185072, hrt := by decide, hc1 := Block65280.hc1821507, hpExp := Block65280.hpExp821507, ht := by decide },
  { original := ⟨65338, by norm_num⟩, p := 821507, hp := Block65280.hp821507, r := 619052, t := 763281, hrt := by decide, hc1 := Block65280.hc1821507, hpExp := Block65280.hpExp821507, ht := by decide },
  { original := ⟨65339, by norm_num⟩, p := 821507, hp := Block65280.hp821507, r := 651409, t := 694661, hrt := by decide, hc1 := Block65280.hc1821507, hpExp := Block65280.hpExp821507, ht := by decide },
  { original := ⟨65340, by norm_num⟩, p := 821519, hp := Block65280.hp821519, r := 288223, t := 436833, hrt := by decide, hc1 := Block65280.hc1821519, hpExp := Block65280.hpExp821519, ht := by decide },
  { original := ⟨65341, by norm_num⟩, p := 821551, hp := Block65280.hp821551, r := 163395, t := 806187, hrt := by decide, hc1 := Block65280.hc1821551, hpExp := Block65280.hpExp821551, ht := by decide },
  { original := ⟨65342, by norm_num⟩, p := 821551, hp := Block65280.hp821551, r := 311773, t := 602166, hrt := by decide, hc1 := Block65280.hc1821551, hpExp := Block65280.hpExp821551, ht := by decide },
  { original := ⟨65343, by norm_num⟩, p := 821551, hp := Block65280.hp821551, r := 809546, t := 234749, hrt := by decide, hc1 := Block65280.hc1821551, hpExp := Block65280.hpExp821551, ht := by decide },
  { original := ⟨65344, by norm_num⟩, p := 821573, hp := Block65280.hp821573, r := 41425, t := 385538, hrt := by decide, hc1 := Block65280.hc1821573, hpExp := Block65280.hpExp821573, ht := by decide },
  { original := ⟨65345, by norm_num⟩, p := 821573, hp := Block65280.hp821573, r := 170544, t := 232838, hrt := by decide, hc1 := Block65280.hc1821573, hpExp := Block65280.hpExp821573, ht := by decide },
  { original := ⟨65346, by norm_num⟩, p := 821573, hp := Block65280.hp821573, r := 704461, t := 203197, hrt := by decide, hc1 := Block65280.hc1821573, hpExp := Block65280.hpExp821573, ht := by decide },
  { original := ⟨65347, by norm_num⟩, p := 821641, hp := Block65280.hp821641, r := 587052, t := 229776, hrt := by decide, hc1 := Block65280.hc1821641, hpExp := Block65280.hpExp821641, ht := by decide },
  { original := ⟨65348, by norm_num⟩, p := 821647, hp := Block65280.hp821647, r := 585043, t := 238365, hrt := by decide, hc1 := Block65280.hc1821647, hpExp := Block65280.hpExp821647, ht := by decide },
  { original := ⟨65349, by norm_num⟩, p := 821651, hp := Block65280.hp821651, r := 756952, t := 68204, hrt := by decide, hc1 := Block65280.hc1821651, hpExp := Block65280.hpExp821651, ht := by decide },
  { original := ⟨65350, by norm_num⟩, p := 821663, hp := Block65280.hp821663, r := 6579, t := 609798, hrt := by decide, hc1 := Block65280.hc1821663, hpExp := Block65280.hpExp821663, ht := by decide },
  { original := ⟨65351, by norm_num⟩, p := 821663, hp := Block65280.hp821663, r := 109300, t := 789804, hrt := by decide, hc1 := Block65280.hc1821663, hpExp := Block65280.hpExp821663, ht := by decide },
  { original := ⟨65352, by norm_num⟩, p := 821663, hp := Block65280.hp821663, r := 455114, t := 243724, hrt := by decide, hc1 := Block65280.hc1821663, hpExp := Block65280.hpExp821663, ht := by decide },
  { original := ⟨65353, by norm_num⟩, p := 821741, hp := Block65280.hp821741, r := 78440, t := 349523, hrt := by decide, hc1 := Block65280.hc1821741, hpExp := Block65280.hpExp821741, ht := by decide },
  { original := ⟨65354, by norm_num⟩, p := 821753, hp := Block65280.hp821753, r := 323989, t := 294991, hrt := by decide, hc1 := Block65280.hc1821753, hpExp := Block65280.hpExp821753, ht := by decide },
  { original := ⟨65355, by norm_num⟩, p := 821759, hp := Block65280.hp821759, r := 272463, t := 565658, hrt := by decide, hc1 := Block65280.hc1821759, hpExp := Block65280.hpExp821759, ht := by decide },
  { original := ⟨65356, by norm_num⟩, p := 821801, hp := Block65280.hp821801, r := 336401, t := 314841, hrt := by decide, hc1 := Block65280.hc1821801, hpExp := Block65280.hpExp821801, ht := by decide },
  { original := ⟨65357, by norm_num⟩, p := 821801, hp := Block65280.hp821801, r := 450763, t := 672592, hrt := by decide, hc1 := Block65280.hc1821801, hpExp := Block65280.hpExp821801, ht := by decide },
  { original := ⟨65358, by norm_num⟩, p := 821801, hp := Block65280.hp821801, r := 544462, t := 656169, hrt := by decide, hc1 := Block65280.hc1821801, hpExp := Block65280.hpExp821801, ht := by decide },
  { original := ⟨65359, by norm_num⟩, p := 821803, hp := Block65280.hp821803, r := 775553, t := 335320, hrt := by decide, hc1 := Block65280.hc1821803, hpExp := Block65280.hpExp821803, ht := by decide },
  { original := ⟨65360, by norm_num⟩, p := 821809, hp := Block65280.hp821809, r := 581349, t := 675785, hrt := by decide, hc1 := Block65280.hc1821809, hpExp := Block65280.hpExp821809, ht := by decide },
  { original := ⟨65361, by norm_num⟩, p := 821819, hp := Block65280.hp821819, r := 499771, t := 246894, hrt := by decide, hc1 := Block65280.hc1821819, hpExp := Block65280.hpExp821819, ht := by decide },
  { original := ⟨65362, by norm_num⟩, p := 821819, hp := Block65280.hp821819, r := 533344, t := 801542, hrt := by decide, hc1 := Block65280.hc1821819, hpExp := Block65280.hpExp821819, ht := by decide },
  { original := ⟨65363, by norm_num⟩, p := 821819, hp := Block65280.hp821819, r := 754067, t := 595202, hrt := by decide, hc1 := Block65280.hc1821819, hpExp := Block65280.hpExp821819, ht := by decide },
  { original := ⟨65364, by norm_num⟩, p := 821827, hp := Block65280.hp821827, r := 499484, t := 384472, hrt := by decide, hc1 := Block65280.hc1821827, hpExp := Block65280.hpExp821827, ht := by decide },
  { original := ⟨65365, by norm_num⟩, p := 821833, hp := Block65280.hp821833, r := 2945, t := 76214, hrt := by decide, hc1 := Block65280.hc1821833, hpExp := Block65280.hpExp821833, ht := by decide },
  { original := ⟨65366, by norm_num⟩, p := 821857, hp := Block65280.hp821857, r := 28324, t := 768095, hrt := by decide, hc1 := Block65280.hc1821857, hpExp := Block65280.hpExp821857, ht := by decide },
  { original := ⟨65367, by norm_num⟩, p := 821857, hp := Block65280.hp821857, r := 334957, t := 147752, hrt := by decide, hc1 := Block65280.hc1821857, hpExp := Block65280.hpExp821857, ht := by decide },
  { original := ⟨65368, by norm_num⟩, p := 821857, hp := Block65280.hp821857, r := 545120, t := 727867, hrt := by decide, hc1 := Block65280.hc1821857, hpExp := Block65280.hpExp821857, ht := by decide },
  { original := ⟨65369, by norm_num⟩, p := 821861, hp := Block65280.hp821861, r := 692717, t := 547576, hrt := by decide, hc1 := Block65280.hc1821861, hpExp := Block65280.hpExp821861, ht := by decide },
  { original := ⟨65370, by norm_num⟩, p := 821879, hp := Block65280.hp821879, r := 71400, t := 441357, hrt := by decide, hc1 := Block65280.hc1821879, hpExp := Block65280.hpExp821879, ht := by decide },
  { original := ⟨65371, by norm_num⟩, p := 821911, hp := Block65280.hp821911, r := 804403, t := 466212, hrt := by decide, hc1 := Block65280.hc1821911, hpExp := Block65280.hpExp821911, ht := by decide },
  { original := ⟨65372, by norm_num⟩, p := 821941, hp := Block65280.hp821941, r := 169360, t := 93951, hrt := by decide, hc1 := Block65280.hc1821941, hpExp := Block65280.hpExp821941, ht := by decide },
  { original := ⟨65373, by norm_num⟩, p := 821971, hp := Block65280.hp821971, r := 271938, t := 20952, hrt := by decide, hc1 := Block65280.hc1821971, hpExp := Block65280.hpExp821971, ht := by decide },
  { original := ⟨65374, by norm_num⟩, p := 822007, hp := Block65280.hp822007, r := 61138, t := 42390, hrt := by decide, hc1 := Block65280.hc1822007, hpExp := Block65280.hpExp822007, ht := by decide },
  { original := ⟨65375, by norm_num⟩, p := 822007, hp := Block65280.hp822007, r := 362191, t := 259282, hrt := by decide, hc1 := Block65280.hc1822007, hpExp := Block65280.hpExp822007, ht := by decide },
  { original := ⟨65376, by norm_num⟩, p := 822007, hp := Block65280.hp822007, r := 713948, t := 520335, hrt := by decide, hc1 := Block65280.hc1822007, hpExp := Block65280.hpExp822007, ht := by decide },
  { original := ⟨65377, by norm_num⟩, p := 822011, hp := Block65280.hp822011, r := 700595, t := 237418, hrt := by decide, hc1 := Block65280.hc1822011, hpExp := Block65280.hpExp822011, ht := by decide },
  { original := ⟨65378, by norm_num⟩, p := 822013, hp := Block65280.hp822013, r := 307889, t := 176062, hrt := by decide, hc1 := Block65280.hc1822013, hpExp := Block65280.hpExp822013, ht := by decide },
  { original := ⟨65379, by norm_num⟩, p := 822013, hp := Block65280.hp822013, r := 675128, t := 58437, hrt := by decide, hc1 := Block65280.hc1822013, hpExp := Block65280.hpExp822013, ht := by decide },
  { original := ⟨65380, by norm_num⟩, p := 822013, hp := Block65280.hp822013, r := 818655, t := 587514, hrt := by decide, hc1 := Block65280.hc1822013, hpExp := Block65280.hpExp822013, ht := by decide },
  { original := ⟨65381, by norm_num⟩, p := 822037, hp := Block65280.hp822037, r := 103220, t := 328685, hrt := by decide, hc1 := Block65280.hc1822037, hpExp := Block65280.hpExp822037, ht := by decide },
  { original := ⟨65382, by norm_num⟩, p := 822049, hp := Block65280.hp822049, r := 235370, t := 778886, hrt := by decide, hc1 := Block65280.hc1822049, hpExp := Block65280.hpExp822049, ht := by decide },
  { original := ⟨65383, by norm_num⟩, p := 822067, hp := Block65280.hp822067, r := 353045, t := 28436, hrt := by decide, hc1 := Block65280.hc1822067, hpExp := Block65280.hpExp822067, ht := by decide },
  { original := ⟨65384, by norm_num⟩, p := 822067, hp := Block65280.hp822067, r := 715170, t := 563610, hrt := by decide, hc1 := Block65280.hc1822067, hpExp := Block65280.hpExp822067, ht := by decide },
  { original := ⟨65385, by norm_num⟩, p := 822067, hp := Block65280.hp822067, r := 779687, t := 230021, hrt := by decide, hc1 := Block65280.hc1822067, hpExp := Block65280.hpExp822067, ht := by decide },
  { original := ⟨65386, by norm_num⟩, p := 822079, hp := Block65280.hp822079, r := 170266, t := 85787, hrt := by decide, hc1 := Block65280.hc1822079, hpExp := Block65280.hpExp822079, ht := by decide },
  { original := ⟨65387, by norm_num⟩, p := 822079, hp := Block65280.hp822079, r := 203559, t := 686540, hrt := by decide, hc1 := Block65280.hc1822079, hpExp := Block65280.hpExp822079, ht := by decide },
  { original := ⟨65388, by norm_num⟩, p := 822079, hp := Block65280.hp822079, r := 485347, t := 49752, hrt := by decide, hc1 := Block65280.hc1822079, hpExp := Block65280.hpExp822079, ht := by decide },
  { original := ⟨65389, by norm_num⟩, p := 822131, hp := Block65280.hp822131, r := 275690, t := 572014, hrt := by decide, hc1 := Block65280.hc1822131, hpExp := Block65280.hpExp822131, ht := by decide },
  { original := ⟨65390, by norm_num⟩, p := 822161, hp := Block65280.hp822161, r := 487914, t := 36084, hrt := by decide, hc1 := Block65280.hc1822161, hpExp := Block65280.hpExp822161, ht := by decide },
  { original := ⟨65391, by norm_num⟩, p := 822169, hp := Block65280.hp822169, r := 693087, t := 695474, hrt := by decide, hc1 := Block65280.hc1822169, hpExp := Block65280.hpExp822169, ht := by decide },
  { original := ⟨65392, by norm_num⟩, p := 822191, hp := Block65280.hp822191, r := 28965, t := 373809, hrt := by decide, hc1 := Block65280.hc1822191, hpExp := Block65280.hpExp822191, ht := by decide },
  { original := ⟨65393, by norm_num⟩, p := 822223, hp := Block65280.hp822223, r := 651735, t := 233804, hrt := by decide, hc1 := Block65280.hc1822223, hpExp := Block65280.hpExp822223, ht := by decide },
  { original := ⟨65394, by norm_num⟩, p := 822229, hp := Block65280.hp822229, r := 104868, t := 204353, hrt := by decide, hc1 := Block65280.hc1822229, hpExp := Block65280.hpExp822229, ht := by decide },
  { original := ⟨65395, by norm_num⟩, p := 822229, hp := Block65280.hp822229, r := 333521, t := 170156, hrt := by decide, hc1 := Block65280.hc1822229, hpExp := Block65280.hpExp822229, ht := by decide },
  { original := ⟨65396, by norm_num⟩, p := 822229, hp := Block65280.hp822229, r := 703375, t := 447720, hrt := by decide, hc1 := Block65280.hc1822229, hpExp := Block65280.hpExp822229, ht := by decide },
  { original := ⟨65397, by norm_num⟩, p := 822233, hp := Block65280.hp822233, r := 716376, t := 386330, hrt := by decide, hc1 := Block65280.hc1822233, hpExp := Block65280.hpExp822233, ht := by decide },
  { original := ⟨65398, by norm_num⟩, p := 822253, hp := Block65280.hp822253, r := 12890, t := 123800, hrt := by decide, hc1 := Block65280.hc1822253, hpExp := Block65280.hpExp822253, ht := by decide },
  { original := ⟨65399, by norm_num⟩, p := 822253, hp := Block65280.hp822253, r := 268860, t := 77806, hrt := by decide, hc1 := Block65280.hc1822253, hpExp := Block65280.hpExp822253, ht := by decide },
  { original := ⟨65400, by norm_num⟩, p := 822253, hp := Block65280.hp822253, r := 340653, t := 620647, hrt := by decide, hc1 := Block65280.hc1822253, hpExp := Block65280.hpExp822253, ht := by decide },
  { original := ⟨65401, by norm_num⟩, p := 822259, hp := Block65280.hp822259, r := 524231, t := 164005, hrt := by decide, hc1 := Block65280.hc1822259, hpExp := Block65280.hpExp822259, ht := by decide },
  { original := ⟨65402, by norm_num⟩, p := 822277, hp := Block65280.hp822277, r := 675231, t := 755673, hrt := by decide, hc1 := Block65280.hc1822277, hpExp := Block65280.hpExp822277, ht := by decide },
  { original := ⟨65403, by norm_num⟩, p := 822313, hp := Block65280.hp822313, r := 726040, t := 82806, hrt := by decide, hc1 := Block65280.hc1822313, hpExp := Block65280.hpExp822313, ht := by decide },
  { original := ⟨65404, by norm_num⟩, p := 822329, hp := Block65280.hp822329, r := 733748, t := 68093, hrt := by decide, hc1 := Block65280.hc1822329, hpExp := Block65280.hpExp822329, ht := by decide },
  { original := ⟨65405, by norm_num⟩, p := 822347, hp := Block65280.hp822347, r := 209586, t := 43391, hrt := by decide, hc1 := Block65280.hc1822347, hpExp := Block65280.hpExp822347, ht := by decide },
  { original := ⟨65406, by norm_num⟩, p := 822361, hp := Block65280.hp822361, r := 80764, t := 613203, hrt := by decide, hc1 := Block65280.hc1822361, hpExp := Block65280.hpExp822361, ht := by decide },
  { original := ⟨65407, by norm_num⟩, p := 822361, hp := Block65280.hp822361, r := 468289, t := 453153, hrt := by decide, hc1 := Block65280.hc1822361, hpExp := Block65280.hpExp822361, ht := by decide },
  { original := ⟨65408, by norm_num⟩, p := 822361, hp := Block65280.hp822361, r := 813677, t := 578366, hrt := by decide, hc1 := Block65280.hc1822361, hpExp := Block65280.hpExp822361, ht := by decide },
  { original := ⟨65409, by norm_num⟩, p := 822379, hp := Block65280.hp822379, r := 36627, t := 257570, hrt := by decide, hc1 := Block65280.hc1822379, hpExp := Block65280.hpExp822379, ht := by decide },
  { original := ⟨65410, by norm_num⟩, p := 822383, hp := Block65280.hp822383, r := 296037, t := 803402, hrt := by decide, hc1 := Block65280.hc1822383, hpExp := Block65280.hpExp822383, ht := by decide },
  { original := ⟨65411, by norm_num⟩, p := 822383, hp := Block65280.hp822383, r := 473155, t := 535696, hrt := by decide, hc1 := Block65280.hc1822383, hpExp := Block65280.hpExp822383, ht := by decide },
  { original := ⟨65412, by norm_num⟩, p := 822383, hp := Block65280.hp822383, r := 498958, t := 305668, hrt := by decide, hc1 := Block65280.hc1822383, hpExp := Block65280.hpExp822383, ht := by decide },
  { original := ⟨65413, by norm_num⟩, p := 822391, hp := Block65280.hp822391, r := 167547, t := 246139, hrt := by decide, hc1 := Block65280.hc1822391, hpExp := Block65280.hpExp822391, ht := by decide },
  { original := ⟨65414, by norm_num⟩, p := 822433, hp := Block65280.hp822433, r := 501715, t := 122657, hrt := by decide, hc1 := Block65280.hc1822433, hpExp := Block65280.hpExp822433, ht := by decide },
  { original := ⟨65415, by norm_num⟩, p := 822517, hp := Block65280.hp822517, r := 217348, t := 501676, hrt := by decide, hc1 := Block65280.hc1822517, hpExp := Block65280.hpExp822517, ht := by decide },
  { original := ⟨65416, by norm_num⟩, p := 822541, hp := Block65280.hp822541, r := 340805, t := 722995, hrt := by decide, hc1 := Block65280.hc1822541, hpExp := Block65280.hpExp822541, ht := by decide },
  { original := ⟨65417, by norm_num⟩, p := 822541, hp := Block65280.hp822541, r := 457404, t := 27198, hrt := by decide, hc1 := Block65280.hc1822541, hpExp := Block65280.hpExp822541, ht := by decide },
  { original := ⟨65418, by norm_num⟩, p := 822541, hp := Block65280.hp822541, r := 760024, t := 72348, hrt := by decide, hc1 := Block65280.hc1822541, hpExp := Block65280.hpExp822541, ht := by decide },
  { original := ⟨65419, by norm_num⟩, p := 822551, hp := Block65280.hp822551, r := 752548, t := 92435, hrt := by decide, hc1 := Block65280.hc1822551, hpExp := Block65280.hpExp822551, ht := by decide },
  { original := ⟨65420, by norm_num⟩, p := 822571, hp := Block65280.hp822571, r := 813157, t := 10106, hrt := by decide, hc1 := Block65280.hc1822571, hpExp := Block65280.hpExp822571, ht := by decide },
  { original := ⟨65421, by norm_num⟩, p := 822587, hp := Block65280.hp822587, r := 77624, t := 466069, hrt := by decide, hc1 := Block65280.hc1822587, hpExp := Block65280.hpExp822587, ht := by decide },
  { original := ⟨65422, by norm_num⟩, p := 822587, hp := Block65280.hp822587, r := 471692, t := 355916, hrt := by decide, hc1 := Block65280.hc1822587, hpExp := Block65280.hpExp822587, ht := by decide },
  { original := ⟨65423, by norm_num⟩, p := 822587, hp := Block65280.hp822587, r := 527076, t := 602, hrt := by decide, hc1 := Block65280.hc1822587, hpExp := Block65280.hpExp822587, ht := by decide },
  { original := ⟨65424, by norm_num⟩, p := 822589, hp := Block65280.hp822589, r := 245789, t := 47842, hrt := by decide, hc1 := Block65280.hc1822589, hpExp := Block65280.hpExp822589, ht := by decide },
  { original := ⟨65425, by norm_num⟩, p := 822599, hp := Block65280.hp822599, r := 311661, t := 168888, hrt := by decide, hc1 := Block65280.hc1822599, hpExp := Block65280.hpExp822599, ht := by decide },
  { original := ⟨65426, by norm_num⟩, p := 822607, hp := Block65280.hp822607, r := 24351, t := 655520, hrt := by decide, hc1 := Block65280.hc1822607, hpExp := Block65280.hpExp822607, ht := by decide },
  { original := ⟨65427, by norm_num⟩, p := 822607, hp := Block65280.hp822607, r := 307889, t := 90108, hrt := by decide, hc1 := Block65280.hc1822607, hpExp := Block65280.hpExp822607, ht := by decide },
  { original := ⟨65428, by norm_num⟩, p := 822607, hp := Block65280.hp822607, r := 471888, t := 76979, hrt := by decide, hc1 := Block65280.hc1822607, hpExp := Block65280.hpExp822607, ht := by decide },
  { original := ⟨65429, by norm_num⟩, p := 822611, hp := Block65280.hp822611, r := 65755, t := 100101, hrt := by decide, hc1 := Block65280.hc1822611, hpExp := Block65280.hpExp822611, ht := by decide },
  { original := ⟨65430, by norm_num⟩, p := 822611, hp := Block65280.hp822611, r := 395165, t := 397669, hrt := by decide, hc1 := Block65280.hc1822611, hpExp := Block65280.hpExp822611, ht := by decide },
  { original := ⟨65431, by norm_num⟩, p := 822611, hp := Block65280.hp822611, r := 441244, t := 324841, hrt := by decide, hc1 := Block65280.hc1822611, hpExp := Block65280.hpExp822611, ht := by decide },
  { original := ⟨65432, by norm_num⟩, p := 822631, hp := Block65280.hp822631, r := 797255, t := 424816, hrt := by decide, hc1 := Block65280.hc1822631, hpExp := Block65280.hpExp822631, ht := by decide },
  { original := ⟨65433, by norm_num⟩, p := 822667, hp := Block65280.hp822667, r := 578465, t := 50420, hrt := by decide, hc1 := Block65280.hc1822667, hpExp := Block65280.hpExp822667, ht := by decide },
  { original := ⟨65434, by norm_num⟩, p := 822671, hp := Block65280.hp822671, r := 265485, t := 297662, hrt := by decide, hc1 := Block65280.hc1822671, hpExp := Block65280.hpExp822671, ht := by decide },
  { original := ⟨65435, by norm_num⟩, p := 822673, hp := Block65280.hp822673, r := 95659, t := 82548, hrt := by decide, hc1 := Block65280.hc1822673, hpExp := Block65280.hpExp822673, ht := by decide },
  { original := ⟨65436, by norm_num⟩, p := 822673, hp := Block65280.hp822673, r := 360802, t := 789656, hrt := by decide, hc1 := Block65280.hc1822673, hpExp := Block65280.hpExp822673, ht := by decide },
  { original := ⟨65437, by norm_num⟩, p := 822673, hp := Block65280.hp822673, r := 433330, t := 773142, hrt := by decide, hc1 := Block65280.hc1822673, hpExp := Block65280.hpExp822673, ht := by decide },
  { original := ⟨65438, by norm_num⟩, p := 822683, hp := Block65280.hp822683, r := 421447, t := 57642, hrt := by decide, hc1 := Block65280.hc1822683, hpExp := Block65280.hpExp822683, ht := by decide },
  { original := ⟨65439, by norm_num⟩, p := 822683, hp := Block65280.hp822683, r := 510938, t := 596624, hrt := by decide, hc1 := Block65280.hc1822683, hpExp := Block65280.hpExp822683, ht := by decide },
  { original := ⟨65440, by norm_num⟩, p := 822683, hp := Block65280.hp822683, r := 816719, t := 168417, hrt := by decide, hc1 := Block65280.hc1822683, hpExp := Block65280.hpExp822683, ht := by decide },
  { original := ⟨65441, by norm_num⟩, p := 822697, hp := Block65280.hp822697, r := 527006, t := 215559, hrt := by decide, hc1 := Block65280.hc1822697, hpExp := Block65280.hpExp822697, ht := by decide },
  { original := ⟨65442, by norm_num⟩, p := 822721, hp := Block65280.hp822721, r := 84121, t := 479065, hrt := by decide, hc1 := Block65280.hc1822721, hpExp := Block65280.hpExp822721, ht := by decide },
  { original := ⟨65443, by norm_num⟩, p := 822721, hp := Block65280.hp822721, r := 96560, t := 624951, hrt := by decide, hc1 := Block65280.hc1822721, hpExp := Block65280.hpExp822721, ht := by decide },
  { original := ⟨65444, by norm_num⟩, p := 822721, hp := Block65280.hp822721, r := 807248, t := 541426, hrt := by decide, hc1 := Block65280.hc1822721, hpExp := Block65280.hpExp822721, ht := by decide },
  { original := ⟨65445, by norm_num⟩, p := 822727, hp := Block65280.hp822727, r := 674505, t := 437060, hrt := by decide, hc1 := Block65280.hc1822727, hpExp := Block65280.hpExp822727, ht := by decide },
  { original := ⟨65446, by norm_num⟩, p := 822761, hp := Block65280.hp822761, r := 740542, t := 349961, hrt := by decide, hc1 := Block65280.hc1822761, hpExp := Block65280.hpExp822761, ht := by decide },
  { original := ⟨65447, by norm_num⟩, p := 822791, hp := Block65280.hp822791, r := 273912, t := 111402, hrt := by decide, hc1 := Block65280.hc1822791, hpExp := Block65280.hpExp822791, ht := by decide },
  { original := ⟨65448, by norm_num⟩, p := 822791, hp := Block65280.hp822791, r := 335749, t := 532863, hrt := by decide, hc1 := Block65280.hc1822791, hpExp := Block65280.hpExp822791, ht := by decide },
  { original := ⟨65449, by norm_num⟩, p := 822791, hp := Block65280.hp822791, r := 506940, t := 178526, hrt := by decide, hc1 := Block65280.hc1822791, hpExp := Block65280.hpExp822791, ht := by decide },
  { original := ⟨65450, by norm_num⟩, p := 822803, hp := Block65280.hp822803, r := 202013, t := 573578, hrt := by decide, hc1 := Block65280.hc1822803, hpExp := Block65280.hpExp822803, ht := by decide },
  { original := ⟨65451, by norm_num⟩, p := 822803, hp := Block65280.hp822803, r := 272161, t := 428647, hrt := by decide, hc1 := Block65280.hc1822803, hpExp := Block65280.hpExp822803, ht := by decide },
  { original := ⟨65452, by norm_num⟩, p := 822803, hp := Block65280.hp822803, r := 538143, t := 643381, hrt := by decide, hc1 := Block65280.hc1822803, hpExp := Block65280.hpExp822803, ht := by decide },
  { original := ⟨65453, by norm_num⟩, p := 822823, hp := Block65280.hp822823, r := 104518, t := 185925, hrt := by decide, hc1 := Block65280.hc1822823, hpExp := Block65280.hpExp822823, ht := by decide },
  { original := ⟨65454, by norm_num⟩, p := 822823, hp := Block65280.hp822823, r := 174768, t := 5726, hrt := by decide, hc1 := Block65280.hc1822823, hpExp := Block65280.hpExp822823, ht := by decide },
  { original := ⟨65455, by norm_num⟩, p := 822823, hp := Block65280.hp822823, r := 604969, t := 631172, hrt := by decide, hc1 := Block65280.hc1822823, hpExp := Block65280.hpExp822823, ht := by decide },
  { original := ⟨65456, by norm_num⟩, p := 822839, hp := Block65280.hp822839, r := 357785, t := 86258, hrt := by decide, hc1 := Block65280.hc1822839, hpExp := Block65280.hpExp822839, ht := by decide },
  { original := ⟨65457, by norm_num⟩, p := 822839, hp := Block65280.hp822839, r := 517660, t := 238068, hrt := by decide, hc1 := Block65280.hc1822839, hpExp := Block65280.hpExp822839, ht := by decide },
  { original := ⟨65458, by norm_num⟩, p := 822839, hp := Block65280.hp822839, r := 809042, t := 498513, hrt := by decide, hc1 := Block65280.hc1822839, hpExp := Block65280.hpExp822839, ht := by decide },
  { original := ⟨65459, by norm_num⟩, p := 822853, hp := Block65280.hp822853, r := 802848, t := 803196, hrt := by decide, hc1 := Block65280.hc1822853, hpExp := Block65280.hpExp822853, ht := by decide },
  { original := ⟨65460, by norm_num⟩, p := 822881, hp := Block65280.hp822881, r := 138179, t := 670011, hrt := by decide, hc1 := Block65280.hc1822881, hpExp := Block65280.hpExp822881, ht := by decide },
  { original := ⟨65461, by norm_num⟩, p := 822881, hp := Block65280.hp822881, r := 402015, t := 189145, hrt := by decide, hc1 := Block65280.hc1822881, hpExp := Block65280.hpExp822881, ht := by decide },
  { original := ⟨65462, by norm_num⟩, p := 822881, hp := Block65280.hp822881, r := 648495, t := 786606, hrt := by decide, hc1 := Block65280.hc1822881, hpExp := Block65280.hpExp822881, ht := by decide },
  { original := ⟨65463, by norm_num⟩, p := 822907, hp := Block65280.hp822907, r := 56764, t := 332829, hrt := by decide, hc1 := Block65280.hc1822907, hpExp := Block65280.hpExp822907, ht := by decide },
  { original := ⟨65464, by norm_num⟩, p := 822949, hp := Block65280.hp822949, r := 470125, t := 456794, hrt := by decide, hc1 := Block65280.hc1822949, hpExp := Block65280.hpExp822949, ht := by decide },
  { original := ⟨65465, by norm_num⟩, p := 822971, hp := Block65280.hp822971, r := 452886, t := 658799, hrt := by decide, hc1 := Block65280.hc1822971, hpExp := Block65280.hpExp822971, ht := by decide },
  { original := ⟨65466, by norm_num⟩, p := 822973, hp := Block65280.hp822973, r := 240838, t := 596370, hrt := by decide, hc1 := Block65280.hc1822973, hpExp := Block65280.hpExp822973, ht := by decide },
  { original := ⟨65467, by norm_num⟩, p := 822973, hp := Block65280.hp822973, r := 592178, t := 88779, hrt := by decide, hc1 := Block65280.hc1822973, hpExp := Block65280.hpExp822973, ht := by decide },
  { original := ⟨65468, by norm_num⟩, p := 822973, hp := Block65280.hp822973, r := 765623, t := 137824, hrt := by decide, hc1 := Block65280.hc1822973, hpExp := Block65280.hpExp822973, ht := by decide },
  { original := ⟨65469, by norm_num⟩, p := 822989, hp := Block65280.hp822989, r := 557408, t := 303448, hrt := by decide, hc1 := Block65280.hc1822989, hpExp := Block65280.hpExp822989, ht := by decide },
  { original := ⟨65470, by norm_num⟩, p := 823001, hp := Block65280.hp823001, r := 719227, t := 11730, hrt := by decide, hc1 := Block65280.hc1823001, hpExp := Block65280.hpExp823001, ht := by decide },
  { original := ⟨65471, by norm_num⟩, p := 823013, hp := Block65280.hp823013, r := 298987, t := 182042, hrt := by decide, hc1 := Block65280.hc1823013, hpExp := Block65280.hpExp823013, ht := by decide },
  { original := ⟨65472, by norm_num⟩, p := 823033, hp := Block65280.hp823033, r := 438242, t := 693011, hrt := by decide, hc1 := Block65280.hc1823033, hpExp := Block65280.hpExp823033, ht := by decide },
  { original := ⟨65473, by norm_num⟩, p := 823051, hp := Block65280.hp823051, r := 743775, t := 5882, hrt := by decide, hc1 := Block65280.hc1823051, hpExp := Block65280.hpExp823051, ht := by decide },
  { original := ⟨65474, by norm_num⟩, p := 823127, hp := Block65280.hp823127, r := 509639, t := 391949, hrt := by decide, hc1 := Block65280.hc1823127, hpExp := Block65280.hpExp823127, ht := by decide },
  { original := ⟨65475, by norm_num⟩, p := 823169, hp := Block65280.hp823169, r := 12621, t := 618256, hrt := by decide, hc1 := Block65280.hc1823169, hpExp := Block65280.hpExp823169, ht := by decide },
  { original := ⟨65476, by norm_num⟩, p := 823169, hp := Block65280.hp823169, r := 346124, t := 581138, hrt := by decide, hc1 := Block65280.hc1823169, hpExp := Block65280.hpExp823169, ht := by decide },
  { original := ⟨65477, by norm_num⟩, p := 823169, hp := Block65280.hp823169, r := 453285, t := 446944, hrt := by decide, hc1 := Block65280.hc1823169, hpExp := Block65280.hpExp823169, ht := by decide },
  { original := ⟨65478, by norm_num⟩, p := 823177, hp := Block65280.hp823177, r := 811494, t := 566965, hrt := by decide, hc1 := Block65280.hc1823177, hpExp := Block65280.hpExp823177, ht := by decide },
  { original := ⟨65479, by norm_num⟩, p := 823183, hp := Block65280.hp823183, r := 475713, t := 345256, hrt := by decide, hc1 := Block65280.hc1823183, hpExp := Block65280.hpExp823183, ht := by decide },
  { original := ⟨65480, by norm_num⟩, p := 823201, hp := Block65280.hp823201, r := 747189, t := 395377, hrt := by decide, hc1 := Block65280.hc1823201, hpExp := Block65280.hpExp823201, ht := by decide },
  { original := ⟨65481, by norm_num⟩, p := 823231, hp := Block65280.hp823231, r := 487921, t := 554096, hrt := by decide, hc1 := Block65280.hc1823231, hpExp := Block65280.hpExp823231, ht := by decide },
  { original := ⟨65482, by norm_num⟩, p := 823231, hp := Block65280.hp823231, r := 690396, t := 656733, hrt := by decide, hc1 := Block65280.hc1823231, hpExp := Block65280.hpExp823231, ht := by decide },
  { original := ⟨65483, by norm_num⟩, p := 823231, hp := Block65280.hp823231, r := 753721, t := 435633, hrt := by decide, hc1 := Block65280.hc1823231, hpExp := Block65280.hpExp823231, ht := by decide },
  { original := ⟨65484, by norm_num⟩, p := 823237, hp := Block65280.hp823237, r := 301499, t := 286424, hrt := by decide, hc1 := Block65280.hc1823237, hpExp := Block65280.hpExp823237, ht := by decide },
  { original := ⟨65485, by norm_num⟩, p := 823243, hp := Block65280.hp823243, r := 224244, t := 576862, hrt := by decide, hc1 := Block65280.hc1823243, hpExp := Block65280.hpExp823243, ht := by decide },
  { original := ⟨65486, by norm_num⟩, p := 823243, hp := Block65280.hp823243, r := 753408, t := 228602, hrt := by decide, hc1 := Block65280.hc1823243, hpExp := Block65280.hpExp823243, ht := by decide },
  { original := ⟨65487, by norm_num⟩, p := 823243, hp := Block65280.hp823243, r := 820941, t := 17779, hrt := by decide, hc1 := Block65280.hc1823243, hpExp := Block65280.hpExp823243, ht := by decide },
  { original := ⟨65488, by norm_num⟩, p := 823261, hp := Block65280.hp823261, r := 220985, t := 367243, hrt := by decide, hc1 := Block65280.hc1823261, hpExp := Block65280.hpExp823261, ht := by decide },
  { original := ⟨65489, by norm_num⟩, p := 823271, hp := Block65280.hp823271, r := 769270, t := 252081, hrt := by decide, hc1 := Block65280.hc1823271, hpExp := Block65280.hpExp823271, ht := by decide },
  { original := ⟨65490, by norm_num⟩, p := 823283, hp := Block65280.hp823283, r := 111937, t := 358078, hrt := by decide, hc1 := Block65280.hc1823283, hpExp := Block65280.hpExp823283, ht := by decide },
  { original := ⟨65491, by norm_num⟩, p := 823309, hp := Block65280.hp823309, r := 11019, t := 301331, hrt := by decide, hc1 := Block65280.hc1823309, hpExp := Block65280.hpExp823309, ht := by decide },
  { original := ⟨65492, by norm_num⟩, p := 823337, hp := Block65280.hp823337, r := 706738, t := 16276, hrt := by decide, hc1 := Block65280.hc1823337, hpExp := Block65280.hpExp823337, ht := by decide },
  { original := ⟨65493, by norm_num⟩, p := 823349, hp := Block65280.hp823349, r := 186553, t := 598341, hrt := by decide, hc1 := Block65280.hc1823349, hpExp := Block65280.hpExp823349, ht := by decide },
  { original := ⟨65494, by norm_num⟩, p := 823351, hp := Block65280.hp823351, r := 143393, t := 24824, hrt := by decide, hc1 := Block65280.hc1823351, hpExp := Block65280.hpExp823351, ht := by decide },
  { original := ⟨65495, by norm_num⟩, p := 823357, hp := Block65280.hp823357, r := 741171, t := 156977, hrt := by decide, hc1 := Block65280.hc1823357, hpExp := Block65280.hpExp823357, ht := by decide },
  { original := ⟨65496, by norm_num⟩, p := 823373, hp := Block65280.hp823373, r := 192852, t := 338071, hrt := by decide, hc1 := Block65280.hc1823373, hpExp := Block65280.hpExp823373, ht := by decide },
  { original := ⟨65497, by norm_num⟩, p := 823399, hp := Block65280.hp823399, r := 287360, t := 580927, hrt := by decide, hc1 := Block65280.hc1823399, hpExp := Block65280.hpExp823399, ht := by decide },
  { original := ⟨65498, by norm_num⟩, p := 823399, hp := Block65280.hp823399, r := 390437, t := 64972, hrt := by decide, hc1 := Block65280.hc1823399, hpExp := Block65280.hpExp823399, ht := by decide },
  { original := ⟨65499, by norm_num⟩, p := 823399, hp := Block65280.hp823399, r := 699274, t := 177500, hrt := by decide, hc1 := Block65280.hc1823399, hpExp := Block65280.hpExp823399, ht := by decide },
  { original := ⟨65500, by norm_num⟩, p := 823481, hp := Block65280.hp823481, r := 426860, t := 557055, hrt := by decide, hc1 := Block65280.hc1823481, hpExp := Block65280.hpExp823481, ht := by decide },
  { original := ⟨65501, by norm_num⟩, p := 823481, hp := Block65280.hp823481, r := 596783, t := 18372, hrt := by decide, hc1 := Block65280.hc1823481, hpExp := Block65280.hpExp823481, ht := by decide },
  { original := ⟨65502, by norm_num⟩, p := 823481, hp := Block65280.hp823481, r := 648188, t := 248054, hrt := by decide, hc1 := Block65280.hc1823481, hpExp := Block65280.hpExp823481, ht := by decide },
  { original := ⟨65503, by norm_num⟩, p := 823483, hp := Block65280.hp823483, r := 92404, t := 62170, hrt := by decide, hc1 := Block65280.hc1823483, hpExp := Block65280.hpExp823483, ht := by decide },
  { original := ⟨65504, by norm_num⟩, p := 823483, hp := Block65280.hp823483, r := 101610, t := 153484, hrt := by decide, hc1 := Block65280.hc1823483, hpExp := Block65280.hpExp823483, ht := by decide },
  { original := ⟨65505, by norm_num⟩, p := 823483, hp := Block65280.hp823483, r := 784692, t := 607829, hrt := by decide, hc1 := Block65280.hc1823483, hpExp := Block65280.hpExp823483, ht := by decide },
  { original := ⟨65506, by norm_num⟩, p := 823489, hp := Block65280.hp823489, r := 473243, t := 481763, hrt := by decide, hc1 := Block65280.hc1823489, hpExp := Block65280.hpExp823489, ht := by decide },
  { original := ⟨65507, by norm_num⟩, p := 823499, hp := Block65280.hp823499, r := 39544, t := 655272, hrt := by decide, hc1 := Block65280.hc1823499, hpExp := Block65280.hpExp823499, ht := by decide },
  { original := ⟨65508, by norm_num⟩, p := 823499, hp := Block65280.hp823499, r := 106598, t := 734776, hrt := by decide, hc1 := Block65280.hc1823499, hpExp := Block65280.hpExp823499, ht := by decide },
  { original := ⟨65509, by norm_num⟩, p := 823499, hp := Block65280.hp823499, r := 428696, t := 256950, hrt := by decide, hc1 := Block65280.hc1823499, hpExp := Block65280.hpExp823499, ht := by decide },
  { original := ⟨65510, by norm_num⟩, p := 823519, hp := Block65280.hp823519, r := 594092, t := 524120, hrt := by decide, hc1 := Block65280.hc1823519, hpExp := Block65280.hpExp823519, ht := by decide },
  { original := ⟨65511, by norm_num⟩, p := 823541, hp := Block65280.hp823541, r := 499075, t := 216926, hrt := by decide, hc1 := Block65280.hc1823541, hpExp := Block65280.hpExp823541, ht := by decide },
  { original := ⟨65512, by norm_num⟩, p := 823547, hp := Block65280.hp823547, r := 675872, t := 301397, hrt := by decide, hc1 := Block65280.hc1823547, hpExp := Block65280.hpExp823547, ht := by decide },
  { original := ⟨65513, by norm_num⟩, p := 823553, hp := Block65280.hp823553, r := 257931, t := 500372, hrt := by decide, hc1 := Block65280.hc1823553, hpExp := Block65280.hpExp823553, ht := by decide },
  { original := ⟨65514, by norm_num⟩, p := 823573, hp := Block65280.hp823573, r := 597452, t := 49451, hrt := by decide, hc1 := Block65280.hc1823573, hpExp := Block65280.hpExp823573, ht := by decide },
  { original := ⟨65515, by norm_num⟩, p := 823591, hp := Block65280.hp823591, r := 242608, t := 494595, hrt := by decide, hc1 := Block65280.hc1823591, hpExp := Block65280.hpExp823591, ht := by decide },
  { original := ⟨65516, by norm_num⟩, p := 823601, hp := Block65280.hp823601, r := 768469, t := 449376, hrt := by decide, hc1 := Block65280.hc1823601, hpExp := Block65280.hpExp823601, ht := by decide },
  { original := ⟨65517, by norm_num⟩, p := 823637, hp := Block65280.hp823637, r := 32271, t := 206679, hrt := by decide, hc1 := Block65280.hc1823637, hpExp := Block65280.hpExp823637, ht := by decide },
  { original := ⟨65518, by norm_num⟩, p := 823637, hp := Block65280.hp823637, r := 540881, t := 39383, hrt := by decide, hc1 := Block65280.hc1823637, hpExp := Block65280.hpExp823637, ht := by decide },
  { original := ⟨65519, by norm_num⟩, p := 823637, hp := Block65280.hp823637, r := 821196, t := 577575, hrt := by decide, hc1 := Block65280.hc1823637, hpExp := Block65280.hpExp823637, ht := by decide },
  { original := ⟨65520, by norm_num⟩, p := 823651, hp := Block65280.hp823651, r := 721012, t := 252719, hrt := by decide, hc1 := Block65280.hc1823651, hpExp := Block65280.hpExp823651, ht := by decide },
  { original := ⟨65521, by norm_num⟩, p := 823663, hp := Block65280.hp823663, r := 179279, t := 770231, hrt := by decide, hc1 := Block65280.hc1823663, hpExp := Block65280.hpExp823663, ht := by decide },
  { original := ⟨65522, by norm_num⟩, p := 823679, hp := Block65280.hp823679, r := 516207, t := 677965, hrt := by decide, hc1 := Block65280.hc1823679, hpExp := Block65280.hpExp823679, ht := by decide },
  { original := ⟨65523, by norm_num⟩, p := 823709, hp := Block65280.hp823709, r := 159916, t := 682473, hrt := by decide, hc1 := Block65280.hc1823709, hpExp := Block65280.hpExp823709, ht := by decide },
  { original := ⟨65524, by norm_num⟩, p := 823721, hp := Block65280.hp823721, r := 678491, t := 394288, hrt := by decide, hc1 := Block65280.hc1823721, hpExp := Block65280.hpExp823721, ht := by decide },
  { original := ⟨65525, by norm_num⟩, p := 823723, hp := Block65280.hp823723, r := 492489, t := 774291, hrt := by decide, hc1 := Block65280.hc1823723, hpExp := Block65280.hpExp823723, ht := by decide },
  { original := ⟨65526, by norm_num⟩, p := 823747, hp := Block65280.hp823747, r := 76812, t := 6772, hrt := by decide, hc1 := Block65280.hc1823747, hpExp := Block65280.hpExp823747, ht := by decide },
  { original := ⟨65527, by norm_num⟩, p := 823759, hp := Block65280.hp823759, r := 320517, t := 476609, hrt := by decide, hc1 := Block65280.hc1823759, hpExp := Block65280.hpExp823759, ht := by decide },
  { original := ⟨65528, by norm_num⟩, p := 823759, hp := Block65280.hp823759, r := 787220, t := 159593, hrt := by decide, hc1 := Block65280.hc1823759, hpExp := Block65280.hpExp823759, ht := by decide },
  { original := ⟨65529, by norm_num⟩, p := 823759, hp := Block65280.hp823759, r := 804601, t := 187557, hrt := by decide, hc1 := Block65280.hc1823759, hpExp := Block65280.hpExp823759, ht := by decide },
  { original := ⟨65530, by norm_num⟩, p := 823777, hp := Block65280.hp823777, r := 138093, t := 107604, hrt := by decide, hc1 := Block65280.hc1823777, hpExp := Block65280.hpExp823777, ht := by decide },
  { original := ⟨65531, by norm_num⟩, p := 823787, hp := Block65280.hp823787, r := 163240, t := 93176, hrt := by decide, hc1 := Block65280.hc1823787, hpExp := Block65280.hpExp823787, ht := by decide },
  { original := ⟨65532, by norm_num⟩, p := 823789, hp := Block65280.hp823789, r := 162566, t := 243132, hrt := by decide, hc1 := Block65280.hc1823789, hpExp := Block65280.hpExp823789, ht := by decide },
  { original := ⟨65533, by norm_num⟩, p := 823789, hp := Block65280.hp823789, r := 545719, t := 283113, hrt := by decide, hc1 := Block65280.hc1823789, hpExp := Block65280.hpExp823789, ht := by decide },
  { original := ⟨65534, by norm_num⟩, p := 823789, hp := Block65280.hp823789, r := 631434, t := 297544, hrt := by decide, hc1 := Block65280.hc1823789, hpExp := Block65280.hpExp823789, ht := by decide },
  { original := ⟨65535, by norm_num⟩, p := 823819, hp := Block65280.hp823819, r := 465307, t := 46381, hrt := by decide, hc1 := Block65280.hc1823819, hpExp := Block65280.hpExp823819, ht := by decide },
  { original := ⟨65536, by norm_num⟩, p := 823831, hp := Block65280.hp823831, r := 296140, t := 126115, hrt := by decide, hc1 := Block65280.hc1823831, hpExp := Block65280.hpExp823831, ht := by decide },
  { original := ⟨65537, by norm_num⟩, p := 823841, hp := Block65280.hp823841, r := 216589, t := 691240, hrt := by decide, hc1 := Block65280.hc1823841, hpExp := Block65280.hpExp823841, ht := by decide },
  { original := ⟨65538, by norm_num⟩, p := 823843, hp := Block65280.hp823843, r := 236235, t := 405786, hrt := by decide, hc1 := Block65280.hc1823843, hpExp := Block65280.hpExp823843, ht := by decide },
  { original := ⟨65539, by norm_num⟩, p := 823843, hp := Block65280.hp823843, r := 340349, t := 255627, hrt := by decide, hc1 := Block65280.hc1823843, hpExp := Block65280.hpExp823843, ht := by decide },
  { original := ⟨65540, by norm_num⟩, p := 823843, hp := Block65280.hp823843, r := 616219, t := 162430, hrt := by decide, hc1 := Block65280.hc1823843, hpExp := Block65280.hpExp823843, ht := by decide },
  { original := ⟨65541, by norm_num⟩, p := 823903, hp := Block65280.hp823903, r := 6562, t := 610094, hrt := by decide, hc1 := Block65280.hc1823903, hpExp := Block65280.hpExp823903, ht := by decide },
  { original := ⟨65542, by norm_num⟩, p := 823913, hp := Block65280.hp823913, r := 663444, t := 549437, hrt := by decide, hc1 := Block65280.hc1823913, hpExp := Block65280.hpExp823913, ht := by decide },
  { original := ⟨65543, by norm_num⟩, p := 823967, hp := Block65280.hp823967, r := 732476, t := 300118, hrt := by decide, hc1 := Block65280.hc1823967, hpExp := Block65280.hpExp823967, ht := by decide },
  { original := ⟨65544, by norm_num⟩, p := 823969, hp := Block65280.hp823969, r := 548485, t := 603013, hrt := by decide, hc1 := Block65280.hc1823969, hpExp := Block65280.hpExp823969, ht := by decide },
  { original := ⟨65545, by norm_num⟩, p := 823981, hp := Block65280.hp823981, r := 32891, t := 687681, hrt := by decide, hc1 := Block65280.hc1823981, hpExp := Block65280.hpExp823981, ht := by decide },
  { original := ⟨65546, by norm_num⟩, p := 823981, hp := Block65280.hp823981, r := 204106, t := 209939, hrt := by decide, hc1 := Block65280.hc1823981, hpExp := Block65280.hpExp823981, ht := by decide },
  { original := ⟨65547, by norm_num⟩, p := 823981, hp := Block65280.hp823981, r := 800757, t := 750342, hrt := by decide, hc1 := Block65280.hc1823981, hpExp := Block65280.hpExp823981, ht := by decide },
  { original := ⟨65548, by norm_num⟩, p := 823993, hp := Block65280.hp823993, r := 494953, t := 522017, hrt := by decide, hc1 := Block65280.hc1823993, hpExp := Block65280.hpExp823993, ht := by decide },
  { original := ⟨65549, by norm_num⟩, p := 824017, hp := Block65280.hp824017, r := 4486, t := 289879, hrt := by decide, hc1 := Block65280.hc1824017, hpExp := Block65280.hpExp824017, ht := by decide },
  { original := ⟨65550, by norm_num⟩, p := 824017, hp := Block65280.hp824017, r := 513929, t := 74449, hrt := by decide, hc1 := Block65280.hc1824017, hpExp := Block65280.hpExp824017, ht := by decide },
  { original := ⟨65551, by norm_num⟩, p := 824017, hp := Block65280.hp824017, r := 781785, t := 459689, hrt := by decide, hc1 := Block65280.hc1824017, hpExp := Block65280.hpExp824017, ht := by decide },
  { original := ⟨65552, by norm_num⟩, p := 824029, hp := Block65280.hp824029, r := 140109, t := 317521, hrt := by decide, hc1 := Block65280.hc1824029, hpExp := Block65280.hpExp824029, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime65280 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert65280 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert65280_original : CertSeq 65280 cert65280 := by intro i; fin_cases i <;> rfl

theorem cert65280_rawRoot (i : Fin 256) : rawEval (cert65280 i).p (cert65280 i).r = 0 := by
  exact cert_rawRoot (cert65280 i)

@[simp] theorem prime65280_absNorm (i : Fin 256) :
    (prime65280 i).asIdeal.absNorm = (cert65280 i).p := by
  simp [prime65280]

@[simp] theorem prime65280_inertiaDeg (i : Fin 256) :
    (prime65280 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime65280]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert65280_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert65280_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime65280_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime65280_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
