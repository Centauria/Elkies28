import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block29440
theorem hp343649 : Nat.Prime 343649 := by norm_num
theorem hc1343649 : (K28Cubic.c1 : ZMod 343649) ≠ 0 := by decide
theorem hpExp343649 : ¬ 343649 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 343649 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp343661 : Nat.Prime 343661 := by norm_num
theorem hc1343661 : (K28Cubic.c1 : ZMod 343661) ≠ 0 := by decide
theorem hpExp343661 : ¬ 343661 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 343661 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp343687 : Nat.Prime 343687 := by norm_num
theorem hc1343687 : (K28Cubic.c1 : ZMod 343687) ≠ 0 := by decide
theorem hpExp343687 : ¬ 343687 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 343687 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp343709 : Nat.Prime 343709 := by norm_num
theorem hc1343709 : (K28Cubic.c1 : ZMod 343709) ≠ 0 := by decide
theorem hpExp343709 : ¬ 343709 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 343709 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp343769 : Nat.Prime 343769 := by norm_num
theorem hc1343769 : (K28Cubic.c1 : ZMod 343769) ≠ 0 := by decide
theorem hpExp343769 : ¬ 343769 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 343769 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp343771 : Nat.Prime 343771 := by norm_num
theorem hc1343771 : (K28Cubic.c1 : ZMod 343771) ≠ 0 := by decide
theorem hpExp343771 : ¬ 343771 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 343771 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp343801 : Nat.Prime 343801 := by norm_num
theorem hc1343801 : (K28Cubic.c1 : ZMod 343801) ≠ 0 := by decide
theorem hpExp343801 : ¬ 343801 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 343801 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp343817 : Nat.Prime 343817 := by norm_num
theorem hc1343817 : (K28Cubic.c1 : ZMod 343817) ≠ 0 := by decide
theorem hpExp343817 : ¬ 343817 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 343817 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp343823 : Nat.Prime 343823 := by norm_num
theorem hc1343823 : (K28Cubic.c1 : ZMod 343823) ≠ 0 := by decide
theorem hpExp343823 : ¬ 343823 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 343823 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp343831 : Nat.Prime 343831 := by norm_num
theorem hc1343831 : (K28Cubic.c1 : ZMod 343831) ≠ 0 := by decide
theorem hpExp343831 : ¬ 343831 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 343831 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp343891 : Nat.Prime 343891 := by norm_num
theorem hc1343891 : (K28Cubic.c1 : ZMod 343891) ≠ 0 := by decide
theorem hpExp343891 : ¬ 343891 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 343891 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp343897 : Nat.Prime 343897 := by norm_num
theorem hc1343897 : (K28Cubic.c1 : ZMod 343897) ≠ 0 := by decide
theorem hpExp343897 : ¬ 343897 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 343897 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp343901 : Nat.Prime 343901 := by norm_num
theorem hc1343901 : (K28Cubic.c1 : ZMod 343901) ≠ 0 := by decide
theorem hpExp343901 : ¬ 343901 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 343901 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp343913 : Nat.Prime 343913 := by norm_num
theorem hc1343913 : (K28Cubic.c1 : ZMod 343913) ≠ 0 := by decide
theorem hpExp343913 : ¬ 343913 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 343913 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp343951 : Nat.Prime 343951 := by norm_num
theorem hc1343951 : (K28Cubic.c1 : ZMod 343951) ≠ 0 := by decide
theorem hpExp343951 : ¬ 343951 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 343951 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp343963 : Nat.Prime 343963 := by norm_num
theorem hc1343963 : (K28Cubic.c1 : ZMod 343963) ≠ 0 := by decide
theorem hpExp343963 : ¬ 343963 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 343963 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp343997 : Nat.Prime 343997 := by norm_num
theorem hc1343997 : (K28Cubic.c1 : ZMod 343997) ≠ 0 := by decide
theorem hpExp343997 : ¬ 343997 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 343997 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp344017 : Nat.Prime 344017 := by norm_num
theorem hc1344017 : (K28Cubic.c1 : ZMod 344017) ≠ 0 := by decide
theorem hpExp344017 : ¬ 344017 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 344017 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp344021 : Nat.Prime 344021 := by norm_num
theorem hc1344021 : (K28Cubic.c1 : ZMod 344021) ≠ 0 := by decide
theorem hpExp344021 : ¬ 344021 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 344021 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp344039 : Nat.Prime 344039 := by norm_num
theorem hc1344039 : (K28Cubic.c1 : ZMod 344039) ≠ 0 := by decide
theorem hpExp344039 : ¬ 344039 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 344039 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp344111 : Nat.Prime 344111 := by norm_num
theorem hc1344111 : (K28Cubic.c1 : ZMod 344111) ≠ 0 := by decide
theorem hpExp344111 : ¬ 344111 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 344111 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp344117 : Nat.Prime 344117 := by norm_num
theorem hc1344117 : (K28Cubic.c1 : ZMod 344117) ≠ 0 := by decide
theorem hpExp344117 : ¬ 344117 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 344117 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp344153 : Nat.Prime 344153 := by norm_num
theorem hc1344153 : (K28Cubic.c1 : ZMod 344153) ≠ 0 := by decide
theorem hpExp344153 : ¬ 344153 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 344153 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp344161 : Nat.Prime 344161 := by norm_num
theorem hc1344161 : (K28Cubic.c1 : ZMod 344161) ≠ 0 := by decide
theorem hpExp344161 : ¬ 344161 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 344161 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp344167 : Nat.Prime 344167 := by norm_num
theorem hc1344167 : (K28Cubic.c1 : ZMod 344167) ≠ 0 := by decide
theorem hpExp344167 : ¬ 344167 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 344167 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp344171 : Nat.Prime 344171 := by norm_num
theorem hc1344171 : (K28Cubic.c1 : ZMod 344171) ≠ 0 := by decide
theorem hpExp344171 : ¬ 344171 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 344171 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp344173 : Nat.Prime 344173 := by norm_num
theorem hc1344173 : (K28Cubic.c1 : ZMod 344173) ≠ 0 := by decide
theorem hpExp344173 : ¬ 344173 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 344173 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp344177 : Nat.Prime 344177 := by norm_num
theorem hc1344177 : (K28Cubic.c1 : ZMod 344177) ≠ 0 := by decide
theorem hpExp344177 : ¬ 344177 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 344177 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp344189 : Nat.Prime 344189 := by norm_num
theorem hc1344189 : (K28Cubic.c1 : ZMod 344189) ≠ 0 := by decide
theorem hpExp344189 : ¬ 344189 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 344189 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp344213 : Nat.Prime 344213 := by norm_num
theorem hc1344213 : (K28Cubic.c1 : ZMod 344213) ≠ 0 := by decide
theorem hpExp344213 : ¬ 344213 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 344213 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp344221 : Nat.Prime 344221 := by norm_num
theorem hc1344221 : (K28Cubic.c1 : ZMod 344221) ≠ 0 := by decide
theorem hpExp344221 : ¬ 344221 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 344221 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp344231 : Nat.Prime 344231 := by norm_num
theorem hc1344231 : (K28Cubic.c1 : ZMod 344231) ≠ 0 := by decide
theorem hpExp344231 : ¬ 344231 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 344231 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp344243 : Nat.Prime 344243 := by norm_num
theorem hc1344243 : (K28Cubic.c1 : ZMod 344243) ≠ 0 := by decide
theorem hpExp344243 : ¬ 344243 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 344243 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp344249 : Nat.Prime 344249 := by norm_num
theorem hc1344249 : (K28Cubic.c1 : ZMod 344249) ≠ 0 := by decide
theorem hpExp344249 : ¬ 344249 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 344249 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp344257 : Nat.Prime 344257 := by norm_num
theorem hc1344257 : (K28Cubic.c1 : ZMod 344257) ≠ 0 := by decide
theorem hpExp344257 : ¬ 344257 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 344257 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp344263 : Nat.Prime 344263 := by norm_num
theorem hc1344263 : (K28Cubic.c1 : ZMod 344263) ≠ 0 := by decide
theorem hpExp344263 : ¬ 344263 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 344263 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp344293 : Nat.Prime 344293 := by norm_num
theorem hc1344293 : (K28Cubic.c1 : ZMod 344293) ≠ 0 := by decide
theorem hpExp344293 : ¬ 344293 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 344293 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp344327 : Nat.Prime 344327 := by norm_num
theorem hc1344327 : (K28Cubic.c1 : ZMod 344327) ≠ 0 := by decide
theorem hpExp344327 : ¬ 344327 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 344327 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp344347 : Nat.Prime 344347 := by norm_num
theorem hc1344347 : (K28Cubic.c1 : ZMod 344347) ≠ 0 := by decide
theorem hpExp344347 : ¬ 344347 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 344347 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp344353 : Nat.Prime 344353 := by norm_num
theorem hc1344353 : (K28Cubic.c1 : ZMod 344353) ≠ 0 := by decide
theorem hpExp344353 : ¬ 344353 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 344353 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp344417 : Nat.Prime 344417 := by norm_num
theorem hc1344417 : (K28Cubic.c1 : ZMod 344417) ≠ 0 := by decide
theorem hpExp344417 : ¬ 344417 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 344417 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp344429 : Nat.Prime 344429 := by norm_num
theorem hc1344429 : (K28Cubic.c1 : ZMod 344429) ≠ 0 := by decide
theorem hpExp344429 : ¬ 344429 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 344429 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp344453 : Nat.Prime 344453 := by norm_num
theorem hc1344453 : (K28Cubic.c1 : ZMod 344453) ≠ 0 := by decide
theorem hpExp344453 : ¬ 344453 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 344453 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp344483 : Nat.Prime 344483 := by norm_num
theorem hc1344483 : (K28Cubic.c1 : ZMod 344483) ≠ 0 := by decide
theorem hpExp344483 : ¬ 344483 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 344483 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp344497 : Nat.Prime 344497 := by norm_num
theorem hc1344497 : (K28Cubic.c1 : ZMod 344497) ≠ 0 := by decide
theorem hpExp344497 : ¬ 344497 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 344497 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp344543 : Nat.Prime 344543 := by norm_num
theorem hc1344543 : (K28Cubic.c1 : ZMod 344543) ≠ 0 := by decide
theorem hpExp344543 : ¬ 344543 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 344543 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp344567 : Nat.Prime 344567 := by norm_num
theorem hc1344567 : (K28Cubic.c1 : ZMod 344567) ≠ 0 := by decide
theorem hpExp344567 : ¬ 344567 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 344567 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp344587 : Nat.Prime 344587 := by norm_num
theorem hc1344587 : (K28Cubic.c1 : ZMod 344587) ≠ 0 := by decide
theorem hpExp344587 : ¬ 344587 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 344587 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp344599 : Nat.Prime 344599 := by norm_num
theorem hc1344599 : (K28Cubic.c1 : ZMod 344599) ≠ 0 := by decide
theorem hpExp344599 : ¬ 344599 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 344599 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp344621 : Nat.Prime 344621 := by norm_num
theorem hc1344621 : (K28Cubic.c1 : ZMod 344621) ≠ 0 := by decide
theorem hpExp344621 : ¬ 344621 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 344621 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp344629 : Nat.Prime 344629 := by norm_num
theorem hc1344629 : (K28Cubic.c1 : ZMod 344629) ≠ 0 := by decide
theorem hpExp344629 : ¬ 344629 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 344629 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp344671 : Nat.Prime 344671 := by norm_num
theorem hc1344671 : (K28Cubic.c1 : ZMod 344671) ≠ 0 := by decide
theorem hpExp344671 : ¬ 344671 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 344671 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp344681 : Nat.Prime 344681 := by norm_num
theorem hc1344681 : (K28Cubic.c1 : ZMod 344681) ≠ 0 := by decide
theorem hpExp344681 : ¬ 344681 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 344681 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp344683 : Nat.Prime 344683 := by norm_num
theorem hc1344683 : (K28Cubic.c1 : ZMod 344683) ≠ 0 := by decide
theorem hpExp344683 : ¬ 344683 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 344683 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp344693 : Nat.Prime 344693 := by norm_num
theorem hc1344693 : (K28Cubic.c1 : ZMod 344693) ≠ 0 := by decide
theorem hpExp344693 : ¬ 344693 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 344693 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp344719 : Nat.Prime 344719 := by norm_num
theorem hc1344719 : (K28Cubic.c1 : ZMod 344719) ≠ 0 := by decide
theorem hpExp344719 : ¬ 344719 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 344719 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp344749 : Nat.Prime 344749 := by norm_num
theorem hc1344749 : (K28Cubic.c1 : ZMod 344749) ≠ 0 := by decide
theorem hpExp344749 : ¬ 344749 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 344749 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp344759 : Nat.Prime 344759 := by norm_num
theorem hc1344759 : (K28Cubic.c1 : ZMod 344759) ≠ 0 := by decide
theorem hpExp344759 : ¬ 344759 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 344759 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp344791 : Nat.Prime 344791 := by norm_num
theorem hc1344791 : (K28Cubic.c1 : ZMod 344791) ≠ 0 := by decide
theorem hpExp344791 : ¬ 344791 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 344791 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp344797 : Nat.Prime 344797 := by norm_num
theorem hc1344797 : (K28Cubic.c1 : ZMod 344797) ≠ 0 := by decide
theorem hpExp344797 : ¬ 344797 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 344797 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp344801 : Nat.Prime 344801 := by norm_num
theorem hc1344801 : (K28Cubic.c1 : ZMod 344801) ≠ 0 := by decide
theorem hpExp344801 : ¬ 344801 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 344801 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp344819 : Nat.Prime 344819 := by norm_num
theorem hc1344819 : (K28Cubic.c1 : ZMod 344819) ≠ 0 := by decide
theorem hpExp344819 : ¬ 344819 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 344819 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp344821 : Nat.Prime 344821 := by norm_num
theorem hc1344821 : (K28Cubic.c1 : ZMod 344821) ≠ 0 := by decide
theorem hpExp344821 : ¬ 344821 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 344821 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp344843 : Nat.Prime 344843 := by norm_num
theorem hc1344843 : (K28Cubic.c1 : ZMod 344843) ≠ 0 := by decide
theorem hpExp344843 : ¬ 344843 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 344843 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp344857 : Nat.Prime 344857 := by norm_num
theorem hc1344857 : (K28Cubic.c1 : ZMod 344857) ≠ 0 := by decide
theorem hpExp344857 : ¬ 344857 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 344857 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp344863 : Nat.Prime 344863 := by norm_num
theorem hc1344863 : (K28Cubic.c1 : ZMod 344863) ≠ 0 := by decide
theorem hpExp344863 : ¬ 344863 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 344863 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp344873 : Nat.Prime 344873 := by norm_num
theorem hc1344873 : (K28Cubic.c1 : ZMod 344873) ≠ 0 := by decide
theorem hpExp344873 : ¬ 344873 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 344873 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp344893 : Nat.Prime 344893 := by norm_num
theorem hc1344893 : (K28Cubic.c1 : ZMod 344893) ≠ 0 := by decide
theorem hpExp344893 : ¬ 344893 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 344893 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp344917 : Nat.Prime 344917 := by norm_num
theorem hc1344917 : (K28Cubic.c1 : ZMod 344917) ≠ 0 := by decide
theorem hpExp344917 : ¬ 344917 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 344917 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp344921 : Nat.Prime 344921 := by norm_num
theorem hc1344921 : (K28Cubic.c1 : ZMod 344921) ≠ 0 := by decide
theorem hpExp344921 : ¬ 344921 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 344921 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp344941 : Nat.Prime 344941 := by norm_num
theorem hc1344941 : (K28Cubic.c1 : ZMod 344941) ≠ 0 := by decide
theorem hpExp344941 : ¬ 344941 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 344941 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp344957 : Nat.Prime 344957 := by norm_num
theorem hc1344957 : (K28Cubic.c1 : ZMod 344957) ≠ 0 := by decide
theorem hpExp344957 : ¬ 344957 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 344957 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp344959 : Nat.Prime 344959 := by norm_num
theorem hc1344959 : (K28Cubic.c1 : ZMod 344959) ≠ 0 := by decide
theorem hpExp344959 : ¬ 344959 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 344959 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp344969 : Nat.Prime 344969 := by norm_num
theorem hc1344969 : (K28Cubic.c1 : ZMod 344969) ≠ 0 := by decide
theorem hpExp344969 : ¬ 344969 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 344969 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp345001 : Nat.Prime 345001 := by norm_num
theorem hc1345001 : (K28Cubic.c1 : ZMod 345001) ≠ 0 := by decide
theorem hpExp345001 : ¬ 345001 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 345001 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp345017 : Nat.Prime 345017 := by norm_num
theorem hc1345017 : (K28Cubic.c1 : ZMod 345017) ≠ 0 := by decide
theorem hpExp345017 : ¬ 345017 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 345017 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp345019 : Nat.Prime 345019 := by norm_num
theorem hc1345019 : (K28Cubic.c1 : ZMod 345019) ≠ 0 := by decide
theorem hpExp345019 : ¬ 345019 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 345019 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp345041 : Nat.Prime 345041 := by norm_num
theorem hc1345041 : (K28Cubic.c1 : ZMod 345041) ≠ 0 := by decide
theorem hpExp345041 : ¬ 345041 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 345041 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp345089 : Nat.Prime 345089 := by norm_num
theorem hc1345089 : (K28Cubic.c1 : ZMod 345089) ≠ 0 := by decide
theorem hpExp345089 : ¬ 345089 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 345089 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp345109 : Nat.Prime 345109 := by norm_num
theorem hc1345109 : (K28Cubic.c1 : ZMod 345109) ≠ 0 := by decide
theorem hpExp345109 : ¬ 345109 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 345109 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp345133 : Nat.Prime 345133 := by norm_num
theorem hc1345133 : (K28Cubic.c1 : ZMod 345133) ≠ 0 := by decide
theorem hpExp345133 : ¬ 345133 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 345133 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp345143 : Nat.Prime 345143 := by norm_num
theorem hc1345143 : (K28Cubic.c1 : ZMod 345143) ≠ 0 := by decide
theorem hpExp345143 : ¬ 345143 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 345143 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp345181 : Nat.Prime 345181 := by norm_num
theorem hc1345181 : (K28Cubic.c1 : ZMod 345181) ≠ 0 := by decide
theorem hpExp345181 : ¬ 345181 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 345181 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp345221 : Nat.Prime 345221 := by norm_num
theorem hc1345221 : (K28Cubic.c1 : ZMod 345221) ≠ 0 := by decide
theorem hpExp345221 : ¬ 345221 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 345221 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp345227 : Nat.Prime 345227 := by norm_num
theorem hc1345227 : (K28Cubic.c1 : ZMod 345227) ≠ 0 := by decide
theorem hpExp345227 : ¬ 345227 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 345227 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp345259 : Nat.Prime 345259 := by norm_num
theorem hc1345259 : (K28Cubic.c1 : ZMod 345259) ≠ 0 := by decide
theorem hpExp345259 : ¬ 345259 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 345259 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp345271 : Nat.Prime 345271 := by norm_num
theorem hc1345271 : (K28Cubic.c1 : ZMod 345271) ≠ 0 := by decide
theorem hpExp345271 : ¬ 345271 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 345271 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp345307 : Nat.Prime 345307 := by norm_num
theorem hc1345307 : (K28Cubic.c1 : ZMod 345307) ≠ 0 := by decide
theorem hpExp345307 : ¬ 345307 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 345307 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp345329 : Nat.Prime 345329 := by norm_num
theorem hc1345329 : (K28Cubic.c1 : ZMod 345329) ≠ 0 := by decide
theorem hpExp345329 : ¬ 345329 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 345329 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp345379 : Nat.Prime 345379 := by norm_num
theorem hc1345379 : (K28Cubic.c1 : ZMod 345379) ≠ 0 := by decide
theorem hpExp345379 : ¬ 345379 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 345379 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp345451 : Nat.Prime 345451 := by norm_num
theorem hc1345451 : (K28Cubic.c1 : ZMod 345451) ≠ 0 := by decide
theorem hpExp345451 : ¬ 345451 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 345451 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp345461 : Nat.Prime 345461 := by norm_num
theorem hc1345461 : (K28Cubic.c1 : ZMod 345461) ≠ 0 := by decide
theorem hpExp345461 : ¬ 345461 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 345461 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp345463 : Nat.Prime 345463 := by norm_num
theorem hc1345463 : (K28Cubic.c1 : ZMod 345463) ≠ 0 := by decide
theorem hpExp345463 : ¬ 345463 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 345463 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp345473 : Nat.Prime 345473 := by norm_num
theorem hc1345473 : (K28Cubic.c1 : ZMod 345473) ≠ 0 := by decide
theorem hpExp345473 : ¬ 345473 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 345473 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp345479 : Nat.Prime 345479 := by norm_num
theorem hc1345479 : (K28Cubic.c1 : ZMod 345479) ≠ 0 := by decide
theorem hpExp345479 : ¬ 345479 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 345479 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp345517 : Nat.Prime 345517 := by norm_num
theorem hc1345517 : (K28Cubic.c1 : ZMod 345517) ≠ 0 := by decide
theorem hpExp345517 : ¬ 345517 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 345517 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp345551 : Nat.Prime 345551 := by norm_num
theorem hc1345551 : (K28Cubic.c1 : ZMod 345551) ≠ 0 := by decide
theorem hpExp345551 : ¬ 345551 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 345551 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp345571 : Nat.Prime 345571 := by norm_num
theorem hc1345571 : (K28Cubic.c1 : ZMod 345571) ≠ 0 := by decide
theorem hpExp345571 : ¬ 345571 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 345571 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp345577 : Nat.Prime 345577 := by norm_num
theorem hc1345577 : (K28Cubic.c1 : ZMod 345577) ≠ 0 := by decide
theorem hpExp345577 : ¬ 345577 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 345577 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp345581 : Nat.Prime 345581 := by norm_num
theorem hc1345581 : (K28Cubic.c1 : ZMod 345581) ≠ 0 := by decide
theorem hpExp345581 : ¬ 345581 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 345581 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp345601 : Nat.Prime 345601 := by norm_num
theorem hc1345601 : (K28Cubic.c1 : ZMod 345601) ≠ 0 := by decide
theorem hpExp345601 : ¬ 345601 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 345601 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp345607 : Nat.Prime 345607 := by norm_num
theorem hc1345607 : (K28Cubic.c1 : ZMod 345607) ≠ 0 := by decide
theorem hpExp345607 : ¬ 345607 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 345607 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp345659 : Nat.Prime 345659 := by norm_num
theorem hc1345659 : (K28Cubic.c1 : ZMod 345659) ≠ 0 := by decide
theorem hpExp345659 : ¬ 345659 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 345659 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp345673 : Nat.Prime 345673 := by norm_num
theorem hc1345673 : (K28Cubic.c1 : ZMod 345673) ≠ 0 := by decide
theorem hpExp345673 : ¬ 345673 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 345673 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp345689 : Nat.Prime 345689 := by norm_num
theorem hc1345689 : (K28Cubic.c1 : ZMod 345689) ≠ 0 := by decide
theorem hpExp345689 : ¬ 345689 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 345689 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp345701 : Nat.Prime 345701 := by norm_num
theorem hc1345701 : (K28Cubic.c1 : ZMod 345701) ≠ 0 := by decide
theorem hpExp345701 : ¬ 345701 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 345701 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp345707 : Nat.Prime 345707 := by norm_num
theorem hc1345707 : (K28Cubic.c1 : ZMod 345707) ≠ 0 := by decide
theorem hpExp345707 : ¬ 345707 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 345707 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp345727 : Nat.Prime 345727 := by norm_num
theorem hc1345727 : (K28Cubic.c1 : ZMod 345727) ≠ 0 := by decide
theorem hpExp345727 : ¬ 345727 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 345727 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp345733 : Nat.Prime 345733 := by norm_num
theorem hc1345733 : (K28Cubic.c1 : ZMod 345733) ≠ 0 := by decide
theorem hpExp345733 : ¬ 345733 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 345733 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp345749 : Nat.Prime 345749 := by norm_num
theorem hc1345749 : (K28Cubic.c1 : ZMod 345749) ≠ 0 := by decide
theorem hpExp345749 : ¬ 345749 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 345749 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp345757 : Nat.Prime 345757 := by norm_num
theorem hc1345757 : (K28Cubic.c1 : ZMod 345757) ≠ 0 := by decide
theorem hpExp345757 : ¬ 345757 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 345757 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp345769 : Nat.Prime 345769 := by norm_num
theorem hc1345769 : (K28Cubic.c1 : ZMod 345769) ≠ 0 := by decide
theorem hpExp345769 : ¬ 345769 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 345769 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp345817 : Nat.Prime 345817 := by norm_num
theorem hc1345817 : (K28Cubic.c1 : ZMod 345817) ≠ 0 := by decide
theorem hpExp345817 : ¬ 345817 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 345817 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp345823 : Nat.Prime 345823 := by norm_num
theorem hc1345823 : (K28Cubic.c1 : ZMod 345823) ≠ 0 := by decide
theorem hpExp345823 : ¬ 345823 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 345823 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp345853 : Nat.Prime 345853 := by norm_num
theorem hc1345853 : (K28Cubic.c1 : ZMod 345853) ≠ 0 := by decide
theorem hpExp345853 : ¬ 345853 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 345853 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp345869 : Nat.Prime 345869 := by norm_num
theorem hc1345869 : (K28Cubic.c1 : ZMod 345869) ≠ 0 := by decide
theorem hpExp345869 : ¬ 345869 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 345869 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp345881 : Nat.Prime 345881 := by norm_num
theorem hc1345881 : (K28Cubic.c1 : ZMod 345881) ≠ 0 := by decide
theorem hpExp345881 : ¬ 345881 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 345881 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp345887 : Nat.Prime 345887 := by norm_num
theorem hc1345887 : (K28Cubic.c1 : ZMod 345887) ≠ 0 := by decide
theorem hpExp345887 : ¬ 345887 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 345887 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp345907 : Nat.Prime 345907 := by norm_num
theorem hc1345907 : (K28Cubic.c1 : ZMod 345907) ≠ 0 := by decide
theorem hpExp345907 : ¬ 345907 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 345907 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp345923 : Nat.Prime 345923 := by norm_num
theorem hc1345923 : (K28Cubic.c1 : ZMod 345923) ≠ 0 := by decide
theorem hpExp345923 : ¬ 345923 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 345923 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp345937 : Nat.Prime 345937 := by norm_num
theorem hc1345937 : (K28Cubic.c1 : ZMod 345937) ≠ 0 := by decide
theorem hpExp345937 : ¬ 345937 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 345937 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp346039 : Nat.Prime 346039 := by norm_num
theorem hc1346039 : (K28Cubic.c1 : ZMod 346039) ≠ 0 := by decide
theorem hpExp346039 : ¬ 346039 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 346039 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp346051 : Nat.Prime 346051 := by norm_num
theorem hc1346051 : (K28Cubic.c1 : ZMod 346051) ≠ 0 := by decide
theorem hpExp346051 : ¬ 346051 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 346051 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp346079 : Nat.Prime 346079 := by norm_num
theorem hc1346079 : (K28Cubic.c1 : ZMod 346079) ≠ 0 := by decide
theorem hpExp346079 : ¬ 346079 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 346079 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp346111 : Nat.Prime 346111 := by norm_num
theorem hc1346111 : (K28Cubic.c1 : ZMod 346111) ≠ 0 := by decide
theorem hpExp346111 : ¬ 346111 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 346111 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp346117 : Nat.Prime 346117 := by norm_num
theorem hc1346117 : (K28Cubic.c1 : ZMod 346117) ≠ 0 := by decide
theorem hpExp346117 : ¬ 346117 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 346117 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp346139 : Nat.Prime 346139 := by norm_num
theorem hc1346139 : (K28Cubic.c1 : ZMod 346139) ≠ 0 := by decide
theorem hpExp346139 : ¬ 346139 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 346139 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp346141 : Nat.Prime 346141 := by norm_num
theorem hc1346141 : (K28Cubic.c1 : ZMod 346141) ≠ 0 := by decide
theorem hpExp346141 : ¬ 346141 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 346141 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp346147 : Nat.Prime 346147 := by norm_num
theorem hc1346147 : (K28Cubic.c1 : ZMod 346147) ≠ 0 := by decide
theorem hpExp346147 : ¬ 346147 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 346147 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp346169 : Nat.Prime 346169 := by norm_num
theorem hc1346169 : (K28Cubic.c1 : ZMod 346169) ≠ 0 := by decide
theorem hpExp346169 : ¬ 346169 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 346169 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp346187 : Nat.Prime 346187 := by norm_num
theorem hc1346187 : (K28Cubic.c1 : ZMod 346187) ≠ 0 := by decide
theorem hpExp346187 : ¬ 346187 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 346187 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp346201 : Nat.Prime 346201 := by norm_num
theorem hc1346201 : (K28Cubic.c1 : ZMod 346201) ≠ 0 := by decide
theorem hpExp346201 : ¬ 346201 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 346201 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp346217 : Nat.Prime 346217 := by norm_num
theorem hc1346217 : (K28Cubic.c1 : ZMod 346217) ≠ 0 := by decide
theorem hpExp346217 : ¬ 346217 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 346217 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp346259 : Nat.Prime 346259 := by norm_num
theorem hc1346259 : (K28Cubic.c1 : ZMod 346259) ≠ 0 := by decide
theorem hpExp346259 : ¬ 346259 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 346259 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp346261 : Nat.Prime 346261 := by norm_num
theorem hc1346261 : (K28Cubic.c1 : ZMod 346261) ≠ 0 := by decide
theorem hpExp346261 : ¬ 346261 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 346261 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp346277 : Nat.Prime 346277 := by norm_num
theorem hc1346277 : (K28Cubic.c1 : ZMod 346277) ≠ 0 := by decide
theorem hpExp346277 : ¬ 346277 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 346277 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp346303 : Nat.Prime 346303 := by norm_num
theorem hc1346303 : (K28Cubic.c1 : ZMod 346303) ≠ 0 := by decide
theorem hpExp346303 : ¬ 346303 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 346303 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp346309 : Nat.Prime 346309 := by norm_num
theorem hc1346309 : (K28Cubic.c1 : ZMod 346309) ≠ 0 := by decide
theorem hpExp346309 : ¬ 346309 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 346309 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp346321 : Nat.Prime 346321 := by norm_num
theorem hc1346321 : (K28Cubic.c1 : ZMod 346321) ≠ 0 := by decide
theorem hpExp346321 : ¬ 346321 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 346321 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp346331 : Nat.Prime 346331 := by norm_num
theorem hc1346331 : (K28Cubic.c1 : ZMod 346331) ≠ 0 := by decide
theorem hpExp346331 : ¬ 346331 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 346331 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp346349 : Nat.Prime 346349 := by norm_num
theorem hc1346349 : (K28Cubic.c1 : ZMod 346349) ≠ 0 := by decide
theorem hpExp346349 : ¬ 346349 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 346349 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp346361 : Nat.Prime 346361 := by norm_num
theorem hc1346361 : (K28Cubic.c1 : ZMod 346361) ≠ 0 := by decide
theorem hpExp346361 : ¬ 346361 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 346361 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp346373 : Nat.Prime 346373 := by norm_num
theorem hc1346373 : (K28Cubic.c1 : ZMod 346373) ≠ 0 := by decide
theorem hpExp346373 : ¬ 346373 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 346373 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp346391 : Nat.Prime 346391 := by norm_num
theorem hc1346391 : (K28Cubic.c1 : ZMod 346391) ≠ 0 := by decide
theorem hpExp346391 : ¬ 346391 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 346391 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp346393 : Nat.Prime 346393 := by norm_num
theorem hc1346393 : (K28Cubic.c1 : ZMod 346393) ≠ 0 := by decide
theorem hpExp346393 : ¬ 346393 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 346393 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp346397 : Nat.Prime 346397 := by norm_num
theorem hc1346397 : (K28Cubic.c1 : ZMod 346397) ≠ 0 := by decide
theorem hpExp346397 : ¬ 346397 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 346397 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp346417 : Nat.Prime 346417 := by norm_num
theorem hc1346417 : (K28Cubic.c1 : ZMod 346417) ≠ 0 := by decide
theorem hpExp346417 : ¬ 346417 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 346417 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp346439 : Nat.Prime 346439 := by norm_num
theorem hc1346439 : (K28Cubic.c1 : ZMod 346439) ≠ 0 := by decide
theorem hpExp346439 : ¬ 346439 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 346439 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp346441 : Nat.Prime 346441 := by norm_num
theorem hc1346441 : (K28Cubic.c1 : ZMod 346441) ≠ 0 := by decide
theorem hpExp346441 : ¬ 346441 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 346441 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp346447 : Nat.Prime 346447 := by norm_num
theorem hc1346447 : (K28Cubic.c1 : ZMod 346447) ≠ 0 := by decide
theorem hpExp346447 : ¬ 346447 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 346447 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp346469 : Nat.Prime 346469 := by norm_num
theorem hc1346469 : (K28Cubic.c1 : ZMod 346469) ≠ 0 := by decide
theorem hpExp346469 : ¬ 346469 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 346469 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp346529 : Nat.Prime 346529 := by norm_num
theorem hc1346529 : (K28Cubic.c1 : ZMod 346529) ≠ 0 := by decide
theorem hpExp346529 : ¬ 346529 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 346529 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp346543 : Nat.Prime 346543 := by norm_num
theorem hc1346543 : (K28Cubic.c1 : ZMod 346543) ≠ 0 := by decide
theorem hpExp346543 : ¬ 346543 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 346543 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp346553 : Nat.Prime 346553 := by norm_num
theorem hc1346553 : (K28Cubic.c1 : ZMod 346553) ≠ 0 := by decide
theorem hpExp346553 : ¬ 346553 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 346553 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp346559 : Nat.Prime 346559 := by norm_num
theorem hc1346559 : (K28Cubic.c1 : ZMod 346559) ≠ 0 := by decide
theorem hpExp346559 : ¬ 346559 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 346559 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp346561 : Nat.Prime 346561 := by norm_num
theorem hc1346561 : (K28Cubic.c1 : ZMod 346561) ≠ 0 := by decide
theorem hpExp346561 : ¬ 346561 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 346561 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp346589 : Nat.Prime 346589 := by norm_num
theorem hc1346589 : (K28Cubic.c1 : ZMod 346589) ≠ 0 := by decide
theorem hpExp346589 : ¬ 346589 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 346589 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp346601 : Nat.Prime 346601 := by norm_num
theorem hc1346601 : (K28Cubic.c1 : ZMod 346601) ≠ 0 := by decide
theorem hpExp346601 : ¬ 346601 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 346601 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp346607 : Nat.Prime 346607 := by norm_num
theorem hc1346607 : (K28Cubic.c1 : ZMod 346607) ≠ 0 := by decide
theorem hpExp346607 : ¬ 346607 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 346607 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp346627 : Nat.Prime 346627 := by norm_num
theorem hc1346627 : (K28Cubic.c1 : ZMod 346627) ≠ 0 := by decide
theorem hpExp346627 : ¬ 346627 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 346627 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp346649 : Nat.Prime 346649 := by norm_num
theorem hc1346649 : (K28Cubic.c1 : ZMod 346649) ≠ 0 := by decide
theorem hpExp346649 : ¬ 346649 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 346649 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp346667 : Nat.Prime 346667 := by norm_num
theorem hc1346667 : (K28Cubic.c1 : ZMod 346667) ≠ 0 := by decide
theorem hpExp346667 : ¬ 346667 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 346667 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp346699 : Nat.Prime 346699 := by norm_num
theorem hc1346699 : (K28Cubic.c1 : ZMod 346699) ≠ 0 := by decide
theorem hpExp346699 : ¬ 346699 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 346699 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp346711 : Nat.Prime 346711 := by norm_num
theorem hc1346711 : (K28Cubic.c1 : ZMod 346711) ≠ 0 := by decide
theorem hpExp346711 : ¬ 346711 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 346711 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp346721 : Nat.Prime 346721 := by norm_num
theorem hc1346721 : (K28Cubic.c1 : ZMod 346721) ≠ 0 := by decide
theorem hpExp346721 : ¬ 346721 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 346721 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp346751 : Nat.Prime 346751 := by norm_num
theorem hc1346751 : (K28Cubic.c1 : ZMod 346751) ≠ 0 := by decide
theorem hpExp346751 : ¬ 346751 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 346751 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp346793 : Nat.Prime 346793 := by norm_num
theorem hc1346793 : (K28Cubic.c1 : ZMod 346793) ≠ 0 := by decide
theorem hpExp346793 : ¬ 346793 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 346793 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp346831 : Nat.Prime 346831 := by norm_num
theorem hc1346831 : (K28Cubic.c1 : ZMod 346831) ≠ 0 := by decide
theorem hpExp346831 : ¬ 346831 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 346831 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp346849 : Nat.Prime 346849 := by norm_num
theorem hc1346849 : (K28Cubic.c1 : ZMod 346849) ≠ 0 := by decide
theorem hpExp346849 : ¬ 346849 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 346849 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp346873 : Nat.Prime 346873 := by norm_num
theorem hc1346873 : (K28Cubic.c1 : ZMod 346873) ≠ 0 := by decide
theorem hpExp346873 : ¬ 346873 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 346873 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp346891 : Nat.Prime 346891 := by norm_num
theorem hc1346891 : (K28Cubic.c1 : ZMod 346891) ≠ 0 := by decide
theorem hpExp346891 : ¬ 346891 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 346891 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp346903 : Nat.Prime 346903 := by norm_num
theorem hc1346903 : (K28Cubic.c1 : ZMod 346903) ≠ 0 := by decide
theorem hpExp346903 : ¬ 346903 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 346903 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp346933 : Nat.Prime 346933 := by norm_num
theorem hc1346933 : (K28Cubic.c1 : ZMod 346933) ≠ 0 := by decide
theorem hpExp346933 : ¬ 346933 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 346933 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp346943 : Nat.Prime 346943 := by norm_num
theorem hc1346943 : (K28Cubic.c1 : ZMod 346943) ≠ 0 := by decide
theorem hpExp346943 : ¬ 346943 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 346943 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp346961 : Nat.Prime 346961 := by norm_num
theorem hc1346961 : (K28Cubic.c1 : ZMod 346961) ≠ 0 := by decide
theorem hpExp346961 : ¬ 346961 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 346961 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp346963 : Nat.Prime 346963 := by norm_num
theorem hc1346963 : (K28Cubic.c1 : ZMod 346963) ≠ 0 := by decide
theorem hpExp346963 : ¬ 346963 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 346963 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block29440

/-- Raw-root certificates 29440 through 29695; original columns are stored explicitly. -/
def cert29440 : Fin 256 → RootCert := ![
  { original := ⟨29457, by norm_num⟩, p := 343649, hp := Block29440.hp343649, r := 8249, t := 233126, hrt := by decide, hc1 := Block29440.hc1343649, hpExp := Block29440.hpExp343649, ht := by decide },
  { original := ⟨29458, by norm_num⟩, p := 343661, hp := Block29440.hp343661, r := 297361, t := 120075, hrt := by decide, hc1 := Block29440.hc1343661, hpExp := Block29440.hpExp343661, ht := by decide },
  { original := ⟨29459, by norm_num⟩, p := 343687, hp := Block29440.hp343687, r := 89406, t := 277345, hrt := by decide, hc1 := Block29440.hc1343687, hpExp := Block29440.hpExp343687, ht := by decide },
  { original := ⟨29460, by norm_num⟩, p := 343687, hp := Block29440.hp343687, r := 130668, t := 137949, hrt := by decide, hc1 := Block29440.hc1343687, hpExp := Block29440.hpExp343687, ht := by decide },
  { original := ⟨29461, by norm_num⟩, p := 343687, hp := Block29440.hp343687, r := 174147, t := 272080, hrt := by decide, hc1 := Block29440.hc1343687, hpExp := Block29440.hpExp343687, ht := by decide },
  { original := ⟨29462, by norm_num⟩, p := 343709, hp := Block29440.hp343709, r := 161541, t := 24844, hrt := by decide, hc1 := Block29440.hc1343709, hpExp := Block29440.hpExp343709, ht := by decide },
  { original := ⟨29463, by norm_num⟩, p := 343769, hp := Block29440.hp343769, r := 200283, t := 236539, hrt := by decide, hc1 := Block29440.hc1343769, hpExp := Block29440.hpExp343769, ht := by decide },
  { original := ⟨29464, by norm_num⟩, p := 343771, hp := Block29440.hp343771, r := 107858, t := 161954, hrt := by decide, hc1 := Block29440.hc1343771, hpExp := Block29440.hpExp343771, ht := by decide },
  { original := ⟨29465, by norm_num⟩, p := 343801, hp := Block29440.hp343801, r := 172310, t := 135825, hrt := by decide, hc1 := Block29440.hc1343801, hpExp := Block29440.hpExp343801, ht := by decide },
  { original := ⟨29466, by norm_num⟩, p := 343817, hp := Block29440.hp343817, r := 244186, t := 284208, hrt := by decide, hc1 := Block29440.hc1343817, hpExp := Block29440.hpExp343817, ht := by decide },
  { original := ⟨29467, by norm_num⟩, p := 343823, hp := Block29440.hp343823, r := 236486, t := 252919, hrt := by decide, hc1 := Block29440.hc1343823, hpExp := Block29440.hpExp343823, ht := by decide },
  { original := ⟨29468, by norm_num⟩, p := 343831, hp := Block29440.hp343831, r := 140659, t := 341556, hrt := by decide, hc1 := Block29440.hc1343831, hpExp := Block29440.hpExp343831, ht := by decide },
  { original := ⟨29469, by norm_num⟩, p := 343891, hp := Block29440.hp343891, r := 47391, t := 245651, hrt := by decide, hc1 := Block29440.hc1343891, hpExp := Block29440.hpExp343891, ht := by decide },
  { original := ⟨29470, by norm_num⟩, p := 343897, hp := Block29440.hp343897, r := 231265, t := 195881, hrt := by decide, hc1 := Block29440.hc1343897, hpExp := Block29440.hpExp343897, ht := by decide },
  { original := ⟨29471, by norm_num⟩, p := 343901, hp := Block29440.hp343901, r := 61296, t := 44324, hrt := by decide, hc1 := Block29440.hc1343901, hpExp := Block29440.hpExp343901, ht := by decide },
  { original := ⟨29472, by norm_num⟩, p := 343901, hp := Block29440.hp343901, r := 154357, t := 111458, hrt := by decide, hc1 := Block29440.hc1343901, hpExp := Block29440.hpExp343901, ht := by decide },
  { original := ⟨29473, by norm_num⟩, p := 343901, hp := Block29440.hp343901, r := 275987, t := 188119, hrt := by decide, hc1 := Block29440.hc1343901, hpExp := Block29440.hpExp343901, ht := by decide },
  { original := ⟨29474, by norm_num⟩, p := 343913, hp := Block29440.hp343913, r := 68220, t := 166954, hrt := by decide, hc1 := Block29440.hc1343913, hpExp := Block29440.hpExp343913, ht := by decide },
  { original := ⟨29475, by norm_num⟩, p := 343913, hp := Block29440.hp343913, r := 273432, t := 31481, hrt := by decide, hc1 := Block29440.hc1343913, hpExp := Block29440.hpExp343913, ht := by decide },
  { original := ⟨29476, by norm_num⟩, p := 343913, hp := Block29440.hp343913, r := 316584, t := 145478, hrt := by decide, hc1 := Block29440.hc1343913, hpExp := Block29440.hpExp343913, ht := by decide },
  { original := ⟨29477, by norm_num⟩, p := 343951, hp := Block29440.hp343951, r := 139147, t := 108250, hrt := by decide, hc1 := Block29440.hc1343951, hpExp := Block29440.hpExp343951, ht := by decide },
  { original := ⟨29478, by norm_num⟩, p := 343963, hp := Block29440.hp343963, r := 41244, t := 193637, hrt := by decide, hc1 := Block29440.hc1343963, hpExp := Block29440.hpExp343963, ht := by decide },
  { original := ⟨29479, by norm_num⟩, p := 343963, hp := Block29440.hp343963, r := 116060, t := 342283, hrt := by decide, hc1 := Block29440.hc1343963, hpExp := Block29440.hpExp343963, ht := by decide },
  { original := ⟨29480, by norm_num⟩, p := 343963, hp := Block29440.hp343963, r := 196606, t := 152006, hrt := by decide, hc1 := Block29440.hc1343963, hpExp := Block29440.hpExp343963, ht := by decide },
  { original := ⟨29481, by norm_num⟩, p := 343997, hp := Block29440.hp343997, r := 51825, t := 251159, hrt := by decide, hc1 := Block29440.hc1343997, hpExp := Block29440.hpExp343997, ht := by decide },
  { original := ⟨29482, by norm_num⟩, p := 343997, hp := Block29440.hp343997, r := 254772, t := 62443, hrt := by decide, hc1 := Block29440.hc1343997, hpExp := Block29440.hpExp343997, ht := by decide },
  { original := ⟨29483, by norm_num⟩, p := 343997, hp := Block29440.hp343997, r := 272299, t := 30395, hrt := by decide, hc1 := Block29440.hc1343997, hpExp := Block29440.hpExp343997, ht := by decide },
  { original := ⟨29484, by norm_num⟩, p := 344017, hp := Block29440.hp344017, r := 164401, t := 265544, hrt := by decide, hc1 := Block29440.hc1344017, hpExp := Block29440.hpExp344017, ht := by decide },
  { original := ⟨29485, by norm_num⟩, p := 344021, hp := Block29440.hp344021, r := 211431, t := 49559, hrt := by decide, hc1 := Block29440.hc1344021, hpExp := Block29440.hpExp344021, ht := by decide },
  { original := ⟨29486, by norm_num⟩, p := 344039, hp := Block29440.hp344039, r := 68663, t := 147782, hrt := by decide, hc1 := Block29440.hc1344039, hpExp := Block29440.hpExp344039, ht := by decide },
  { original := ⟨29487, by norm_num⟩, p := 344039, hp := Block29440.hp344039, r := 177611, t := 126970, hrt := by decide, hc1 := Block29440.hc1344039, hpExp := Block29440.hpExp344039, ht := by decide },
  { original := ⟨29488, by norm_num⟩, p := 344039, hp := Block29440.hp344039, r := 229628, t := 69287, hrt := by decide, hc1 := Block29440.hc1344039, hpExp := Block29440.hpExp344039, ht := by decide },
  { original := ⟨29489, by norm_num⟩, p := 344111, hp := Block29440.hp344111, r := 276790, t := 19220, hrt := by decide, hc1 := Block29440.hc1344111, hpExp := Block29440.hpExp344111, ht := by decide },
  { original := ⟨29490, by norm_num⟩, p := 344117, hp := Block29440.hp344117, r := 239684, t := 176007, hrt := by decide, hc1 := Block29440.hc1344117, hpExp := Block29440.hpExp344117, ht := by decide },
  { original := ⟨29491, by norm_num⟩, p := 344153, hp := Block29440.hp344153, r := 81699, t := 105347, hrt := by decide, hc1 := Block29440.hc1344153, hpExp := Block29440.hpExp344153, ht := by decide },
  { original := ⟨29492, by norm_num⟩, p := 344161, hp := Block29440.hp344161, r := 99074, t := 188092, hrt := by decide, hc1 := Block29440.hc1344161, hpExp := Block29440.hpExp344161, ht := by decide },
  { original := ⟨29493, by norm_num⟩, p := 344167, hp := Block29440.hp344167, r := 189538, t := 127988, hrt := by decide, hc1 := Block29440.hc1344167, hpExp := Block29440.hpExp344167, ht := by decide },
  { original := ⟨29494, by norm_num⟩, p := 344167, hp := Block29440.hp344167, r := 220179, t := 46655, hrt := by decide, hc1 := Block29440.hc1344167, hpExp := Block29440.hpExp344167, ht := by decide },
  { original := ⟨29495, by norm_num⟩, p := 344167, hp := Block29440.hp344167, r := 254675, t := 169524, hrt := by decide, hc1 := Block29440.hc1344167, hpExp := Block29440.hpExp344167, ht := by decide },
  { original := ⟨29496, by norm_num⟩, p := 344171, hp := Block29440.hp344171, r := 218841, t := 11971, hrt := by decide, hc1 := Block29440.hc1344171, hpExp := Block29440.hpExp344171, ht := by decide },
  { original := ⟨29497, by norm_num⟩, p := 344173, hp := Block29440.hp344173, r := 253691, t := 11224, hrt := by decide, hc1 := Block29440.hc1344173, hpExp := Block29440.hpExp344173, ht := by decide },
  { original := ⟨29498, by norm_num⟩, p := 344177, hp := Block29440.hp344177, r := 42580, t := 253165, hrt := by decide, hc1 := Block29440.hc1344177, hpExp := Block29440.hpExp344177, ht := by decide },
  { original := ⟨29499, by norm_num⟩, p := 344177, hp := Block29440.hp344177, r := 96588, t := 236301, hrt := by decide, hc1 := Block29440.hc1344177, hpExp := Block29440.hpExp344177, ht := by decide },
  { original := ⟨29500, by norm_num⟩, p := 344177, hp := Block29440.hp344177, r := 99013, t := 198888, hrt := by decide, hc1 := Block29440.hc1344177, hpExp := Block29440.hpExp344177, ht := by decide },
  { original := ⟨29501, by norm_num⟩, p := 344189, hp := Block29440.hp344189, r := 50503, t := 118266, hrt := by decide, hc1 := Block29440.hc1344189, hpExp := Block29440.hpExp344189, ht := by decide },
  { original := ⟨29502, by norm_num⟩, p := 344213, hp := Block29440.hp344213, r := 164715, t := 224473, hrt := by decide, hc1 := Block29440.hc1344213, hpExp := Block29440.hpExp344213, ht := by decide },
  { original := ⟨29503, by norm_num⟩, p := 344221, hp := Block29440.hp344221, r := 178442, t := 334543, hrt := by decide, hc1 := Block29440.hc1344221, hpExp := Block29440.hpExp344221, ht := by decide },
  { original := ⟨29504, by norm_num⟩, p := 344231, hp := Block29440.hp344231, r := 287137, t := 136665, hrt := by decide, hc1 := Block29440.hc1344231, hpExp := Block29440.hpExp344231, ht := by decide },
  { original := ⟨29505, by norm_num⟩, p := 344243, hp := Block29440.hp344243, r := 195273, t := 108395, hrt := by decide, hc1 := Block29440.hc1344243, hpExp := Block29440.hpExp344243, ht := by decide },
  { original := ⟨29506, by norm_num⟩, p := 344243, hp := Block29440.hp344243, r := 205335, t := 323811, hrt := by decide, hc1 := Block29440.hc1344243, hpExp := Block29440.hpExp344243, ht := by decide },
  { original := ⟨29507, by norm_num⟩, p := 344243, hp := Block29440.hp344243, r := 210858, t := 256280, hrt := by decide, hc1 := Block29440.hc1344243, hpExp := Block29440.hpExp344243, ht := by decide },
  { original := ⟨29508, by norm_num⟩, p := 344249, hp := Block29440.hp344249, r := 181757, t := 325430, hrt := by decide, hc1 := Block29440.hc1344249, hpExp := Block29440.hpExp344249, ht := by decide },
  { original := ⟨29509, by norm_num⟩, p := 344257, hp := Block29440.hp344257, r := 119775, t := 111456, hrt := by decide, hc1 := Block29440.hc1344257, hpExp := Block29440.hpExp344257, ht := by decide },
  { original := ⟨29510, by norm_num⟩, p := 344263, hp := Block29440.hp344263, r := 6662, t := 326797, hrt := by decide, hc1 := Block29440.hc1344263, hpExp := Block29440.hpExp344263, ht := by decide },
  { original := ⟨29511, by norm_num⟩, p := 344263, hp := Block29440.hp344263, r := 159061, t := 153188, hrt := by decide, hc1 := Block29440.hc1344263, hpExp := Block29440.hpExp344263, ht := by decide },
  { original := ⟨29512, by norm_num⟩, p := 344263, hp := Block29440.hp344263, r := 267461, t := 208541, hrt := by decide, hc1 := Block29440.hc1344263, hpExp := Block29440.hpExp344263, ht := by decide },
  { original := ⟨29513, by norm_num⟩, p := 344293, hp := Block29440.hp344293, r := 127187, t := 259034, hrt := by decide, hc1 := Block29440.hc1344293, hpExp := Block29440.hpExp344293, ht := by decide },
  { original := ⟨29514, by norm_num⟩, p := 344293, hp := Block29440.hp344293, r := 292387, t := 230804, hrt := by decide, hc1 := Block29440.hc1344293, hpExp := Block29440.hpExp344293, ht := by decide },
  { original := ⟨29515, by norm_num⟩, p := 344293, hp := Block29440.hp344293, r := 335210, t := 198748, hrt := by decide, hc1 := Block29440.hc1344293, hpExp := Block29440.hpExp344293, ht := by decide },
  { original := ⟨29516, by norm_num⟩, p := 344327, hp := Block29440.hp344327, r := 2019, t := 100034, hrt := by decide, hc1 := Block29440.hc1344327, hpExp := Block29440.hpExp344327, ht := by decide },
  { original := ⟨29517, by norm_num⟩, p := 344327, hp := Block29440.hp344327, r := 78095, t := 335521, hrt := by decide, hc1 := Block29440.hc1344327, hpExp := Block29440.hpExp344327, ht := by decide },
  { original := ⟨29518, by norm_num⟩, p := 344327, hp := Block29440.hp344327, r := 171467, t := 253099, hrt := by decide, hc1 := Block29440.hc1344327, hpExp := Block29440.hpExp344327, ht := by decide },
  { original := ⟨29519, by norm_num⟩, p := 344347, hp := Block29440.hp344347, r := 33034, t := 52008, hrt := by decide, hc1 := Block29440.hc1344347, hpExp := Block29440.hpExp344347, ht := by decide },
  { original := ⟨29520, by norm_num⟩, p := 344353, hp := Block29440.hp344353, r := 17900, t := 91263, hrt := by decide, hc1 := Block29440.hc1344353, hpExp := Block29440.hpExp344353, ht := by decide },
  { original := ⟨29521, by norm_num⟩, p := 344417, hp := Block29440.hp344417, r := 318123, t := 307179, hrt := by decide, hc1 := Block29440.hc1344417, hpExp := Block29440.hpExp344417, ht := by decide },
  { original := ⟨29522, by norm_num⟩, p := 344429, hp := Block29440.hp344429, r := 294982, t := 225042, hrt := by decide, hc1 := Block29440.hc1344429, hpExp := Block29440.hpExp344429, ht := by decide },
  { original := ⟨29523, by norm_num⟩, p := 344453, hp := Block29440.hp344453, r := 184858, t := 153413, hrt := by decide, hc1 := Block29440.hc1344453, hpExp := Block29440.hpExp344453, ht := by decide },
  { original := ⟨29524, by norm_num⟩, p := 344483, hp := Block29440.hp344483, r := 16403, t := 12480, hrt := by decide, hc1 := Block29440.hc1344483, hpExp := Block29440.hpExp344483, ht := by decide },
  { original := ⟨29525, by norm_num⟩, p := 344497, hp := Block29440.hp344497, r := 165385, t := 217895, hrt := by decide, hc1 := Block29440.hc1344497, hpExp := Block29440.hpExp344497, ht := by decide },
  { original := ⟨29526, by norm_num⟩, p := 344497, hp := Block29440.hp344497, r := 218102, t := 295804, hrt := by decide, hc1 := Block29440.hc1344497, hpExp := Block29440.hpExp344497, ht := by decide },
  { original := ⟨29527, by norm_num⟩, p := 344497, hp := Block29440.hp344497, r := 343579, t := 175295, hrt := by decide, hc1 := Block29440.hc1344497, hpExp := Block29440.hpExp344497, ht := by decide },
  { original := ⟨29528, by norm_num⟩, p := 344543, hp := Block29440.hp344543, r := 41618, t := 261321, hrt := by decide, hc1 := Block29440.hc1344543, hpExp := Block29440.hpExp344543, ht := by decide },
  { original := ⟨29529, by norm_num⟩, p := 344567, hp := Block29440.hp344567, r := 3806, t := 149336, hrt := by decide, hc1 := Block29440.hc1344567, hpExp := Block29440.hpExp344567, ht := by decide },
  { original := ⟨29530, by norm_num⟩, p := 344587, hp := Block29440.hp344587, r := 50485, t := 28433, hrt := by decide, hc1 := Block29440.hc1344587, hpExp := Block29440.hpExp344587, ht := by decide },
  { original := ⟨29531, by norm_num⟩, p := 344599, hp := Block29440.hp344599, r := 243512, t := 169150, hrt := by decide, hc1 := Block29440.hc1344599, hpExp := Block29440.hpExp344599, ht := by decide },
  { original := ⟨29532, by norm_num⟩, p := 344621, hp := Block29440.hp344621, r := 108281, t := 316969, hrt := by decide, hc1 := Block29440.hc1344621, hpExp := Block29440.hpExp344621, ht := by decide },
  { original := ⟨29533, by norm_num⟩, p := 344629, hp := Block29440.hp344629, r := 289817, t := 94940, hrt := by decide, hc1 := Block29440.hc1344629, hpExp := Block29440.hpExp344629, ht := by decide },
  { original := ⟨29534, by norm_num⟩, p := 344671, hp := Block29440.hp344671, r := 11278, t := 121313, hrt := by decide, hc1 := Block29440.hc1344671, hpExp := Block29440.hpExp344671, ht := by decide },
  { original := ⟨29535, by norm_num⟩, p := 344681, hp := Block29440.hp344681, r := 292267, t := 112480, hrt := by decide, hc1 := Block29440.hc1344681, hpExp := Block29440.hpExp344681, ht := by decide },
  { original := ⟨29536, by norm_num⟩, p := 344683, hp := Block29440.hp344683, r := 17140, t := 274988, hrt := by decide, hc1 := Block29440.hc1344683, hpExp := Block29440.hpExp344683, ht := by decide },
  { original := ⟨29537, by norm_num⟩, p := 344693, hp := Block29440.hp344693, r := 182913, t := 257054, hrt := by decide, hc1 := Block29440.hc1344693, hpExp := Block29440.hpExp344693, ht := by decide },
  { original := ⟨29538, by norm_num⟩, p := 344693, hp := Block29440.hp344693, r := 261738, t := 145802, hrt := by decide, hc1 := Block29440.hc1344693, hpExp := Block29440.hpExp344693, ht := by decide },
  { original := ⟨29539, by norm_num⟩, p := 344693, hp := Block29440.hp344693, r := 272415, t := 286530, hrt := by decide, hc1 := Block29440.hc1344693, hpExp := Block29440.hpExp344693, ht := by decide },
  { original := ⟨29540, by norm_num⟩, p := 344719, hp := Block29440.hp344719, r := 284109, t := 152025, hrt := by decide, hc1 := Block29440.hc1344719, hpExp := Block29440.hpExp344719, ht := by decide },
  { original := ⟨29541, by norm_num⟩, p := 344749, hp := Block29440.hp344749, r := 69600, t := 141076, hrt := by decide, hc1 := Block29440.hc1344749, hpExp := Block29440.hpExp344749, ht := by decide },
  { original := ⟨29542, by norm_num⟩, p := 344759, hp := Block29440.hp344759, r := 9400, t := 273719, hrt := by decide, hc1 := Block29440.hc1344759, hpExp := Block29440.hpExp344759, ht := by decide },
  { original := ⟨29543, by norm_num⟩, p := 344791, hp := Block29440.hp344791, r := 274598, t := 91848, hrt := by decide, hc1 := Block29440.hc1344791, hpExp := Block29440.hpExp344791, ht := by decide },
  { original := ⟨29544, by norm_num⟩, p := 344797, hp := Block29440.hp344797, r := 3093, t := 80863, hrt := by decide, hc1 := Block29440.hc1344797, hpExp := Block29440.hpExp344797, ht := by decide },
  { original := ⟨29545, by norm_num⟩, p := 344801, hp := Block29440.hp344801, r := 242905, t := 208513, hrt := by decide, hc1 := Block29440.hc1344801, hpExp := Block29440.hpExp344801, ht := by decide },
  { original := ⟨29546, by norm_num⟩, p := 344819, hp := Block29440.hp344819, r := 40735, t := 214036, hrt := by decide, hc1 := Block29440.hc1344819, hpExp := Block29440.hpExp344819, ht := by decide },
  { original := ⟨29547, by norm_num⟩, p := 344821, hp := Block29440.hp344821, r := 70857, t := 37627, hrt := by decide, hc1 := Block29440.hc1344821, hpExp := Block29440.hpExp344821, ht := by decide },
  { original := ⟨29548, by norm_num⟩, p := 344843, hp := Block29440.hp344843, r := 27158, t := 48844, hrt := by decide, hc1 := Block29440.hc1344843, hpExp := Block29440.hpExp344843, ht := by decide },
  { original := ⟨29549, by norm_num⟩, p := 344843, hp := Block29440.hp344843, r := 49618, t := 177917, hrt := by decide, hc1 := Block29440.hc1344843, hpExp := Block29440.hpExp344843, ht := by decide },
  { original := ⟨29550, by norm_num⟩, p := 344843, hp := Block29440.hp344843, r := 309704, t := 118082, hrt := by decide, hc1 := Block29440.hc1344843, hpExp := Block29440.hpExp344843, ht := by decide },
  { original := ⟨29551, by norm_num⟩, p := 344857, hp := Block29440.hp344857, r := 27751, t := 133128, hrt := by decide, hc1 := Block29440.hc1344857, hpExp := Block29440.hpExp344857, ht := by decide },
  { original := ⟨29552, by norm_num⟩, p := 344863, hp := Block29440.hp344863, r := 263140, t := 125059, hrt := by decide, hc1 := Block29440.hc1344863, hpExp := Block29440.hpExp344863, ht := by decide },
  { original := ⟨29553, by norm_num⟩, p := 344873, hp := Block29440.hp344873, r := 255426, t := 231993, hrt := by decide, hc1 := Block29440.hc1344873, hpExp := Block29440.hpExp344873, ht := by decide },
  { original := ⟨29554, by norm_num⟩, p := 344893, hp := Block29440.hp344893, r := 307506, t := 318007, hrt := by decide, hc1 := Block29440.hc1344893, hpExp := Block29440.hpExp344893, ht := by decide },
  { original := ⟨29555, by norm_num⟩, p := 344917, hp := Block29440.hp344917, r := 48758, t := 340881, hrt := by decide, hc1 := Block29440.hc1344917, hpExp := Block29440.hpExp344917, ht := by decide },
  { original := ⟨29556, by norm_num⟩, p := 344921, hp := Block29440.hp344921, r := 243823, t := 260208, hrt := by decide, hc1 := Block29440.hc1344921, hpExp := Block29440.hpExp344921, ht := by decide },
  { original := ⟨29557, by norm_num⟩, p := 344941, hp := Block29440.hp344941, r := 152522, t := 98295, hrt := by decide, hc1 := Block29440.hc1344941, hpExp := Block29440.hpExp344941, ht := by decide },
  { original := ⟨29558, by norm_num⟩, p := 344941, hp := Block29440.hp344941, r := 189104, t := 20386, hrt := by decide, hc1 := Block29440.hc1344941, hpExp := Block29440.hpExp344941, ht := by decide },
  { original := ⟨29559, by norm_num⟩, p := 344941, hp := Block29440.hp344941, r := 205594, t := 226260, hrt := by decide, hc1 := Block29440.hc1344941, hpExp := Block29440.hpExp344941, ht := by decide },
  { original := ⟨29560, by norm_num⟩, p := 344957, hp := Block29440.hp344957, r := 244151, t := 102106, hrt := by decide, hc1 := Block29440.hc1344957, hpExp := Block29440.hpExp344957, ht := by decide },
  { original := ⟨29561, by norm_num⟩, p := 344959, hp := Block29440.hp344959, r := 101229, t := 247260, hrt := by decide, hc1 := Block29440.hc1344959, hpExp := Block29440.hpExp344959, ht := by decide },
  { original := ⟨29562, by norm_num⟩, p := 344969, hp := Block29440.hp344969, r := 227700, t := 117963, hrt := by decide, hc1 := Block29440.hc1344969, hpExp := Block29440.hpExp344969, ht := by decide },
  { original := ⟨29563, by norm_num⟩, p := 345001, hp := Block29440.hp345001, r := 206109, t := 54724, hrt := by decide, hc1 := Block29440.hc1345001, hpExp := Block29440.hpExp345001, ht := by decide },
  { original := ⟨29564, by norm_num⟩, p := 345017, hp := Block29440.hp345017, r := 132074, t := 270486, hrt := by decide, hc1 := Block29440.hc1345017, hpExp := Block29440.hpExp345017, ht := by decide },
  { original := ⟨29565, by norm_num⟩, p := 345017, hp := Block29440.hp345017, r := 177383, t := 33223, hrt := by decide, hc1 := Block29440.hc1345017, hpExp := Block29440.hpExp345017, ht := by decide },
  { original := ⟨29566, by norm_num⟩, p := 345017, hp := Block29440.hp345017, r := 279750, t := 41308, hrt := by decide, hc1 := Block29440.hc1345017, hpExp := Block29440.hpExp345017, ht := by decide },
  { original := ⟨29567, by norm_num⟩, p := 345019, hp := Block29440.hp345019, r := 187311, t := 308736, hrt := by decide, hc1 := Block29440.hc1345019, hpExp := Block29440.hpExp345019, ht := by decide },
  { original := ⟨29568, by norm_num⟩, p := 345041, hp := Block29440.hp345041, r := 165283, t := 256710, hrt := by decide, hc1 := Block29440.hc1345041, hpExp := Block29440.hpExp345041, ht := by decide },
  { original := ⟨29569, by norm_num⟩, p := 345089, hp := Block29440.hp345089, r := 80526, t := 49864, hrt := by decide, hc1 := Block29440.hc1345089, hpExp := Block29440.hpExp345089, ht := by decide },
  { original := ⟨29570, by norm_num⟩, p := 345109, hp := Block29440.hp345109, r := 117376, t := 178706, hrt := by decide, hc1 := Block29440.hc1345109, hpExp := Block29440.hpExp345109, ht := by decide },
  { original := ⟨29571, by norm_num⟩, p := 345133, hp := Block29440.hp345133, r := 260867, t := 34625, hrt := by decide, hc1 := Block29440.hc1345133, hpExp := Block29440.hpExp345133, ht := by decide },
  { original := ⟨29572, by norm_num⟩, p := 345143, hp := Block29440.hp345143, r := 65064, t := 13772, hrt := by decide, hc1 := Block29440.hc1345143, hpExp := Block29440.hpExp345143, ht := by decide },
  { original := ⟨29573, by norm_num⟩, p := 345181, hp := Block29440.hp345181, r := 102247, t := 288044, hrt := by decide, hc1 := Block29440.hc1345181, hpExp := Block29440.hpExp345181, ht := by decide },
  { original := ⟨29574, by norm_num⟩, p := 345181, hp := Block29440.hp345181, r := 158537, t := 37319, hrt := by decide, hc1 := Block29440.hc1345181, hpExp := Block29440.hpExp345181, ht := by decide },
  { original := ⟨29575, by norm_num⟩, p := 345181, hp := Block29440.hp345181, r := 201820, t := 19818, hrt := by decide, hc1 := Block29440.hc1345181, hpExp := Block29440.hpExp345181, ht := by decide },
  { original := ⟨29576, by norm_num⟩, p := 345221, hp := Block29440.hp345221, r := 47505, t := 58443, hrt := by decide, hc1 := Block29440.hc1345221, hpExp := Block29440.hpExp345221, ht := by decide },
  { original := ⟨29577, by norm_num⟩, p := 345227, hp := Block29440.hp345227, r := 18082, t := 255102, hrt := by decide, hc1 := Block29440.hc1345227, hpExp := Block29440.hpExp345227, ht := by decide },
  { original := ⟨29578, by norm_num⟩, p := 345259, hp := Block29440.hp345259, r := 73267, t := 187783, hrt := by decide, hc1 := Block29440.hc1345259, hpExp := Block29440.hpExp345259, ht := by decide },
  { original := ⟨29579, by norm_num⟩, p := 345271, hp := Block29440.hp345271, r := 184867, t := 214729, hrt := by decide, hc1 := Block29440.hc1345271, hpExp := Block29440.hpExp345271, ht := by decide },
  { original := ⟨29580, by norm_num⟩, p := 345307, hp := Block29440.hp345307, r := 108703, t := 16960, hrt := by decide, hc1 := Block29440.hc1345307, hpExp := Block29440.hpExp345307, ht := by decide },
  { original := ⟨29581, by norm_num⟩, p := 345329, hp := Block29440.hp345329, r := 123443, t := 146684, hrt := by decide, hc1 := Block29440.hc1345329, hpExp := Block29440.hpExp345329, ht := by decide },
  { original := ⟨29582, by norm_num⟩, p := 345379, hp := Block29440.hp345379, r := 113316, t := 79132, hrt := by decide, hc1 := Block29440.hc1345379, hpExp := Block29440.hpExp345379, ht := by decide },
  { original := ⟨29583, by norm_num⟩, p := 345379, hp := Block29440.hp345379, r := 263641, t := 36455, hrt := by decide, hc1 := Block29440.hc1345379, hpExp := Block29440.hpExp345379, ht := by decide },
  { original := ⟨29584, by norm_num⟩, p := 345379, hp := Block29440.hp345379, r := 328657, t := 229792, hrt := by decide, hc1 := Block29440.hc1345379, hpExp := Block29440.hpExp345379, ht := by decide },
  { original := ⟨29585, by norm_num⟩, p := 345451, hp := Block29440.hp345451, r := 308086, t := 127797, hrt := by decide, hc1 := Block29440.hc1345451, hpExp := Block29440.hpExp345451, ht := by decide },
  { original := ⟨29586, by norm_num⟩, p := 345461, hp := Block29440.hp345461, r := 296626, t := 314406, hrt := by decide, hc1 := Block29440.hc1345461, hpExp := Block29440.hpExp345461, ht := by decide },
  { original := ⟨29587, by norm_num⟩, p := 345461, hp := Block29440.hp345461, r := 297128, t := 122409, hrt := by decide, hc1 := Block29440.hc1345461, hpExp := Block29440.hpExp345461, ht := by decide },
  { original := ⟨29588, by norm_num⟩, p := 345461, hp := Block29440.hp345461, r := 304177, t := 254107, hrt := by decide, hc1 := Block29440.hc1345461, hpExp := Block29440.hpExp345461, ht := by decide },
  { original := ⟨29589, by norm_num⟩, p := 345463, hp := Block29440.hp345463, r := 326473, t := 155922, hrt := by decide, hc1 := Block29440.hc1345463, hpExp := Block29440.hpExp345463, ht := by decide },
  { original := ⟨29590, by norm_num⟩, p := 345473, hp := Block29440.hp345473, r := 329593, t := 5549, hrt := by decide, hc1 := Block29440.hc1345473, hpExp := Block29440.hpExp345473, ht := by decide },
  { original := ⟨29591, by norm_num⟩, p := 345479, hp := Block29440.hp345479, r := 15963, t := 241264, hrt := by decide, hc1 := Block29440.hc1345479, hpExp := Block29440.hpExp345479, ht := by decide },
  { original := ⟨29592, by norm_num⟩, p := 345479, hp := Block29440.hp345479, r := 190502, t := 144635, hrt := by decide, hc1 := Block29440.hc1345479, hpExp := Block29440.hpExp345479, ht := by decide },
  { original := ⟨29593, by norm_num⟩, p := 345479, hp := Block29440.hp345479, r := 203918, t := 305059, hrt := by decide, hc1 := Block29440.hc1345479, hpExp := Block29440.hpExp345479, ht := by decide },
  { original := ⟨29594, by norm_num⟩, p := 345517, hp := Block29440.hp345517, r := 162604, t := 122389, hrt := by decide, hc1 := Block29440.hc1345517, hpExp := Block29440.hpExp345517, ht := by decide },
  { original := ⟨29595, by norm_num⟩, p := 345551, hp := Block29440.hp345551, r := 161677, t := 88446, hrt := by decide, hc1 := Block29440.hc1345551, hpExp := Block29440.hpExp345551, ht := by decide },
  { original := ⟨29596, by norm_num⟩, p := 345571, hp := Block29440.hp345571, r := 126620, t := 114462, hrt := by decide, hc1 := Block29440.hc1345571, hpExp := Block29440.hpExp345571, ht := by decide },
  { original := ⟨29597, by norm_num⟩, p := 345577, hp := Block29440.hp345577, r := 293173, t := 81221, hrt := by decide, hc1 := Block29440.hc1345577, hpExp := Block29440.hpExp345577, ht := by decide },
  { original := ⟨29598, by norm_num⟩, p := 345581, hp := Block29440.hp345581, r := 165505, t := 180136, hrt := by decide, hc1 := Block29440.hc1345581, hpExp := Block29440.hpExp345581, ht := by decide },
  { original := ⟨29599, by norm_num⟩, p := 345581, hp := Block29440.hp345581, r := 219006, t := 333141, hrt := by decide, hc1 := Block29440.hc1345581, hpExp := Block29440.hpExp345581, ht := by decide },
  { original := ⟨29600, by norm_num⟩, p := 345581, hp := Block29440.hp345581, r := 269159, t := 177885, hrt := by decide, hc1 := Block29440.hc1345581, hpExp := Block29440.hpExp345581, ht := by decide },
  { original := ⟨29601, by norm_num⟩, p := 345601, hp := Block29440.hp345601, r := 176446, t := 319620, hrt := by decide, hc1 := Block29440.hc1345601, hpExp := Block29440.hpExp345601, ht := by decide },
  { original := ⟨29602, by norm_num⟩, p := 345601, hp := Block29440.hp345601, r := 279128, t := 165640, hrt := by decide, hc1 := Block29440.hc1345601, hpExp := Block29440.hpExp345601, ht := by decide },
  { original := ⟨29603, by norm_num⟩, p := 345601, hp := Block29440.hp345601, r := 298183, t := 205942, hrt := by decide, hc1 := Block29440.hc1345601, hpExp := Block29440.hpExp345601, ht := by decide },
  { original := ⟨29604, by norm_num⟩, p := 345607, hp := Block29440.hp345607, r := 78536, t := 260305, hrt := by decide, hc1 := Block29440.hc1345607, hpExp := Block29440.hpExp345607, ht := by decide },
  { original := ⟨29605, by norm_num⟩, p := 345607, hp := Block29440.hp345607, r := 96425, t := 36547, hrt := by decide, hc1 := Block29440.hc1345607, hpExp := Block29440.hpExp345607, ht := by decide },
  { original := ⟨29606, by norm_num⟩, p := 345607, hp := Block29440.hp345607, r := 168661, t := 48755, hrt := by decide, hc1 := Block29440.hc1345607, hpExp := Block29440.hpExp345607, ht := by decide },
  { original := ⟨29607, by norm_num⟩, p := 345659, hp := Block29440.hp345659, r := 85924, t := 61367, hrt := by decide, hc1 := Block29440.hc1345659, hpExp := Block29440.hpExp345659, ht := by decide },
  { original := ⟨29608, by norm_num⟩, p := 345659, hp := Block29440.hp345659, r := 249235, t := 260585, hrt := by decide, hc1 := Block29440.hc1345659, hpExp := Block29440.hpExp345659, ht := by decide },
  { original := ⟨29609, by norm_num⟩, p := 345659, hp := Block29440.hp345659, r := 263532, t := 23707, hrt := by decide, hc1 := Block29440.hc1345659, hpExp := Block29440.hpExp345659, ht := by decide },
  { original := ⟨29610, by norm_num⟩, p := 345673, hp := Block29440.hp345673, r := 89033, t := 179961, hrt := by decide, hc1 := Block29440.hc1345673, hpExp := Block29440.hpExp345673, ht := by decide },
  { original := ⟨29611, by norm_num⟩, p := 345689, hp := Block29440.hp345689, r := 167155, t := 326139, hrt := by decide, hc1 := Block29440.hc1345689, hpExp := Block29440.hpExp345689, ht := by decide },
  { original := ⟨29612, by norm_num⟩, p := 345701, hp := Block29440.hp345701, r := 217652, t := 97101, hrt := by decide, hc1 := Block29440.hc1345701, hpExp := Block29440.hpExp345701, ht := by decide },
  { original := ⟨29613, by norm_num⟩, p := 345701, hp := Block29440.hp345701, r := 265242, t := 148700, hrt := by decide, hc1 := Block29440.hc1345701, hpExp := Block29440.hpExp345701, ht := by decide },
  { original := ⟨29614, by norm_num⟩, p := 345701, hp := Block29440.hp345701, r := 296986, t := 99900, hrt := by decide, hc1 := Block29440.hc1345701, hpExp := Block29440.hpExp345701, ht := by decide },
  { original := ⟨29615, by norm_num⟩, p := 345707, hp := Block29440.hp345707, r := 61191, t := 52636, hrt := by decide, hc1 := Block29440.hc1345707, hpExp := Block29440.hpExp345707, ht := by decide },
  { original := ⟨29616, by norm_num⟩, p := 345727, hp := Block29440.hp345727, r := 161863, t := 1857, hrt := by decide, hc1 := Block29440.hc1345727, hpExp := Block29440.hpExp345727, ht := by decide },
  { original := ⟨29617, by norm_num⟩, p := 345727, hp := Block29440.hp345727, r := 204091, t := 304832, hrt := by decide, hc1 := Block29440.hc1345727, hpExp := Block29440.hpExp345727, ht := by decide },
  { original := ⟨29618, by norm_num⟩, p := 345727, hp := Block29440.hp345727, r := 240779, t := 39038, hrt := by decide, hc1 := Block29440.hc1345727, hpExp := Block29440.hpExp345727, ht := by decide },
  { original := ⟨29619, by norm_num⟩, p := 345733, hp := Block29440.hp345733, r := 53437, t := 111406, hrt := by decide, hc1 := Block29440.hc1345733, hpExp := Block29440.hpExp345733, ht := by decide },
  { original := ⟨29620, by norm_num⟩, p := 345749, hp := Block29440.hp345749, r := 208164, t := 109633, hrt := by decide, hc1 := Block29440.hc1345749, hpExp := Block29440.hpExp345749, ht := by decide },
  { original := ⟨29621, by norm_num⟩, p := 345757, hp := Block29440.hp345757, r := 330993, t := 18402, hrt := by decide, hc1 := Block29440.hc1345757, hpExp := Block29440.hpExp345757, ht := by decide },
  { original := ⟨29622, by norm_num⟩, p := 345769, hp := Block29440.hp345769, r := 30623, t := 7272, hrt := by decide, hc1 := Block29440.hc1345769, hpExp := Block29440.hpExp345769, ht := by decide },
  { original := ⟨29623, by norm_num⟩, p := 345769, hp := Block29440.hp345769, r := 31479, t := 174344, hrt := by decide, hc1 := Block29440.hc1345769, hpExp := Block29440.hpExp345769, ht := by decide },
  { original := ⟨29624, by norm_num⟩, p := 345769, hp := Block29440.hp345769, r := 103829, t := 164153, hrt := by decide, hc1 := Block29440.hc1345769, hpExp := Block29440.hpExp345769, ht := by decide },
  { original := ⟨29625, by norm_num⟩, p := 345817, hp := Block29440.hp345817, r := 22622, t := 264090, hrt := by decide, hc1 := Block29440.hc1345817, hpExp := Block29440.hpExp345817, ht := by decide },
  { original := ⟨29626, by norm_num⟩, p := 345823, hp := Block29440.hp345823, r := 230856, t := 4108, hrt := by decide, hc1 := Block29440.hc1345823, hpExp := Block29440.hpExp345823, ht := by decide },
  { original := ⟨29627, by norm_num⟩, p := 345853, hp := Block29440.hp345853, r := 291068, t := 4039, hrt := by decide, hc1 := Block29440.hc1345853, hpExp := Block29440.hpExp345853, ht := by decide },
  { original := ⟨29628, by norm_num⟩, p := 345869, hp := Block29440.hp345869, r := 342232, t := 157295, hrt := by decide, hc1 := Block29440.hc1345869, hpExp := Block29440.hpExp345869, ht := by decide },
  { original := ⟨29629, by norm_num⟩, p := 345881, hp := Block29440.hp345881, r := 62496, t := 87771, hrt := by decide, hc1 := Block29440.hc1345881, hpExp := Block29440.hpExp345881, ht := by decide },
  { original := ⟨29630, by norm_num⟩, p := 345881, hp := Block29440.hp345881, r := 190680, t := 89695, hrt := by decide, hc1 := Block29440.hc1345881, hpExp := Block29440.hpExp345881, ht := by decide },
  { original := ⟨29631, by norm_num⟩, p := 345881, hp := Block29440.hp345881, r := 298857, t := 168415, hrt := by decide, hc1 := Block29440.hc1345881, hpExp := Block29440.hpExp345881, ht := by decide },
  { original := ⟨29632, by norm_num⟩, p := 345887, hp := Block29440.hp345887, r := 77851, t := 292676, hrt := by decide, hc1 := Block29440.hc1345887, hpExp := Block29440.hpExp345887, ht := by decide },
  { original := ⟨29633, by norm_num⟩, p := 345887, hp := Block29440.hp345887, r := 103592, t := 78604, hrt := by decide, hc1 := Block29440.hc1345887, hpExp := Block29440.hpExp345887, ht := by decide },
  { original := ⟨29634, by norm_num⟩, p := 345887, hp := Block29440.hp345887, r := 261038, t := 320494, hrt := by decide, hc1 := Block29440.hc1345887, hpExp := Block29440.hpExp345887, ht := by decide },
  { original := ⟨29635, by norm_num⟩, p := 345907, hp := Block29440.hp345907, r := 68495, t := 311075, hrt := by decide, hc1 := Block29440.hc1345907, hpExp := Block29440.hpExp345907, ht := by decide },
  { original := ⟨29636, by norm_num⟩, p := 345923, hp := Block29440.hp345923, r := 73355, t := 203915, hrt := by decide, hc1 := Block29440.hc1345923, hpExp := Block29440.hpExp345923, ht := by decide },
  { original := ⟨29637, by norm_num⟩, p := 345937, hp := Block29440.hp345937, r := 303046, t := 172267, hrt := by decide, hc1 := Block29440.hc1345937, hpExp := Block29440.hpExp345937, ht := by decide },
  { original := ⟨29638, by norm_num⟩, p := 346039, hp := Block29440.hp346039, r := 283078, t := 18041, hrt := by decide, hc1 := Block29440.hc1346039, hpExp := Block29440.hpExp346039, ht := by decide },
  { original := ⟨29639, by norm_num⟩, p := 346051, hp := Block29440.hp346051, r := 27514, t := 119907, hrt := by decide, hc1 := Block29440.hc1346051, hpExp := Block29440.hpExp346051, ht := by decide },
  { original := ⟨29640, by norm_num⟩, p := 346051, hp := Block29440.hp346051, r := 53661, t := 208975, hrt := by decide, hc1 := Block29440.hc1346051, hpExp := Block29440.hpExp346051, ht := by decide },
  { original := ⟨29641, by norm_num⟩, p := 346051, hp := Block29440.hp346051, r := 154450, t := 17169, hrt := by decide, hc1 := Block29440.hc1346051, hpExp := Block29440.hpExp346051, ht := by decide },
  { original := ⟨29642, by norm_num⟩, p := 346079, hp := Block29440.hp346079, r := 113734, t := 149603, hrt := by decide, hc1 := Block29440.hc1346079, hpExp := Block29440.hpExp346079, ht := by decide },
  { original := ⟨29643, by norm_num⟩, p := 346111, hp := Block29440.hp346111, r := 29066, t := 245630, hrt := by decide, hc1 := Block29440.hc1346111, hpExp := Block29440.hpExp346111, ht := by decide },
  { original := ⟨29644, by norm_num⟩, p := 346117, hp := Block29440.hp346117, r := 293757, t := 101236, hrt := by decide, hc1 := Block29440.hc1346117, hpExp := Block29440.hpExp346117, ht := by decide },
  { original := ⟨29645, by norm_num⟩, p := 346139, hp := Block29440.hp346139, r := 91057, t := 216232, hrt := by decide, hc1 := Block29440.hc1346139, hpExp := Block29440.hpExp346139, ht := by decide },
  { original := ⟨29646, by norm_num⟩, p := 346141, hp := Block29440.hp346141, r := 21906, t := 56579, hrt := by decide, hc1 := Block29440.hc1346141, hpExp := Block29440.hpExp346141, ht := by decide },
  { original := ⟨29647, by norm_num⟩, p := 346147, hp := Block29440.hp346147, r := 176365, t := 133181, hrt := by decide, hc1 := Block29440.hc1346147, hpExp := Block29440.hpExp346147, ht := by decide },
  { original := ⟨29648, by norm_num⟩, p := 346169, hp := Block29440.hp346169, r := 198416, t := 260325, hrt := by decide, hc1 := Block29440.hc1346169, hpExp := Block29440.hpExp346169, ht := by decide },
  { original := ⟨29649, by norm_num⟩, p := 346187, hp := Block29440.hp346187, r := 104365, t := 105670, hrt := by decide, hc1 := Block29440.hc1346187, hpExp := Block29440.hpExp346187, ht := by decide },
  { original := ⟨29650, by norm_num⟩, p := 346187, hp := Block29440.hp346187, r := 194050, t := 197004, hrt := by decide, hc1 := Block29440.hc1346187, hpExp := Block29440.hpExp346187, ht := by decide },
  { original := ⟨29651, by norm_num⟩, p := 346187, hp := Block29440.hp346187, r := 320696, t := 43513, hrt := by decide, hc1 := Block29440.hc1346187, hpExp := Block29440.hpExp346187, ht := by decide },
  { original := ⟨29652, by norm_num⟩, p := 346201, hp := Block29440.hp346201, r := 257352, t := 335347, hrt := by decide, hc1 := Block29440.hc1346201, hpExp := Block29440.hpExp346201, ht := by decide },
  { original := ⟨29653, by norm_num⟩, p := 346217, hp := Block29440.hp346217, r := 34568, t := 147523, hrt := by decide, hc1 := Block29440.hc1346217, hpExp := Block29440.hpExp346217, ht := by decide },
  { original := ⟨29654, by norm_num⟩, p := 346259, hp := Block29440.hp346259, r := 215499, t := 87124, hrt := by decide, hc1 := Block29440.hc1346259, hpExp := Block29440.hpExp346259, ht := by decide },
  { original := ⟨29655, by norm_num⟩, p := 346261, hp := Block29440.hp346261, r := 228780, t := 46129, hrt := by decide, hc1 := Block29440.hc1346261, hpExp := Block29440.hpExp346261, ht := by decide },
  { original := ⟨29656, by norm_num⟩, p := 346277, hp := Block29440.hp346277, r := 94389, t := 159455, hrt := by decide, hc1 := Block29440.hc1346277, hpExp := Block29440.hpExp346277, ht := by decide },
  { original := ⟨29657, by norm_num⟩, p := 346303, hp := Block29440.hp346303, r := 54054, t := 270719, hrt := by decide, hc1 := Block29440.hc1346303, hpExp := Block29440.hpExp346303, ht := by decide },
  { original := ⟨29658, by norm_num⟩, p := 346309, hp := Block29440.hp346309, r := 182223, t := 198059, hrt := by decide, hc1 := Block29440.hc1346309, hpExp := Block29440.hpExp346309, ht := by decide },
  { original := ⟨29659, by norm_num⟩, p := 346321, hp := Block29440.hp346321, r := 22210, t := 245344, hrt := by decide, hc1 := Block29440.hc1346321, hpExp := Block29440.hpExp346321, ht := by decide },
  { original := ⟨29660, by norm_num⟩, p := 346331, hp := Block29440.hp346331, r := 140843, t := 12667, hrt := by decide, hc1 := Block29440.hc1346331, hpExp := Block29440.hpExp346331, ht := by decide },
  { original := ⟨29661, by norm_num⟩, p := 346349, hp := Block29440.hp346349, r := 130104, t := 156964, hrt := by decide, hc1 := Block29440.hc1346349, hpExp := Block29440.hpExp346349, ht := by decide },
  { original := ⟨29662, by norm_num⟩, p := 346349, hp := Block29440.hp346349, r := 147622, t := 290587, hrt := by decide, hc1 := Block29440.hc1346349, hpExp := Block29440.hpExp346349, ht := by decide },
  { original := ⟨29663, by norm_num⟩, p := 346349, hp := Block29440.hp346349, r := 269753, t := 245147, hrt := by decide, hc1 := Block29440.hc1346349, hpExp := Block29440.hpExp346349, ht := by decide },
  { original := ⟨29664, by norm_num⟩, p := 346361, hp := Block29440.hp346361, r := 161269, t := 234712, hrt := by decide, hc1 := Block29440.hc1346361, hpExp := Block29440.hpExp346361, ht := by decide },
  { original := ⟨29665, by norm_num⟩, p := 346373, hp := Block29440.hp346373, r := 273581, t := 303183, hrt := by decide, hc1 := Block29440.hc1346373, hpExp := Block29440.hpExp346373, ht := by decide },
  { original := ⟨29666, by norm_num⟩, p := 346391, hp := Block29440.hp346391, r := 275573, t := 275953, hrt := by decide, hc1 := Block29440.hc1346391, hpExp := Block29440.hpExp346391, ht := by decide },
  { original := ⟨29667, by norm_num⟩, p := 346393, hp := Block29440.hp346393, r := 246449, t := 93045, hrt := by decide, hc1 := Block29440.hc1346393, hpExp := Block29440.hpExp346393, ht := by decide },
  { original := ⟨29668, by norm_num⟩, p := 346397, hp := Block29440.hp346397, r := 105174, t := 189304, hrt := by decide, hc1 := Block29440.hc1346397, hpExp := Block29440.hpExp346397, ht := by decide },
  { original := ⟨29669, by norm_num⟩, p := 346417, hp := Block29440.hp346417, r := 24637, t := 179401, hrt := by decide, hc1 := Block29440.hc1346417, hpExp := Block29440.hpExp346417, ht := by decide },
  { original := ⟨29670, by norm_num⟩, p := 346417, hp := Block29440.hp346417, r := 77184, t := 200531, hrt := by decide, hc1 := Block29440.hc1346417, hpExp := Block29440.hpExp346417, ht := by decide },
  { original := ⟨29671, by norm_num⟩, p := 346417, hp := Block29440.hp346417, r := 322516, t := 312902, hrt := by decide, hc1 := Block29440.hc1346417, hpExp := Block29440.hpExp346417, ht := by decide },
  { original := ⟨29672, by norm_num⟩, p := 346439, hp := Block29440.hp346439, r := 23702, t := 335993, hrt := by decide, hc1 := Block29440.hc1346439, hpExp := Block29440.hpExp346439, ht := by decide },
  { original := ⟨29673, by norm_num⟩, p := 346441, hp := Block29440.hp346441, r := 49727, t := 200251, hrt := by decide, hc1 := Block29440.hc1346441, hpExp := Block29440.hpExp346441, ht := by decide },
  { original := ⟨29674, by norm_num⟩, p := 346447, hp := Block29440.hp346447, r := 303788, t := 172083, hrt := by decide, hc1 := Block29440.hc1346447, hpExp := Block29440.hpExp346447, ht := by decide },
  { original := ⟨29675, by norm_num⟩, p := 346469, hp := Block29440.hp346469, r := 19130, t := 98614, hrt := by decide, hc1 := Block29440.hc1346469, hpExp := Block29440.hpExp346469, ht := by decide },
  { original := ⟨29676, by norm_num⟩, p := 346469, hp := Block29440.hp346469, r := 149054, t := 178335, hrt := by decide, hc1 := Block29440.hc1346469, hpExp := Block29440.hpExp346469, ht := by decide },
  { original := ⟨29677, by norm_num⟩, p := 346469, hp := Block29440.hp346469, r := 194900, t := 69520, hrt := by decide, hc1 := Block29440.hc1346469, hpExp := Block29440.hpExp346469, ht := by decide },
  { original := ⟨29678, by norm_num⟩, p := 346529, hp := Block29440.hp346529, r := 166829, t := 67500, hrt := by decide, hc1 := Block29440.hc1346529, hpExp := Block29440.hpExp346529, ht := by decide },
  { original := ⟨29679, by norm_num⟩, p := 346543, hp := Block29440.hp346543, r := 257137, t := 3019, hrt := by decide, hc1 := Block29440.hc1346543, hpExp := Block29440.hpExp346543, ht := by decide },
  { original := ⟨29680, by norm_num⟩, p := 346553, hp := Block29440.hp346553, r := 158298, t := 260763, hrt := by decide, hc1 := Block29440.hc1346553, hpExp := Block29440.hpExp346553, ht := by decide },
  { original := ⟨29681, by norm_num⟩, p := 346553, hp := Block29440.hp346553, r := 248504, t := 65010, hrt := by decide, hc1 := Block29440.hc1346553, hpExp := Block29440.hpExp346553, ht := by decide },
  { original := ⟨29682, by norm_num⟩, p := 346553, hp := Block29440.hp346553, r := 273202, t := 20780, hrt := by decide, hc1 := Block29440.hc1346553, hpExp := Block29440.hpExp346553, ht := by decide },
  { original := ⟨29683, by norm_num⟩, p := 346559, hp := Block29440.hp346559, r := 113960, t := 267810, hrt := by decide, hc1 := Block29440.hc1346559, hpExp := Block29440.hpExp346559, ht := by decide },
  { original := ⟨29684, by norm_num⟩, p := 346559, hp := Block29440.hp346559, r := 173223, t := 270685, hrt := by decide, hc1 := Block29440.hc1346559, hpExp := Block29440.hpExp346559, ht := by decide },
  { original := ⟨29685, by norm_num⟩, p := 346559, hp := Block29440.hp346559, r := 280135, t := 154623, hrt := by decide, hc1 := Block29440.hc1346559, hpExp := Block29440.hpExp346559, ht := by decide },
  { original := ⟨29686, by norm_num⟩, p := 346561, hp := Block29440.hp346561, r := 273411, t := 332529, hrt := by decide, hc1 := Block29440.hc1346561, hpExp := Block29440.hpExp346561, ht := by decide },
  { original := ⟨29687, by norm_num⟩, p := 346589, hp := Block29440.hp346589, r := 200019, t := 234350, hrt := by decide, hc1 := Block29440.hc1346589, hpExp := Block29440.hpExp346589, ht := by decide },
  { original := ⟨29688, by norm_num⟩, p := 346589, hp := Block29440.hp346589, r := 289378, t := 342882, hrt := by decide, hc1 := Block29440.hc1346589, hpExp := Block29440.hpExp346589, ht := by decide },
  { original := ⟨29689, by norm_num⟩, p := 346589, hp := Block29440.hp346589, r := 303258, t := 115946, hrt := by decide, hc1 := Block29440.hc1346589, hpExp := Block29440.hpExp346589, ht := by decide },
  { original := ⟨29690, by norm_num⟩, p := 346601, hp := Block29440.hp346601, r := 214261, t := 191558, hrt := by decide, hc1 := Block29440.hc1346601, hpExp := Block29440.hpExp346601, ht := by decide },
  { original := ⟨29691, by norm_num⟩, p := 346607, hp := Block29440.hp346607, r := 324736, t := 238953, hrt := by decide, hc1 := Block29440.hc1346607, hpExp := Block29440.hpExp346607, ht := by decide },
  { original := ⟨29692, by norm_num⟩, p := 346627, hp := Block29440.hp346627, r := 131516, t := 62570, hrt := by decide, hc1 := Block29440.hc1346627, hpExp := Block29440.hpExp346627, ht := by decide },
  { original := ⟨29693, by norm_num⟩, p := 346649, hp := Block29440.hp346649, r := 13596, t := 20903, hrt := by decide, hc1 := Block29440.hc1346649, hpExp := Block29440.hpExp346649, ht := by decide },
  { original := ⟨29694, by norm_num⟩, p := 346667, hp := Block29440.hp346667, r := 195985, t := 175590, hrt := by decide, hc1 := Block29440.hc1346667, hpExp := Block29440.hpExp346667, ht := by decide },
  { original := ⟨29695, by norm_num⟩, p := 346699, hp := Block29440.hp346699, r := 239942, t := 78507, hrt := by decide, hc1 := Block29440.hc1346699, hpExp := Block29440.hpExp346699, ht := by decide },
  { original := ⟨29696, by norm_num⟩, p := 346711, hp := Block29440.hp346711, r := 207873, t := 227558, hrt := by decide, hc1 := Block29440.hc1346711, hpExp := Block29440.hpExp346711, ht := by decide },
  { original := ⟨29697, by norm_num⟩, p := 346721, hp := Block29440.hp346721, r := 284046, t := 69313, hrt := by decide, hc1 := Block29440.hc1346721, hpExp := Block29440.hpExp346721, ht := by decide },
  { original := ⟨29698, by norm_num⟩, p := 346751, hp := Block29440.hp346751, r := 49596, t := 206807, hrt := by decide, hc1 := Block29440.hc1346751, hpExp := Block29440.hpExp346751, ht := by decide },
  { original := ⟨29699, by norm_num⟩, p := 346793, hp := Block29440.hp346793, r := 193077, t := 97691, hrt := by decide, hc1 := Block29440.hc1346793, hpExp := Block29440.hpExp346793, ht := by decide },
  { original := ⟨29700, by norm_num⟩, p := 346793, hp := Block29440.hp346793, r := 254752, t := 97385, hrt := by decide, hc1 := Block29440.hc1346793, hpExp := Block29440.hpExp346793, ht := by decide },
  { original := ⟨29701, by norm_num⟩, p := 346793, hp := Block29440.hp346793, r := 324324, t := 151717, hrt := by decide, hc1 := Block29440.hc1346793, hpExp := Block29440.hpExp346793, ht := by decide },
  { original := ⟨29702, by norm_num⟩, p := 346831, hp := Block29440.hp346831, r := 297868, t := 38399, hrt := by decide, hc1 := Block29440.hc1346831, hpExp := Block29440.hpExp346831, ht := by decide },
  { original := ⟨29703, by norm_num⟩, p := 346849, hp := Block29440.hp346849, r := 9658, t := 135344, hrt := by decide, hc1 := Block29440.hc1346849, hpExp := Block29440.hpExp346849, ht := by decide },
  { original := ⟨29704, by norm_num⟩, p := 346873, hp := Block29440.hp346873, r := 178829, t := 42509, hrt := by decide, hc1 := Block29440.hc1346873, hpExp := Block29440.hpExp346873, ht := by decide },
  { original := ⟨29705, by norm_num⟩, p := 346891, hp := Block29440.hp346891, r := 72085, t := 139526, hrt := by decide, hc1 := Block29440.hc1346891, hpExp := Block29440.hpExp346891, ht := by decide },
  { original := ⟨29706, by norm_num⟩, p := 346903, hp := Block29440.hp346903, r := 91540, t := 346073, hrt := by decide, hc1 := Block29440.hc1346903, hpExp := Block29440.hpExp346903, ht := by decide },
  { original := ⟨29707, by norm_num⟩, p := 346903, hp := Block29440.hp346903, r := 191070, t := 44304, hrt := by decide, hc1 := Block29440.hc1346903, hpExp := Block29440.hpExp346903, ht := by decide },
  { original := ⟨29708, by norm_num⟩, p := 346903, hp := Block29440.hp346903, r := 245638, t := 303429, hrt := by decide, hc1 := Block29440.hc1346903, hpExp := Block29440.hpExp346903, ht := by decide },
  { original := ⟨29709, by norm_num⟩, p := 346933, hp := Block29440.hp346933, r := 152369, t := 109201, hrt := by decide, hc1 := Block29440.hc1346933, hpExp := Block29440.hpExp346933, ht := by decide },
  { original := ⟨29710, by norm_num⟩, p := 346943, hp := Block29440.hp346943, r := 267439, t := 157329, hrt := by decide, hc1 := Block29440.hc1346943, hpExp := Block29440.hpExp346943, ht := by decide },
  { original := ⟨29711, by norm_num⟩, p := 346961, hp := Block29440.hp346961, r := 168024, t := 8834, hrt := by decide, hc1 := Block29440.hc1346961, hpExp := Block29440.hpExp346961, ht := by decide },
  { original := ⟨29712, by norm_num⟩, p := 346963, hp := Block29440.hp346963, r := 3896, t := 306330, hrt := by decide, hc1 := Block29440.hc1346963, hpExp := Block29440.hpExp346963, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime29440 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert29440 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert29440_original : CertSeq 29440 cert29440 := by intro i; fin_cases i <;> rfl

theorem cert29440_rawRoot (i : Fin 256) : rawEval (cert29440 i).p (cert29440 i).r = 0 := by
  exact cert_rawRoot (cert29440 i)

@[simp] theorem prime29440_absNorm (i : Fin 256) :
    (prime29440 i).asIdeal.absNorm = (cert29440 i).p := by
  simp [prime29440]

@[simp] theorem prime29440_inertiaDeg (i : Fin 256) :
    (prime29440 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime29440]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert29440_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert29440_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime29440_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime29440_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
