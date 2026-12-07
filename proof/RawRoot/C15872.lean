import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block15872
theorem hp173291 : Nat.Prime 173291 := by norm_num
theorem hc1173291 : (K28Cubic.c1 : ZMod 173291) ≠ 0 := by decide
theorem hpExp173291 : ¬ 173291 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 173291 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp173357 : Nat.Prime 173357 := by norm_num
theorem hc1173357 : (K28Cubic.c1 : ZMod 173357) ≠ 0 := by decide
theorem hpExp173357 : ¬ 173357 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 173357 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp173429 : Nat.Prime 173429 := by norm_num
theorem hc1173429 : (K28Cubic.c1 : ZMod 173429) ≠ 0 := by decide
theorem hpExp173429 : ¬ 173429 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 173429 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp173431 : Nat.Prime 173431 := by norm_num
theorem hc1173431 : (K28Cubic.c1 : ZMod 173431) ≠ 0 := by decide
theorem hpExp173431 : ¬ 173431 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 173431 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp173473 : Nat.Prime 173473 := by norm_num
theorem hc1173473 : (K28Cubic.c1 : ZMod 173473) ≠ 0 := by decide
theorem hpExp173473 : ¬ 173473 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 173473 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp173491 : Nat.Prime 173491 := by norm_num
theorem hc1173491 : (K28Cubic.c1 : ZMod 173491) ≠ 0 := by decide
theorem hpExp173491 : ¬ 173491 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 173491 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp173497 : Nat.Prime 173497 := by norm_num
theorem hc1173497 : (K28Cubic.c1 : ZMod 173497) ≠ 0 := by decide
theorem hpExp173497 : ¬ 173497 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 173497 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp173501 : Nat.Prime 173501 := by norm_num
theorem hc1173501 : (K28Cubic.c1 : ZMod 173501) ≠ 0 := by decide
theorem hpExp173501 : ¬ 173501 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 173501 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp173531 : Nat.Prime 173531 := by norm_num
theorem hc1173531 : (K28Cubic.c1 : ZMod 173531) ≠ 0 := by decide
theorem hpExp173531 : ¬ 173531 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 173531 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp173539 : Nat.Prime 173539 := by norm_num
theorem hc1173539 : (K28Cubic.c1 : ZMod 173539) ≠ 0 := by decide
theorem hpExp173539 : ¬ 173539 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 173539 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp173543 : Nat.Prime 173543 := by norm_num
theorem hc1173543 : (K28Cubic.c1 : ZMod 173543) ≠ 0 := by decide
theorem hpExp173543 : ¬ 173543 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 173543 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp173549 : Nat.Prime 173549 := by norm_num
theorem hc1173549 : (K28Cubic.c1 : ZMod 173549) ≠ 0 := by decide
theorem hpExp173549 : ¬ 173549 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 173549 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp173561 : Nat.Prime 173561 := by norm_num
theorem hc1173561 : (K28Cubic.c1 : ZMod 173561) ≠ 0 := by decide
theorem hpExp173561 : ¬ 173561 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 173561 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp173573 : Nat.Prime 173573 := by norm_num
theorem hc1173573 : (K28Cubic.c1 : ZMod 173573) ≠ 0 := by decide
theorem hpExp173573 : ¬ 173573 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 173573 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp173617 : Nat.Prime 173617 := by norm_num
theorem hc1173617 : (K28Cubic.c1 : ZMod 173617) ≠ 0 := by decide
theorem hpExp173617 : ¬ 173617 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 173617 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp173647 : Nat.Prime 173647 := by norm_num
theorem hc1173647 : (K28Cubic.c1 : ZMod 173647) ≠ 0 := by decide
theorem hpExp173647 : ¬ 173647 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 173647 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp173669 : Nat.Prime 173669 := by norm_num
theorem hc1173669 : (K28Cubic.c1 : ZMod 173669) ≠ 0 := by decide
theorem hpExp173669 : ¬ 173669 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 173669 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp173671 : Nat.Prime 173671 := by norm_num
theorem hc1173671 : (K28Cubic.c1 : ZMod 173671) ≠ 0 := by decide
theorem hpExp173671 : ¬ 173671 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 173671 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp173683 : Nat.Prime 173683 := by norm_num
theorem hc1173683 : (K28Cubic.c1 : ZMod 173683) ≠ 0 := by decide
theorem hpExp173683 : ¬ 173683 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 173683 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp173687 : Nat.Prime 173687 := by norm_num
theorem hc1173687 : (K28Cubic.c1 : ZMod 173687) ≠ 0 := by decide
theorem hpExp173687 : ¬ 173687 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 173687 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp173699 : Nat.Prime 173699 := by norm_num
theorem hc1173699 : (K28Cubic.c1 : ZMod 173699) ≠ 0 := by decide
theorem hpExp173699 : ¬ 173699 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 173699 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp173707 : Nat.Prime 173707 := by norm_num
theorem hc1173707 : (K28Cubic.c1 : ZMod 173707) ≠ 0 := by decide
theorem hpExp173707 : ¬ 173707 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 173707 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp173743 : Nat.Prime 173743 := by norm_num
theorem hc1173743 : (K28Cubic.c1 : ZMod 173743) ≠ 0 := by decide
theorem hpExp173743 : ¬ 173743 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 173743 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp173773 : Nat.Prime 173773 := by norm_num
theorem hc1173773 : (K28Cubic.c1 : ZMod 173773) ≠ 0 := by decide
theorem hpExp173773 : ¬ 173773 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 173773 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp173783 : Nat.Prime 173783 := by norm_num
theorem hc1173783 : (K28Cubic.c1 : ZMod 173783) ≠ 0 := by decide
theorem hpExp173783 : ¬ 173783 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 173783 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp173807 : Nat.Prime 173807 := by norm_num
theorem hc1173807 : (K28Cubic.c1 : ZMod 173807) ≠ 0 := by decide
theorem hpExp173807 : ¬ 173807 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 173807 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp173819 : Nat.Prime 173819 := by norm_num
theorem hc1173819 : (K28Cubic.c1 : ZMod 173819) ≠ 0 := by decide
theorem hpExp173819 : ¬ 173819 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 173819 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp173827 : Nat.Prime 173827 := by norm_num
theorem hc1173827 : (K28Cubic.c1 : ZMod 173827) ≠ 0 := by decide
theorem hpExp173827 : ¬ 173827 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 173827 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp173867 : Nat.Prime 173867 := by norm_num
theorem hc1173867 : (K28Cubic.c1 : ZMod 173867) ≠ 0 := by decide
theorem hpExp173867 : ¬ 173867 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 173867 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp173897 : Nat.Prime 173897 := by norm_num
theorem hc1173897 : (K28Cubic.c1 : ZMod 173897) ≠ 0 := by decide
theorem hpExp173897 : ¬ 173897 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 173897 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp173909 : Nat.Prime 173909 := by norm_num
theorem hc1173909 : (K28Cubic.c1 : ZMod 173909) ≠ 0 := by decide
theorem hpExp173909 : ¬ 173909 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 173909 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp173917 : Nat.Prime 173917 := by norm_num
theorem hc1173917 : (K28Cubic.c1 : ZMod 173917) ≠ 0 := by decide
theorem hpExp173917 : ¬ 173917 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 173917 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp173923 : Nat.Prime 173923 := by norm_num
theorem hc1173923 : (K28Cubic.c1 : ZMod 173923) ≠ 0 := by decide
theorem hpExp173923 : ¬ 173923 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 173923 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp173933 : Nat.Prime 173933 := by norm_num
theorem hc1173933 : (K28Cubic.c1 : ZMod 173933) ≠ 0 := by decide
theorem hpExp173933 : ¬ 173933 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 173933 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp173977 : Nat.Prime 173977 := by norm_num
theorem hc1173977 : (K28Cubic.c1 : ZMod 173977) ≠ 0 := by decide
theorem hpExp173977 : ¬ 173977 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 173977 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp173981 : Nat.Prime 173981 := by norm_num
theorem hc1173981 : (K28Cubic.c1 : ZMod 173981) ≠ 0 := by decide
theorem hpExp173981 : ¬ 173981 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 173981 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp173993 : Nat.Prime 173993 := by norm_num
theorem hc1173993 : (K28Cubic.c1 : ZMod 173993) ≠ 0 := by decide
theorem hpExp173993 : ¬ 173993 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 173993 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp174007 : Nat.Prime 174007 := by norm_num
theorem hc1174007 : (K28Cubic.c1 : ZMod 174007) ≠ 0 := by decide
theorem hpExp174007 : ¬ 174007 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 174007 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp174047 : Nat.Prime 174047 := by norm_num
theorem hc1174047 : (K28Cubic.c1 : ZMod 174047) ≠ 0 := by decide
theorem hpExp174047 : ¬ 174047 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 174047 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp174061 : Nat.Prime 174061 := by norm_num
theorem hc1174061 : (K28Cubic.c1 : ZMod 174061) ≠ 0 := by decide
theorem hpExp174061 : ¬ 174061 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 174061 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp174071 : Nat.Prime 174071 := by norm_num
theorem hc1174071 : (K28Cubic.c1 : ZMod 174071) ≠ 0 := by decide
theorem hpExp174071 : ¬ 174071 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 174071 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp174077 : Nat.Prime 174077 := by norm_num
theorem hc1174077 : (K28Cubic.c1 : ZMod 174077) ≠ 0 := by decide
theorem hpExp174077 : ¬ 174077 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 174077 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp174079 : Nat.Prime 174079 := by norm_num
theorem hc1174079 : (K28Cubic.c1 : ZMod 174079) ≠ 0 := by decide
theorem hpExp174079 : ¬ 174079 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 174079 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp174091 : Nat.Prime 174091 := by norm_num
theorem hc1174091 : (K28Cubic.c1 : ZMod 174091) ≠ 0 := by decide
theorem hpExp174091 : ¬ 174091 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 174091 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp174101 : Nat.Prime 174101 := by norm_num
theorem hc1174101 : (K28Cubic.c1 : ZMod 174101) ≠ 0 := by decide
theorem hpExp174101 : ¬ 174101 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 174101 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp174121 : Nat.Prime 174121 := by norm_num
theorem hc1174121 : (K28Cubic.c1 : ZMod 174121) ≠ 0 := by decide
theorem hpExp174121 : ¬ 174121 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 174121 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp174137 : Nat.Prime 174137 := by norm_num
theorem hc1174137 : (K28Cubic.c1 : ZMod 174137) ≠ 0 := by decide
theorem hpExp174137 : ¬ 174137 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 174137 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp174143 : Nat.Prime 174143 := by norm_num
theorem hc1174143 : (K28Cubic.c1 : ZMod 174143) ≠ 0 := by decide
theorem hpExp174143 : ¬ 174143 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 174143 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp174197 : Nat.Prime 174197 := by norm_num
theorem hc1174197 : (K28Cubic.c1 : ZMod 174197) ≠ 0 := by decide
theorem hpExp174197 : ¬ 174197 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 174197 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp174241 : Nat.Prime 174241 := by norm_num
theorem hc1174241 : (K28Cubic.c1 : ZMod 174241) ≠ 0 := by decide
theorem hpExp174241 : ¬ 174241 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 174241 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp174259 : Nat.Prime 174259 := by norm_num
theorem hc1174259 : (K28Cubic.c1 : ZMod 174259) ≠ 0 := by decide
theorem hpExp174259 : ¬ 174259 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 174259 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp174263 : Nat.Prime 174263 := by norm_num
theorem hc1174263 : (K28Cubic.c1 : ZMod 174263) ≠ 0 := by decide
theorem hpExp174263 : ¬ 174263 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 174263 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp174281 : Nat.Prime 174281 := by norm_num
theorem hc1174281 : (K28Cubic.c1 : ZMod 174281) ≠ 0 := by decide
theorem hpExp174281 : ¬ 174281 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 174281 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp174289 : Nat.Prime 174289 := by norm_num
theorem hc1174289 : (K28Cubic.c1 : ZMod 174289) ≠ 0 := by decide
theorem hpExp174289 : ¬ 174289 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 174289 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp174299 : Nat.Prime 174299 := by norm_num
theorem hc1174299 : (K28Cubic.c1 : ZMod 174299) ≠ 0 := by decide
theorem hpExp174299 : ¬ 174299 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 174299 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp174311 : Nat.Prime 174311 := by norm_num
theorem hc1174311 : (K28Cubic.c1 : ZMod 174311) ≠ 0 := by decide
theorem hpExp174311 : ¬ 174311 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 174311 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp174329 : Nat.Prime 174329 := by norm_num
theorem hc1174329 : (K28Cubic.c1 : ZMod 174329) ≠ 0 := by decide
theorem hpExp174329 : ¬ 174329 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 174329 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp174331 : Nat.Prime 174331 := by norm_num
theorem hc1174331 : (K28Cubic.c1 : ZMod 174331) ≠ 0 := by decide
theorem hpExp174331 : ¬ 174331 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 174331 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp174337 : Nat.Prime 174337 := by norm_num
theorem hc1174337 : (K28Cubic.c1 : ZMod 174337) ≠ 0 := by decide
theorem hpExp174337 : ¬ 174337 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 174337 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp174347 : Nat.Prime 174347 := by norm_num
theorem hc1174347 : (K28Cubic.c1 : ZMod 174347) ≠ 0 := by decide
theorem hpExp174347 : ¬ 174347 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 174347 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp174367 : Nat.Prime 174367 := by norm_num
theorem hc1174367 : (K28Cubic.c1 : ZMod 174367) ≠ 0 := by decide
theorem hpExp174367 : ¬ 174367 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 174367 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp174389 : Nat.Prime 174389 := by norm_num
theorem hc1174389 : (K28Cubic.c1 : ZMod 174389) ≠ 0 := by decide
theorem hpExp174389 : ¬ 174389 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 174389 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp174413 : Nat.Prime 174413 := by norm_num
theorem hc1174413 : (K28Cubic.c1 : ZMod 174413) ≠ 0 := by decide
theorem hpExp174413 : ¬ 174413 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 174413 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp174431 : Nat.Prime 174431 := by norm_num
theorem hc1174431 : (K28Cubic.c1 : ZMod 174431) ≠ 0 := by decide
theorem hpExp174431 : ¬ 174431 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 174431 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp174457 : Nat.Prime 174457 := by norm_num
theorem hc1174457 : (K28Cubic.c1 : ZMod 174457) ≠ 0 := by decide
theorem hpExp174457 : ¬ 174457 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 174457 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp174467 : Nat.Prime 174467 := by norm_num
theorem hc1174467 : (K28Cubic.c1 : ZMod 174467) ≠ 0 := by decide
theorem hpExp174467 : ¬ 174467 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 174467 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp174481 : Nat.Prime 174481 := by norm_num
theorem hc1174481 : (K28Cubic.c1 : ZMod 174481) ≠ 0 := by decide
theorem hpExp174481 : ¬ 174481 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 174481 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp174491 : Nat.Prime 174491 := by norm_num
theorem hc1174491 : (K28Cubic.c1 : ZMod 174491) ≠ 0 := by decide
theorem hpExp174491 : ¬ 174491 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 174491 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp174533 : Nat.Prime 174533 := by norm_num
theorem hc1174533 : (K28Cubic.c1 : ZMod 174533) ≠ 0 := by decide
theorem hpExp174533 : ¬ 174533 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 174533 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp174569 : Nat.Prime 174569 := by norm_num
theorem hc1174569 : (K28Cubic.c1 : ZMod 174569) ≠ 0 := by decide
theorem hpExp174569 : ¬ 174569 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 174569 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp174583 : Nat.Prime 174583 := by norm_num
theorem hc1174583 : (K28Cubic.c1 : ZMod 174583) ≠ 0 := by decide
theorem hpExp174583 : ¬ 174583 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 174583 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp174599 : Nat.Prime 174599 := by norm_num
theorem hc1174599 : (K28Cubic.c1 : ZMod 174599) ≠ 0 := by decide
theorem hpExp174599 : ¬ 174599 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 174599 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp174613 : Nat.Prime 174613 := by norm_num
theorem hc1174613 : (K28Cubic.c1 : ZMod 174613) ≠ 0 := by decide
theorem hpExp174613 : ¬ 174613 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 174613 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp174617 : Nat.Prime 174617 := by norm_num
theorem hc1174617 : (K28Cubic.c1 : ZMod 174617) ≠ 0 := by decide
theorem hpExp174617 : ¬ 174617 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 174617 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp174631 : Nat.Prime 174631 := by norm_num
theorem hc1174631 : (K28Cubic.c1 : ZMod 174631) ≠ 0 := by decide
theorem hpExp174631 : ¬ 174631 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 174631 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp174637 : Nat.Prime 174637 := by norm_num
theorem hc1174637 : (K28Cubic.c1 : ZMod 174637) ≠ 0 := by decide
theorem hpExp174637 : ¬ 174637 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 174637 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp174649 : Nat.Prime 174649 := by norm_num
theorem hc1174649 : (K28Cubic.c1 : ZMod 174649) ≠ 0 := by decide
theorem hpExp174649 : ¬ 174649 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 174649 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp174653 : Nat.Prime 174653 := by norm_num
theorem hc1174653 : (K28Cubic.c1 : ZMod 174653) ≠ 0 := by decide
theorem hpExp174653 : ¬ 174653 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 174653 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp174659 : Nat.Prime 174659 := by norm_num
theorem hc1174659 : (K28Cubic.c1 : ZMod 174659) ≠ 0 := by decide
theorem hpExp174659 : ¬ 174659 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 174659 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp174679 : Nat.Prime 174679 := by norm_num
theorem hc1174679 : (K28Cubic.c1 : ZMod 174679) ≠ 0 := by decide
theorem hpExp174679 : ¬ 174679 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 174679 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp174703 : Nat.Prime 174703 := by norm_num
theorem hc1174703 : (K28Cubic.c1 : ZMod 174703) ≠ 0 := by decide
theorem hpExp174703 : ¬ 174703 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 174703 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp174721 : Nat.Prime 174721 := by norm_num
theorem hc1174721 : (K28Cubic.c1 : ZMod 174721) ≠ 0 := by decide
theorem hpExp174721 : ¬ 174721 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 174721 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp174749 : Nat.Prime 174749 := by norm_num
theorem hc1174749 : (K28Cubic.c1 : ZMod 174749) ≠ 0 := by decide
theorem hpExp174749 : ¬ 174749 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 174749 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp174761 : Nat.Prime 174761 := by norm_num
theorem hc1174761 : (K28Cubic.c1 : ZMod 174761) ≠ 0 := by decide
theorem hpExp174761 : ¬ 174761 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 174761 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp174763 : Nat.Prime 174763 := by norm_num
theorem hc1174763 : (K28Cubic.c1 : ZMod 174763) ≠ 0 := by decide
theorem hpExp174763 : ¬ 174763 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 174763 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp174799 : Nat.Prime 174799 := by norm_num
theorem hc1174799 : (K28Cubic.c1 : ZMod 174799) ≠ 0 := by decide
theorem hpExp174799 : ¬ 174799 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 174799 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp174821 : Nat.Prime 174821 := by norm_num
theorem hc1174821 : (K28Cubic.c1 : ZMod 174821) ≠ 0 := by decide
theorem hpExp174821 : ¬ 174821 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 174821 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp174859 : Nat.Prime 174859 := by norm_num
theorem hc1174859 : (K28Cubic.c1 : ZMod 174859) ≠ 0 := by decide
theorem hpExp174859 : ¬ 174859 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 174859 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp174877 : Nat.Prime 174877 := by norm_num
theorem hc1174877 : (K28Cubic.c1 : ZMod 174877) ≠ 0 := by decide
theorem hpExp174877 : ¬ 174877 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 174877 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp174893 : Nat.Prime 174893 := by norm_num
theorem hc1174893 : (K28Cubic.c1 : ZMod 174893) ≠ 0 := by decide
theorem hpExp174893 : ¬ 174893 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 174893 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp174907 : Nat.Prime 174907 := by norm_num
theorem hc1174907 : (K28Cubic.c1 : ZMod 174907) ≠ 0 := by decide
theorem hpExp174907 : ¬ 174907 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 174907 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp174917 : Nat.Prime 174917 := by norm_num
theorem hc1174917 : (K28Cubic.c1 : ZMod 174917) ≠ 0 := by decide
theorem hpExp174917 : ¬ 174917 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 174917 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp174943 : Nat.Prime 174943 := by norm_num
theorem hc1174943 : (K28Cubic.c1 : ZMod 174943) ≠ 0 := by decide
theorem hpExp174943 : ¬ 174943 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 174943 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp174989 : Nat.Prime 174989 := by norm_num
theorem hc1174989 : (K28Cubic.c1 : ZMod 174989) ≠ 0 := by decide
theorem hpExp174989 : ¬ 174989 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 174989 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp175003 : Nat.Prime 175003 := by norm_num
theorem hc1175003 : (K28Cubic.c1 : ZMod 175003) ≠ 0 := by decide
theorem hpExp175003 : ¬ 175003 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 175003 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp175013 : Nat.Prime 175013 := by norm_num
theorem hc1175013 : (K28Cubic.c1 : ZMod 175013) ≠ 0 := by decide
theorem hpExp175013 : ¬ 175013 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 175013 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp175039 : Nat.Prime 175039 := by norm_num
theorem hc1175039 : (K28Cubic.c1 : ZMod 175039) ≠ 0 := by decide
theorem hpExp175039 : ¬ 175039 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 175039 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp175067 : Nat.Prime 175067 := by norm_num
theorem hc1175067 : (K28Cubic.c1 : ZMod 175067) ≠ 0 := by decide
theorem hpExp175067 : ¬ 175067 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 175067 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp175079 : Nat.Prime 175079 := by norm_num
theorem hc1175079 : (K28Cubic.c1 : ZMod 175079) ≠ 0 := by decide
theorem hpExp175079 : ¬ 175079 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 175079 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp175081 : Nat.Prime 175081 := by norm_num
theorem hc1175081 : (K28Cubic.c1 : ZMod 175081) ≠ 0 := by decide
theorem hpExp175081 : ¬ 175081 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 175081 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp175103 : Nat.Prime 175103 := by norm_num
theorem hc1175103 : (K28Cubic.c1 : ZMod 175103) ≠ 0 := by decide
theorem hpExp175103 : ¬ 175103 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 175103 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp175129 : Nat.Prime 175129 := by norm_num
theorem hc1175129 : (K28Cubic.c1 : ZMod 175129) ≠ 0 := by decide
theorem hpExp175129 : ¬ 175129 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 175129 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp175141 : Nat.Prime 175141 := by norm_num
theorem hc1175141 : (K28Cubic.c1 : ZMod 175141) ≠ 0 := by decide
theorem hpExp175141 : ¬ 175141 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 175141 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp175211 : Nat.Prime 175211 := by norm_num
theorem hc1175211 : (K28Cubic.c1 : ZMod 175211) ≠ 0 := by decide
theorem hpExp175211 : ¬ 175211 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 175211 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp175261 : Nat.Prime 175261 := by norm_num
theorem hc1175261 : (K28Cubic.c1 : ZMod 175261) ≠ 0 := by decide
theorem hpExp175261 : ¬ 175261 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 175261 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp175267 : Nat.Prime 175267 := by norm_num
theorem hc1175267 : (K28Cubic.c1 : ZMod 175267) ≠ 0 := by decide
theorem hpExp175267 : ¬ 175267 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 175267 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp175277 : Nat.Prime 175277 := by norm_num
theorem hc1175277 : (K28Cubic.c1 : ZMod 175277) ≠ 0 := by decide
theorem hpExp175277 : ¬ 175277 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 175277 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp175291 : Nat.Prime 175291 := by norm_num
theorem hc1175291 : (K28Cubic.c1 : ZMod 175291) ≠ 0 := by decide
theorem hpExp175291 : ¬ 175291 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 175291 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp175303 : Nat.Prime 175303 := by norm_num
theorem hc1175303 : (K28Cubic.c1 : ZMod 175303) ≠ 0 := by decide
theorem hpExp175303 : ¬ 175303 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 175303 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp175333 : Nat.Prime 175333 := by norm_num
theorem hc1175333 : (K28Cubic.c1 : ZMod 175333) ≠ 0 := by decide
theorem hpExp175333 : ¬ 175333 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 175333 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp175349 : Nat.Prime 175349 := by norm_num
theorem hc1175349 : (K28Cubic.c1 : ZMod 175349) ≠ 0 := by decide
theorem hpExp175349 : ¬ 175349 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 175349 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp175361 : Nat.Prime 175361 := by norm_num
theorem hc1175361 : (K28Cubic.c1 : ZMod 175361) ≠ 0 := by decide
theorem hpExp175361 : ¬ 175361 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 175361 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp175393 : Nat.Prime 175393 := by norm_num
theorem hc1175393 : (K28Cubic.c1 : ZMod 175393) ≠ 0 := by decide
theorem hpExp175393 : ¬ 175393 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 175393 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp175411 : Nat.Prime 175411 := by norm_num
theorem hc1175411 : (K28Cubic.c1 : ZMod 175411) ≠ 0 := by decide
theorem hpExp175411 : ¬ 175411 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 175411 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp175433 : Nat.Prime 175433 := by norm_num
theorem hc1175433 : (K28Cubic.c1 : ZMod 175433) ≠ 0 := by decide
theorem hpExp175433 : ¬ 175433 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 175433 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp175453 : Nat.Prime 175453 := by norm_num
theorem hc1175453 : (K28Cubic.c1 : ZMod 175453) ≠ 0 := by decide
theorem hpExp175453 : ¬ 175453 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 175453 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp175463 : Nat.Prime 175463 := by norm_num
theorem hc1175463 : (K28Cubic.c1 : ZMod 175463) ≠ 0 := by decide
theorem hpExp175463 : ¬ 175463 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 175463 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp175493 : Nat.Prime 175493 := by norm_num
theorem hc1175493 : (K28Cubic.c1 : ZMod 175493) ≠ 0 := by decide
theorem hpExp175493 : ¬ 175493 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 175493 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp175499 : Nat.Prime 175499 := by norm_num
theorem hc1175499 : (K28Cubic.c1 : ZMod 175499) ≠ 0 := by decide
theorem hpExp175499 : ¬ 175499 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 175499 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp175519 : Nat.Prime 175519 := by norm_num
theorem hc1175519 : (K28Cubic.c1 : ZMod 175519) ≠ 0 := by decide
theorem hpExp175519 : ¬ 175519 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 175519 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp175543 : Nat.Prime 175543 := by norm_num
theorem hc1175543 : (K28Cubic.c1 : ZMod 175543) ≠ 0 := by decide
theorem hpExp175543 : ¬ 175543 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 175543 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp175573 : Nat.Prime 175573 := by norm_num
theorem hc1175573 : (K28Cubic.c1 : ZMod 175573) ≠ 0 := by decide
theorem hpExp175573 : ¬ 175573 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 175573 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp175601 : Nat.Prime 175601 := by norm_num
theorem hc1175601 : (K28Cubic.c1 : ZMod 175601) ≠ 0 := by decide
theorem hpExp175601 : ¬ 175601 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 175601 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp175621 : Nat.Prime 175621 := by norm_num
theorem hc1175621 : (K28Cubic.c1 : ZMod 175621) ≠ 0 := by decide
theorem hpExp175621 : ¬ 175621 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 175621 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp175633 : Nat.Prime 175633 := by norm_num
theorem hc1175633 : (K28Cubic.c1 : ZMod 175633) ≠ 0 := by decide
theorem hpExp175633 : ¬ 175633 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 175633 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp175649 : Nat.Prime 175649 := by norm_num
theorem hc1175649 : (K28Cubic.c1 : ZMod 175649) ≠ 0 := by decide
theorem hpExp175649 : ¬ 175649 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 175649 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp175663 : Nat.Prime 175663 := by norm_num
theorem hc1175663 : (K28Cubic.c1 : ZMod 175663) ≠ 0 := by decide
theorem hpExp175663 : ¬ 175663 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 175663 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp175673 : Nat.Prime 175673 := by norm_num
theorem hc1175673 : (K28Cubic.c1 : ZMod 175673) ≠ 0 := by decide
theorem hpExp175673 : ¬ 175673 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 175673 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp175687 : Nat.Prime 175687 := by norm_num
theorem hc1175687 : (K28Cubic.c1 : ZMod 175687) ≠ 0 := by decide
theorem hpExp175687 : ¬ 175687 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 175687 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp175691 : Nat.Prime 175691 := by norm_num
theorem hc1175691 : (K28Cubic.c1 : ZMod 175691) ≠ 0 := by decide
theorem hpExp175691 : ¬ 175691 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 175691 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp175699 : Nat.Prime 175699 := by norm_num
theorem hc1175699 : (K28Cubic.c1 : ZMod 175699) ≠ 0 := by decide
theorem hpExp175699 : ¬ 175699 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 175699 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp175709 : Nat.Prime 175709 := by norm_num
theorem hc1175709 : (K28Cubic.c1 : ZMod 175709) ≠ 0 := by decide
theorem hpExp175709 : ¬ 175709 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 175709 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp175723 : Nat.Prime 175723 := by norm_num
theorem hc1175723 : (K28Cubic.c1 : ZMod 175723) ≠ 0 := by decide
theorem hpExp175723 : ¬ 175723 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 175723 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp175753 : Nat.Prime 175753 := by norm_num
theorem hc1175753 : (K28Cubic.c1 : ZMod 175753) ≠ 0 := by decide
theorem hpExp175753 : ¬ 175753 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 175753 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp175757 : Nat.Prime 175757 := by norm_num
theorem hc1175757 : (K28Cubic.c1 : ZMod 175757) ≠ 0 := by decide
theorem hpExp175757 : ¬ 175757 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 175757 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp175781 : Nat.Prime 175781 := by norm_num
theorem hc1175781 : (K28Cubic.c1 : ZMod 175781) ≠ 0 := by decide
theorem hpExp175781 : ¬ 175781 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 175781 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp175783 : Nat.Prime 175783 := by norm_num
theorem hc1175783 : (K28Cubic.c1 : ZMod 175783) ≠ 0 := by decide
theorem hpExp175783 : ¬ 175783 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 175783 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp175811 : Nat.Prime 175811 := by norm_num
theorem hc1175811 : (K28Cubic.c1 : ZMod 175811) ≠ 0 := by decide
theorem hpExp175811 : ¬ 175811 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 175811 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp175829 : Nat.Prime 175829 := by norm_num
theorem hc1175829 : (K28Cubic.c1 : ZMod 175829) ≠ 0 := by decide
theorem hpExp175829 : ¬ 175829 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 175829 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp175837 : Nat.Prime 175837 := by norm_num
theorem hc1175837 : (K28Cubic.c1 : ZMod 175837) ≠ 0 := by decide
theorem hpExp175837 : ¬ 175837 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 175837 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp175843 : Nat.Prime 175843 := by norm_num
theorem hc1175843 : (K28Cubic.c1 : ZMod 175843) ≠ 0 := by decide
theorem hpExp175843 : ¬ 175843 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 175843 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp175853 : Nat.Prime 175853 := by norm_num
theorem hc1175853 : (K28Cubic.c1 : ZMod 175853) ≠ 0 := by decide
theorem hpExp175853 : ¬ 175853 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 175853 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp175859 : Nat.Prime 175859 := by norm_num
theorem hc1175859 : (K28Cubic.c1 : ZMod 175859) ≠ 0 := by decide
theorem hpExp175859 : ¬ 175859 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 175859 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp175873 : Nat.Prime 175873 := by norm_num
theorem hc1175873 : (K28Cubic.c1 : ZMod 175873) ≠ 0 := by decide
theorem hpExp175873 : ¬ 175873 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 175873 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp175891 : Nat.Prime 175891 := by norm_num
theorem hc1175891 : (K28Cubic.c1 : ZMod 175891) ≠ 0 := by decide
theorem hpExp175891 : ¬ 175891 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 175891 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp175909 : Nat.Prime 175909 := by norm_num
theorem hc1175909 : (K28Cubic.c1 : ZMod 175909) ≠ 0 := by decide
theorem hpExp175909 : ¬ 175909 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 175909 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp175919 : Nat.Prime 175919 := by norm_num
theorem hc1175919 : (K28Cubic.c1 : ZMod 175919) ≠ 0 := by decide
theorem hpExp175919 : ¬ 175919 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 175919 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp175949 : Nat.Prime 175949 := by norm_num
theorem hc1175949 : (K28Cubic.c1 : ZMod 175949) ≠ 0 := by decide
theorem hpExp175949 : ¬ 175949 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 175949 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp175961 : Nat.Prime 175961 := by norm_num
theorem hc1175961 : (K28Cubic.c1 : ZMod 175961) ≠ 0 := by decide
theorem hpExp175961 : ¬ 175961 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 175961 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp175963 : Nat.Prime 175963 := by norm_num
theorem hc1175963 : (K28Cubic.c1 : ZMod 175963) ≠ 0 := by decide
theorem hpExp175963 : ¬ 175963 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 175963 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp175991 : Nat.Prime 175991 := by norm_num
theorem hc1175991 : (K28Cubic.c1 : ZMod 175991) ≠ 0 := by decide
theorem hpExp175991 : ¬ 175991 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 175991 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp176017 : Nat.Prime 176017 := by norm_num
theorem hc1176017 : (K28Cubic.c1 : ZMod 176017) ≠ 0 := by decide
theorem hpExp176017 : ¬ 176017 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 176017 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp176021 : Nat.Prime 176021 := by norm_num
theorem hc1176021 : (K28Cubic.c1 : ZMod 176021) ≠ 0 := by decide
theorem hpExp176021 : ¬ 176021 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 176021 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp176047 : Nat.Prime 176047 := by norm_num
theorem hc1176047 : (K28Cubic.c1 : ZMod 176047) ≠ 0 := by decide
theorem hpExp176047 : ¬ 176047 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 176047 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp176051 : Nat.Prime 176051 := by norm_num
theorem hc1176051 : (K28Cubic.c1 : ZMod 176051) ≠ 0 := by decide
theorem hpExp176051 : ¬ 176051 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 176051 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp176053 : Nat.Prime 176053 := by norm_num
theorem hc1176053 : (K28Cubic.c1 : ZMod 176053) ≠ 0 := by decide
theorem hpExp176053 : ¬ 176053 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 176053 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp176081 : Nat.Prime 176081 := by norm_num
theorem hc1176081 : (K28Cubic.c1 : ZMod 176081) ≠ 0 := by decide
theorem hpExp176081 : ¬ 176081 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 176081 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp176087 : Nat.Prime 176087 := by norm_num
theorem hc1176087 : (K28Cubic.c1 : ZMod 176087) ≠ 0 := by decide
theorem hpExp176087 : ¬ 176087 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 176087 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp176123 : Nat.Prime 176123 := by norm_num
theorem hc1176123 : (K28Cubic.c1 : ZMod 176123) ≠ 0 := by decide
theorem hpExp176123 : ¬ 176123 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 176123 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp176153 : Nat.Prime 176153 := by norm_num
theorem hc1176153 : (K28Cubic.c1 : ZMod 176153) ≠ 0 := by decide
theorem hpExp176153 : ¬ 176153 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 176153 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp176159 : Nat.Prime 176159 := by norm_num
theorem hc1176159 : (K28Cubic.c1 : ZMod 176159) ≠ 0 := by decide
theorem hpExp176159 : ¬ 176159 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 176159 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp176161 : Nat.Prime 176161 := by norm_num
theorem hc1176161 : (K28Cubic.c1 : ZMod 176161) ≠ 0 := by decide
theorem hpExp176161 : ¬ 176161 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 176161 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp176201 : Nat.Prime 176201 := by norm_num
theorem hc1176201 : (K28Cubic.c1 : ZMod 176201) ≠ 0 := by decide
theorem hpExp176201 : ¬ 176201 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 176201 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp176207 : Nat.Prime 176207 := by norm_num
theorem hc1176207 : (K28Cubic.c1 : ZMod 176207) ≠ 0 := by decide
theorem hpExp176207 : ¬ 176207 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 176207 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp176213 : Nat.Prime 176213 := by norm_num
theorem hc1176213 : (K28Cubic.c1 : ZMod 176213) ≠ 0 := by decide
theorem hpExp176213 : ¬ 176213 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 176213 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp176227 : Nat.Prime 176227 := by norm_num
theorem hc1176227 : (K28Cubic.c1 : ZMod 176227) ≠ 0 := by decide
theorem hpExp176227 : ¬ 176227 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 176227 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp176261 : Nat.Prime 176261 := by norm_num
theorem hc1176261 : (K28Cubic.c1 : ZMod 176261) ≠ 0 := by decide
theorem hpExp176261 : ¬ 176261 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 176261 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp176303 : Nat.Prime 176303 := by norm_num
theorem hc1176303 : (K28Cubic.c1 : ZMod 176303) ≠ 0 := by decide
theorem hpExp176303 : ¬ 176303 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 176303 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp176317 : Nat.Prime 176317 := by norm_num
theorem hc1176317 : (K28Cubic.c1 : ZMod 176317) ≠ 0 := by decide
theorem hpExp176317 : ¬ 176317 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 176317 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp176321 : Nat.Prime 176321 := by norm_num
theorem hc1176321 : (K28Cubic.c1 : ZMod 176321) ≠ 0 := by decide
theorem hpExp176321 : ¬ 176321 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 176321 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp176327 : Nat.Prime 176327 := by norm_num
theorem hc1176327 : (K28Cubic.c1 : ZMod 176327) ≠ 0 := by decide
theorem hpExp176327 : ¬ 176327 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 176327 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp176347 : Nat.Prime 176347 := by norm_num
theorem hc1176347 : (K28Cubic.c1 : ZMod 176347) ≠ 0 := by decide
theorem hpExp176347 : ¬ 176347 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 176347 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp176353 : Nat.Prime 176353 := by norm_num
theorem hc1176353 : (K28Cubic.c1 : ZMod 176353) ≠ 0 := by decide
theorem hpExp176353 : ¬ 176353 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 176353 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp176383 : Nat.Prime 176383 := by norm_num
theorem hc1176383 : (K28Cubic.c1 : ZMod 176383) ≠ 0 := by decide
theorem hpExp176383 : ¬ 176383 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 176383 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp176389 : Nat.Prime 176389 := by norm_num
theorem hc1176389 : (K28Cubic.c1 : ZMod 176389) ≠ 0 := by decide
theorem hpExp176389 : ¬ 176389 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 176389 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp176417 : Nat.Prime 176417 := by norm_num
theorem hc1176417 : (K28Cubic.c1 : ZMod 176417) ≠ 0 := by decide
theorem hpExp176417 : ¬ 176417 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 176417 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block15872

/-- Raw-root certificates 15872 through 16127; original columns are stored explicitly. -/
def cert15872 : Fin 256 → RootCert := ![
  { original := ⟨15889, by norm_num⟩, p := 173291, hp := Block15872.hp173291, r := 137198, t := 60187, hrt := by decide, hc1 := Block15872.hc1173291, hpExp := Block15872.hpExp173291, ht := by decide },
  { original := ⟨15890, by norm_num⟩, p := 173357, hp := Block15872.hp173357, r := 146500, t := 114259, hrt := by decide, hc1 := Block15872.hc1173357, hpExp := Block15872.hpExp173357, ht := by decide },
  { original := ⟨15891, by norm_num⟩, p := 173429, hp := Block15872.hp173429, r := 67418, t := 121057, hrt := by decide, hc1 := Block15872.hc1173429, hpExp := Block15872.hpExp173429, ht := by decide },
  { original := ⟨15892, by norm_num⟩, p := 173429, hp := Block15872.hp173429, r := 69862, t := 155575, hrt := by decide, hc1 := Block15872.hc1173429, hpExp := Block15872.hpExp173429, ht := by decide },
  { original := ⟨15893, by norm_num⟩, p := 173429, hp := Block15872.hp173429, r := 170485, t := 70226, hrt := by decide, hc1 := Block15872.hc1173429, hpExp := Block15872.hpExp173429, ht := by decide },
  { original := ⟨15894, by norm_num⟩, p := 173431, hp := Block15872.hp173431, r := 100721, t := 134068, hrt := by decide, hc1 := Block15872.hc1173431, hpExp := Block15872.hpExp173431, ht := by decide },
  { original := ⟨15895, by norm_num⟩, p := 173473, hp := Block15872.hp173473, r := 44493, t := 91972, hrt := by decide, hc1 := Block15872.hc1173473, hpExp := Block15872.hpExp173473, ht := by decide },
  { original := ⟨15896, by norm_num⟩, p := 173473, hp := Block15872.hp173473, r := 45971, t := 64618, hrt := by decide, hc1 := Block15872.hc1173473, hpExp := Block15872.hpExp173473, ht := by decide },
  { original := ⟨15897, by norm_num⟩, p := 173473, hp := Block15872.hp173473, r := 110205, t := 16883, hrt := by decide, hc1 := Block15872.hc1173473, hpExp := Block15872.hpExp173473, ht := by decide },
  { original := ⟨15898, by norm_num⟩, p := 173491, hp := Block15872.hp173491, r := 138385, t := 102197, hrt := by decide, hc1 := Block15872.hc1173491, hpExp := Block15872.hpExp173491, ht := by decide },
  { original := ⟨15899, by norm_num⟩, p := 173497, hp := Block15872.hp173497, r := 147765, t := 61795, hrt := by decide, hc1 := Block15872.hc1173497, hpExp := Block15872.hpExp173497, ht := by decide },
  { original := ⟨15900, by norm_num⟩, p := 173501, hp := Block15872.hp173501, r := 87360, t := 18075, hrt := by decide, hc1 := Block15872.hc1173501, hpExp := Block15872.hpExp173501, ht := by decide },
  { original := ⟨15901, by norm_num⟩, p := 173531, hp := Block15872.hp173531, r := 94071, t := 160365, hrt := by decide, hc1 := Block15872.hc1173531, hpExp := Block15872.hpExp173531, ht := by decide },
  { original := ⟨15902, by norm_num⟩, p := 173531, hp := Block15872.hp173531, r := 112326, t := 7215, hrt := by decide, hc1 := Block15872.hc1173531, hpExp := Block15872.hpExp173531, ht := by decide },
  { original := ⟨15903, by norm_num⟩, p := 173531, hp := Block15872.hp173531, r := 159930, t := 5951, hrt := by decide, hc1 := Block15872.hc1173531, hpExp := Block15872.hpExp173531, ht := by decide },
  { original := ⟨15904, by norm_num⟩, p := 173539, hp := Block15872.hp173539, r := 168613, t := 151030, hrt := by decide, hc1 := Block15872.hc1173539, hpExp := Block15872.hpExp173539, ht := by decide },
  { original := ⟨15905, by norm_num⟩, p := 173543, hp := Block15872.hp173543, r := 78641, t := 22672, hrt := by decide, hc1 := Block15872.hc1173543, hpExp := Block15872.hpExp173543, ht := by decide },
  { original := ⟨15906, by norm_num⟩, p := 173549, hp := Block15872.hp173549, r := 128298, t := 63892, hrt := by decide, hc1 := Block15872.hc1173549, hpExp := Block15872.hpExp173549, ht := by decide },
  { original := ⟨15907, by norm_num⟩, p := 173561, hp := Block15872.hp173561, r := 29260, t := 82466, hrt := by decide, hc1 := Block15872.hc1173561, hpExp := Block15872.hpExp173561, ht := by decide },
  { original := ⟨15908, by norm_num⟩, p := 173561, hp := Block15872.hp173561, r := 63481, t := 84902, hrt := by decide, hc1 := Block15872.hc1173561, hpExp := Block15872.hpExp173561, ht := by decide },
  { original := ⟨15909, by norm_num⟩, p := 173561, hp := Block15872.hp173561, r := 124609, t := 6193, hrt := by decide, hc1 := Block15872.hc1173561, hpExp := Block15872.hpExp173561, ht := by decide },
  { original := ⟨15910, by norm_num⟩, p := 173573, hp := Block15872.hp173573, r := 36403, t := 41850, hrt := by decide, hc1 := Block15872.hc1173573, hpExp := Block15872.hpExp173573, ht := by decide },
  { original := ⟨15911, by norm_num⟩, p := 173573, hp := Block15872.hp173573, r := 48174, t := 16761, hrt := by decide, hc1 := Block15872.hc1173573, hpExp := Block15872.hpExp173573, ht := by decide },
  { original := ⟨15912, by norm_num⟩, p := 173573, hp := Block15872.hp173573, r := 151633, t := 114962, hrt := by decide, hc1 := Block15872.hc1173573, hpExp := Block15872.hpExp173573, ht := by decide },
  { original := ⟨15913, by norm_num⟩, p := 173617, hp := Block15872.hp173617, r := 165657, t := 45773, hrt := by decide, hc1 := Block15872.hc1173617, hpExp := Block15872.hpExp173617, ht := by decide },
  { original := ⟨15914, by norm_num⟩, p := 173647, hp := Block15872.hp173647, r := 172376, t := 101559, hrt := by decide, hc1 := Block15872.hc1173647, hpExp := Block15872.hpExp173647, ht := by decide },
  { original := ⟨15915, by norm_num⟩, p := 173669, hp := Block15872.hp173669, r := 126787, t := 3341, hrt := by decide, hc1 := Block15872.hc1173669, hpExp := Block15872.hpExp173669, ht := by decide },
  { original := ⟨15916, by norm_num⟩, p := 173671, hp := Block15872.hp173671, r := 140057, t := 171777, hrt := by decide, hc1 := Block15872.hc1173671, hpExp := Block15872.hpExp173671, ht := by decide },
  { original := ⟨15917, by norm_num⟩, p := 173683, hp := Block15872.hp173683, r := 133651, t := 74984, hrt := by decide, hc1 := Block15872.hc1173683, hpExp := Block15872.hpExp173683, ht := by decide },
  { original := ⟨15918, by norm_num⟩, p := 173687, hp := Block15872.hp173687, r := 24538, t := 64358, hrt := by decide, hc1 := Block15872.hc1173687, hpExp := Block15872.hpExp173687, ht := by decide },
  { original := ⟨15919, by norm_num⟩, p := 173687, hp := Block15872.hp173687, r := 61494, t := 101544, hrt := by decide, hc1 := Block15872.hc1173687, hpExp := Block15872.hpExp173687, ht := by decide },
  { original := ⟨15920, by norm_num⟩, p := 173687, hp := Block15872.hp173687, r := 158826, t := 7785, hrt := by decide, hc1 := Block15872.hc1173687, hpExp := Block15872.hpExp173687, ht := by decide },
  { original := ⟨15921, by norm_num⟩, p := 173699, hp := Block15872.hp173699, r := 121308, t := 66027, hrt := by decide, hc1 := Block15872.hc1173699, hpExp := Block15872.hpExp173699, ht := by decide },
  { original := ⟨15922, by norm_num⟩, p := 173707, hp := Block15872.hp173707, r := 47983, t := 130449, hrt := by decide, hc1 := Block15872.hc1173707, hpExp := Block15872.hpExp173707, ht := by decide },
  { original := ⟨15923, by norm_num⟩, p := 173743, hp := Block15872.hp173743, r := 81100, t := 100865, hrt := by decide, hc1 := Block15872.hc1173743, hpExp := Block15872.hpExp173743, ht := by decide },
  { original := ⟨15924, by norm_num⟩, p := 173773, hp := Block15872.hp173773, r := 88127, t := 151034, hrt := by decide, hc1 := Block15872.hc1173773, hpExp := Block15872.hpExp173773, ht := by decide },
  { original := ⟨15925, by norm_num⟩, p := 173783, hp := Block15872.hp173783, r := 166760, t := 103242, hrt := by decide, hc1 := Block15872.hc1173783, hpExp := Block15872.hpExp173783, ht := by decide },
  { original := ⟨15926, by norm_num⟩, p := 173807, hp := Block15872.hp173807, r := 40789, t := 128311, hrt := by decide, hc1 := Block15872.hc1173807, hpExp := Block15872.hpExp173807, ht := by decide },
  { original := ⟨15927, by norm_num⟩, p := 173807, hp := Block15872.hp173807, r := 87284, t := 83602, hrt := by decide, hc1 := Block15872.hc1173807, hpExp := Block15872.hpExp173807, ht := by decide },
  { original := ⟨15928, by norm_num⟩, p := 173807, hp := Block15872.hp173807, r := 89500, t := 135701, hrt := by decide, hc1 := Block15872.hc1173807, hpExp := Block15872.hpExp173807, ht := by decide },
  { original := ⟨15929, by norm_num⟩, p := 173819, hp := Block15872.hp173819, r := 106314, t := 50173, hrt := by decide, hc1 := Block15872.hc1173819, hpExp := Block15872.hpExp173819, ht := by decide },
  { original := ⟨15930, by norm_num⟩, p := 173827, hp := Block15872.hp173827, r := 129346, t := 62684, hrt := by decide, hc1 := Block15872.hc1173827, hpExp := Block15872.hpExp173827, ht := by decide },
  { original := ⟨15931, by norm_num⟩, p := 173867, hp := Block15872.hp173867, r := 77838, t := 18690, hrt := by decide, hc1 := Block15872.hc1173867, hpExp := Block15872.hpExp173867, ht := by decide },
  { original := ⟨15932, by norm_num⟩, p := 173897, hp := Block15872.hp173897, r := 25872, t := 123283, hrt := by decide, hc1 := Block15872.hc1173897, hpExp := Block15872.hpExp173897, ht := by decide },
  { original := ⟨15933, by norm_num⟩, p := 173909, hp := Block15872.hp173909, r := 141385, t := 110495, hrt := by decide, hc1 := Block15872.hc1173909, hpExp := Block15872.hpExp173909, ht := by decide },
  { original := ⟨15934, by norm_num⟩, p := 173917, hp := Block15872.hp173917, r := 35978, t := 15549, hrt := by decide, hc1 := Block15872.hc1173917, hpExp := Block15872.hpExp173917, ht := by decide },
  { original := ⟨15935, by norm_num⟩, p := 173923, hp := Block15872.hp173923, r := 19671, t := 124945, hrt := by decide, hc1 := Block15872.hc1173923, hpExp := Block15872.hpExp173923, ht := by decide },
  { original := ⟨15936, by norm_num⟩, p := 173933, hp := Block15872.hp173933, r := 119263, t := 117442, hrt := by decide, hc1 := Block15872.hc1173933, hpExp := Block15872.hpExp173933, ht := by decide },
  { original := ⟨15937, by norm_num⟩, p := 173977, hp := Block15872.hp173977, r := 87989, t := 101539, hrt := by decide, hc1 := Block15872.hc1173977, hpExp := Block15872.hpExp173977, ht := by decide },
  { original := ⟨15938, by norm_num⟩, p := 173981, hp := Block15872.hp173981, r := 130228, t := 45392, hrt := by decide, hc1 := Block15872.hc1173981, hpExp := Block15872.hpExp173981, ht := by decide },
  { original := ⟨15939, by norm_num⟩, p := 173993, hp := Block15872.hp173993, r := 14212, t := 15202, hrt := by decide, hc1 := Block15872.hc1173993, hpExp := Block15872.hpExp173993, ht := by decide },
  { original := ⟨15940, by norm_num⟩, p := 174007, hp := Block15872.hp174007, r := 121353, t := 144688, hrt := by decide, hc1 := Block15872.hc1174007, hpExp := Block15872.hpExp174007, ht := by decide },
  { original := ⟨15941, by norm_num⟩, p := 174047, hp := Block15872.hp174047, r := 107672, t := 103376, hrt := by decide, hc1 := Block15872.hc1174047, hpExp := Block15872.hpExp174047, ht := by decide },
  { original := ⟨15942, by norm_num⟩, p := 174061, hp := Block15872.hp174061, r := 5397, t := 73823, hrt := by decide, hc1 := Block15872.hc1174061, hpExp := Block15872.hpExp174061, ht := by decide },
  { original := ⟨15943, by norm_num⟩, p := 174061, hp := Block15872.hp174061, r := 11517, t := 148928, hrt := by decide, hc1 := Block15872.hc1174061, hpExp := Block15872.hpExp174061, ht := by decide },
  { original := ⟨15944, by norm_num⟩, p := 174061, hp := Block15872.hp174061, r := 15542, t := 125371, hrt := by decide, hc1 := Block15872.hc1174061, hpExp := Block15872.hpExp174061, ht := by decide },
  { original := ⟨15945, by norm_num⟩, p := 174071, hp := Block15872.hp174071, r := 159521, t := 164685, hrt := by decide, hc1 := Block15872.hc1174071, hpExp := Block15872.hpExp174071, ht := by decide },
  { original := ⟨15946, by norm_num⟩, p := 174077, hp := Block15872.hp174077, r := 24607, t := 134610, hrt := by decide, hc1 := Block15872.hc1174077, hpExp := Block15872.hpExp174077, ht := by decide },
  { original := ⟨15947, by norm_num⟩, p := 174077, hp := Block15872.hp174077, r := 138327, t := 48364, hrt := by decide, hc1 := Block15872.hc1174077, hpExp := Block15872.hpExp174077, ht := by decide },
  { original := ⟨15948, by norm_num⟩, p := 174077, hp := Block15872.hp174077, r := 144998, t := 165180, hrt := by decide, hc1 := Block15872.hc1174077, hpExp := Block15872.hpExp174077, ht := by decide },
  { original := ⟨15949, by norm_num⟩, p := 174079, hp := Block15872.hp174079, r := 167926, t := 103968, hrt := by decide, hc1 := Block15872.hc1174079, hpExp := Block15872.hpExp174079, ht := by decide },
  { original := ⟨15950, by norm_num⟩, p := 174091, hp := Block15872.hp174091, r := 132864, t := 37746, hrt := by decide, hc1 := Block15872.hc1174091, hpExp := Block15872.hpExp174091, ht := by decide },
  { original := ⟨15951, by norm_num⟩, p := 174101, hp := Block15872.hp174101, r := 36997, t := 66479, hrt := by decide, hc1 := Block15872.hc1174101, hpExp := Block15872.hpExp174101, ht := by decide },
  { original := ⟨15952, by norm_num⟩, p := 174121, hp := Block15872.hp174121, r := 120739, t := 83000, hrt := by decide, hc1 := Block15872.hc1174121, hpExp := Block15872.hpExp174121, ht := by decide },
  { original := ⟨15953, by norm_num⟩, p := 174137, hp := Block15872.hp174137, r := 162831, t := 70814, hrt := by decide, hc1 := Block15872.hc1174137, hpExp := Block15872.hpExp174137, ht := by decide },
  { original := ⟨15954, by norm_num⟩, p := 174143, hp := Block15872.hp174143, r := 95624, t := 132774, hrt := by decide, hc1 := Block15872.hc1174143, hpExp := Block15872.hpExp174143, ht := by decide },
  { original := ⟨15955, by norm_num⟩, p := 174197, hp := Block15872.hp174197, r := 132386, t := 153828, hrt := by decide, hc1 := Block15872.hc1174197, hpExp := Block15872.hpExp174197, ht := by decide },
  { original := ⟨15956, by norm_num⟩, p := 174241, hp := Block15872.hp174241, r := 142200, t := 44510, hrt := by decide, hc1 := Block15872.hc1174241, hpExp := Block15872.hpExp174241, ht := by decide },
  { original := ⟨15957, by norm_num⟩, p := 174241, hp := Block15872.hp174241, r := 166658, t := 149081, hrt := by decide, hc1 := Block15872.hc1174241, hpExp := Block15872.hpExp174241, ht := by decide },
  { original := ⟨15958, by norm_num⟩, p := 174241, hp := Block15872.hp174241, r := 168920, t := 154891, hrt := by decide, hc1 := Block15872.hc1174241, hpExp := Block15872.hpExp174241, ht := by decide },
  { original := ⟨15959, by norm_num⟩, p := 174259, hp := Block15872.hp174259, r := 39188, t := 170913, hrt := by decide, hc1 := Block15872.hc1174259, hpExp := Block15872.hpExp174259, ht := by decide },
  { original := ⟨15960, by norm_num⟩, p := 174263, hp := Block15872.hp174263, r := 88015, t := 22543, hrt := by decide, hc1 := Block15872.hc1174263, hpExp := Block15872.hpExp174263, ht := by decide },
  { original := ⟨15961, by norm_num⟩, p := 174281, hp := Block15872.hp174281, r := 140165, t := 109795, hrt := by decide, hc1 := Block15872.hc1174281, hpExp := Block15872.hpExp174281, ht := by decide },
  { original := ⟨15962, by norm_num⟩, p := 174289, hp := Block15872.hp174289, r := 18016, t := 134071, hrt := by decide, hc1 := Block15872.hc1174289, hpExp := Block15872.hpExp174289, ht := by decide },
  { original := ⟨15963, by norm_num⟩, p := 174289, hp := Block15872.hp174289, r := 92203, t := 90399, hrt := by decide, hc1 := Block15872.hc1174289, hpExp := Block15872.hpExp174289, ht := by decide },
  { original := ⟨15964, by norm_num⟩, p := 174289, hp := Block15872.hp174289, r := 148277, t := 124108, hrt := by decide, hc1 := Block15872.hc1174289, hpExp := Block15872.hpExp174289, ht := by decide },
  { original := ⟨15965, by norm_num⟩, p := 174299, hp := Block15872.hp174299, r := 168605, t := 157711, hrt := by decide, hc1 := Block15872.hc1174299, hpExp := Block15872.hpExp174299, ht := by decide },
  { original := ⟨15966, by norm_num⟩, p := 174311, hp := Block15872.hp174311, r := 148740, t := 45618, hrt := by decide, hc1 := Block15872.hc1174311, hpExp := Block15872.hpExp174311, ht := by decide },
  { original := ⟨15967, by norm_num⟩, p := 174329, hp := Block15872.hp174329, r := 18570, t := 113133, hrt := by decide, hc1 := Block15872.hc1174329, hpExp := Block15872.hpExp174329, ht := by decide },
  { original := ⟨15968, by norm_num⟩, p := 174331, hp := Block15872.hp174331, r := 78469, t := 26976, hrt := by decide, hc1 := Block15872.hc1174331, hpExp := Block15872.hpExp174331, ht := by decide },
  { original := ⟨15969, by norm_num⟩, p := 174337, hp := Block15872.hp174337, r := 100173, t := 156096, hrt := by decide, hc1 := Block15872.hc1174337, hpExp := Block15872.hpExp174337, ht := by decide },
  { original := ⟨15970, by norm_num⟩, p := 174347, hp := Block15872.hp174347, r := 122304, t := 63129, hrt := by decide, hc1 := Block15872.hc1174347, hpExp := Block15872.hpExp174347, ht := by decide },
  { original := ⟨15971, by norm_num⟩, p := 174367, hp := Block15872.hp174367, r := 136352, t := 67489, hrt := by decide, hc1 := Block15872.hc1174367, hpExp := Block15872.hpExp174367, ht := by decide },
  { original := ⟨15972, by norm_num⟩, p := 174389, hp := Block15872.hp174389, r := 40258, t := 144597, hrt := by decide, hc1 := Block15872.hc1174389, hpExp := Block15872.hpExp174389, ht := by decide },
  { original := ⟨15973, by norm_num⟩, p := 174413, hp := Block15872.hp174413, r := 169031, t := 51967, hrt := by decide, hc1 := Block15872.hc1174413, hpExp := Block15872.hpExp174413, ht := by decide },
  { original := ⟨15974, by norm_num⟩, p := 174431, hp := Block15872.hp174431, r := 6874, t := 119407, hrt := by decide, hc1 := Block15872.hc1174431, hpExp := Block15872.hpExp174431, ht := by decide },
  { original := ⟨15975, by norm_num⟩, p := 174457, hp := Block15872.hp174457, r := 142793, t := 171333, hrt := by decide, hc1 := Block15872.hc1174457, hpExp := Block15872.hpExp174457, ht := by decide },
  { original := ⟨15976, by norm_num⟩, p := 174467, hp := Block15872.hp174467, r := 159140, t := 173824, hrt := by decide, hc1 := Block15872.hc1174467, hpExp := Block15872.hpExp174467, ht := by decide },
  { original := ⟨15977, by norm_num⟩, p := 174481, hp := Block15872.hp174481, r := 53551, t := 134236, hrt := by decide, hc1 := Block15872.hc1174481, hpExp := Block15872.hpExp174481, ht := by decide },
  { original := ⟨15978, by norm_num⟩, p := 174481, hp := Block15872.hp174481, r := 81473, t := 90064, hrt := by decide, hc1 := Block15872.hc1174481, hpExp := Block15872.hpExp174481, ht := by decide },
  { original := ⟨15979, by norm_num⟩, p := 174481, hp := Block15872.hp174481, r := 90587, t := 124662, hrt := by decide, hc1 := Block15872.hc1174481, hpExp := Block15872.hpExp174481, ht := by decide },
  { original := ⟨15980, by norm_num⟩, p := 174491, hp := Block15872.hp174491, r := 4502, t := 135921, hrt := by decide, hc1 := Block15872.hc1174491, hpExp := Block15872.hpExp174491, ht := by decide },
  { original := ⟨15981, by norm_num⟩, p := 174491, hp := Block15872.hp174491, r := 21698, t := 171472, hrt := by decide, hc1 := Block15872.hc1174491, hpExp := Block15872.hpExp174491, ht := by decide },
  { original := ⟨15982, by norm_num⟩, p := 174491, hp := Block15872.hp174491, r := 149812, t := 41589, hrt := by decide, hc1 := Block15872.hc1174491, hpExp := Block15872.hpExp174491, ht := by decide },
  { original := ⟨15983, by norm_num⟩, p := 174533, hp := Block15872.hp174533, r := 18734, t := 18816, hrt := by decide, hc1 := Block15872.hc1174533, hpExp := Block15872.hpExp174533, ht := by decide },
  { original := ⟨15984, by norm_num⟩, p := 174533, hp := Block15872.hp174533, r := 32388, t := 120975, hrt := by decide, hc1 := Block15872.hc1174533, hpExp := Block15872.hpExp174533, ht := by decide },
  { original := ⟨15985, by norm_num⟩, p := 174533, hp := Block15872.hp174533, r := 82288, t := 34742, hrt := by decide, hc1 := Block15872.hc1174533, hpExp := Block15872.hpExp174533, ht := by decide },
  { original := ⟨15986, by norm_num⟩, p := 174569, hp := Block15872.hp174569, r := 83100, t := 59315, hrt := by decide, hc1 := Block15872.hc1174569, hpExp := Block15872.hpExp174569, ht := by decide },
  { original := ⟨15987, by norm_num⟩, p := 174583, hp := Block15872.hp174583, r := 71631, t := 90094, hrt := by decide, hc1 := Block15872.hc1174583, hpExp := Block15872.hpExp174583, ht := by decide },
  { original := ⟨15988, by norm_num⟩, p := 174583, hp := Block15872.hp174583, r := 79091, t := 55103, hrt := by decide, hc1 := Block15872.hc1174583, hpExp := Block15872.hpExp174583, ht := by decide },
  { original := ⟨15989, by norm_num⟩, p := 174583, hp := Block15872.hp174583, r := 132821, t := 29386, hrt := by decide, hc1 := Block15872.hc1174583, hpExp := Block15872.hpExp174583, ht := by decide },
  { original := ⟨15990, by norm_num⟩, p := 174599, hp := Block15872.hp174599, r := 106951, t := 32564, hrt := by decide, hc1 := Block15872.hc1174599, hpExp := Block15872.hpExp174599, ht := by decide },
  { original := ⟨15991, by norm_num⟩, p := 174613, hp := Block15872.hp174613, r := 49943, t := 156446, hrt := by decide, hc1 := Block15872.hc1174613, hpExp := Block15872.hpExp174613, ht := by decide },
  { original := ⟨15992, by norm_num⟩, p := 174617, hp := Block15872.hp174617, r := 167624, t := 119964, hrt := by decide, hc1 := Block15872.hc1174617, hpExp := Block15872.hpExp174617, ht := by decide },
  { original := ⟨15993, by norm_num⟩, p := 174631, hp := Block15872.hp174631, r := 110434, t := 51180, hrt := by decide, hc1 := Block15872.hc1174631, hpExp := Block15872.hpExp174631, ht := by decide },
  { original := ⟨15994, by norm_num⟩, p := 174637, hp := Block15872.hp174637, r := 67872, t := 135708, hrt := by decide, hc1 := Block15872.hc1174637, hpExp := Block15872.hpExp174637, ht := by decide },
  { original := ⟨15995, by norm_num⟩, p := 174649, hp := Block15872.hp174649, r := 91027, t := 89384, hrt := by decide, hc1 := Block15872.hc1174649, hpExp := Block15872.hpExp174649, ht := by decide },
  { original := ⟨15996, by norm_num⟩, p := 174653, hp := Block15872.hp174653, r := 120372, t := 38570, hrt := by decide, hc1 := Block15872.hc1174653, hpExp := Block15872.hpExp174653, ht := by decide },
  { original := ⟨15997, by norm_num⟩, p := 174659, hp := Block15872.hp174659, r := 26310, t := 149838, hrt := by decide, hc1 := Block15872.hc1174659, hpExp := Block15872.hpExp174659, ht := by decide },
  { original := ⟨15998, by norm_num⟩, p := 174679, hp := Block15872.hp174679, r := 171052, t := 59455, hrt := by decide, hc1 := Block15872.hc1174679, hpExp := Block15872.hpExp174679, ht := by decide },
  { original := ⟨15999, by norm_num⟩, p := 174703, hp := Block15872.hp174703, r := 142762, t := 22559, hrt := by decide, hc1 := Block15872.hc1174703, hpExp := Block15872.hpExp174703, ht := by decide },
  { original := ⟨16000, by norm_num⟩, p := 174721, hp := Block15872.hp174721, r := 110340, t := 46838, hrt := by decide, hc1 := Block15872.hc1174721, hpExp := Block15872.hpExp174721, ht := by decide },
  { original := ⟨16001, by norm_num⟩, p := 174749, hp := Block15872.hp174749, r := 23824, t := 109810, hrt := by decide, hc1 := Block15872.hc1174749, hpExp := Block15872.hpExp174749, ht := by decide },
  { original := ⟨16002, by norm_num⟩, p := 174749, hp := Block15872.hp174749, r := 122588, t := 25584, hrt := by decide, hc1 := Block15872.hc1174749, hpExp := Block15872.hpExp174749, ht := by decide },
  { original := ⟨16003, by norm_num⟩, p := 174749, hp := Block15872.hp174749, r := 160998, t := 39355, hrt := by decide, hc1 := Block15872.hc1174749, hpExp := Block15872.hpExp174749, ht := by decide },
  { original := ⟨16004, by norm_num⟩, p := 174761, hp := Block15872.hp174761, r := 132050, t := 111969, hrt := by decide, hc1 := Block15872.hc1174761, hpExp := Block15872.hpExp174761, ht := by decide },
  { original := ⟨16005, by norm_num⟩, p := 174763, hp := Block15872.hp174763, r := 76383, t := 8555, hrt := by decide, hc1 := Block15872.hc1174763, hpExp := Block15872.hpExp174763, ht := by decide },
  { original := ⟨16006, by norm_num⟩, p := 174799, hp := Block15872.hp174799, r := 88064, t := 109962, hrt := by decide, hc1 := Block15872.hc1174799, hpExp := Block15872.hpExp174799, ht := by decide },
  { original := ⟨16007, by norm_num⟩, p := 174821, hp := Block15872.hp174821, r := 44317, t := 58672, hrt := by decide, hc1 := Block15872.hc1174821, hpExp := Block15872.hpExp174821, ht := by decide },
  { original := ⟨16008, by norm_num⟩, p := 174859, hp := Block15872.hp174859, r := 35576, t := 87490, hrt := by decide, hc1 := Block15872.hc1174859, hpExp := Block15872.hpExp174859, ht := by decide },
  { original := ⟨16009, by norm_num⟩, p := 174859, hp := Block15872.hp174859, r := 119655, t := 53759, hrt := by decide, hc1 := Block15872.hc1174859, hpExp := Block15872.hpExp174859, ht := by decide },
  { original := ⟨16010, by norm_num⟩, p := 174859, hp := Block15872.hp174859, r := 148936, t := 33610, hrt := by decide, hc1 := Block15872.hc1174859, hpExp := Block15872.hpExp174859, ht := by decide },
  { original := ⟨16011, by norm_num⟩, p := 174877, hp := Block15872.hp174877, r := 25553, t := 111396, hrt := by decide, hc1 := Block15872.hc1174877, hpExp := Block15872.hpExp174877, ht := by decide },
  { original := ⟨16012, by norm_num⟩, p := 174877, hp := Block15872.hp174877, r := 26837, t := 12929, hrt := by decide, hc1 := Block15872.hc1174877, hpExp := Block15872.hpExp174877, ht := by decide },
  { original := ⟨16013, by norm_num⟩, p := 174877, hp := Block15872.hp174877, r := 97626, t := 50552, hrt := by decide, hc1 := Block15872.hc1174877, hpExp := Block15872.hpExp174877, ht := by decide },
  { original := ⟨16014, by norm_num⟩, p := 174893, hp := Block15872.hp174893, r := 56957, t := 17659, hrt := by decide, hc1 := Block15872.hc1174893, hpExp := Block15872.hpExp174893, ht := by decide },
  { original := ⟨16015, by norm_num⟩, p := 174907, hp := Block15872.hp174907, r := 142817, t := 128922, hrt := by decide, hc1 := Block15872.hc1174907, hpExp := Block15872.hpExp174907, ht := by decide },
  { original := ⟨16016, by norm_num⟩, p := 174917, hp := Block15872.hp174917, r := 45443, t := 84774, hrt := by decide, hc1 := Block15872.hc1174917, hpExp := Block15872.hpExp174917, ht := by decide },
  { original := ⟨16017, by norm_num⟩, p := 174943, hp := Block15872.hp174943, r := 115647, t := 22350, hrt := by decide, hc1 := Block15872.hc1174943, hpExp := Block15872.hpExp174943, ht := by decide },
  { original := ⟨16018, by norm_num⟩, p := 174943, hp := Block15872.hp174943, r := 124995, t := 115252, hrt := by decide, hc1 := Block15872.hc1174943, hpExp := Block15872.hpExp174943, ht := by decide },
  { original := ⟨16019, by norm_num⟩, p := 174943, hp := Block15872.hp174943, r := 148298, t := 37341, hrt := by decide, hc1 := Block15872.hc1174943, hpExp := Block15872.hpExp174943, ht := by decide },
  { original := ⟨16020, by norm_num⟩, p := 174989, hp := Block15872.hp174989, r := 11069, t := 118454, hrt := by decide, hc1 := Block15872.hc1174989, hpExp := Block15872.hpExp174989, ht := by decide },
  { original := ⟨16021, by norm_num⟩, p := 174989, hp := Block15872.hp174989, r := 22645, t := 33754, hrt := by decide, hc1 := Block15872.hc1174989, hpExp := Block15872.hpExp174989, ht := by decide },
  { original := ⟨16022, by norm_num⟩, p := 174989, hp := Block15872.hp174989, r := 137088, t := 22781, hrt := by decide, hc1 := Block15872.hc1174989, hpExp := Block15872.hpExp174989, ht := by decide },
  { original := ⟨16023, by norm_num⟩, p := 175003, hp := Block15872.hp175003, r := 174108, t := 124499, hrt := by decide, hc1 := Block15872.hc1175003, hpExp := Block15872.hpExp175003, ht := by decide },
  { original := ⟨16024, by norm_num⟩, p := 175013, hp := Block15872.hp175013, r := 54338, t := 49873, hrt := by decide, hc1 := Block15872.hc1175013, hpExp := Block15872.hpExp175013, ht := by decide },
  { original := ⟨16025, by norm_num⟩, p := 175013, hp := Block15872.hp175013, r := 102453, t := 125544, hrt := by decide, hc1 := Block15872.hc1175013, hpExp := Block15872.hpExp175013, ht := by decide },
  { original := ⟨16026, by norm_num⟩, p := 175013, hp := Block15872.hp175013, r := 104951, t := 174609, hrt := by decide, hc1 := Block15872.hc1175013, hpExp := Block15872.hpExp175013, ht := by decide },
  { original := ⟨16027, by norm_num⟩, p := 175039, hp := Block15872.hp175039, r := 65191, t := 59929, hrt := by decide, hc1 := Block15872.hc1175039, hpExp := Block15872.hpExp175039, ht := by decide },
  { original := ⟨16028, by norm_num⟩, p := 175067, hp := Block15872.hp175067, r := 63745, t := 171880, hrt := by decide, hc1 := Block15872.hc1175067, hpExp := Block15872.hpExp175067, ht := by decide },
  { original := ⟨16029, by norm_num⟩, p := 175067, hp := Block15872.hp175067, r := 114966, t := 120630, hrt := by decide, hc1 := Block15872.hc1175067, hpExp := Block15872.hpExp175067, ht := by decide },
  { original := ⟨16030, by norm_num⟩, p := 175067, hp := Block15872.hp175067, r := 125406, t := 57624, hrt := by decide, hc1 := Block15872.hc1175067, hpExp := Block15872.hpExp175067, ht := by decide },
  { original := ⟨16031, by norm_num⟩, p := 175079, hp := Block15872.hp175079, r := 116825, t := 18946, hrt := by decide, hc1 := Block15872.hc1175079, hpExp := Block15872.hpExp175079, ht := by decide },
  { original := ⟨16032, by norm_num⟩, p := 175081, hp := Block15872.hp175081, r := 72293, t := 163540, hrt := by decide, hc1 := Block15872.hc1175081, hpExp := Block15872.hpExp175081, ht := by decide },
  { original := ⟨16033, by norm_num⟩, p := 175103, hp := Block15872.hp175103, r := 4084, t := 6074, hrt := by decide, hc1 := Block15872.hc1175103, hpExp := Block15872.hpExp175103, ht := by decide },
  { original := ⟨16034, by norm_num⟩, p := 175103, hp := Block15872.hp175103, r := 97290, t := 22673, hrt := by decide, hc1 := Block15872.hc1175103, hpExp := Block15872.hpExp175103, ht := by decide },
  { original := ⟨16035, by norm_num⟩, p := 175103, hp := Block15872.hp175103, r := 111389, t := 146356, hrt := by decide, hc1 := Block15872.hc1175103, hpExp := Block15872.hpExp175103, ht := by decide },
  { original := ⟨16036, by norm_num⟩, p := 175129, hp := Block15872.hp175129, r := 122639, t := 64944, hrt := by decide, hc1 := Block15872.hc1175129, hpExp := Block15872.hpExp175129, ht := by decide },
  { original := ⟨16037, by norm_num⟩, p := 175141, hp := Block15872.hp175141, r := 3215, t := 135977, hrt := by decide, hc1 := Block15872.hc1175141, hpExp := Block15872.hpExp175141, ht := by decide },
  { original := ⟨16038, by norm_num⟩, p := 175141, hp := Block15872.hp175141, r := 14467, t := 70037, hrt := by decide, hc1 := Block15872.hc1175141, hpExp := Block15872.hpExp175141, ht := by decide },
  { original := ⟨16039, by norm_num⟩, p := 175141, hp := Block15872.hp175141, r := 57397, t := 144268, hrt := by decide, hc1 := Block15872.hc1175141, hpExp := Block15872.hpExp175141, ht := by decide },
  { original := ⟨16040, by norm_num⟩, p := 175211, hp := Block15872.hp175211, r := 59927, t := 115269, hrt := by decide, hc1 := Block15872.hc1175211, hpExp := Block15872.hpExp175211, ht := by decide },
  { original := ⟨16041, by norm_num⟩, p := 175211, hp := Block15872.hp175211, r := 82521, t := 67729, hrt := by decide, hc1 := Block15872.hc1175211, hpExp := Block15872.hpExp175211, ht := by decide },
  { original := ⟨16042, by norm_num⟩, p := 175211, hp := Block15872.hp175211, r := 113605, t := 167424, hrt := by decide, hc1 := Block15872.hc1175211, hpExp := Block15872.hpExp175211, ht := by decide },
  { original := ⟨16043, by norm_num⟩, p := 175261, hp := Block15872.hp175261, r := 9644, t := 78051, hrt := by decide, hc1 := Block15872.hc1175261, hpExp := Block15872.hpExp175261, ht := by decide },
  { original := ⟨16044, by norm_num⟩, p := 175267, hp := Block15872.hp175267, r := 39767, t := 5485, hrt := by decide, hc1 := Block15872.hc1175267, hpExp := Block15872.hpExp175267, ht := by decide },
  { original := ⟨16045, by norm_num⟩, p := 175267, hp := Block15872.hp175267, r := 100416, t := 114247, hrt := by decide, hc1 := Block15872.hc1175267, hpExp := Block15872.hpExp175267, ht := by decide },
  { original := ⟨16046, by norm_num⟩, p := 175267, hp := Block15872.hp175267, r := 168864, t := 55535, hrt := by decide, hc1 := Block15872.hc1175267, hpExp := Block15872.hpExp175267, ht := by decide },
  { original := ⟨16047, by norm_num⟩, p := 175277, hp := Block15872.hp175277, r := 25084, t := 75125, hrt := by decide, hc1 := Block15872.hc1175277, hpExp := Block15872.hpExp175277, ht := by decide },
  { original := ⟨16048, by norm_num⟩, p := 175277, hp := Block15872.hp175277, r := 87629, t := 94373, hrt := by decide, hc1 := Block15872.hc1175277, hpExp := Block15872.hpExp175277, ht := by decide },
  { original := ⟨16049, by norm_num⟩, p := 175277, hp := Block15872.hp175277, r := 137864, t := 5779, hrt := by decide, hc1 := Block15872.hc1175277, hpExp := Block15872.hpExp175277, ht := by decide },
  { original := ⟨16050, by norm_num⟩, p := 175291, hp := Block15872.hp175291, r := 33938, t := 11660, hrt := by decide, hc1 := Block15872.hc1175291, hpExp := Block15872.hpExp175291, ht := by decide },
  { original := ⟨16051, by norm_num⟩, p := 175303, hp := Block15872.hp175303, r := 152741, t := 173555, hrt := by decide, hc1 := Block15872.hc1175303, hpExp := Block15872.hpExp175303, ht := by decide },
  { original := ⟨16052, by norm_num⟩, p := 175333, hp := Block15872.hp175333, r := 88936, t := 134535, hrt := by decide, hc1 := Block15872.hc1175333, hpExp := Block15872.hpExp175333, ht := by decide },
  { original := ⟨16053, by norm_num⟩, p := 175333, hp := Block15872.hp175333, r := 139910, t := 172424, hrt := by decide, hc1 := Block15872.hc1175333, hpExp := Block15872.hpExp175333, ht := by decide },
  { original := ⟨16054, by norm_num⟩, p := 175333, hp := Block15872.hp175333, r := 170556, t := 43707, hrt := by decide, hc1 := Block15872.hc1175333, hpExp := Block15872.hpExp175333, ht := by decide },
  { original := ⟨16055, by norm_num⟩, p := 175349, hp := Block15872.hp175349, r := 29768, t := 41340, hrt := by decide, hc1 := Block15872.hc1175349, hpExp := Block15872.hpExp175349, ht := by decide },
  { original := ⟨16056, by norm_num⟩, p := 175361, hp := Block15872.hp175361, r := 6328, t := 139707, hrt := by decide, hc1 := Block15872.hc1175361, hpExp := Block15872.hpExp175361, ht := by decide },
  { original := ⟨16057, by norm_num⟩, p := 175393, hp := Block15872.hp175393, r := 183, t := 135372, hrt := by decide, hc1 := Block15872.hc1175393, hpExp := Block15872.hpExp175393, ht := by decide },
  { original := ⟨16058, by norm_num⟩, p := 175411, hp := Block15872.hp175411, r := 18417, t := 156734, hrt := by decide, hc1 := Block15872.hc1175411, hpExp := Block15872.hpExp175411, ht := by decide },
  { original := ⟨16059, by norm_num⟩, p := 175433, hp := Block15872.hp175433, r := 54563, t := 129321, hrt := by decide, hc1 := Block15872.hc1175433, hpExp := Block15872.hpExp175433, ht := by decide },
  { original := ⟨16060, by norm_num⟩, p := 175453, hp := Block15872.hp175453, r := 90499, t := 85995, hrt := by decide, hc1 := Block15872.hc1175453, hpExp := Block15872.hpExp175453, ht := by decide },
  { original := ⟨16061, by norm_num⟩, p := 175463, hp := Block15872.hp175463, r := 155992, t := 130406, hrt := by decide, hc1 := Block15872.hc1175463, hpExp := Block15872.hpExp175463, ht := by decide },
  { original := ⟨16062, by norm_num⟩, p := 175493, hp := Block15872.hp175493, r := 144072, t := 112896, hrt := by decide, hc1 := Block15872.hc1175493, hpExp := Block15872.hpExp175493, ht := by decide },
  { original := ⟨16063, by norm_num⟩, p := 175499, hp := Block15872.hp175499, r := 1426, t := 115074, hrt := by decide, hc1 := Block15872.hc1175499, hpExp := Block15872.hpExp175499, ht := by decide },
  { original := ⟨16064, by norm_num⟩, p := 175519, hp := Block15872.hp175519, r := 10562, t := 43412, hrt := by decide, hc1 := Block15872.hc1175519, hpExp := Block15872.hpExp175519, ht := by decide },
  { original := ⟨16065, by norm_num⟩, p := 175543, hp := Block15872.hp175543, r := 134087, t := 61525, hrt := by decide, hc1 := Block15872.hc1175543, hpExp := Block15872.hpExp175543, ht := by decide },
  { original := ⟨16066, by norm_num⟩, p := 175573, hp := Block15872.hp175573, r := 8484, t := 164479, hrt := by decide, hc1 := Block15872.hc1175573, hpExp := Block15872.hpExp175573, ht := by decide },
  { original := ⟨16067, by norm_num⟩, p := 175601, hp := Block15872.hp175601, r := 119172, t := 165246, hrt := by decide, hc1 := Block15872.hc1175601, hpExp := Block15872.hpExp175601, ht := by decide },
  { original := ⟨16068, by norm_num⟩, p := 175621, hp := Block15872.hp175621, r := 170995, t := 77273, hrt := by decide, hc1 := Block15872.hc1175621, hpExp := Block15872.hpExp175621, ht := by decide },
  { original := ⟨16069, by norm_num⟩, p := 175633, hp := Block15872.hp175633, r := 25431, t := 175075, hrt := by decide, hc1 := Block15872.hc1175633, hpExp := Block15872.hpExp175633, ht := by decide },
  { original := ⟨16070, by norm_num⟩, p := 175649, hp := Block15872.hp175649, r := 80498, t := 147807, hrt := by decide, hc1 := Block15872.hc1175649, hpExp := Block15872.hpExp175649, ht := by decide },
  { original := ⟨16071, by norm_num⟩, p := 175663, hp := Block15872.hp175663, r := 29700, t := 3425, hrt := by decide, hc1 := Block15872.hc1175663, hpExp := Block15872.hpExp175663, ht := by decide },
  { original := ⟨16072, by norm_num⟩, p := 175673, hp := Block15872.hp175673, r := 23831, t := 173608, hrt := by decide, hc1 := Block15872.hc1175673, hpExp := Block15872.hpExp175673, ht := by decide },
  { original := ⟨16073, by norm_num⟩, p := 175673, hp := Block15872.hp175673, r := 58848, t := 121971, hrt := by decide, hc1 := Block15872.hc1175673, hpExp := Block15872.hpExp175673, ht := by decide },
  { original := ⟨16074, by norm_num⟩, p := 175673, hp := Block15872.hp175673, r := 66654, t := 55767, hrt := by decide, hc1 := Block15872.hc1175673, hpExp := Block15872.hpExp175673, ht := by decide },
  { original := ⟨16075, by norm_num⟩, p := 175687, hp := Block15872.hp175687, r := 152192, t := 136861, hrt := by decide, hc1 := Block15872.hc1175687, hpExp := Block15872.hpExp175687, ht := by decide },
  { original := ⟨16076, by norm_num⟩, p := 175691, hp := Block15872.hp175691, r := 81715, t := 14227, hrt := by decide, hc1 := Block15872.hc1175691, hpExp := Block15872.hpExp175691, ht := by decide },
  { original := ⟨16077, by norm_num⟩, p := 175691, hp := Block15872.hp175691, r := 98345, t := 125244, hrt := by decide, hc1 := Block15872.hc1175691, hpExp := Block15872.hpExp175691, ht := by decide },
  { original := ⟨16078, by norm_num⟩, p := 175691, hp := Block15872.hp175691, r := 126213, t := 36220, hrt := by decide, hc1 := Block15872.hc1175691, hpExp := Block15872.hpExp175691, ht := by decide },
  { original := ⟨16079, by norm_num⟩, p := 175699, hp := Block15872.hp175699, r := 93774, t := 97204, hrt := by decide, hc1 := Block15872.hc1175699, hpExp := Block15872.hpExp175699, ht := by decide },
  { original := ⟨16080, by norm_num⟩, p := 175699, hp := Block15872.hp175699, r := 101813, t := 110536, hrt := by decide, hc1 := Block15872.hc1175699, hpExp := Block15872.hpExp175699, ht := by decide },
  { original := ⟨16081, by norm_num⟩, p := 175699, hp := Block15872.hp175699, r := 143161, t := 143658, hrt := by decide, hc1 := Block15872.hc1175699, hpExp := Block15872.hpExp175699, ht := by decide },
  { original := ⟨16082, by norm_num⟩, p := 175709, hp := Block15872.hp175709, r := 19897, t := 50886, hrt := by decide, hc1 := Block15872.hc1175709, hpExp := Block15872.hpExp175709, ht := by decide },
  { original := ⟨16083, by norm_num⟩, p := 175709, hp := Block15872.hp175709, r := 78709, t := 161471, hrt := by decide, hc1 := Block15872.hc1175709, hpExp := Block15872.hpExp175709, ht := by decide },
  { original := ⟨16084, by norm_num⟩, p := 175709, hp := Block15872.hp175709, r := 84086, t := 139061, hrt := by decide, hc1 := Block15872.hc1175709, hpExp := Block15872.hpExp175709, ht := by decide },
  { original := ⟨16085, by norm_num⟩, p := 175723, hp := Block15872.hp175723, r := 40396, t := 160997, hrt := by decide, hc1 := Block15872.hc1175723, hpExp := Block15872.hpExp175723, ht := by decide },
  { original := ⟨16086, by norm_num⟩, p := 175723, hp := Block15872.hp175723, r := 115545, t := 2556, hrt := by decide, hc1 := Block15872.hc1175723, hpExp := Block15872.hpExp175723, ht := by decide },
  { original := ⟨16087, by norm_num⟩, p := 175723, hp := Block15872.hp175723, r := 117370, t := 12170, hrt := by decide, hc1 := Block15872.hc1175723, hpExp := Block15872.hpExp175723, ht := by decide },
  { original := ⟨16088, by norm_num⟩, p := 175753, hp := Block15872.hp175753, r := 17961, t := 11860, hrt := by decide, hc1 := Block15872.hc1175753, hpExp := Block15872.hpExp175753, ht := by decide },
  { original := ⟨16089, by norm_num⟩, p := 175757, hp := Block15872.hp175757, r := 92357, t := 68746, hrt := by decide, hc1 := Block15872.hc1175757, hpExp := Block15872.hpExp175757, ht := by decide },
  { original := ⟨16090, by norm_num⟩, p := 175757, hp := Block15872.hp175757, r := 111131, t := 168199, hrt := by decide, hc1 := Block15872.hc1175757, hpExp := Block15872.hpExp175757, ht := by decide },
  { original := ⟨16091, by norm_num⟩, p := 175757, hp := Block15872.hp175757, r := 126344, t := 114569, hrt := by decide, hc1 := Block15872.hc1175757, hpExp := Block15872.hpExp175757, ht := by decide },
  { original := ⟨16092, by norm_num⟩, p := 175781, hp := Block15872.hp175781, r := 134339, t := 93878, hrt := by decide, hc1 := Block15872.hc1175781, hpExp := Block15872.hpExp175781, ht := by decide },
  { original := ⟨16093, by norm_num⟩, p := 175783, hp := Block15872.hp175783, r := 5116, t := 136978, hrt := by decide, hc1 := Block15872.hc1175783, hpExp := Block15872.hpExp175783, ht := by decide },
  { original := ⟨16094, by norm_num⟩, p := 175811, hp := Block15872.hp175811, r := 93373, t := 101269, hrt := by decide, hc1 := Block15872.hc1175811, hpExp := Block15872.hpExp175811, ht := by decide },
  { original := ⟨16095, by norm_num⟩, p := 175829, hp := Block15872.hp175829, r := 25171, t := 78541, hrt := by decide, hc1 := Block15872.hc1175829, hpExp := Block15872.hpExp175829, ht := by decide },
  { original := ⟨16096, by norm_num⟩, p := 175829, hp := Block15872.hp175829, r := 115393, t := 76331, hrt := by decide, hc1 := Block15872.hc1175829, hpExp := Block15872.hpExp175829, ht := by decide },
  { original := ⟨16097, by norm_num⟩, p := 175829, hp := Block15872.hp175829, r := 126667, t := 20957, hrt := by decide, hc1 := Block15872.hc1175829, hpExp := Block15872.hpExp175829, ht := by decide },
  { original := ⟨16098, by norm_num⟩, p := 175837, hp := Block15872.hp175837, r := 69305, t := 11197, hrt := by decide, hc1 := Block15872.hc1175837, hpExp := Block15872.hpExp175837, ht := by decide },
  { original := ⟨16099, by norm_num⟩, p := 175843, hp := Block15872.hp175843, r := 24213, t := 98130, hrt := by decide, hc1 := Block15872.hc1175843, hpExp := Block15872.hpExp175843, ht := by decide },
  { original := ⟨16100, by norm_num⟩, p := 175843, hp := Block15872.hp175843, r := 27588, t := 51886, hrt := by decide, hc1 := Block15872.hc1175843, hpExp := Block15872.hpExp175843, ht := by decide },
  { original := ⟨16101, by norm_num⟩, p := 175843, hp := Block15872.hp175843, r := 157273, t := 25827, hrt := by decide, hc1 := Block15872.hc1175843, hpExp := Block15872.hpExp175843, ht := by decide },
  { original := ⟨16102, by norm_num⟩, p := 175853, hp := Block15872.hp175853, r := 98502, t := 26596, hrt := by decide, hc1 := Block15872.hc1175853, hpExp := Block15872.hpExp175853, ht := by decide },
  { original := ⟨16103, by norm_num⟩, p := 175859, hp := Block15872.hp175859, r := 4364, t := 115721, hrt := by decide, hc1 := Block15872.hc1175859, hpExp := Block15872.hpExp175859, ht := by decide },
  { original := ⟨16104, by norm_num⟩, p := 175873, hp := Block15872.hp175873, r := 169853, t := 27966, hrt := by decide, hc1 := Block15872.hc1175873, hpExp := Block15872.hpExp175873, ht := by decide },
  { original := ⟨16105, by norm_num⟩, p := 175891, hp := Block15872.hp175891, r := 118236, t := 6514, hrt := by decide, hc1 := Block15872.hc1175891, hpExp := Block15872.hpExp175891, ht := by decide },
  { original := ⟨16106, by norm_num⟩, p := 175909, hp := Block15872.hp175909, r := 124507, t := 64230, hrt := by decide, hc1 := Block15872.hc1175909, hpExp := Block15872.hpExp175909, ht := by decide },
  { original := ⟨16107, by norm_num⟩, p := 175919, hp := Block15872.hp175919, r := 13779, t := 159904, hrt := by decide, hc1 := Block15872.hc1175919, hpExp := Block15872.hpExp175919, ht := by decide },
  { original := ⟨16108, by norm_num⟩, p := 175949, hp := Block15872.hp175949, r := 130075, t := 152285, hrt := by decide, hc1 := Block15872.hc1175949, hpExp := Block15872.hpExp175949, ht := by decide },
  { original := ⟨16109, by norm_num⟩, p := 175961, hp := Block15872.hp175961, r := 4375, t := 88432, hrt := by decide, hc1 := Block15872.hc1175961, hpExp := Block15872.hpExp175961, ht := by decide },
  { original := ⟨16110, by norm_num⟩, p := 175963, hp := Block15872.hp175963, r := 26945, t := 80844, hrt := by decide, hc1 := Block15872.hc1175963, hpExp := Block15872.hpExp175963, ht := by decide },
  { original := ⟨16111, by norm_num⟩, p := 175991, hp := Block15872.hp175991, r := 18717, t := 146861, hrt := by decide, hc1 := Block15872.hc1175991, hpExp := Block15872.hpExp175991, ht := by decide },
  { original := ⟨16112, by norm_num⟩, p := 175991, hp := Block15872.hp175991, r := 157191, t := 24933, hrt := by decide, hc1 := Block15872.hc1175991, hpExp := Block15872.hpExp175991, ht := by decide },
  { original := ⟨16113, by norm_num⟩, p := 175991, hp := Block15872.hp175991, r := 159598, t := 4197, hrt := by decide, hc1 := Block15872.hc1175991, hpExp := Block15872.hpExp175991, ht := by decide },
  { original := ⟨16114, by norm_num⟩, p := 176017, hp := Block15872.hp176017, r := 168617, t := 43384, hrt := by decide, hc1 := Block15872.hc1176017, hpExp := Block15872.hpExp176017, ht := by decide },
  { original := ⟨16115, by norm_num⟩, p := 176021, hp := Block15872.hp176021, r := 87415, t := 115986, hrt := by decide, hc1 := Block15872.hc1176021, hpExp := Block15872.hpExp176021, ht := by decide },
  { original := ⟨16116, by norm_num⟩, p := 176047, hp := Block15872.hp176047, r := 175167, t := 61941, hrt := by decide, hc1 := Block15872.hc1176047, hpExp := Block15872.hpExp176047, ht := by decide },
  { original := ⟨16117, by norm_num⟩, p := 176051, hp := Block15872.hp176051, r := 39829, t := 46618, hrt := by decide, hc1 := Block15872.hc1176051, hpExp := Block15872.hpExp176051, ht := by decide },
  { original := ⟨16118, by norm_num⟩, p := 176053, hp := Block15872.hp176053, r := 84495, t := 71524, hrt := by decide, hc1 := Block15872.hc1176053, hpExp := Block15872.hpExp176053, ht := by decide },
  { original := ⟨16119, by norm_num⟩, p := 176081, hp := Block15872.hp176081, r := 144776, t := 122062, hrt := by decide, hc1 := Block15872.hc1176081, hpExp := Block15872.hpExp176081, ht := by decide },
  { original := ⟨16120, by norm_num⟩, p := 176087, hp := Block15872.hp176087, r := 39364, t := 18271, hrt := by decide, hc1 := Block15872.hc1176087, hpExp := Block15872.hpExp176087, ht := by decide },
  { original := ⟨16121, by norm_num⟩, p := 176123, hp := Block15872.hp176123, r := 129839, t := 131730, hrt := by decide, hc1 := Block15872.hc1176123, hpExp := Block15872.hpExp176123, ht := by decide },
  { original := ⟨16122, by norm_num⟩, p := 176153, hp := Block15872.hp176153, r := 11120, t := 1234, hrt := by decide, hc1 := Block15872.hc1176153, hpExp := Block15872.hpExp176153, ht := by decide },
  { original := ⟨16123, by norm_num⟩, p := 176159, hp := Block15872.hp176159, r := 113577, t := 18051, hrt := by decide, hc1 := Block15872.hc1176159, hpExp := Block15872.hpExp176159, ht := by decide },
  { original := ⟨16124, by norm_num⟩, p := 176161, hp := Block15872.hp176161, r := 28480, t := 104931, hrt := by decide, hc1 := Block15872.hc1176161, hpExp := Block15872.hpExp176161, ht := by decide },
  { original := ⟨16125, by norm_num⟩, p := 176201, hp := Block15872.hp176201, r := 24118, t := 55377, hrt := by decide, hc1 := Block15872.hc1176201, hpExp := Block15872.hpExp176201, ht := by decide },
  { original := ⟨16126, by norm_num⟩, p := 176207, hp := Block15872.hp176207, r := 10024, t := 164462, hrt := by decide, hc1 := Block15872.hc1176207, hpExp := Block15872.hpExp176207, ht := by decide },
  { original := ⟨16127, by norm_num⟩, p := 176207, hp := Block15872.hp176207, r := 11233, t := 112462, hrt := by decide, hc1 := Block15872.hc1176207, hpExp := Block15872.hpExp176207, ht := by decide },
  { original := ⟨16128, by norm_num⟩, p := 176207, hp := Block15872.hp176207, r := 107773, t := 75490, hrt := by decide, hc1 := Block15872.hc1176207, hpExp := Block15872.hpExp176207, ht := by decide },
  { original := ⟨16129, by norm_num⟩, p := 176213, hp := Block15872.hp176213, r := 128230, t := 5680, hrt := by decide, hc1 := Block15872.hc1176213, hpExp := Block15872.hpExp176213, ht := by decide },
  { original := ⟨16130, by norm_num⟩, p := 176227, hp := Block15872.hp176227, r := 139115, t := 30022, hrt := by decide, hc1 := Block15872.hc1176227, hpExp := Block15872.hpExp176227, ht := by decide },
  { original := ⟨16131, by norm_num⟩, p := 176261, hp := Block15872.hp176261, r := 33128, t := 97509, hrt := by decide, hc1 := Block15872.hc1176261, hpExp := Block15872.hpExp176261, ht := by decide },
  { original := ⟨16132, by norm_num⟩, p := 176303, hp := Block15872.hp176303, r := 6548, t := 76607, hrt := by decide, hc1 := Block15872.hc1176303, hpExp := Block15872.hpExp176303, ht := by decide },
  { original := ⟨16133, by norm_num⟩, p := 176303, hp := Block15872.hp176303, r := 92638, t := 73608, hrt := by decide, hc1 := Block15872.hc1176303, hpExp := Block15872.hpExp176303, ht := by decide },
  { original := ⟨16134, by norm_num⟩, p := 176303, hp := Block15872.hp176303, r := 116056, t := 26088, hrt := by decide, hc1 := Block15872.hc1176303, hpExp := Block15872.hpExp176303, ht := by decide },
  { original := ⟨16135, by norm_num⟩, p := 176317, hp := Block15872.hp176317, r := 158408, t := 167135, hrt := by decide, hc1 := Block15872.hc1176317, hpExp := Block15872.hpExp176317, ht := by decide },
  { original := ⟨16136, by norm_num⟩, p := 176321, hp := Block15872.hp176321, r := 62379, t := 143320, hrt := by decide, hc1 := Block15872.hc1176321, hpExp := Block15872.hpExp176321, ht := by decide },
  { original := ⟨16137, by norm_num⟩, p := 176327, hp := Block15872.hp176327, r := 138251, t := 31291, hrt := by decide, hc1 := Block15872.hc1176327, hpExp := Block15872.hpExp176327, ht := by decide },
  { original := ⟨16138, by norm_num⟩, p := 176347, hp := Block15872.hp176347, r := 127480, t := 61764, hrt := by decide, hc1 := Block15872.hc1176347, hpExp := Block15872.hpExp176347, ht := by decide },
  { original := ⟨16139, by norm_num⟩, p := 176353, hp := Block15872.hp176353, r := 17747, t := 122709, hrt := by decide, hc1 := Block15872.hc1176353, hpExp := Block15872.hpExp176353, ht := by decide },
  { original := ⟨16140, by norm_num⟩, p := 176353, hp := Block15872.hp176353, r := 134279, t := 926, hrt := by decide, hc1 := Block15872.hc1176353, hpExp := Block15872.hpExp176353, ht := by decide },
  { original := ⟨16141, by norm_num⟩, p := 176353, hp := Block15872.hp176353, r := 175307, t := 52718, hrt := by decide, hc1 := Block15872.hc1176353, hpExp := Block15872.hpExp176353, ht := by decide },
  { original := ⟨16142, by norm_num⟩, p := 176383, hp := Block15872.hp176383, r := 68733, t := 39411, hrt := by decide, hc1 := Block15872.hc1176383, hpExp := Block15872.hpExp176383, ht := by decide },
  { original := ⟨16143, by norm_num⟩, p := 176389, hp := Block15872.hp176389, r := 58847, t := 44109, hrt := by decide, hc1 := Block15872.hc1176389, hpExp := Block15872.hpExp176389, ht := by decide },
  { original := ⟨16144, by norm_num⟩, p := 176417, hp := Block15872.hp176417, r := 56101, t := 158973, hrt := by decide, hc1 := Block15872.hc1176417, hpExp := Block15872.hpExp176417, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime15872 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert15872 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert15872_original : CertSeq 15872 cert15872 := by intro i; fin_cases i <;> rfl

theorem cert15872_rawRoot (i : Fin 256) : rawEval (cert15872 i).p (cert15872 i).r = 0 := by
  exact cert_rawRoot (cert15872 i)

@[simp] theorem prime15872_absNorm (i : Fin 256) :
    (prime15872 i).asIdeal.absNorm = (cert15872 i).p := by
  simp [prime15872]

@[simp] theorem prime15872_inertiaDeg (i : Fin 256) :
    (prime15872 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime15872]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert15872_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert15872_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime15872_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime15872_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
