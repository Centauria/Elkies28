import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block41216
theorem hp497309 : Nat.Prime 497309 := by norm_num
theorem hc1497309 : (K28Cubic.c1 : ZMod 497309) ≠ 0 := by decide
theorem hpExp497309 : ¬ 497309 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 497309 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp497323 : Nat.Prime 497323 := by norm_num
theorem hc1497323 : (K28Cubic.c1 : ZMod 497323) ≠ 0 := by decide
theorem hpExp497323 : ¬ 497323 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 497323 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp497351 : Nat.Prime 497351 := by norm_num
theorem hc1497351 : (K28Cubic.c1 : ZMod 497351) ≠ 0 := by decide
theorem hpExp497351 : ¬ 497351 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 497351 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp497423 : Nat.Prime 497423 := by norm_num
theorem hc1497423 : (K28Cubic.c1 : ZMod 497423) ≠ 0 := by decide
theorem hpExp497423 : ¬ 497423 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 497423 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp497461 : Nat.Prime 497461 := by norm_num
theorem hc1497461 : (K28Cubic.c1 : ZMod 497461) ≠ 0 := by decide
theorem hpExp497461 : ¬ 497461 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 497461 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp497473 : Nat.Prime 497473 := by norm_num
theorem hc1497473 : (K28Cubic.c1 : ZMod 497473) ≠ 0 := by decide
theorem hpExp497473 : ¬ 497473 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 497473 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp497491 : Nat.Prime 497491 := by norm_num
theorem hc1497491 : (K28Cubic.c1 : ZMod 497491) ≠ 0 := by decide
theorem hpExp497491 : ¬ 497491 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 497491 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp497501 : Nat.Prime 497501 := by norm_num
theorem hc1497501 : (K28Cubic.c1 : ZMod 497501) ≠ 0 := by decide
theorem hpExp497501 : ¬ 497501 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 497501 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp497507 : Nat.Prime 497507 := by norm_num
theorem hc1497507 : (K28Cubic.c1 : ZMod 497507) ≠ 0 := by decide
theorem hpExp497507 : ¬ 497507 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 497507 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp497521 : Nat.Prime 497521 := by norm_num
theorem hc1497521 : (K28Cubic.c1 : ZMod 497521) ≠ 0 := by decide
theorem hpExp497521 : ¬ 497521 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 497521 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp497579 : Nat.Prime 497579 := by norm_num
theorem hc1497579 : (K28Cubic.c1 : ZMod 497579) ≠ 0 := by decide
theorem hpExp497579 : ¬ 497579 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 497579 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp497587 : Nat.Prime 497587 := by norm_num
theorem hc1497587 : (K28Cubic.c1 : ZMod 497587) ≠ 0 := by decide
theorem hpExp497587 : ¬ 497587 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 497587 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp497597 : Nat.Prime 497597 := by norm_num
theorem hc1497597 : (K28Cubic.c1 : ZMod 497597) ≠ 0 := by decide
theorem hpExp497597 : ¬ 497597 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 497597 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp497603 : Nat.Prime 497603 := by norm_num
theorem hc1497603 : (K28Cubic.c1 : ZMod 497603) ≠ 0 := by decide
theorem hpExp497603 : ¬ 497603 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 497603 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp497659 : Nat.Prime 497659 := by norm_num
theorem hc1497659 : (K28Cubic.c1 : ZMod 497659) ≠ 0 := by decide
theorem hpExp497659 : ¬ 497659 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 497659 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp497663 : Nat.Prime 497663 := by norm_num
theorem hc1497663 : (K28Cubic.c1 : ZMod 497663) ≠ 0 := by decide
theorem hpExp497663 : ¬ 497663 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 497663 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp497671 : Nat.Prime 497671 := by norm_num
theorem hc1497671 : (K28Cubic.c1 : ZMod 497671) ≠ 0 := by decide
theorem hpExp497671 : ¬ 497671 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 497671 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp497677 : Nat.Prime 497677 := by norm_num
theorem hc1497677 : (K28Cubic.c1 : ZMod 497677) ≠ 0 := by decide
theorem hpExp497677 : ¬ 497677 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 497677 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp497689 : Nat.Prime 497689 := by norm_num
theorem hc1497689 : (K28Cubic.c1 : ZMod 497689) ≠ 0 := by decide
theorem hpExp497689 : ¬ 497689 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 497689 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp497701 : Nat.Prime 497701 := by norm_num
theorem hc1497701 : (K28Cubic.c1 : ZMod 497701) ≠ 0 := by decide
theorem hpExp497701 : ¬ 497701 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 497701 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp497711 : Nat.Prime 497711 := by norm_num
theorem hc1497711 : (K28Cubic.c1 : ZMod 497711) ≠ 0 := by decide
theorem hpExp497711 : ¬ 497711 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 497711 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp497719 : Nat.Prime 497719 := by norm_num
theorem hc1497719 : (K28Cubic.c1 : ZMod 497719) ≠ 0 := by decide
theorem hpExp497719 : ¬ 497719 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 497719 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp497729 : Nat.Prime 497729 := by norm_num
theorem hc1497729 : (K28Cubic.c1 : ZMod 497729) ≠ 0 := by decide
theorem hpExp497729 : ¬ 497729 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 497729 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp497737 : Nat.Prime 497737 := by norm_num
theorem hc1497737 : (K28Cubic.c1 : ZMod 497737) ≠ 0 := by decide
theorem hpExp497737 : ¬ 497737 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 497737 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp497801 : Nat.Prime 497801 := by norm_num
theorem hc1497801 : (K28Cubic.c1 : ZMod 497801) ≠ 0 := by decide
theorem hpExp497801 : ¬ 497801 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 497801 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp497813 : Nat.Prime 497813 := by norm_num
theorem hc1497813 : (K28Cubic.c1 : ZMod 497813) ≠ 0 := by decide
theorem hpExp497813 : ¬ 497813 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 497813 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp497839 : Nat.Prime 497839 := by norm_num
theorem hc1497839 : (K28Cubic.c1 : ZMod 497839) ≠ 0 := by decide
theorem hpExp497839 : ¬ 497839 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 497839 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp497851 : Nat.Prime 497851 := by norm_num
theorem hc1497851 : (K28Cubic.c1 : ZMod 497851) ≠ 0 := by decide
theorem hpExp497851 : ¬ 497851 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 497851 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp497867 : Nat.Prime 497867 := by norm_num
theorem hc1497867 : (K28Cubic.c1 : ZMod 497867) ≠ 0 := by decide
theorem hpExp497867 : ¬ 497867 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 497867 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp497873 : Nat.Prime 497873 := by norm_num
theorem hc1497873 : (K28Cubic.c1 : ZMod 497873) ≠ 0 := by decide
theorem hpExp497873 : ¬ 497873 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 497873 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp497899 : Nat.Prime 497899 := by norm_num
theorem hc1497899 : (K28Cubic.c1 : ZMod 497899) ≠ 0 := by decide
theorem hpExp497899 : ¬ 497899 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 497899 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp497929 : Nat.Prime 497929 := by norm_num
theorem hc1497929 : (K28Cubic.c1 : ZMod 497929) ≠ 0 := by decide
theorem hpExp497929 : ¬ 497929 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 497929 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp497957 : Nat.Prime 497957 := by norm_num
theorem hc1497957 : (K28Cubic.c1 : ZMod 497957) ≠ 0 := by decide
theorem hpExp497957 : ¬ 497957 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 497957 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp497963 : Nat.Prime 497963 := by norm_num
theorem hc1497963 : (K28Cubic.c1 : ZMod 497963) ≠ 0 := by decide
theorem hpExp497963 : ¬ 497963 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 497963 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp497969 : Nat.Prime 497969 := by norm_num
theorem hc1497969 : (K28Cubic.c1 : ZMod 497969) ≠ 0 := by decide
theorem hpExp497969 : ¬ 497969 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 497969 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp497977 : Nat.Prime 497977 := by norm_num
theorem hc1497977 : (K28Cubic.c1 : ZMod 497977) ≠ 0 := by decide
theorem hpExp497977 : ¬ 497977 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 497977 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp497993 : Nat.Prime 497993 := by norm_num
theorem hc1497993 : (K28Cubic.c1 : ZMod 497993) ≠ 0 := by decide
theorem hpExp497993 : ¬ 497993 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 497993 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp498053 : Nat.Prime 498053 := by norm_num
theorem hc1498053 : (K28Cubic.c1 : ZMod 498053) ≠ 0 := by decide
theorem hpExp498053 : ¬ 498053 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 498053 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp498061 : Nat.Prime 498061 := by norm_num
theorem hc1498061 : (K28Cubic.c1 : ZMod 498061) ≠ 0 := by decide
theorem hpExp498061 : ¬ 498061 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 498061 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp498103 : Nat.Prime 498103 := by norm_num
theorem hc1498103 : (K28Cubic.c1 : ZMod 498103) ≠ 0 := by decide
theorem hpExp498103 : ¬ 498103 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 498103 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp498143 : Nat.Prime 498143 := by norm_num
theorem hc1498143 : (K28Cubic.c1 : ZMod 498143) ≠ 0 := by decide
theorem hpExp498143 : ¬ 498143 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 498143 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp498163 : Nat.Prime 498163 := by norm_num
theorem hc1498163 : (K28Cubic.c1 : ZMod 498163) ≠ 0 := by decide
theorem hpExp498163 : ¬ 498163 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 498163 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp498209 : Nat.Prime 498209 := by norm_num
theorem hc1498209 : (K28Cubic.c1 : ZMod 498209) ≠ 0 := by decide
theorem hpExp498209 : ¬ 498209 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 498209 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp498257 : Nat.Prime 498257 := by norm_num
theorem hc1498257 : (K28Cubic.c1 : ZMod 498257) ≠ 0 := by decide
theorem hpExp498257 : ¬ 498257 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 498257 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp498259 : Nat.Prime 498259 := by norm_num
theorem hc1498259 : (K28Cubic.c1 : ZMod 498259) ≠ 0 := by decide
theorem hpExp498259 : ¬ 498259 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 498259 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp498271 : Nat.Prime 498271 := by norm_num
theorem hc1498271 : (K28Cubic.c1 : ZMod 498271) ≠ 0 := by decide
theorem hpExp498271 : ¬ 498271 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 498271 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp498301 : Nat.Prime 498301 := by norm_num
theorem hc1498301 : (K28Cubic.c1 : ZMod 498301) ≠ 0 := by decide
theorem hpExp498301 : ¬ 498301 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 498301 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp498343 : Nat.Prime 498343 := by norm_num
theorem hc1498343 : (K28Cubic.c1 : ZMod 498343) ≠ 0 := by decide
theorem hpExp498343 : ¬ 498343 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 498343 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp498367 : Nat.Prime 498367 := by norm_num
theorem hc1498367 : (K28Cubic.c1 : ZMod 498367) ≠ 0 := by decide
theorem hpExp498367 : ¬ 498367 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 498367 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp498391 : Nat.Prime 498391 := by norm_num
theorem hc1498391 : (K28Cubic.c1 : ZMod 498391) ≠ 0 := by decide
theorem hpExp498391 : ¬ 498391 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 498391 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp498401 : Nat.Prime 498401 := by norm_num
theorem hc1498401 : (K28Cubic.c1 : ZMod 498401) ≠ 0 := by decide
theorem hpExp498401 : ¬ 498401 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 498401 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp498403 : Nat.Prime 498403 := by norm_num
theorem hc1498403 : (K28Cubic.c1 : ZMod 498403) ≠ 0 := by decide
theorem hpExp498403 : ¬ 498403 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 498403 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp498467 : Nat.Prime 498467 := by norm_num
theorem hc1498467 : (K28Cubic.c1 : ZMod 498467) ≠ 0 := by decide
theorem hpExp498467 : ¬ 498467 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 498467 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp498469 : Nat.Prime 498469 := by norm_num
theorem hc1498469 : (K28Cubic.c1 : ZMod 498469) ≠ 0 := by decide
theorem hpExp498469 : ¬ 498469 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 498469 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp498521 : Nat.Prime 498521 := by norm_num
theorem hc1498521 : (K28Cubic.c1 : ZMod 498521) ≠ 0 := by decide
theorem hpExp498521 : ¬ 498521 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 498521 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp498527 : Nat.Prime 498527 := by norm_num
theorem hc1498527 : (K28Cubic.c1 : ZMod 498527) ≠ 0 := by decide
theorem hpExp498527 : ¬ 498527 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 498527 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp498577 : Nat.Prime 498577 := by norm_num
theorem hc1498577 : (K28Cubic.c1 : ZMod 498577) ≠ 0 := by decide
theorem hpExp498577 : ¬ 498577 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 498577 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp498599 : Nat.Prime 498599 := by norm_num
theorem hc1498599 : (K28Cubic.c1 : ZMod 498599) ≠ 0 := by decide
theorem hpExp498599 : ¬ 498599 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 498599 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp498611 : Nat.Prime 498611 := by norm_num
theorem hc1498611 : (K28Cubic.c1 : ZMod 498611) ≠ 0 := by decide
theorem hpExp498611 : ¬ 498611 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 498611 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp498643 : Nat.Prime 498643 := by norm_num
theorem hc1498643 : (K28Cubic.c1 : ZMod 498643) ≠ 0 := by decide
theorem hpExp498643 : ¬ 498643 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 498643 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp498653 : Nat.Prime 498653 := by norm_num
theorem hc1498653 : (K28Cubic.c1 : ZMod 498653) ≠ 0 := by decide
theorem hpExp498653 : ¬ 498653 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 498653 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp498679 : Nat.Prime 498679 := by norm_num
theorem hc1498679 : (K28Cubic.c1 : ZMod 498679) ≠ 0 := by decide
theorem hpExp498679 : ¬ 498679 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 498679 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp498749 : Nat.Prime 498749 := by norm_num
theorem hc1498749 : (K28Cubic.c1 : ZMod 498749) ≠ 0 := by decide
theorem hpExp498749 : ¬ 498749 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 498749 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp498761 : Nat.Prime 498761 := by norm_num
theorem hc1498761 : (K28Cubic.c1 : ZMod 498761) ≠ 0 := by decide
theorem hpExp498761 : ¬ 498761 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 498761 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp498779 : Nat.Prime 498779 := by norm_num
theorem hc1498779 : (K28Cubic.c1 : ZMod 498779) ≠ 0 := by decide
theorem hpExp498779 : ¬ 498779 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 498779 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp498781 : Nat.Prime 498781 := by norm_num
theorem hc1498781 : (K28Cubic.c1 : ZMod 498781) ≠ 0 := by decide
theorem hpExp498781 : ¬ 498781 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 498781 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp498787 : Nat.Prime 498787 := by norm_num
theorem hc1498787 : (K28Cubic.c1 : ZMod 498787) ≠ 0 := by decide
theorem hpExp498787 : ¬ 498787 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 498787 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp498833 : Nat.Prime 498833 := by norm_num
theorem hc1498833 : (K28Cubic.c1 : ZMod 498833) ≠ 0 := by decide
theorem hpExp498833 : ¬ 498833 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 498833 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp498857 : Nat.Prime 498857 := by norm_num
theorem hc1498857 : (K28Cubic.c1 : ZMod 498857) ≠ 0 := by decide
theorem hpExp498857 : ¬ 498857 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 498857 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp498859 : Nat.Prime 498859 := by norm_num
theorem hc1498859 : (K28Cubic.c1 : ZMod 498859) ≠ 0 := by decide
theorem hpExp498859 : ¬ 498859 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 498859 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp498881 : Nat.Prime 498881 := by norm_num
theorem hc1498881 : (K28Cubic.c1 : ZMod 498881) ≠ 0 := by decide
theorem hpExp498881 : ¬ 498881 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 498881 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp498907 : Nat.Prime 498907 := by norm_num
theorem hc1498907 : (K28Cubic.c1 : ZMod 498907) ≠ 0 := by decide
theorem hpExp498907 : ¬ 498907 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 498907 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp498923 : Nat.Prime 498923 := by norm_num
theorem hc1498923 : (K28Cubic.c1 : ZMod 498923) ≠ 0 := by decide
theorem hpExp498923 : ¬ 498923 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 498923 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp498961 : Nat.Prime 498961 := by norm_num
theorem hc1498961 : (K28Cubic.c1 : ZMod 498961) ≠ 0 := by decide
theorem hpExp498961 : ¬ 498961 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 498961 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp498973 : Nat.Prime 498973 := by norm_num
theorem hc1498973 : (K28Cubic.c1 : ZMod 498973) ≠ 0 := by decide
theorem hpExp498973 : ¬ 498973 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 498973 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp498977 : Nat.Prime 498977 := by norm_num
theorem hc1498977 : (K28Cubic.c1 : ZMod 498977) ≠ 0 := by decide
theorem hpExp498977 : ¬ 498977 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 498977 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp498989 : Nat.Prime 498989 := by norm_num
theorem hc1498989 : (K28Cubic.c1 : ZMod 498989) ≠ 0 := by decide
theorem hpExp498989 : ¬ 498989 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 498989 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp499039 : Nat.Prime 499039 := by norm_num
theorem hc1499039 : (K28Cubic.c1 : ZMod 499039) ≠ 0 := by decide
theorem hpExp499039 : ¬ 499039 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 499039 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp499067 : Nat.Prime 499067 := by norm_num
theorem hc1499067 : (K28Cubic.c1 : ZMod 499067) ≠ 0 := by decide
theorem hpExp499067 : ¬ 499067 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 499067 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp499117 : Nat.Prime 499117 := by norm_num
theorem hc1499117 : (K28Cubic.c1 : ZMod 499117) ≠ 0 := by decide
theorem hpExp499117 : ¬ 499117 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 499117 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp499127 : Nat.Prime 499127 := by norm_num
theorem hc1499127 : (K28Cubic.c1 : ZMod 499127) ≠ 0 := by decide
theorem hpExp499127 : ¬ 499127 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 499127 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp499129 : Nat.Prime 499129 := by norm_num
theorem hc1499129 : (K28Cubic.c1 : ZMod 499129) ≠ 0 := by decide
theorem hpExp499129 : ¬ 499129 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 499129 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp499133 : Nat.Prime 499133 := by norm_num
theorem hc1499133 : (K28Cubic.c1 : ZMod 499133) ≠ 0 := by decide
theorem hpExp499133 : ¬ 499133 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 499133 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp499139 : Nat.Prime 499139 := by norm_num
theorem hc1499139 : (K28Cubic.c1 : ZMod 499139) ≠ 0 := by decide
theorem hpExp499139 : ¬ 499139 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 499139 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp499141 : Nat.Prime 499141 := by norm_num
theorem hc1499141 : (K28Cubic.c1 : ZMod 499141) ≠ 0 := by decide
theorem hpExp499141 : ¬ 499141 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 499141 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp499151 : Nat.Prime 499151 := by norm_num
theorem hc1499151 : (K28Cubic.c1 : ZMod 499151) ≠ 0 := by decide
theorem hpExp499151 : ¬ 499151 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 499151 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp499189 : Nat.Prime 499189 := by norm_num
theorem hc1499189 : (K28Cubic.c1 : ZMod 499189) ≠ 0 := by decide
theorem hpExp499189 : ¬ 499189 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 499189 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp499211 : Nat.Prime 499211 := by norm_num
theorem hc1499211 : (K28Cubic.c1 : ZMod 499211) ≠ 0 := by decide
theorem hpExp499211 : ¬ 499211 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 499211 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp499229 : Nat.Prime 499229 := by norm_num
theorem hc1499229 : (K28Cubic.c1 : ZMod 499229) ≠ 0 := by decide
theorem hpExp499229 : ¬ 499229 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 499229 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp499253 : Nat.Prime 499253 := by norm_num
theorem hc1499253 : (K28Cubic.c1 : ZMod 499253) ≠ 0 := by decide
theorem hpExp499253 : ¬ 499253 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 499253 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp499267 : Nat.Prime 499267 := by norm_num
theorem hc1499267 : (K28Cubic.c1 : ZMod 499267) ≠ 0 := by decide
theorem hpExp499267 : ¬ 499267 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 499267 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp499321 : Nat.Prime 499321 := by norm_num
theorem hc1499321 : (K28Cubic.c1 : ZMod 499321) ≠ 0 := by decide
theorem hpExp499321 : ¬ 499321 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 499321 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp499327 : Nat.Prime 499327 := by norm_num
theorem hc1499327 : (K28Cubic.c1 : ZMod 499327) ≠ 0 := by decide
theorem hpExp499327 : ¬ 499327 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 499327 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp499349 : Nat.Prime 499349 := by norm_num
theorem hc1499349 : (K28Cubic.c1 : ZMod 499349) ≠ 0 := by decide
theorem hpExp499349 : ¬ 499349 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 499349 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp499361 : Nat.Prime 499361 := by norm_num
theorem hc1499361 : (K28Cubic.c1 : ZMod 499361) ≠ 0 := by decide
theorem hpExp499361 : ¬ 499361 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 499361 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp499363 : Nat.Prime 499363 := by norm_num
theorem hc1499363 : (K28Cubic.c1 : ZMod 499363) ≠ 0 := by decide
theorem hpExp499363 : ¬ 499363 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 499363 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp499391 : Nat.Prime 499391 := by norm_num
theorem hc1499391 : (K28Cubic.c1 : ZMod 499391) ≠ 0 := by decide
theorem hpExp499391 : ¬ 499391 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 499391 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp499403 : Nat.Prime 499403 := by norm_num
theorem hc1499403 : (K28Cubic.c1 : ZMod 499403) ≠ 0 := by decide
theorem hpExp499403 : ¬ 499403 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 499403 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp499423 : Nat.Prime 499423 := by norm_num
theorem hc1499423 : (K28Cubic.c1 : ZMod 499423) ≠ 0 := by decide
theorem hpExp499423 : ¬ 499423 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 499423 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp499459 : Nat.Prime 499459 := by norm_num
theorem hc1499459 : (K28Cubic.c1 : ZMod 499459) ≠ 0 := by decide
theorem hpExp499459 : ¬ 499459 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 499459 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp499481 : Nat.Prime 499481 := by norm_num
theorem hc1499481 : (K28Cubic.c1 : ZMod 499481) ≠ 0 := by decide
theorem hpExp499481 : ¬ 499481 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 499481 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp499483 : Nat.Prime 499483 := by norm_num
theorem hc1499483 : (K28Cubic.c1 : ZMod 499483) ≠ 0 := by decide
theorem hpExp499483 : ¬ 499483 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 499483 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp499493 : Nat.Prime 499493 := by norm_num
theorem hc1499493 : (K28Cubic.c1 : ZMod 499493) ≠ 0 := by decide
theorem hpExp499493 : ¬ 499493 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 499493 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp499507 : Nat.Prime 499507 := by norm_num
theorem hc1499507 : (K28Cubic.c1 : ZMod 499507) ≠ 0 := by decide
theorem hpExp499507 : ¬ 499507 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 499507 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp499519 : Nat.Prime 499519 := by norm_num
theorem hc1499519 : (K28Cubic.c1 : ZMod 499519) ≠ 0 := by decide
theorem hpExp499519 : ¬ 499519 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 499519 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp499549 : Nat.Prime 499549 := by norm_num
theorem hc1499549 : (K28Cubic.c1 : ZMod 499549) ≠ 0 := by decide
theorem hpExp499549 : ¬ 499549 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 499549 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp499559 : Nat.Prime 499559 := by norm_num
theorem hc1499559 : (K28Cubic.c1 : ZMod 499559) ≠ 0 := by decide
theorem hpExp499559 : ¬ 499559 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 499559 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp499571 : Nat.Prime 499571 := by norm_num
theorem hc1499571 : (K28Cubic.c1 : ZMod 499571) ≠ 0 := by decide
theorem hpExp499571 : ¬ 499571 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 499571 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp499601 : Nat.Prime 499601 := by norm_num
theorem hc1499601 : (K28Cubic.c1 : ZMod 499601) ≠ 0 := by decide
theorem hpExp499601 : ¬ 499601 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 499601 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp499607 : Nat.Prime 499607 := by norm_num
theorem hc1499607 : (K28Cubic.c1 : ZMod 499607) ≠ 0 := by decide
theorem hpExp499607 : ¬ 499607 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 499607 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp499621 : Nat.Prime 499621 := by norm_num
theorem hc1499621 : (K28Cubic.c1 : ZMod 499621) ≠ 0 := by decide
theorem hpExp499621 : ¬ 499621 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 499621 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp499633 : Nat.Prime 499633 := by norm_num
theorem hc1499633 : (K28Cubic.c1 : ZMod 499633) ≠ 0 := by decide
theorem hpExp499633 : ¬ 499633 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 499633 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp499637 : Nat.Prime 499637 := by norm_num
theorem hc1499637 : (K28Cubic.c1 : ZMod 499637) ≠ 0 := by decide
theorem hpExp499637 : ¬ 499637 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 499637 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp499649 : Nat.Prime 499649 := by norm_num
theorem hc1499649 : (K28Cubic.c1 : ZMod 499649) ≠ 0 := by decide
theorem hpExp499649 : ¬ 499649 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 499649 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp499661 : Nat.Prime 499661 := by norm_num
theorem hc1499661 : (K28Cubic.c1 : ZMod 499661) ≠ 0 := by decide
theorem hpExp499661 : ¬ 499661 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 499661 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp499669 : Nat.Prime 499669 := by norm_num
theorem hc1499669 : (K28Cubic.c1 : ZMod 499669) ≠ 0 := by decide
theorem hpExp499669 : ¬ 499669 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 499669 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp499673 : Nat.Prime 499673 := by norm_num
theorem hc1499673 : (K28Cubic.c1 : ZMod 499673) ≠ 0 := by decide
theorem hpExp499673 : ¬ 499673 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 499673 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp499679 : Nat.Prime 499679 := by norm_num
theorem hc1499679 : (K28Cubic.c1 : ZMod 499679) ≠ 0 := by decide
theorem hpExp499679 : ¬ 499679 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 499679 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp499687 : Nat.Prime 499687 := by norm_num
theorem hc1499687 : (K28Cubic.c1 : ZMod 499687) ≠ 0 := by decide
theorem hpExp499687 : ¬ 499687 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 499687 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp499691 : Nat.Prime 499691 := by norm_num
theorem hc1499691 : (K28Cubic.c1 : ZMod 499691) ≠ 0 := by decide
theorem hpExp499691 : ¬ 499691 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 499691 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp499693 : Nat.Prime 499693 := by norm_num
theorem hc1499693 : (K28Cubic.c1 : ZMod 499693) ≠ 0 := by decide
theorem hpExp499693 : ¬ 499693 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 499693 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp499717 : Nat.Prime 499717 := by norm_num
theorem hc1499717 : (K28Cubic.c1 : ZMod 499717) ≠ 0 := by decide
theorem hpExp499717 : ¬ 499717 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 499717 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp499729 : Nat.Prime 499729 := by norm_num
theorem hc1499729 : (K28Cubic.c1 : ZMod 499729) ≠ 0 := by decide
theorem hpExp499729 : ¬ 499729 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 499729 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp499747 : Nat.Prime 499747 := by norm_num
theorem hc1499747 : (K28Cubic.c1 : ZMod 499747) ≠ 0 := by decide
theorem hpExp499747 : ¬ 499747 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 499747 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp499787 : Nat.Prime 499787 := by norm_num
theorem hc1499787 : (K28Cubic.c1 : ZMod 499787) ≠ 0 := by decide
theorem hpExp499787 : ¬ 499787 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 499787 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp499819 : Nat.Prime 499819 := by norm_num
theorem hc1499819 : (K28Cubic.c1 : ZMod 499819) ≠ 0 := by decide
theorem hpExp499819 : ¬ 499819 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 499819 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp499853 : Nat.Prime 499853 := by norm_num
theorem hc1499853 : (K28Cubic.c1 : ZMod 499853) ≠ 0 := by decide
theorem hpExp499853 : ¬ 499853 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 499853 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp499879 : Nat.Prime 499879 := by norm_num
theorem hc1499879 : (K28Cubic.c1 : ZMod 499879) ≠ 0 := by decide
theorem hpExp499879 : ¬ 499879 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 499879 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp499897 : Nat.Prime 499897 := by norm_num
theorem hc1499897 : (K28Cubic.c1 : ZMod 499897) ≠ 0 := by decide
theorem hpExp499897 : ¬ 499897 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 499897 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp499903 : Nat.Prime 499903 := by norm_num
theorem hc1499903 : (K28Cubic.c1 : ZMod 499903) ≠ 0 := by decide
theorem hpExp499903 : ¬ 499903 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 499903 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp499957 : Nat.Prime 499957 := by norm_num
theorem hc1499957 : (K28Cubic.c1 : ZMod 499957) ≠ 0 := by decide
theorem hpExp499957 : ¬ 499957 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 499957 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp499973 : Nat.Prime 499973 := by norm_num
theorem hc1499973 : (K28Cubic.c1 : ZMod 499973) ≠ 0 := by decide
theorem hpExp499973 : ¬ 499973 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 499973 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp500029 : Nat.Prime 500029 := by norm_num
theorem hc1500029 : (K28Cubic.c1 : ZMod 500029) ≠ 0 := by decide
theorem hpExp500029 : ¬ 500029 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 500029 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp500057 : Nat.Prime 500057 := by norm_num
theorem hc1500057 : (K28Cubic.c1 : ZMod 500057) ≠ 0 := by decide
theorem hpExp500057 : ¬ 500057 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 500057 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp500069 : Nat.Prime 500069 := by norm_num
theorem hc1500069 : (K28Cubic.c1 : ZMod 500069) ≠ 0 := by decide
theorem hpExp500069 : ¬ 500069 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 500069 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp500083 : Nat.Prime 500083 := by norm_num
theorem hc1500083 : (K28Cubic.c1 : ZMod 500083) ≠ 0 := by decide
theorem hpExp500083 : ¬ 500083 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 500083 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp500113 : Nat.Prime 500113 := by norm_num
theorem hc1500113 : (K28Cubic.c1 : ZMod 500113) ≠ 0 := by decide
theorem hpExp500113 : ¬ 500113 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 500113 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp500119 : Nat.Prime 500119 := by norm_num
theorem hc1500119 : (K28Cubic.c1 : ZMod 500119) ≠ 0 := by decide
theorem hpExp500119 : ¬ 500119 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 500119 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp500153 : Nat.Prime 500153 := by norm_num
theorem hc1500153 : (K28Cubic.c1 : ZMod 500153) ≠ 0 := by decide
theorem hpExp500153 : ¬ 500153 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 500153 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp500173 : Nat.Prime 500173 := by norm_num
theorem hc1500173 : (K28Cubic.c1 : ZMod 500173) ≠ 0 := by decide
theorem hpExp500173 : ¬ 500173 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 500173 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp500177 : Nat.Prime 500177 := by norm_num
theorem hc1500177 : (K28Cubic.c1 : ZMod 500177) ≠ 0 := by decide
theorem hpExp500177 : ¬ 500177 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 500177 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp500209 : Nat.Prime 500209 := by norm_num
theorem hc1500209 : (K28Cubic.c1 : ZMod 500209) ≠ 0 := by decide
theorem hpExp500209 : ¬ 500209 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 500209 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp500257 : Nat.Prime 500257 := by norm_num
theorem hc1500257 : (K28Cubic.c1 : ZMod 500257) ≠ 0 := by decide
theorem hpExp500257 : ¬ 500257 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 500257 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp500287 : Nat.Prime 500287 := by norm_num
theorem hc1500287 : (K28Cubic.c1 : ZMod 500287) ≠ 0 := by decide
theorem hpExp500287 : ¬ 500287 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 500287 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp500299 : Nat.Prime 500299 := by norm_num
theorem hc1500299 : (K28Cubic.c1 : ZMod 500299) ≠ 0 := by decide
theorem hpExp500299 : ¬ 500299 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 500299 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp500321 : Nat.Prime 500321 := by norm_num
theorem hc1500321 : (K28Cubic.c1 : ZMod 500321) ≠ 0 := by decide
theorem hpExp500321 : ¬ 500321 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 500321 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp500389 : Nat.Prime 500389 := by norm_num
theorem hc1500389 : (K28Cubic.c1 : ZMod 500389) ≠ 0 := by decide
theorem hpExp500389 : ¬ 500389 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 500389 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp500393 : Nat.Prime 500393 := by norm_num
theorem hc1500393 : (K28Cubic.c1 : ZMod 500393) ≠ 0 := by decide
theorem hpExp500393 : ¬ 500393 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 500393 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp500413 : Nat.Prime 500413 := by norm_num
theorem hc1500413 : (K28Cubic.c1 : ZMod 500413) ≠ 0 := by decide
theorem hpExp500413 : ¬ 500413 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 500413 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp500417 : Nat.Prime 500417 := by norm_num
theorem hc1500417 : (K28Cubic.c1 : ZMod 500417) ≠ 0 := by decide
theorem hpExp500417 : ¬ 500417 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 500417 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp500431 : Nat.Prime 500431 := by norm_num
theorem hc1500431 : (K28Cubic.c1 : ZMod 500431) ≠ 0 := by decide
theorem hpExp500431 : ¬ 500431 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 500431 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp500443 : Nat.Prime 500443 := by norm_num
theorem hc1500443 : (K28Cubic.c1 : ZMod 500443) ≠ 0 := by decide
theorem hpExp500443 : ¬ 500443 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 500443 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp500459 : Nat.Prime 500459 := by norm_num
theorem hc1500459 : (K28Cubic.c1 : ZMod 500459) ≠ 0 := by decide
theorem hpExp500459 : ¬ 500459 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 500459 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp500471 : Nat.Prime 500471 := by norm_num
theorem hc1500471 : (K28Cubic.c1 : ZMod 500471) ≠ 0 := by decide
theorem hpExp500471 : ¬ 500471 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 500471 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp500501 : Nat.Prime 500501 := by norm_num
theorem hc1500501 : (K28Cubic.c1 : ZMod 500501) ≠ 0 := by decide
theorem hpExp500501 : ¬ 500501 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 500501 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp500509 : Nat.Prime 500509 := by norm_num
theorem hc1500509 : (K28Cubic.c1 : ZMod 500509) ≠ 0 := by decide
theorem hpExp500509 : ¬ 500509 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 500509 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp500519 : Nat.Prime 500519 := by norm_num
theorem hc1500519 : (K28Cubic.c1 : ZMod 500519) ≠ 0 := by decide
theorem hpExp500519 : ¬ 500519 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 500519 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp500527 : Nat.Prime 500527 := by norm_num
theorem hc1500527 : (K28Cubic.c1 : ZMod 500527) ≠ 0 := by decide
theorem hpExp500527 : ¬ 500527 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 500527 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp500567 : Nat.Prime 500567 := by norm_num
theorem hc1500567 : (K28Cubic.c1 : ZMod 500567) ≠ 0 := by decide
theorem hpExp500567 : ¬ 500567 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 500567 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp500579 : Nat.Prime 500579 := by norm_num
theorem hc1500579 : (K28Cubic.c1 : ZMod 500579) ≠ 0 := by decide
theorem hpExp500579 : ¬ 500579 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 500579 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp500587 : Nat.Prime 500587 := by norm_num
theorem hc1500587 : (K28Cubic.c1 : ZMod 500587) ≠ 0 := by decide
theorem hpExp500587 : ¬ 500587 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 500587 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp500603 : Nat.Prime 500603 := by norm_num
theorem hc1500603 : (K28Cubic.c1 : ZMod 500603) ≠ 0 := by decide
theorem hpExp500603 : ¬ 500603 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 500603 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp500629 : Nat.Prime 500629 := by norm_num
theorem hc1500629 : (K28Cubic.c1 : ZMod 500629) ≠ 0 := by decide
theorem hpExp500629 : ¬ 500629 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 500629 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp500677 : Nat.Prime 500677 := by norm_num
theorem hc1500677 : (K28Cubic.c1 : ZMod 500677) ≠ 0 := by decide
theorem hpExp500677 : ¬ 500677 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 500677 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp500699 : Nat.Prime 500699 := by norm_num
theorem hc1500699 : (K28Cubic.c1 : ZMod 500699) ≠ 0 := by decide
theorem hpExp500699 : ¬ 500699 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 500699 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp500713 : Nat.Prime 500713 := by norm_num
theorem hc1500713 : (K28Cubic.c1 : ZMod 500713) ≠ 0 := by decide
theorem hpExp500713 : ¬ 500713 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 500713 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp500719 : Nat.Prime 500719 := by norm_num
theorem hc1500719 : (K28Cubic.c1 : ZMod 500719) ≠ 0 := by decide
theorem hpExp500719 : ¬ 500719 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 500719 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp500723 : Nat.Prime 500723 := by norm_num
theorem hc1500723 : (K28Cubic.c1 : ZMod 500723) ≠ 0 := by decide
theorem hpExp500723 : ¬ 500723 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 500723 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp500729 : Nat.Prime 500729 := by norm_num
theorem hc1500729 : (K28Cubic.c1 : ZMod 500729) ≠ 0 := by decide
theorem hpExp500729 : ¬ 500729 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 500729 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp500741 : Nat.Prime 500741 := by norm_num
theorem hc1500741 : (K28Cubic.c1 : ZMod 500741) ≠ 0 := by decide
theorem hpExp500741 : ¬ 500741 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 500741 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp500777 : Nat.Prime 500777 := by norm_num
theorem hc1500777 : (K28Cubic.c1 : ZMod 500777) ≠ 0 := by decide
theorem hpExp500777 : ¬ 500777 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 500777 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp500791 : Nat.Prime 500791 := by norm_num
theorem hc1500791 : (K28Cubic.c1 : ZMod 500791) ≠ 0 := by decide
theorem hpExp500791 : ¬ 500791 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 500791 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp500809 : Nat.Prime 500809 := by norm_num
theorem hc1500809 : (K28Cubic.c1 : ZMod 500809) ≠ 0 := by decide
theorem hpExp500809 : ¬ 500809 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 500809 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp500831 : Nat.Prime 500831 := by norm_num
theorem hc1500831 : (K28Cubic.c1 : ZMod 500831) ≠ 0 := by decide
theorem hpExp500831 : ¬ 500831 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 500831 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block41216

/-- Raw-root certificates 41216 through 41471; original columns are stored explicitly. -/
def cert41216 : Fin 256 → RootCert := ![
  { original := ⟨41233, by norm_num⟩, p := 497309, hp := Block41216.hp497309, r := 165530, t := 400996, hrt := by decide, hc1 := Block41216.hc1497309, hpExp := Block41216.hpExp497309, ht := by decide },
  { original := ⟨41234, by norm_num⟩, p := 497323, hp := Block41216.hp497323, r := 62260, t := 27278, hrt := by decide, hc1 := Block41216.hc1497323, hpExp := Block41216.hpExp497323, ht := by decide },
  { original := ⟨41235, by norm_num⟩, p := 497323, hp := Block41216.hp497323, r := 135913, t := 85068, hrt := by decide, hc1 := Block41216.hc1497323, hpExp := Block41216.hpExp497323, ht := by decide },
  { original := ⟨41236, by norm_num⟩, p := 497323, hp := Block41216.hp497323, r := 361272, t := 384977, hrt := by decide, hc1 := Block41216.hc1497323, hpExp := Block41216.hpExp497323, ht := by decide },
  { original := ⟨41237, by norm_num⟩, p := 497351, hp := Block41216.hp497351, r := 97172, t := 120040, hrt := by decide, hc1 := Block41216.hc1497351, hpExp := Block41216.hpExp497351, ht := by decide },
  { original := ⟨41238, by norm_num⟩, p := 497351, hp := Block41216.hp497351, r := 236560, t := 468732, hrt := by decide, hc1 := Block41216.hc1497351, hpExp := Block41216.hpExp497351, ht := by decide },
  { original := ⟨41239, by norm_num⟩, p := 497351, hp := Block41216.hp497351, r := 449921, t := 405930, hrt := by decide, hc1 := Block41216.hc1497351, hpExp := Block41216.hpExp497351, ht := by decide },
  { original := ⟨41240, by norm_num⟩, p := 497423, hp := Block41216.hp497423, r := 370548, t := 376214, hrt := by decide, hc1 := Block41216.hc1497423, hpExp := Block41216.hpExp497423, ht := by decide },
  { original := ⟨41241, by norm_num⟩, p := 497461, hp := Block41216.hp497461, r := 77601, t := 39566, hrt := by decide, hc1 := Block41216.hc1497461, hpExp := Block41216.hpExp497461, ht := by decide },
  { original := ⟨41242, by norm_num⟩, p := 497461, hp := Block41216.hp497461, r := 147390, t := 107321, hrt := by decide, hc1 := Block41216.hc1497461, hpExp := Block41216.hpExp497461, ht := by decide },
  { original := ⟨41243, by norm_num⟩, p := 497461, hp := Block41216.hp497461, r := 165261, t := 350574, hrt := by decide, hc1 := Block41216.hc1497461, hpExp := Block41216.hpExp497461, ht := by decide },
  { original := ⟨41244, by norm_num⟩, p := 497473, hp := Block41216.hp497473, r := 448654, t := 251692, hrt := by decide, hc1 := Block41216.hc1497473, hpExp := Block41216.hpExp497473, ht := by decide },
  { original := ⟨41245, by norm_num⟩, p := 497491, hp := Block41216.hp497491, r := 95199, t := 97554, hrt := by decide, hc1 := Block41216.hc1497491, hpExp := Block41216.hpExp497491, ht := by decide },
  { original := ⟨41246, by norm_num⟩, p := 497491, hp := Block41216.hp497491, r := 187545, t := 213323, hrt := by decide, hc1 := Block41216.hc1497491, hpExp := Block41216.hpExp497491, ht := by decide },
  { original := ⟨41247, by norm_num⟩, p := 497491, hp := Block41216.hp497491, r := 479842, t := 186614, hrt := by decide, hc1 := Block41216.hc1497491, hpExp := Block41216.hpExp497491, ht := by decide },
  { original := ⟨41248, by norm_num⟩, p := 497501, hp := Block41216.hp497501, r := 455343, t := 98730, hrt := by decide, hc1 := Block41216.hc1497501, hpExp := Block41216.hpExp497501, ht := by decide },
  { original := ⟨41249, by norm_num⟩, p := 497507, hp := Block41216.hp497507, r := 331670, t := 145534, hrt := by decide, hc1 := Block41216.hc1497507, hpExp := Block41216.hpExp497507, ht := by decide },
  { original := ⟨41250, by norm_num⟩, p := 497521, hp := Block41216.hp497521, r := 423811, t := 228670, hrt := by decide, hc1 := Block41216.hc1497521, hpExp := Block41216.hpExp497521, ht := by decide },
  { original := ⟨41251, by norm_num⟩, p := 497579, hp := Block41216.hp497579, r := 428350, t := 259098, hrt := by decide, hc1 := Block41216.hc1497579, hpExp := Block41216.hpExp497579, ht := by decide },
  { original := ⟨41252, by norm_num⟩, p := 497587, hp := Block41216.hp497587, r := 202749, t := 188630, hrt := by decide, hc1 := Block41216.hc1497587, hpExp := Block41216.hpExp497587, ht := by decide },
  { original := ⟨41253, by norm_num⟩, p := 497597, hp := Block41216.hp497597, r := 1441, t := 434658, hrt := by decide, hc1 := Block41216.hc1497597, hpExp := Block41216.hpExp497597, ht := by decide },
  { original := ⟨41254, by norm_num⟩, p := 497597, hp := Block41216.hp497597, r := 138402, t := 425149, hrt := by decide, hc1 := Block41216.hc1497597, hpExp := Block41216.hpExp497597, ht := by decide },
  { original := ⟨41255, by norm_num⟩, p := 497597, hp := Block41216.hp497597, r := 342982, t := 135387, hrt := by decide, hc1 := Block41216.hc1497597, hpExp := Block41216.hpExp497597, ht := by decide },
  { original := ⟨41256, by norm_num⟩, p := 497603, hp := Block41216.hp497603, r := 159692, t := 312701, hrt := by decide, hc1 := Block41216.hc1497603, hpExp := Block41216.hpExp497603, ht := by decide },
  { original := ⟨41257, by norm_num⟩, p := 497603, hp := Block41216.hp497603, r := 161228, t := 95742, hrt := by decide, hc1 := Block41216.hc1497603, hpExp := Block41216.hpExp497603, ht := by decide },
  { original := ⟨41258, by norm_num⟩, p := 497603, hp := Block41216.hp497603, r := 246023, t := 89160, hrt := by decide, hc1 := Block41216.hc1497603, hpExp := Block41216.hpExp497603, ht := by decide },
  { original := ⟨41259, by norm_num⟩, p := 497659, hp := Block41216.hp497659, r := 26170, t := 164056, hrt := by decide, hc1 := Block41216.hc1497659, hpExp := Block41216.hpExp497659, ht := by decide },
  { original := ⟨41260, by norm_num⟩, p := 497659, hp := Block41216.hp497659, r := 372454, t := 432053, hrt := by decide, hc1 := Block41216.hc1497659, hpExp := Block41216.hpExp497659, ht := by decide },
  { original := ⟨41261, by norm_num⟩, p := 497659, hp := Block41216.hp497659, r := 489493, t := 399209, hrt := by decide, hc1 := Block41216.hc1497659, hpExp := Block41216.hpExp497659, ht := by decide },
  { original := ⟨41262, by norm_num⟩, p := 497663, hp := Block41216.hp497663, r := 115110, t := 41949, hrt := by decide, hc1 := Block41216.hc1497663, hpExp := Block41216.hpExp497663, ht := by decide },
  { original := ⟨41263, by norm_num⟩, p := 497671, hp := Block41216.hp497671, r := 357459, t := 248765, hrt := by decide, hc1 := Block41216.hc1497671, hpExp := Block41216.hpExp497671, ht := by decide },
  { original := ⟨41264, by norm_num⟩, p := 497671, hp := Block41216.hp497671, r := 433526, t := 223942, hrt := by decide, hc1 := Block41216.hc1497671, hpExp := Block41216.hpExp497671, ht := by decide },
  { original := ⟨41265, by norm_num⟩, p := 497671, hp := Block41216.hp497671, r := 453394, t := 24964, hrt := by decide, hc1 := Block41216.hc1497671, hpExp := Block41216.hpExp497671, ht := by decide },
  { original := ⟨41266, by norm_num⟩, p := 497677, hp := Block41216.hp497677, r := 400333, t := 194663, hrt := by decide, hc1 := Block41216.hc1497677, hpExp := Block41216.hpExp497677, ht := by decide },
  { original := ⟨41267, by norm_num⟩, p := 497689, hp := Block41216.hp497689, r := 66210, t := 123991, hrt := by decide, hc1 := Block41216.hc1497689, hpExp := Block41216.hpExp497689, ht := by decide },
  { original := ⟨41268, by norm_num⟩, p := 497701, hp := Block41216.hp497701, r := 367348, t := 24910, hrt := by decide, hc1 := Block41216.hc1497701, hpExp := Block41216.hpExp497701, ht := by decide },
  { original := ⟨41269, by norm_num⟩, p := 497711, hp := Block41216.hp497711, r := 357660, t := 35355, hrt := by decide, hc1 := Block41216.hc1497711, hpExp := Block41216.hpExp497711, ht := by decide },
  { original := ⟨41270, by norm_num⟩, p := 497719, hp := Block41216.hp497719, r := 31392, t := 465906, hrt := by decide, hc1 := Block41216.hc1497719, hpExp := Block41216.hpExp497719, ht := by decide },
  { original := ⟨41271, by norm_num⟩, p := 497729, hp := Block41216.hp497729, r := 363391, t := 328200, hrt := by decide, hc1 := Block41216.hc1497729, hpExp := Block41216.hpExp497729, ht := by decide },
  { original := ⟨41272, by norm_num⟩, p := 497737, hp := Block41216.hp497737, r := 8602, t := 426081, hrt := by decide, hc1 := Block41216.hc1497737, hpExp := Block41216.hpExp497737, ht := by decide },
  { original := ⟨41273, by norm_num⟩, p := 497737, hp := Block41216.hp497737, r := 200663, t := 67010, hrt := by decide, hc1 := Block41216.hc1497737, hpExp := Block41216.hpExp497737, ht := by decide },
  { original := ⟨41274, by norm_num⟩, p := 497737, hp := Block41216.hp497737, r := 221969, t := 4646, hrt := by decide, hc1 := Block41216.hc1497737, hpExp := Block41216.hpExp497737, ht := by decide },
  { original := ⟨41275, by norm_num⟩, p := 497801, hp := Block41216.hp497801, r := 301645, t := 492030, hrt := by decide, hc1 := Block41216.hc1497801, hpExp := Block41216.hpExp497801, ht := by decide },
  { original := ⟨41276, by norm_num⟩, p := 497813, hp := Block41216.hp497813, r := 197491, t := 495677, hrt := by decide, hc1 := Block41216.hc1497813, hpExp := Block41216.hpExp497813, ht := by decide },
  { original := ⟨41277, by norm_num⟩, p := 497839, hp := Block41216.hp497839, r := 247485, t := 128359, hrt := by decide, hc1 := Block41216.hc1497839, hpExp := Block41216.hpExp497839, ht := by decide },
  { original := ⟨41278, by norm_num⟩, p := 497839, hp := Block41216.hp497839, r := 291848, t := 136978, hrt := by decide, hc1 := Block41216.hc1497839, hpExp := Block41216.hpExp497839, ht := by decide },
  { original := ⟨41279, by norm_num⟩, p := 497839, hp := Block41216.hp497839, r := 401319, t := 232502, hrt := by decide, hc1 := Block41216.hc1497839, hpExp := Block41216.hpExp497839, ht := by decide },
  { original := ⟨41280, by norm_num⟩, p := 497851, hp := Block41216.hp497851, r := 360694, t := 429321, hrt := by decide, hc1 := Block41216.hc1497851, hpExp := Block41216.hpExp497851, ht := by decide },
  { original := ⟨41281, by norm_num⟩, p := 497867, hp := Block41216.hp497867, r := 294120, t := 300507, hrt := by decide, hc1 := Block41216.hc1497867, hpExp := Block41216.hpExp497867, ht := by decide },
  { original := ⟨41282, by norm_num⟩, p := 497873, hp := Block41216.hp497873, r := 401873, t := 212605, hrt := by decide, hc1 := Block41216.hc1497873, hpExp := Block41216.hpExp497873, ht := by decide },
  { original := ⟨41283, by norm_num⟩, p := 497899, hp := Block41216.hp497899, r := 269645, t := 77296, hrt := by decide, hc1 := Block41216.hc1497899, hpExp := Block41216.hpExp497899, ht := by decide },
  { original := ⟨41284, by norm_num⟩, p := 497899, hp := Block41216.hp497899, r := 286784, t := 184034, hrt := by decide, hc1 := Block41216.hc1497899, hpExp := Block41216.hpExp497899, ht := by decide },
  { original := ⟨41285, by norm_num⟩, p := 497899, hp := Block41216.hp497899, r := 386764, t := 236569, hrt := by decide, hc1 := Block41216.hc1497899, hpExp := Block41216.hpExp497899, ht := by decide },
  { original := ⟨41286, by norm_num⟩, p := 497929, hp := Block41216.hp497929, r := 148546, t := 25995, hrt := by decide, hc1 := Block41216.hc1497929, hpExp := Block41216.hpExp497929, ht := by decide },
  { original := ⟨41287, by norm_num⟩, p := 497957, hp := Block41216.hp497957, r := 290869, t := 166118, hrt := by decide, hc1 := Block41216.hc1497957, hpExp := Block41216.hpExp497957, ht := by decide },
  { original := ⟨41288, by norm_num⟩, p := 497963, hp := Block41216.hp497963, r := 262928, t := 406710, hrt := by decide, hc1 := Block41216.hc1497963, hpExp := Block41216.hpExp497963, ht := by decide },
  { original := ⟨41289, by norm_num⟩, p := 497969, hp := Block41216.hp497969, r := 421155, t := 55244, hrt := by decide, hc1 := Block41216.hc1497969, hpExp := Block41216.hpExp497969, ht := by decide },
  { original := ⟨41290, by norm_num⟩, p := 497977, hp := Block41216.hp497977, r := 82168, t := 200068, hrt := by decide, hc1 := Block41216.hc1497977, hpExp := Block41216.hpExp497977, ht := by decide },
  { original := ⟨41291, by norm_num⟩, p := 497993, hp := Block41216.hp497993, r := 139611, t := 23834, hrt := by decide, hc1 := Block41216.hc1497993, hpExp := Block41216.hpExp497993, ht := by decide },
  { original := ⟨41292, by norm_num⟩, p := 497993, hp := Block41216.hp497993, r := 145641, t := 386389, hrt := by decide, hc1 := Block41216.hc1497993, hpExp := Block41216.hpExp497993, ht := by decide },
  { original := ⟨41293, by norm_num⟩, p := 497993, hp := Block41216.hp497993, r := 361372, t := 87770, hrt := by decide, hc1 := Block41216.hc1497993, hpExp := Block41216.hpExp497993, ht := by decide },
  { original := ⟨41294, by norm_num⟩, p := 498053, hp := Block41216.hp498053, r := 55552, t := 484370, hrt := by decide, hc1 := Block41216.hc1498053, hpExp := Block41216.hpExp498053, ht := by decide },
  { original := ⟨41295, by norm_num⟩, p := 498061, hp := Block41216.hp498061, r := 353257, t := 120924, hrt := by decide, hc1 := Block41216.hc1498061, hpExp := Block41216.hpExp498061, ht := by decide },
  { original := ⟨41296, by norm_num⟩, p := 498103, hp := Block41216.hp498103, r := 44187, t := 360381, hrt := by decide, hc1 := Block41216.hc1498103, hpExp := Block41216.hpExp498103, ht := by decide },
  { original := ⟨41297, by norm_num⟩, p := 498143, hp := Block41216.hp498143, r := 381833, t := 195930, hrt := by decide, hc1 := Block41216.hc1498143, hpExp := Block41216.hpExp498143, ht := by decide },
  { original := ⟨41298, by norm_num⟩, p := 498163, hp := Block41216.hp498163, r := 68629, t := 95716, hrt := by decide, hc1 := Block41216.hc1498163, hpExp := Block41216.hpExp498163, ht := by decide },
  { original := ⟨41299, by norm_num⟩, p := 498163, hp := Block41216.hp498163, r := 246090, t := 158385, hrt := by decide, hc1 := Block41216.hc1498163, hpExp := Block41216.hpExp498163, ht := by decide },
  { original := ⟨41300, by norm_num⟩, p := 498163, hp := Block41216.hp498163, r := 361732, t := 244062, hrt := by decide, hc1 := Block41216.hc1498163, hpExp := Block41216.hpExp498163, ht := by decide },
  { original := ⟨41301, by norm_num⟩, p := 498209, hp := Block41216.hp498209, r := 374095, t := 170693, hrt := by decide, hc1 := Block41216.hc1498209, hpExp := Block41216.hpExp498209, ht := by decide },
  { original := ⟨41302, by norm_num⟩, p := 498257, hp := Block41216.hp498257, r := 314798, t := 456612, hrt := by decide, hc1 := Block41216.hc1498257, hpExp := Block41216.hpExp498257, ht := by decide },
  { original := ⟨41303, by norm_num⟩, p := 498259, hp := Block41216.hp498259, r := 473342, t := 488387, hrt := by decide, hc1 := Block41216.hc1498259, hpExp := Block41216.hpExp498259, ht := by decide },
  { original := ⟨41304, by norm_num⟩, p := 498271, hp := Block41216.hp498271, r := 129158, t := 176227, hrt := by decide, hc1 := Block41216.hc1498271, hpExp := Block41216.hpExp498271, ht := by decide },
  { original := ⟨41305, by norm_num⟩, p := 498271, hp := Block41216.hp498271, r := 280683, t := 69040, hrt := by decide, hc1 := Block41216.hc1498271, hpExp := Block41216.hpExp498271, ht := by decide },
  { original := ⟨41306, by norm_num⟩, p := 498271, hp := Block41216.hp498271, r := 386482, t := 253004, hrt := by decide, hc1 := Block41216.hc1498271, hpExp := Block41216.hpExp498271, ht := by decide },
  { original := ⟨41307, by norm_num⟩, p := 498301, hp := Block41216.hp498301, r := 380873, t := 272646, hrt := by decide, hc1 := Block41216.hc1498301, hpExp := Block41216.hpExp498301, ht := by decide },
  { original := ⟨41308, by norm_num⟩, p := 498343, hp := Block41216.hp498343, r := 139130, t := 422555, hrt := by decide, hc1 := Block41216.hc1498343, hpExp := Block41216.hpExp498343, ht := by decide },
  { original := ⟨41309, by norm_num⟩, p := 498343, hp := Block41216.hp498343, r := 236144, t := 8943, hrt := by decide, hc1 := Block41216.hc1498343, hpExp := Block41216.hpExp498343, ht := by decide },
  { original := ⟨41310, by norm_num⟩, p := 498343, hp := Block41216.hp498343, r := 322325, t := 66845, hrt := by decide, hc1 := Block41216.hc1498343, hpExp := Block41216.hpExp498343, ht := by decide },
  { original := ⟨41311, by norm_num⟩, p := 498367, hp := Block41216.hp498367, r := 351317, t := 71906, hrt := by decide, hc1 := Block41216.hc1498367, hpExp := Block41216.hpExp498367, ht := by decide },
  { original := ⟨41312, by norm_num⟩, p := 498391, hp := Block41216.hp498391, r := 55913, t := 444619, hrt := by decide, hc1 := Block41216.hc1498391, hpExp := Block41216.hpExp498391, ht := by decide },
  { original := ⟨41313, by norm_num⟩, p := 498391, hp := Block41216.hp498391, r := 147000, t := 209514, hrt := by decide, hc1 := Block41216.hc1498391, hpExp := Block41216.hpExp498391, ht := by decide },
  { original := ⟨41314, by norm_num⟩, p := 498391, hp := Block41216.hp498391, r := 195636, t := 342649, hrt := by decide, hc1 := Block41216.hc1498391, hpExp := Block41216.hpExp498391, ht := by decide },
  { original := ⟨41315, by norm_num⟩, p := 498401, hp := Block41216.hp498401, r := 300649, t := 93378, hrt := by decide, hc1 := Block41216.hc1498401, hpExp := Block41216.hpExp498401, ht := by decide },
  { original := ⟨41316, by norm_num⟩, p := 498403, hp := Block41216.hp498403, r := 119246, t := 60848, hrt := by decide, hc1 := Block41216.hc1498403, hpExp := Block41216.hpExp498403, ht := by decide },
  { original := ⟨41317, by norm_num⟩, p := 498467, hp := Block41216.hp498467, r := 266134, t := 155406, hrt := by decide, hc1 := Block41216.hc1498467, hpExp := Block41216.hpExp498467, ht := by decide },
  { original := ⟨41318, by norm_num⟩, p := 498467, hp := Block41216.hp498467, r := 353586, t := 328590, hrt := by decide, hc1 := Block41216.hc1498467, hpExp := Block41216.hpExp498467, ht := by decide },
  { original := ⟨41319, by norm_num⟩, p := 498467, hp := Block41216.hp498467, r := 412643, t := 14471, hrt := by decide, hc1 := Block41216.hc1498467, hpExp := Block41216.hpExp498467, ht := by decide },
  { original := ⟨41320, by norm_num⟩, p := 498469, hp := Block41216.hp498469, r := 38156, t := 326097, hrt := by decide, hc1 := Block41216.hc1498469, hpExp := Block41216.hpExp498469, ht := by decide },
  { original := ⟨41321, by norm_num⟩, p := 498469, hp := Block41216.hp498469, r := 192775, t := 180644, hrt := by decide, hc1 := Block41216.hc1498469, hpExp := Block41216.hpExp498469, ht := by decide },
  { original := ⟨41322, by norm_num⟩, p := 498469, hp := Block41216.hp498469, r := 261632, t := 490197, hrt := by decide, hc1 := Block41216.hc1498469, hpExp := Block41216.hpExp498469, ht := by decide },
  { original := ⟨41323, by norm_num⟩, p := 498521, hp := Block41216.hp498521, r := 307362, t := 405757, hrt := by decide, hc1 := Block41216.hc1498521, hpExp := Block41216.hpExp498521, ht := by decide },
  { original := ⟨41324, by norm_num⟩, p := 498527, hp := Block41216.hp498527, r := 185597, t := 188928, hrt := by decide, hc1 := Block41216.hc1498527, hpExp := Block41216.hpExp498527, ht := by decide },
  { original := ⟨41325, by norm_num⟩, p := 498577, hp := Block41216.hp498577, r := 495593, t := 301521, hrt := by decide, hc1 := Block41216.hc1498577, hpExp := Block41216.hpExp498577, ht := by decide },
  { original := ⟨41326, by norm_num⟩, p := 498599, hp := Block41216.hp498599, r := 363314, t := 130151, hrt := by decide, hc1 := Block41216.hc1498599, hpExp := Block41216.hpExp498599, ht := by decide },
  { original := ⟨41327, by norm_num⟩, p := 498611, hp := Block41216.hp498611, r := 76245, t := 182291, hrt := by decide, hc1 := Block41216.hc1498611, hpExp := Block41216.hpExp498611, ht := by decide },
  { original := ⟨41328, by norm_num⟩, p := 498643, hp := Block41216.hp498643, r := 50807, t := 238940, hrt := by decide, hc1 := Block41216.hc1498643, hpExp := Block41216.hpExp498643, ht := by decide },
  { original := ⟨41329, by norm_num⟩, p := 498653, hp := Block41216.hp498653, r := 253177, t := 225652, hrt := by decide, hc1 := Block41216.hc1498653, hpExp := Block41216.hpExp498653, ht := by decide },
  { original := ⟨41330, by norm_num⟩, p := 498653, hp := Block41216.hp498653, r := 335823, t := 97167, hrt := by decide, hc1 := Block41216.hc1498653, hpExp := Block41216.hpExp498653, ht := by decide },
  { original := ⟨41331, by norm_num⟩, p := 498653, hp := Block41216.hp498653, r := 397030, t := 175834, hrt := by decide, hc1 := Block41216.hc1498653, hpExp := Block41216.hpExp498653, ht := by decide },
  { original := ⟨41332, by norm_num⟩, p := 498679, hp := Block41216.hp498679, r := 304364, t := 61465, hrt := by decide, hc1 := Block41216.hc1498679, hpExp := Block41216.hpExp498679, ht := by decide },
  { original := ⟨41333, by norm_num⟩, p := 498679, hp := Block41216.hp498679, r := 317269, t := 26942, hrt := by decide, hc1 := Block41216.hc1498679, hpExp := Block41216.hpExp498679, ht := by decide },
  { original := ⟨41334, by norm_num⟩, p := 498679, hp := Block41216.hp498679, r := 380148, t := 410272, hrt := by decide, hc1 := Block41216.hc1498679, hpExp := Block41216.hpExp498679, ht := by decide },
  { original := ⟨41335, by norm_num⟩, p := 498749, hp := Block41216.hp498749, r := 107177, t := 383276, hrt := by decide, hc1 := Block41216.hc1498749, hpExp := Block41216.hpExp498749, ht := by decide },
  { original := ⟨41336, by norm_num⟩, p := 498749, hp := Block41216.hp498749, r := 315390, t := 135608, hrt := by decide, hc1 := Block41216.hc1498749, hpExp := Block41216.hpExp498749, ht := by decide },
  { original := ⟨41337, by norm_num⟩, p := 498749, hp := Block41216.hp498749, r := 450384, t := 478614, hrt := by decide, hc1 := Block41216.hc1498749, hpExp := Block41216.hpExp498749, ht := by decide },
  { original := ⟨41338, by norm_num⟩, p := 498761, hp := Block41216.hp498761, r := 474378, t := 397967, hrt := by decide, hc1 := Block41216.hc1498761, hpExp := Block41216.hpExp498761, ht := by decide },
  { original := ⟨41339, by norm_num⟩, p := 498779, hp := Block41216.hp498779, r := 498400, t := 156484, hrt := by decide, hc1 := Block41216.hc1498779, hpExp := Block41216.hpExp498779, ht := by decide },
  { original := ⟨41340, by norm_num⟩, p := 498781, hp := Block41216.hp498781, r := 122394, t := 482112, hrt := by decide, hc1 := Block41216.hc1498781, hpExp := Block41216.hpExp498781, ht := by decide },
  { original := ⟨41341, by norm_num⟩, p := 498787, hp := Block41216.hp498787, r := 395045, t := 367157, hrt := by decide, hc1 := Block41216.hc1498787, hpExp := Block41216.hpExp498787, ht := by decide },
  { original := ⟨41342, by norm_num⟩, p := 498833, hp := Block41216.hp498833, r := 84019, t := 343206, hrt := by decide, hc1 := Block41216.hc1498833, hpExp := Block41216.hpExp498833, ht := by decide },
  { original := ⟨41343, by norm_num⟩, p := 498833, hp := Block41216.hp498833, r := 192566, t := 439991, hrt := by decide, hc1 := Block41216.hc1498833, hpExp := Block41216.hpExp498833, ht := by decide },
  { original := ⟨41344, by norm_num⟩, p := 498833, hp := Block41216.hp498833, r := 475646, t := 214469, hrt := by decide, hc1 := Block41216.hc1498833, hpExp := Block41216.hpExp498833, ht := by decide },
  { original := ⟨41345, by norm_num⟩, p := 498857, hp := Block41216.hp498857, r := 67542, t := 412560, hrt := by decide, hc1 := Block41216.hc1498857, hpExp := Block41216.hpExp498857, ht := by decide },
  { original := ⟨41346, by norm_num⟩, p := 498859, hp := Block41216.hp498859, r := 212785, t := 451077, hrt := by decide, hc1 := Block41216.hc1498859, hpExp := Block41216.hpExp498859, ht := by decide },
  { original := ⟨41347, by norm_num⟩, p := 498881, hp := Block41216.hp498881, r := 65012, t := 482564, hrt := by decide, hc1 := Block41216.hc1498881, hpExp := Block41216.hpExp498881, ht := by decide },
  { original := ⟨41348, by norm_num⟩, p := 498907, hp := Block41216.hp498907, r := 217959, t := 365161, hrt := by decide, hc1 := Block41216.hc1498907, hpExp := Block41216.hpExp498907, ht := by decide },
  { original := ⟨41349, by norm_num⟩, p := 498923, hp := Block41216.hp498923, r := 338370, t := 98524, hrt := by decide, hc1 := Block41216.hc1498923, hpExp := Block41216.hpExp498923, ht := by decide },
  { original := ⟨41350, by norm_num⟩, p := 498961, hp := Block41216.hp498961, r := 463367, t := 28867, hrt := by decide, hc1 := Block41216.hc1498961, hpExp := Block41216.hpExp498961, ht := by decide },
  { original := ⟨41351, by norm_num⟩, p := 498973, hp := Block41216.hp498973, r := 382323, t := 58407, hrt := by decide, hc1 := Block41216.hc1498973, hpExp := Block41216.hpExp498973, ht := by decide },
  { original := ⟨41352, by norm_num⟩, p := 498977, hp := Block41216.hp498977, r := 179827, t := 393381, hrt := by decide, hc1 := Block41216.hc1498977, hpExp := Block41216.hpExp498977, ht := by decide },
  { original := ⟨41353, by norm_num⟩, p := 498989, hp := Block41216.hp498989, r := 118738, t := 82689, hrt := by decide, hc1 := Block41216.hc1498989, hpExp := Block41216.hpExp498989, ht := by decide },
  { original := ⟨41354, by norm_num⟩, p := 499039, hp := Block41216.hp499039, r := 209454, t := 307570, hrt := by decide, hc1 := Block41216.hc1499039, hpExp := Block41216.hpExp499039, ht := by decide },
  { original := ⟨41355, by norm_num⟩, p := 499067, hp := Block41216.hp499067, r := 472378, t := 43859, hrt := by decide, hc1 := Block41216.hc1499067, hpExp := Block41216.hpExp499067, ht := by decide },
  { original := ⟨41356, by norm_num⟩, p := 499117, hp := Block41216.hp499117, r := 160883, t := 250647, hrt := by decide, hc1 := Block41216.hc1499117, hpExp := Block41216.hpExp499117, ht := by decide },
  { original := ⟨41357, by norm_num⟩, p := 499127, hp := Block41216.hp499127, r := 134738, t := 12897, hrt := by decide, hc1 := Block41216.hc1499127, hpExp := Block41216.hpExp499127, ht := by decide },
  { original := ⟨41358, by norm_num⟩, p := 499129, hp := Block41216.hp499129, r := 194464, t := 286955, hrt := by decide, hc1 := Block41216.hc1499129, hpExp := Block41216.hpExp499129, ht := by decide },
  { original := ⟨41359, by norm_num⟩, p := 499129, hp := Block41216.hp499129, r := 210718, t := 429397, hrt := by decide, hc1 := Block41216.hc1499129, hpExp := Block41216.hpExp499129, ht := by decide },
  { original := ⟨41360, by norm_num⟩, p := 499129, hp := Block41216.hp499129, r := 366387, t := 281906, hrt := by decide, hc1 := Block41216.hc1499129, hpExp := Block41216.hpExp499129, ht := by decide },
  { original := ⟨41361, by norm_num⟩, p := 499133, hp := Block41216.hp499133, r := 9110, t := 165548, hrt := by decide, hc1 := Block41216.hc1499133, hpExp := Block41216.hpExp499133, ht := by decide },
  { original := ⟨41362, by norm_num⟩, p := 499133, hp := Block41216.hp499133, r := 252588, t := 472872, hrt := by decide, hc1 := Block41216.hc1499133, hpExp := Block41216.hpExp499133, ht := by decide },
  { original := ⟨41363, by norm_num⟩, p := 499133, hp := Block41216.hp499133, r := 458517, t := 359846, hrt := by decide, hc1 := Block41216.hc1499133, hpExp := Block41216.hpExp499133, ht := by decide },
  { original := ⟨41364, by norm_num⟩, p := 499139, hp := Block41216.hp499139, r := 133503, t := 239542, hrt := by decide, hc1 := Block41216.hc1499139, hpExp := Block41216.hpExp499139, ht := by decide },
  { original := ⟨41365, by norm_num⟩, p := 499139, hp := Block41216.hp499139, r := 236627, t := 56054, hrt := by decide, hc1 := Block41216.hc1499139, hpExp := Block41216.hpExp499139, ht := by decide },
  { original := ⟨41366, by norm_num⟩, p := 499139, hp := Block41216.hp499139, r := 323731, t := 203543, hrt := by decide, hc1 := Block41216.hc1499139, hpExp := Block41216.hpExp499139, ht := by decide },
  { original := ⟨41367, by norm_num⟩, p := 499141, hp := Block41216.hp499141, r := 100039, t := 59456, hrt := by decide, hc1 := Block41216.hc1499141, hpExp := Block41216.hpExp499141, ht := by decide },
  { original := ⟨41368, by norm_num⟩, p := 499141, hp := Block41216.hp499141, r := 165880, t := 288526, hrt := by decide, hc1 := Block41216.hc1499141, hpExp := Block41216.hpExp499141, ht := by decide },
  { original := ⟨41369, by norm_num⟩, p := 499141, hp := Block41216.hp499141, r := 396694, t := 151159, hrt := by decide, hc1 := Block41216.hc1499141, hpExp := Block41216.hpExp499141, ht := by decide },
  { original := ⟨41370, by norm_num⟩, p := 499151, hp := Block41216.hp499151, r := 65347, t := 89955, hrt := by decide, hc1 := Block41216.hc1499151, hpExp := Block41216.hpExp499151, ht := by decide },
  { original := ⟨41371, by norm_num⟩, p := 499151, hp := Block41216.hp499151, r := 127181, t := 108966, hrt := by decide, hc1 := Block41216.hc1499151, hpExp := Block41216.hpExp499151, ht := by decide },
  { original := ⟨41372, by norm_num⟩, p := 499151, hp := Block41216.hp499151, r := 442763, t := 300230, hrt := by decide, hc1 := Block41216.hc1499151, hpExp := Block41216.hpExp499151, ht := by decide },
  { original := ⟨41373, by norm_num⟩, p := 499189, hp := Block41216.hp499189, r := 436353, t := 439837, hrt := by decide, hc1 := Block41216.hc1499189, hpExp := Block41216.hpExp499189, ht := by decide },
  { original := ⟨41374, by norm_num⟩, p := 499211, hp := Block41216.hp499211, r := 373403, t := 179980, hrt := by decide, hc1 := Block41216.hc1499211, hpExp := Block41216.hpExp499211, ht := by decide },
  { original := ⟨41375, by norm_num⟩, p := 499229, hp := Block41216.hp499229, r := 106407, t := 839, hrt := by decide, hc1 := Block41216.hc1499229, hpExp := Block41216.hpExp499229, ht := by decide },
  { original := ⟨41376, by norm_num⟩, p := 499229, hp := Block41216.hp499229, r := 234364, t := 10169, hrt := by decide, hc1 := Block41216.hc1499229, hpExp := Block41216.hpExp499229, ht := by decide },
  { original := ⟨41377, by norm_num⟩, p := 499229, hp := Block41216.hp499229, r := 254865, t := 488221, hrt := by decide, hc1 := Block41216.hc1499229, hpExp := Block41216.hpExp499229, ht := by decide },
  { original := ⟨41378, by norm_num⟩, p := 499253, hp := Block41216.hp499253, r := 14074, t := 209623, hrt := by decide, hc1 := Block41216.hc1499253, hpExp := Block41216.hpExp499253, ht := by decide },
  { original := ⟨41379, by norm_num⟩, p := 499267, hp := Block41216.hp499267, r := 295917, t := 90869, hrt := by decide, hc1 := Block41216.hc1499267, hpExp := Block41216.hpExp499267, ht := by decide },
  { original := ⟨41380, by norm_num⟩, p := 499267, hp := Block41216.hp499267, r := 413464, t := 200879, hrt := by decide, hc1 := Block41216.hc1499267, hpExp := Block41216.hpExp499267, ht := by decide },
  { original := ⟨41381, by norm_num⟩, p := 499267, hp := Block41216.hp499267, r := 462312, t := 207519, hrt := by decide, hc1 := Block41216.hc1499267, hpExp := Block41216.hpExp499267, ht := by decide },
  { original := ⟨41382, by norm_num⟩, p := 499321, hp := Block41216.hp499321, r := 386200, t := 185171, hrt := by decide, hc1 := Block41216.hc1499321, hpExp := Block41216.hpExp499321, ht := by decide },
  { original := ⟨41383, by norm_num⟩, p := 499327, hp := Block41216.hp499327, r := 365719, t := 483041, hrt := by decide, hc1 := Block41216.hc1499327, hpExp := Block41216.hpExp499327, ht := by decide },
  { original := ⟨41384, by norm_num⟩, p := 499349, hp := Block41216.hp499349, r := 145095, t := 377844, hrt := by decide, hc1 := Block41216.hc1499349, hpExp := Block41216.hpExp499349, ht := by decide },
  { original := ⟨41385, by norm_num⟩, p := 499361, hp := Block41216.hp499361, r := 306296, t := 174486, hrt := by decide, hc1 := Block41216.hc1499361, hpExp := Block41216.hpExp499361, ht := by decide },
  { original := ⟨41386, by norm_num⟩, p := 499361, hp := Block41216.hp499361, r := 330192, t := 316475, hrt := by decide, hc1 := Block41216.hc1499361, hpExp := Block41216.hpExp499361, ht := by decide },
  { original := ⟨41387, by norm_num⟩, p := 499361, hp := Block41216.hp499361, r := 483000, t := 8400, hrt := by decide, hc1 := Block41216.hc1499361, hpExp := Block41216.hpExp499361, ht := by decide },
  { original := ⟨41388, by norm_num⟩, p := 499363, hp := Block41216.hp499363, r := 382252, t := 164283, hrt := by decide, hc1 := Block41216.hc1499363, hpExp := Block41216.hpExp499363, ht := by decide },
  { original := ⟨41389, by norm_num⟩, p := 499391, hp := Block41216.hp499391, r := 150967, t := 265677, hrt := by decide, hc1 := Block41216.hc1499391, hpExp := Block41216.hpExp499391, ht := by decide },
  { original := ⟨41390, by norm_num⟩, p := 499403, hp := Block41216.hp499403, r := 199092, t := 296163, hrt := by decide, hc1 := Block41216.hc1499403, hpExp := Block41216.hpExp499403, ht := by decide },
  { original := ⟨41391, by norm_num⟩, p := 499423, hp := Block41216.hp499423, r := 153192, t := 342218, hrt := by decide, hc1 := Block41216.hc1499423, hpExp := Block41216.hpExp499423, ht := by decide },
  { original := ⟨41392, by norm_num⟩, p := 499459, hp := Block41216.hp499459, r := 214499, t := 226266, hrt := by decide, hc1 := Block41216.hc1499459, hpExp := Block41216.hpExp499459, ht := by decide },
  { original := ⟨41393, by norm_num⟩, p := 499481, hp := Block41216.hp499481, r := 149777, t := 385534, hrt := by decide, hc1 := Block41216.hc1499481, hpExp := Block41216.hpExp499481, ht := by decide },
  { original := ⟨41394, by norm_num⟩, p := 499483, hp := Block41216.hp499483, r := 247100, t := 395956, hrt := by decide, hc1 := Block41216.hc1499483, hpExp := Block41216.hpExp499483, ht := by decide },
  { original := ⟨41395, by norm_num⟩, p := 499493, hp := Block41216.hp499493, r := 478053, t := 275891, hrt := by decide, hc1 := Block41216.hc1499493, hpExp := Block41216.hpExp499493, ht := by decide },
  { original := ⟨41396, by norm_num⟩, p := 499507, hp := Block41216.hp499507, r := 449447, t := 428941, hrt := by decide, hc1 := Block41216.hc1499507, hpExp := Block41216.hpExp499507, ht := by decide },
  { original := ⟨41397, by norm_num⟩, p := 499519, hp := Block41216.hp499519, r := 385006, t := 352329, hrt := by decide, hc1 := Block41216.hc1499519, hpExp := Block41216.hpExp499519, ht := by decide },
  { original := ⟨41398, by norm_num⟩, p := 499549, hp := Block41216.hp499549, r := 126277, t := 310637, hrt := by decide, hc1 := Block41216.hc1499549, hpExp := Block41216.hpExp499549, ht := by decide },
  { original := ⟨41399, by norm_num⟩, p := 499559, hp := Block41216.hp499559, r := 365845, t := 366855, hrt := by decide, hc1 := Block41216.hc1499559, hpExp := Block41216.hpExp499559, ht := by decide },
  { original := ⟨41400, by norm_num⟩, p := 499571, hp := Block41216.hp499571, r := 3897, t := 316141, hrt := by decide, hc1 := Block41216.hc1499571, hpExp := Block41216.hpExp499571, ht := by decide },
  { original := ⟨41401, by norm_num⟩, p := 499571, hp := Block41216.hp499571, r := 123629, t := 275842, hrt := by decide, hc1 := Block41216.hc1499571, hpExp := Block41216.hpExp499571, ht := by decide },
  { original := ⟨41402, by norm_num⟩, p := 499571, hp := Block41216.hp499571, r := 461366, t := 407159, hrt := by decide, hc1 := Block41216.hc1499571, hpExp := Block41216.hpExp499571, ht := by decide },
  { original := ⟨41403, by norm_num⟩, p := 499601, hp := Block41216.hp499601, r := 185756, t := 297428, hrt := by decide, hc1 := Block41216.hc1499601, hpExp := Block41216.hpExp499601, ht := by decide },
  { original := ⟨41404, by norm_num⟩, p := 499607, hp := Block41216.hp499607, r := 254277, t := 126923, hrt := by decide, hc1 := Block41216.hc1499607, hpExp := Block41216.hpExp499607, ht := by decide },
  { original := ⟨41405, by norm_num⟩, p := 499621, hp := Block41216.hp499621, r := 53481, t := 336597, hrt := by decide, hc1 := Block41216.hc1499621, hpExp := Block41216.hpExp499621, ht := by decide },
  { original := ⟨41406, by norm_num⟩, p := 499633, hp := Block41216.hp499633, r := 210166, t := 376503, hrt := by decide, hc1 := Block41216.hc1499633, hpExp := Block41216.hpExp499633, ht := by decide },
  { original := ⟨41407, by norm_num⟩, p := 499637, hp := Block41216.hp499637, r := 83637, t := 435031, hrt := by decide, hc1 := Block41216.hc1499637, hpExp := Block41216.hpExp499637, ht := by decide },
  { original := ⟨41408, by norm_num⟩, p := 499637, hp := Block41216.hp499637, r := 202630, t := 90829, hrt := by decide, hc1 := Block41216.hc1499637, hpExp := Block41216.hpExp499637, ht := by decide },
  { original := ⟨41409, by norm_num⟩, p := 499637, hp := Block41216.hp499637, r := 275344, t := 473414, hrt := by decide, hc1 := Block41216.hc1499637, hpExp := Block41216.hpExp499637, ht := by decide },
  { original := ⟨41410, by norm_num⟩, p := 499649, hp := Block41216.hp499649, r := 72222, t := 105515, hrt := by decide, hc1 := Block41216.hc1499649, hpExp := Block41216.hpExp499649, ht := by decide },
  { original := ⟨41411, by norm_num⟩, p := 499661, hp := Block41216.hp499661, r := 81973, t := 352399, hrt := by decide, hc1 := Block41216.hc1499661, hpExp := Block41216.hpExp499661, ht := by decide },
  { original := ⟨41412, by norm_num⟩, p := 499669, hp := Block41216.hp499669, r := 392508, t := 263928, hrt := by decide, hc1 := Block41216.hc1499669, hpExp := Block41216.hpExp499669, ht := by decide },
  { original := ⟨41413, by norm_num⟩, p := 499673, hp := Block41216.hp499673, r := 456224, t := 80744, hrt := by decide, hc1 := Block41216.hc1499673, hpExp := Block41216.hpExp499673, ht := by decide },
  { original := ⟨41414, by norm_num⟩, p := 499679, hp := Block41216.hp499679, r := 474058, t := 368968, hrt := by decide, hc1 := Block41216.hc1499679, hpExp := Block41216.hpExp499679, ht := by decide },
  { original := ⟨41415, by norm_num⟩, p := 499687, hp := Block41216.hp499687, r := 318529, t := 444870, hrt := by decide, hc1 := Block41216.hc1499687, hpExp := Block41216.hpExp499687, ht := by decide },
  { original := ⟨41416, by norm_num⟩, p := 499691, hp := Block41216.hp499691, r := 221269, t := 351047, hrt := by decide, hc1 := Block41216.hc1499691, hpExp := Block41216.hpExp499691, ht := by decide },
  { original := ⟨41417, by norm_num⟩, p := 499693, hp := Block41216.hp499693, r := 22772, t := 422222, hrt := by decide, hc1 := Block41216.hc1499693, hpExp := Block41216.hpExp499693, ht := by decide },
  { original := ⟨41418, by norm_num⟩, p := 499717, hp := Block41216.hp499717, r := 232690, t := 39788, hrt := by decide, hc1 := Block41216.hc1499717, hpExp := Block41216.hpExp499717, ht := by decide },
  { original := ⟨41419, by norm_num⟩, p := 499729, hp := Block41216.hp499729, r := 394598, t := 136802, hrt := by decide, hc1 := Block41216.hc1499729, hpExp := Block41216.hpExp499729, ht := by decide },
  { original := ⟨41420, by norm_num⟩, p := 499747, hp := Block41216.hp499747, r := 389467, t := 400363, hrt := by decide, hc1 := Block41216.hc1499747, hpExp := Block41216.hpExp499747, ht := by decide },
  { original := ⟨41421, by norm_num⟩, p := 499787, hp := Block41216.hp499787, r := 116754, t := 125226, hrt := by decide, hc1 := Block41216.hc1499787, hpExp := Block41216.hpExp499787, ht := by decide },
  { original := ⟨41422, by norm_num⟩, p := 499819, hp := Block41216.hp499819, r := 321044, t := 227837, hrt := by decide, hc1 := Block41216.hc1499819, hpExp := Block41216.hpExp499819, ht := by decide },
  { original := ⟨41423, by norm_num⟩, p := 499853, hp := Block41216.hp499853, r := 267248, t := 110515, hrt := by decide, hc1 := Block41216.hc1499853, hpExp := Block41216.hpExp499853, ht := by decide },
  { original := ⟨41424, by norm_num⟩, p := 499879, hp := Block41216.hp499879, r := 129893, t := 267217, hrt := by decide, hc1 := Block41216.hc1499879, hpExp := Block41216.hpExp499879, ht := by decide },
  { original := ⟨41425, by norm_num⟩, p := 499879, hp := Block41216.hp499879, r := 191082, t := 314744, hrt := by decide, hc1 := Block41216.hc1499879, hpExp := Block41216.hpExp499879, ht := by decide },
  { original := ⟨41426, by norm_num⟩, p := 499879, hp := Block41216.hp499879, r := 329154, t := 417797, hrt := by decide, hc1 := Block41216.hc1499879, hpExp := Block41216.hpExp499879, ht := by decide },
  { original := ⟨41427, by norm_num⟩, p := 499897, hp := Block41216.hp499897, r := 151529, t := 153606, hrt := by decide, hc1 := Block41216.hc1499897, hpExp := Block41216.hpExp499897, ht := by decide },
  { original := ⟨41428, by norm_num⟩, p := 499903, hp := Block41216.hp499903, r := 174429, t := 351343, hrt := by decide, hc1 := Block41216.hc1499903, hpExp := Block41216.hpExp499903, ht := by decide },
  { original := ⟨41429, by norm_num⟩, p := 499957, hp := Block41216.hp499957, r := 250287, t := 9925, hrt := by decide, hc1 := Block41216.hc1499957, hpExp := Block41216.hpExp499957, ht := by decide },
  { original := ⟨41430, by norm_num⟩, p := 499973, hp := Block41216.hp499973, r := 321587, t := 398176, hrt := by decide, hc1 := Block41216.hc1499973, hpExp := Block41216.hpExp499973, ht := by decide },
  { original := ⟨41431, by norm_num⟩, p := 500029, hp := Block41216.hp500029, r := 358285, t := 84870, hrt := by decide, hc1 := Block41216.hc1500029, hpExp := Block41216.hpExp500029, ht := by decide },
  { original := ⟨41432, by norm_num⟩, p := 500057, hp := Block41216.hp500057, r := 438770, t := 327066, hrt := by decide, hc1 := Block41216.hc1500057, hpExp := Block41216.hpExp500057, ht := by decide },
  { original := ⟨41433, by norm_num⟩, p := 500069, hp := Block41216.hp500069, r := 264488, t := 179258, hrt := by decide, hc1 := Block41216.hc1500069, hpExp := Block41216.hpExp500069, ht := by decide },
  { original := ⟨41434, by norm_num⟩, p := 500083, hp := Block41216.hp500083, r := 82476, t := 277615, hrt := by decide, hc1 := Block41216.hc1500083, hpExp := Block41216.hpExp500083, ht := by decide },
  { original := ⟨41435, by norm_num⟩, p := 500113, hp := Block41216.hp500113, r := 19050, t := 372899, hrt := by decide, hc1 := Block41216.hc1500113, hpExp := Block41216.hpExp500113, ht := by decide },
  { original := ⟨41436, by norm_num⟩, p := 500119, hp := Block41216.hp500119, r := 248575, t := 148331, hrt := by decide, hc1 := Block41216.hc1500119, hpExp := Block41216.hpExp500119, ht := by decide },
  { original := ⟨41437, by norm_num⟩, p := 500153, hp := Block41216.hp500153, r := 158378, t := 492061, hrt := by decide, hc1 := Block41216.hc1500153, hpExp := Block41216.hpExp500153, ht := by decide },
  { original := ⟨41438, by norm_num⟩, p := 500173, hp := Block41216.hp500173, r := 143034, t := 449094, hrt := by decide, hc1 := Block41216.hc1500173, hpExp := Block41216.hpExp500173, ht := by decide },
  { original := ⟨41439, by norm_num⟩, p := 500177, hp := Block41216.hp500177, r := 66753, t := 47314, hrt := by decide, hc1 := Block41216.hc1500177, hpExp := Block41216.hpExp500177, ht := by decide },
  { original := ⟨41440, by norm_num⟩, p := 500209, hp := Block41216.hp500209, r := 262562, t := 292304, hrt := by decide, hc1 := Block41216.hc1500209, hpExp := Block41216.hpExp500209, ht := by decide },
  { original := ⟨41441, by norm_num⟩, p := 500209, hp := Block41216.hp500209, r := 272433, t := 373907, hrt := by decide, hc1 := Block41216.hc1500209, hpExp := Block41216.hpExp500209, ht := by decide },
  { original := ⟨41442, by norm_num⟩, p := 500209, hp := Block41216.hp500209, r := 402578, t := 334207, hrt := by decide, hc1 := Block41216.hc1500209, hpExp := Block41216.hpExp500209, ht := by decide },
  { original := ⟨41443, by norm_num⟩, p := 500257, hp := Block41216.hp500257, r := 427224, t := 364432, hrt := by decide, hc1 := Block41216.hc1500257, hpExp := Block41216.hpExp500257, ht := by decide },
  { original := ⟨41444, by norm_num⟩, p := 500287, hp := Block41216.hp500287, r := 478278, t := 342519, hrt := by decide, hc1 := Block41216.hc1500287, hpExp := Block41216.hpExp500287, ht := by decide },
  { original := ⟨41445, by norm_num⟩, p := 500299, hp := Block41216.hp500299, r := 173865, t := 234648, hrt := by decide, hc1 := Block41216.hc1500299, hpExp := Block41216.hpExp500299, ht := by decide },
  { original := ⟨41446, by norm_num⟩, p := 500321, hp := Block41216.hp500321, r := 176435, t := 322915, hrt := by decide, hc1 := Block41216.hc1500321, hpExp := Block41216.hpExp500321, ht := by decide },
  { original := ⟨41447, by norm_num⟩, p := 500389, hp := Block41216.hp500389, r := 372264, t := 370541, hrt := by decide, hc1 := Block41216.hc1500389, hpExp := Block41216.hpExp500389, ht := by decide },
  { original := ⟨41448, by norm_num⟩, p := 500389, hp := Block41216.hp500389, r := 375090, t := 131711, hrt := by decide, hc1 := Block41216.hc1500389, hpExp := Block41216.hpExp500389, ht := by decide },
  { original := ⟨41449, by norm_num⟩, p := 500389, hp := Block41216.hp500389, r := 401360, t := 498526, hrt := by decide, hc1 := Block41216.hc1500389, hpExp := Block41216.hpExp500389, ht := by decide },
  { original := ⟨41450, by norm_num⟩, p := 500393, hp := Block41216.hp500393, r := 129442, t := 426808, hrt := by decide, hc1 := Block41216.hc1500393, hpExp := Block41216.hpExp500393, ht := by decide },
  { original := ⟨41451, by norm_num⟩, p := 500393, hp := Block41216.hp500393, r := 181495, t := 182492, hrt := by decide, hc1 := Block41216.hc1500393, hpExp := Block41216.hpExp500393, ht := by decide },
  { original := ⟨41452, by norm_num⟩, p := 500393, hp := Block41216.hp500393, r := 355549, t := 391486, hrt := by decide, hc1 := Block41216.hc1500393, hpExp := Block41216.hpExp500393, ht := by decide },
  { original := ⟨41453, by norm_num⟩, p := 500413, hp := Block41216.hp500413, r := 88880, t := 150136, hrt := by decide, hc1 := Block41216.hc1500413, hpExp := Block41216.hpExp500413, ht := by decide },
  { original := ⟨41454, by norm_num⟩, p := 500417, hp := Block41216.hp500417, r := 228453, t := 420225, hrt := by decide, hc1 := Block41216.hc1500417, hpExp := Block41216.hpExp500417, ht := by decide },
  { original := ⟨41455, by norm_num⟩, p := 500431, hp := Block41216.hp500431, r := 117004, t := 458112, hrt := by decide, hc1 := Block41216.hc1500431, hpExp := Block41216.hpExp500431, ht := by decide },
  { original := ⟨41456, by norm_num⟩, p := 500431, hp := Block41216.hp500431, r := 335218, t := 221123, hrt := by decide, hc1 := Block41216.hc1500431, hpExp := Block41216.hpExp500431, ht := by decide },
  { original := ⟨41457, by norm_num⟩, p := 500431, hp := Block41216.hp500431, r := 373242, t := 321627, hrt := by decide, hc1 := Block41216.hc1500431, hpExp := Block41216.hpExp500431, ht := by decide },
  { original := ⟨41458, by norm_num⟩, p := 500443, hp := Block41216.hp500443, r := 90966, t := 363549, hrt := by decide, hc1 := Block41216.hc1500443, hpExp := Block41216.hpExp500443, ht := by decide },
  { original := ⟨41459, by norm_num⟩, p := 500443, hp := Block41216.hp500443, r := 267783, t := 99958, hrt := by decide, hc1 := Block41216.hc1500443, hpExp := Block41216.hpExp500443, ht := by decide },
  { original := ⟨41460, by norm_num⟩, p := 500443, hp := Block41216.hp500443, r := 329021, t := 36936, hrt := by decide, hc1 := Block41216.hc1500443, hpExp := Block41216.hpExp500443, ht := by decide },
  { original := ⟨41461, by norm_num⟩, p := 500459, hp := Block41216.hp500459, r := 156554, t := 410894, hrt := by decide, hc1 := Block41216.hc1500459, hpExp := Block41216.hpExp500459, ht := by decide },
  { original := ⟨41462, by norm_num⟩, p := 500471, hp := Block41216.hp500471, r := 313961, t := 485832, hrt := by decide, hc1 := Block41216.hc1500471, hpExp := Block41216.hpExp500471, ht := by decide },
  { original := ⟨41463, by norm_num⟩, p := 500501, hp := Block41216.hp500501, r := 334829, t := 448676, hrt := by decide, hc1 := Block41216.hc1500501, hpExp := Block41216.hpExp500501, ht := by decide },
  { original := ⟨41464, by norm_num⟩, p := 500509, hp := Block41216.hp500509, r := 178510, t := 358000, hrt := by decide, hc1 := Block41216.hc1500509, hpExp := Block41216.hpExp500509, ht := by decide },
  { original := ⟨41465, by norm_num⟩, p := 500519, hp := Block41216.hp500519, r := 365722, t := 483437, hrt := by decide, hc1 := Block41216.hc1500519, hpExp := Block41216.hpExp500519, ht := by decide },
  { original := ⟨41466, by norm_num⟩, p := 500527, hp := Block41216.hp500527, r := 269722, t := 362608, hrt := by decide, hc1 := Block41216.hc1500527, hpExp := Block41216.hpExp500527, ht := by decide },
  { original := ⟨41467, by norm_num⟩, p := 500567, hp := Block41216.hp500567, r := 10228, t := 193405, hrt := by decide, hc1 := Block41216.hc1500567, hpExp := Block41216.hpExp500567, ht := by decide },
  { original := ⟨41468, by norm_num⟩, p := 500579, hp := Block41216.hp500579, r := 228856, t := 265352, hrt := by decide, hc1 := Block41216.hc1500579, hpExp := Block41216.hpExp500579, ht := by decide },
  { original := ⟨41469, by norm_num⟩, p := 500579, hp := Block41216.hp500579, r := 364626, t := 182037, hrt := by decide, hc1 := Block41216.hc1500579, hpExp := Block41216.hpExp500579, ht := by decide },
  { original := ⟨41470, by norm_num⟩, p := 500579, hp := Block41216.hp500579, r := 441001, t := 53190, hrt := by decide, hc1 := Block41216.hc1500579, hpExp := Block41216.hpExp500579, ht := by decide },
  { original := ⟨41471, by norm_num⟩, p := 500587, hp := Block41216.hp500587, r := 57027, t := 28955, hrt := by decide, hc1 := Block41216.hc1500587, hpExp := Block41216.hpExp500587, ht := by decide },
  { original := ⟨41472, by norm_num⟩, p := 500587, hp := Block41216.hp500587, r := 310589, t := 162387, hrt := by decide, hc1 := Block41216.hc1500587, hpExp := Block41216.hpExp500587, ht := by decide },
  { original := ⟨41473, by norm_num⟩, p := 500587, hp := Block41216.hp500587, r := 447688, t := 309245, hrt := by decide, hc1 := Block41216.hc1500587, hpExp := Block41216.hpExp500587, ht := by decide },
  { original := ⟨41474, by norm_num⟩, p := 500603, hp := Block41216.hp500603, r := 478967, t := 39802, hrt := by decide, hc1 := Block41216.hc1500603, hpExp := Block41216.hpExp500603, ht := by decide },
  { original := ⟨41475, by norm_num⟩, p := 500629, hp := Block41216.hp500629, r := 12302, t := 242664, hrt := by decide, hc1 := Block41216.hc1500629, hpExp := Block41216.hpExp500629, ht := by decide },
  { original := ⟨41476, by norm_num⟩, p := 500677, hp := Block41216.hp500677, r := 454845, t := 399772, hrt := by decide, hc1 := Block41216.hc1500677, hpExp := Block41216.hpExp500677, ht := by decide },
  { original := ⟨41477, by norm_num⟩, p := 500699, hp := Block41216.hp500699, r := 319425, t := 150538, hrt := by decide, hc1 := Block41216.hc1500699, hpExp := Block41216.hpExp500699, ht := by decide },
  { original := ⟨41478, by norm_num⟩, p := 500713, hp := Block41216.hp500713, r := 37166, t := 400125, hrt := by decide, hc1 := Block41216.hc1500713, hpExp := Block41216.hpExp500713, ht := by decide },
  { original := ⟨41479, by norm_num⟩, p := 500719, hp := Block41216.hp500719, r := 252807, t := 463629, hrt := by decide, hc1 := Block41216.hc1500719, hpExp := Block41216.hpExp500719, ht := by decide },
  { original := ⟨41480, by norm_num⟩, p := 500723, hp := Block41216.hp500723, r := 216441, t := 102130, hrt := by decide, hc1 := Block41216.hc1500723, hpExp := Block41216.hpExp500723, ht := by decide },
  { original := ⟨41481, by norm_num⟩, p := 500729, hp := Block41216.hp500729, r := 134911, t := 452246, hrt := by decide, hc1 := Block41216.hc1500729, hpExp := Block41216.hpExp500729, ht := by decide },
  { original := ⟨41482, by norm_num⟩, p := 500729, hp := Block41216.hp500729, r := 209376, t := 462023, hrt := by decide, hc1 := Block41216.hc1500729, hpExp := Block41216.hpExp500729, ht := by decide },
  { original := ⟨41483, by norm_num⟩, p := 500729, hp := Block41216.hp500729, r := 426745, t := 87189, hrt := by decide, hc1 := Block41216.hc1500729, hpExp := Block41216.hpExp500729, ht := by decide },
  { original := ⟨41484, by norm_num⟩, p := 500741, hp := Block41216.hp500741, r := 419888, t := 441839, hrt := by decide, hc1 := Block41216.hc1500741, hpExp := Block41216.hpExp500741, ht := by decide },
  { original := ⟨41485, by norm_num⟩, p := 500777, hp := Block41216.hp500777, r := 276248, t := 20493, hrt := by decide, hc1 := Block41216.hc1500777, hpExp := Block41216.hpExp500777, ht := by decide },
  { original := ⟨41486, by norm_num⟩, p := 500791, hp := Block41216.hp500791, r := 473798, t := 209390, hrt := by decide, hc1 := Block41216.hc1500791, hpExp := Block41216.hpExp500791, ht := by decide },
  { original := ⟨41487, by norm_num⟩, p := 500809, hp := Block41216.hp500809, r := 217868, t := 409704, hrt := by decide, hc1 := Block41216.hc1500809, hpExp := Block41216.hpExp500809, ht := by decide },
  { original := ⟨41488, by norm_num⟩, p := 500831, hp := Block41216.hp500831, r := 205426, t := 290493, hrt := by decide, hc1 := Block41216.hc1500831, hpExp := Block41216.hpExp500831, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime41216 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert41216 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert41216_original : CertSeq 41216 cert41216 := by intro i; fin_cases i <;> rfl

theorem cert41216_rawRoot (i : Fin 256) : rawEval (cert41216 i).p (cert41216 i).r = 0 := by
  exact cert_rawRoot (cert41216 i)

@[simp] theorem prime41216_absNorm (i : Fin 256) :
    (prime41216 i).asIdeal.absNorm = (cert41216 i).p := by
  simp [prime41216]

@[simp] theorem prime41216_inertiaDeg (i : Fin 256) :
    (prime41216 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime41216]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert41216_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert41216_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime41216_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime41216_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
