import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block21760
theorem hp246689 : Nat.Prime 246689 := by norm_num
theorem hc1246689 : (K28Cubic.c1 : ZMod 246689) ≠ 0 := by decide
theorem hpExp246689 : ¬ 246689 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 246689 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp246707 : Nat.Prime 246707 := by norm_num
theorem hc1246707 : (K28Cubic.c1 : ZMod 246707) ≠ 0 := by decide
theorem hpExp246707 : ¬ 246707 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 246707 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp246709 : Nat.Prime 246709 := by norm_num
theorem hc1246709 : (K28Cubic.c1 : ZMod 246709) ≠ 0 := by decide
theorem hpExp246709 : ¬ 246709 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 246709 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp246731 : Nat.Prime 246731 := by norm_num
theorem hc1246731 : (K28Cubic.c1 : ZMod 246731) ≠ 0 := by decide
theorem hpExp246731 : ¬ 246731 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 246731 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp246773 : Nat.Prime 246773 := by norm_num
theorem hc1246773 : (K28Cubic.c1 : ZMod 246773) ≠ 0 := by decide
theorem hpExp246773 : ¬ 246773 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 246773 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp246793 : Nat.Prime 246793 := by norm_num
theorem hc1246793 : (K28Cubic.c1 : ZMod 246793) ≠ 0 := by decide
theorem hpExp246793 : ¬ 246793 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 246793 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp246803 : Nat.Prime 246803 := by norm_num
theorem hc1246803 : (K28Cubic.c1 : ZMod 246803) ≠ 0 := by decide
theorem hpExp246803 : ¬ 246803 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 246803 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp246809 : Nat.Prime 246809 := by norm_num
theorem hc1246809 : (K28Cubic.c1 : ZMod 246809) ≠ 0 := by decide
theorem hpExp246809 : ¬ 246809 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 246809 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp246817 : Nat.Prime 246817 := by norm_num
theorem hc1246817 : (K28Cubic.c1 : ZMod 246817) ≠ 0 := by decide
theorem hpExp246817 : ¬ 246817 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 246817 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp246833 : Nat.Prime 246833 := by norm_num
theorem hc1246833 : (K28Cubic.c1 : ZMod 246833) ≠ 0 := by decide
theorem hpExp246833 : ¬ 246833 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 246833 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp246839 : Nat.Prime 246839 := by norm_num
theorem hc1246839 : (K28Cubic.c1 : ZMod 246839) ≠ 0 := by decide
theorem hpExp246839 : ¬ 246839 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 246839 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp246889 : Nat.Prime 246889 := by norm_num
theorem hc1246889 : (K28Cubic.c1 : ZMod 246889) ≠ 0 := by decide
theorem hpExp246889 : ¬ 246889 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 246889 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp246913 : Nat.Prime 246913 := by norm_num
theorem hc1246913 : (K28Cubic.c1 : ZMod 246913) ≠ 0 := by decide
theorem hpExp246913 : ¬ 246913 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 246913 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp246919 : Nat.Prime 246919 := by norm_num
theorem hc1246919 : (K28Cubic.c1 : ZMod 246919) ≠ 0 := by decide
theorem hpExp246919 : ¬ 246919 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 246919 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp246923 : Nat.Prime 246923 := by norm_num
theorem hc1246923 : (K28Cubic.c1 : ZMod 246923) ≠ 0 := by decide
theorem hpExp246923 : ¬ 246923 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 246923 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp246931 : Nat.Prime 246931 := by norm_num
theorem hc1246931 : (K28Cubic.c1 : ZMod 246931) ≠ 0 := by decide
theorem hpExp246931 : ¬ 246931 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 246931 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp246937 : Nat.Prime 246937 := by norm_num
theorem hc1246937 : (K28Cubic.c1 : ZMod 246937) ≠ 0 := by decide
theorem hpExp246937 : ¬ 246937 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 246937 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp246941 : Nat.Prime 246941 := by norm_num
theorem hc1246941 : (K28Cubic.c1 : ZMod 246941) ≠ 0 := by decide
theorem hpExp246941 : ¬ 246941 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 246941 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp246947 : Nat.Prime 246947 := by norm_num
theorem hc1246947 : (K28Cubic.c1 : ZMod 246947) ≠ 0 := by decide
theorem hpExp246947 : ¬ 246947 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 246947 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp246971 : Nat.Prime 246971 := by norm_num
theorem hc1246971 : (K28Cubic.c1 : ZMod 246971) ≠ 0 := by decide
theorem hpExp246971 : ¬ 246971 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 246971 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp246979 : Nat.Prime 246979 := by norm_num
theorem hc1246979 : (K28Cubic.c1 : ZMod 246979) ≠ 0 := by decide
theorem hpExp246979 : ¬ 246979 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 246979 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp247001 : Nat.Prime 247001 := by norm_num
theorem hc1247001 : (K28Cubic.c1 : ZMod 247001) ≠ 0 := by decide
theorem hpExp247001 : ¬ 247001 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 247001 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp247007 : Nat.Prime 247007 := by norm_num
theorem hc1247007 : (K28Cubic.c1 : ZMod 247007) ≠ 0 := by decide
theorem hpExp247007 : ¬ 247007 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 247007 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp247031 : Nat.Prime 247031 := by norm_num
theorem hc1247031 : (K28Cubic.c1 : ZMod 247031) ≠ 0 := by decide
theorem hpExp247031 : ¬ 247031 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 247031 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp247067 : Nat.Prime 247067 := by norm_num
theorem hc1247067 : (K28Cubic.c1 : ZMod 247067) ≠ 0 := by decide
theorem hpExp247067 : ¬ 247067 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 247067 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp247069 : Nat.Prime 247069 := by norm_num
theorem hc1247069 : (K28Cubic.c1 : ZMod 247069) ≠ 0 := by decide
theorem hpExp247069 : ¬ 247069 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 247069 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp247087 : Nat.Prime 247087 := by norm_num
theorem hc1247087 : (K28Cubic.c1 : ZMod 247087) ≠ 0 := by decide
theorem hpExp247087 : ¬ 247087 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 247087 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp247099 : Nat.Prime 247099 := by norm_num
theorem hc1247099 : (K28Cubic.c1 : ZMod 247099) ≠ 0 := by decide
theorem hpExp247099 : ¬ 247099 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 247099 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp247141 : Nat.Prime 247141 := by norm_num
theorem hc1247141 : (K28Cubic.c1 : ZMod 247141) ≠ 0 := by decide
theorem hpExp247141 : ¬ 247141 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 247141 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp247183 : Nat.Prime 247183 := by norm_num
theorem hc1247183 : (K28Cubic.c1 : ZMod 247183) ≠ 0 := by decide
theorem hpExp247183 : ¬ 247183 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 247183 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp247193 : Nat.Prime 247193 := by norm_num
theorem hc1247193 : (K28Cubic.c1 : ZMod 247193) ≠ 0 := by decide
theorem hpExp247193 : ¬ 247193 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 247193 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp247201 : Nat.Prime 247201 := by norm_num
theorem hc1247201 : (K28Cubic.c1 : ZMod 247201) ≠ 0 := by decide
theorem hpExp247201 : ¬ 247201 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 247201 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp247249 : Nat.Prime 247249 := by norm_num
theorem hc1247249 : (K28Cubic.c1 : ZMod 247249) ≠ 0 := by decide
theorem hpExp247249 : ¬ 247249 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 247249 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp247259 : Nat.Prime 247259 := by norm_num
theorem hc1247259 : (K28Cubic.c1 : ZMod 247259) ≠ 0 := by decide
theorem hpExp247259 : ¬ 247259 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 247259 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp247279 : Nat.Prime 247279 := by norm_num
theorem hc1247279 : (K28Cubic.c1 : ZMod 247279) ≠ 0 := by decide
theorem hpExp247279 : ¬ 247279 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 247279 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp247343 : Nat.Prime 247343 := by norm_num
theorem hc1247343 : (K28Cubic.c1 : ZMod 247343) ≠ 0 := by decide
theorem hpExp247343 : ¬ 247343 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 247343 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp247391 : Nat.Prime 247391 := by norm_num
theorem hc1247391 : (K28Cubic.c1 : ZMod 247391) ≠ 0 := by decide
theorem hpExp247391 : ¬ 247391 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 247391 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp247393 : Nat.Prime 247393 := by norm_num
theorem hc1247393 : (K28Cubic.c1 : ZMod 247393) ≠ 0 := by decide
theorem hpExp247393 : ¬ 247393 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 247393 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp247409 : Nat.Prime 247409 := by norm_num
theorem hc1247409 : (K28Cubic.c1 : ZMod 247409) ≠ 0 := by decide
theorem hpExp247409 : ¬ 247409 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 247409 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp247439 : Nat.Prime 247439 := by norm_num
theorem hc1247439 : (K28Cubic.c1 : ZMod 247439) ≠ 0 := by decide
theorem hpExp247439 : ¬ 247439 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 247439 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp247463 : Nat.Prime 247463 := by norm_num
theorem hc1247463 : (K28Cubic.c1 : ZMod 247463) ≠ 0 := by decide
theorem hpExp247463 : ¬ 247463 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 247463 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp247501 : Nat.Prime 247501 := by norm_num
theorem hc1247501 : (K28Cubic.c1 : ZMod 247501) ≠ 0 := by decide
theorem hpExp247501 : ¬ 247501 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 247501 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp247519 : Nat.Prime 247519 := by norm_num
theorem hc1247519 : (K28Cubic.c1 : ZMod 247519) ≠ 0 := by decide
theorem hpExp247519 : ¬ 247519 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 247519 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp247529 : Nat.Prime 247529 := by norm_num
theorem hc1247529 : (K28Cubic.c1 : ZMod 247529) ≠ 0 := by decide
theorem hpExp247529 : ¬ 247529 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 247529 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp247531 : Nat.Prime 247531 := by norm_num
theorem hc1247531 : (K28Cubic.c1 : ZMod 247531) ≠ 0 := by decide
theorem hpExp247531 : ¬ 247531 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 247531 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp247547 : Nat.Prime 247547 := by norm_num
theorem hc1247547 : (K28Cubic.c1 : ZMod 247547) ≠ 0 := by decide
theorem hpExp247547 : ¬ 247547 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 247547 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp247553 : Nat.Prime 247553 := by norm_num
theorem hc1247553 : (K28Cubic.c1 : ZMod 247553) ≠ 0 := by decide
theorem hpExp247553 : ¬ 247553 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 247553 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp247579 : Nat.Prime 247579 := by norm_num
theorem hc1247579 : (K28Cubic.c1 : ZMod 247579) ≠ 0 := by decide
theorem hpExp247579 : ¬ 247579 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 247579 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp247591 : Nat.Prime 247591 := by norm_num
theorem hc1247591 : (K28Cubic.c1 : ZMod 247591) ≠ 0 := by decide
theorem hpExp247591 : ¬ 247591 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 247591 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp247601 : Nat.Prime 247601 := by norm_num
theorem hc1247601 : (K28Cubic.c1 : ZMod 247601) ≠ 0 := by decide
theorem hpExp247601 : ¬ 247601 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 247601 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp247603 : Nat.Prime 247603 := by norm_num
theorem hc1247603 : (K28Cubic.c1 : ZMod 247603) ≠ 0 := by decide
theorem hpExp247603 : ¬ 247603 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 247603 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp247607 : Nat.Prime 247607 := by norm_num
theorem hc1247607 : (K28Cubic.c1 : ZMod 247607) ≠ 0 := by decide
theorem hpExp247607 : ¬ 247607 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 247607 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp247609 : Nat.Prime 247609 := by norm_num
theorem hc1247609 : (K28Cubic.c1 : ZMod 247609) ≠ 0 := by decide
theorem hpExp247609 : ¬ 247609 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 247609 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp247613 : Nat.Prime 247613 := by norm_num
theorem hc1247613 : (K28Cubic.c1 : ZMod 247613) ≠ 0 := by decide
theorem hpExp247613 : ¬ 247613 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 247613 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp247633 : Nat.Prime 247633 := by norm_num
theorem hc1247633 : (K28Cubic.c1 : ZMod 247633) ≠ 0 := by decide
theorem hpExp247633 : ¬ 247633 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 247633 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp247649 : Nat.Prime 247649 := by norm_num
theorem hc1247649 : (K28Cubic.c1 : ZMod 247649) ≠ 0 := by decide
theorem hpExp247649 : ¬ 247649 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 247649 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp247651 : Nat.Prime 247651 := by norm_num
theorem hc1247651 : (K28Cubic.c1 : ZMod 247651) ≠ 0 := by decide
theorem hpExp247651 : ¬ 247651 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 247651 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp247691 : Nat.Prime 247691 := by norm_num
theorem hc1247691 : (K28Cubic.c1 : ZMod 247691) ≠ 0 := by decide
theorem hpExp247691 : ¬ 247691 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 247691 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp247693 : Nat.Prime 247693 := by norm_num
theorem hc1247693 : (K28Cubic.c1 : ZMod 247693) ≠ 0 := by decide
theorem hpExp247693 : ¬ 247693 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 247693 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp247711 : Nat.Prime 247711 := by norm_num
theorem hc1247711 : (K28Cubic.c1 : ZMod 247711) ≠ 0 := by decide
theorem hpExp247711 : ¬ 247711 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 247711 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp247717 : Nat.Prime 247717 := by norm_num
theorem hc1247717 : (K28Cubic.c1 : ZMod 247717) ≠ 0 := by decide
theorem hpExp247717 : ¬ 247717 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 247717 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp247729 : Nat.Prime 247729 := by norm_num
theorem hc1247729 : (K28Cubic.c1 : ZMod 247729) ≠ 0 := by decide
theorem hpExp247729 : ¬ 247729 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 247729 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp247759 : Nat.Prime 247759 := by norm_num
theorem hc1247759 : (K28Cubic.c1 : ZMod 247759) ≠ 0 := by decide
theorem hpExp247759 : ¬ 247759 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 247759 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp247769 : Nat.Prime 247769 := by norm_num
theorem hc1247769 : (K28Cubic.c1 : ZMod 247769) ≠ 0 := by decide
theorem hpExp247769 : ¬ 247769 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 247769 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp247771 : Nat.Prime 247771 := by norm_num
theorem hc1247771 : (K28Cubic.c1 : ZMod 247771) ≠ 0 := by decide
theorem hpExp247771 : ¬ 247771 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 247771 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp247781 : Nat.Prime 247781 := by norm_num
theorem hc1247781 : (K28Cubic.c1 : ZMod 247781) ≠ 0 := by decide
theorem hpExp247781 : ¬ 247781 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 247781 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp247799 : Nat.Prime 247799 := by norm_num
theorem hc1247799 : (K28Cubic.c1 : ZMod 247799) ≠ 0 := by decide
theorem hpExp247799 : ¬ 247799 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 247799 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp247811 : Nat.Prime 247811 := by norm_num
theorem hc1247811 : (K28Cubic.c1 : ZMod 247811) ≠ 0 := by decide
theorem hpExp247811 : ¬ 247811 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 247811 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp247813 : Nat.Prime 247813 := by norm_num
theorem hc1247813 : (K28Cubic.c1 : ZMod 247813) ≠ 0 := by decide
theorem hpExp247813 : ¬ 247813 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 247813 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp247847 : Nat.Prime 247847 := by norm_num
theorem hc1247847 : (K28Cubic.c1 : ZMod 247847) ≠ 0 := by decide
theorem hpExp247847 : ¬ 247847 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 247847 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp247873 : Nat.Prime 247873 := by norm_num
theorem hc1247873 : (K28Cubic.c1 : ZMod 247873) ≠ 0 := by decide
theorem hpExp247873 : ¬ 247873 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 247873 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp247879 : Nat.Prime 247879 := by norm_num
theorem hc1247879 : (K28Cubic.c1 : ZMod 247879) ≠ 0 := by decide
theorem hpExp247879 : ¬ 247879 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 247879 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp247889 : Nat.Prime 247889 := by norm_num
theorem hc1247889 : (K28Cubic.c1 : ZMod 247889) ≠ 0 := by decide
theorem hpExp247889 : ¬ 247889 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 247889 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp247901 : Nat.Prime 247901 := by norm_num
theorem hc1247901 : (K28Cubic.c1 : ZMod 247901) ≠ 0 := by decide
theorem hpExp247901 : ¬ 247901 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 247901 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp247913 : Nat.Prime 247913 := by norm_num
theorem hc1247913 : (K28Cubic.c1 : ZMod 247913) ≠ 0 := by decide
theorem hpExp247913 : ¬ 247913 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 247913 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp247939 : Nat.Prime 247939 := by norm_num
theorem hc1247939 : (K28Cubic.c1 : ZMod 247939) ≠ 0 := by decide
theorem hpExp247939 : ¬ 247939 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 247939 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp247943 : Nat.Prime 247943 := by norm_num
theorem hc1247943 : (K28Cubic.c1 : ZMod 247943) ≠ 0 := by decide
theorem hpExp247943 : ¬ 247943 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 247943 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp247957 : Nat.Prime 247957 := by norm_num
theorem hc1247957 : (K28Cubic.c1 : ZMod 247957) ≠ 0 := by decide
theorem hpExp247957 : ¬ 247957 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 247957 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp247991 : Nat.Prime 247991 := by norm_num
theorem hc1247991 : (K28Cubic.c1 : ZMod 247991) ≠ 0 := by decide
theorem hpExp247991 : ¬ 247991 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 247991 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp247999 : Nat.Prime 247999 := by norm_num
theorem hc1247999 : (K28Cubic.c1 : ZMod 247999) ≠ 0 := by decide
theorem hpExp247999 : ¬ 247999 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 247999 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp248021 : Nat.Prime 248021 := by norm_num
theorem hc1248021 : (K28Cubic.c1 : ZMod 248021) ≠ 0 := by decide
theorem hpExp248021 : ¬ 248021 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 248021 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp248041 : Nat.Prime 248041 := by norm_num
theorem hc1248041 : (K28Cubic.c1 : ZMod 248041) ≠ 0 := by decide
theorem hpExp248041 : ¬ 248041 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 248041 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp248071 : Nat.Prime 248071 := by norm_num
theorem hc1248071 : (K28Cubic.c1 : ZMod 248071) ≠ 0 := by decide
theorem hpExp248071 : ¬ 248071 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 248071 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp248077 : Nat.Prime 248077 := by norm_num
theorem hc1248077 : (K28Cubic.c1 : ZMod 248077) ≠ 0 := by decide
theorem hpExp248077 : ¬ 248077 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 248077 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp248089 : Nat.Prime 248089 := by norm_num
theorem hc1248089 : (K28Cubic.c1 : ZMod 248089) ≠ 0 := by decide
theorem hpExp248089 : ¬ 248089 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 248089 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp248099 : Nat.Prime 248099 := by norm_num
theorem hc1248099 : (K28Cubic.c1 : ZMod 248099) ≠ 0 := by decide
theorem hpExp248099 : ¬ 248099 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 248099 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp248119 : Nat.Prime 248119 := by norm_num
theorem hc1248119 : (K28Cubic.c1 : ZMod 248119) ≠ 0 := by decide
theorem hpExp248119 : ¬ 248119 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 248119 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp248137 : Nat.Prime 248137 := by norm_num
theorem hc1248137 : (K28Cubic.c1 : ZMod 248137) ≠ 0 := by decide
theorem hpExp248137 : ¬ 248137 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 248137 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp248141 : Nat.Prime 248141 := by norm_num
theorem hc1248141 : (K28Cubic.c1 : ZMod 248141) ≠ 0 := by decide
theorem hpExp248141 : ¬ 248141 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 248141 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp248161 : Nat.Prime 248161 := by norm_num
theorem hc1248161 : (K28Cubic.c1 : ZMod 248161) ≠ 0 := by decide
theorem hpExp248161 : ¬ 248161 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 248161 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp248167 : Nat.Prime 248167 := by norm_num
theorem hc1248167 : (K28Cubic.c1 : ZMod 248167) ≠ 0 := by decide
theorem hpExp248167 : ¬ 248167 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 248167 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp248177 : Nat.Prime 248177 := by norm_num
theorem hc1248177 : (K28Cubic.c1 : ZMod 248177) ≠ 0 := by decide
theorem hpExp248177 : ¬ 248177 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 248177 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp248179 : Nat.Prime 248179 := by norm_num
theorem hc1248179 : (K28Cubic.c1 : ZMod 248179) ≠ 0 := by decide
theorem hpExp248179 : ¬ 248179 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 248179 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp248189 : Nat.Prime 248189 := by norm_num
theorem hc1248189 : (K28Cubic.c1 : ZMod 248189) ≠ 0 := by decide
theorem hpExp248189 : ¬ 248189 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 248189 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp248203 : Nat.Prime 248203 := by norm_num
theorem hc1248203 : (K28Cubic.c1 : ZMod 248203) ≠ 0 := by decide
theorem hpExp248203 : ¬ 248203 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 248203 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp248243 : Nat.Prime 248243 := by norm_num
theorem hc1248243 : (K28Cubic.c1 : ZMod 248243) ≠ 0 := by decide
theorem hpExp248243 : ¬ 248243 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 248243 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp248257 : Nat.Prime 248257 := by norm_num
theorem hc1248257 : (K28Cubic.c1 : ZMod 248257) ≠ 0 := by decide
theorem hpExp248257 : ¬ 248257 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 248257 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp248291 : Nat.Prime 248291 := by norm_num
theorem hc1248291 : (K28Cubic.c1 : ZMod 248291) ≠ 0 := by decide
theorem hpExp248291 : ¬ 248291 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 248291 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp248299 : Nat.Prime 248299 := by norm_num
theorem hc1248299 : (K28Cubic.c1 : ZMod 248299) ≠ 0 := by decide
theorem hpExp248299 : ¬ 248299 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 248299 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp248309 : Nat.Prime 248309 := by norm_num
theorem hc1248309 : (K28Cubic.c1 : ZMod 248309) ≠ 0 := by decide
theorem hpExp248309 : ¬ 248309 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 248309 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp248317 : Nat.Prime 248317 := by norm_num
theorem hc1248317 : (K28Cubic.c1 : ZMod 248317) ≠ 0 := by decide
theorem hpExp248317 : ¬ 248317 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 248317 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp248323 : Nat.Prime 248323 := by norm_num
theorem hc1248323 : (K28Cubic.c1 : ZMod 248323) ≠ 0 := by decide
theorem hpExp248323 : ¬ 248323 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 248323 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp248357 : Nat.Prime 248357 := by norm_num
theorem hc1248357 : (K28Cubic.c1 : ZMod 248357) ≠ 0 := by decide
theorem hpExp248357 : ¬ 248357 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 248357 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp248407 : Nat.Prime 248407 := by norm_num
theorem hc1248407 : (K28Cubic.c1 : ZMod 248407) ≠ 0 := by decide
theorem hpExp248407 : ¬ 248407 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 248407 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp248431 : Nat.Prime 248431 := by norm_num
theorem hc1248431 : (K28Cubic.c1 : ZMod 248431) ≠ 0 := by decide
theorem hpExp248431 : ¬ 248431 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 248431 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp248441 : Nat.Prime 248441 := by norm_num
theorem hc1248441 : (K28Cubic.c1 : ZMod 248441) ≠ 0 := by decide
theorem hpExp248441 : ¬ 248441 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 248441 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp248447 : Nat.Prime 248447 := by norm_num
theorem hc1248447 : (K28Cubic.c1 : ZMod 248447) ≠ 0 := by decide
theorem hpExp248447 : ¬ 248447 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 248447 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp248461 : Nat.Prime 248461 := by norm_num
theorem hc1248461 : (K28Cubic.c1 : ZMod 248461) ≠ 0 := by decide
theorem hpExp248461 : ¬ 248461 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 248461 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp248473 : Nat.Prime 248473 := by norm_num
theorem hc1248473 : (K28Cubic.c1 : ZMod 248473) ≠ 0 := by decide
theorem hpExp248473 : ¬ 248473 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 248473 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp248477 : Nat.Prime 248477 := by norm_num
theorem hc1248477 : (K28Cubic.c1 : ZMod 248477) ≠ 0 := by decide
theorem hpExp248477 : ¬ 248477 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 248477 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp248483 : Nat.Prime 248483 := by norm_num
theorem hc1248483 : (K28Cubic.c1 : ZMod 248483) ≠ 0 := by decide
theorem hpExp248483 : ¬ 248483 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 248483 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp248543 : Nat.Prime 248543 := by norm_num
theorem hc1248543 : (K28Cubic.c1 : ZMod 248543) ≠ 0 := by decide
theorem hpExp248543 : ¬ 248543 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 248543 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp248569 : Nat.Prime 248569 := by norm_num
theorem hc1248569 : (K28Cubic.c1 : ZMod 248569) ≠ 0 := by decide
theorem hpExp248569 : ¬ 248569 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 248569 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp248579 : Nat.Prime 248579 := by norm_num
theorem hc1248579 : (K28Cubic.c1 : ZMod 248579) ≠ 0 := by decide
theorem hpExp248579 : ¬ 248579 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 248579 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp248587 : Nat.Prime 248587 := by norm_num
theorem hc1248587 : (K28Cubic.c1 : ZMod 248587) ≠ 0 := by decide
theorem hpExp248587 : ¬ 248587 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 248587 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp248593 : Nat.Prime 248593 := by norm_num
theorem hc1248593 : (K28Cubic.c1 : ZMod 248593) ≠ 0 := by decide
theorem hpExp248593 : ¬ 248593 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 248593 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp248597 : Nat.Prime 248597 := by norm_num
theorem hc1248597 : (K28Cubic.c1 : ZMod 248597) ≠ 0 := by decide
theorem hpExp248597 : ¬ 248597 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 248597 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp248609 : Nat.Prime 248609 := by norm_num
theorem hc1248609 : (K28Cubic.c1 : ZMod 248609) ≠ 0 := by decide
theorem hpExp248609 : ¬ 248609 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 248609 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp248621 : Nat.Prime 248621 := by norm_num
theorem hc1248621 : (K28Cubic.c1 : ZMod 248621) ≠ 0 := by decide
theorem hpExp248621 : ¬ 248621 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 248621 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp248627 : Nat.Prime 248627 := by norm_num
theorem hc1248627 : (K28Cubic.c1 : ZMod 248627) ≠ 0 := by decide
theorem hpExp248627 : ¬ 248627 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 248627 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp248639 : Nat.Prime 248639 := by norm_num
theorem hc1248639 : (K28Cubic.c1 : ZMod 248639) ≠ 0 := by decide
theorem hpExp248639 : ¬ 248639 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 248639 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp248641 : Nat.Prime 248641 := by norm_num
theorem hc1248641 : (K28Cubic.c1 : ZMod 248641) ≠ 0 := by decide
theorem hpExp248641 : ¬ 248641 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 248641 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp248707 : Nat.Prime 248707 := by norm_num
theorem hc1248707 : (K28Cubic.c1 : ZMod 248707) ≠ 0 := by decide
theorem hpExp248707 : ¬ 248707 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 248707 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp248719 : Nat.Prime 248719 := by norm_num
theorem hc1248719 : (K28Cubic.c1 : ZMod 248719) ≠ 0 := by decide
theorem hpExp248719 : ¬ 248719 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 248719 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp248737 : Nat.Prime 248737 := by norm_num
theorem hc1248737 : (K28Cubic.c1 : ZMod 248737) ≠ 0 := by decide
theorem hpExp248737 : ¬ 248737 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 248737 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp248749 : Nat.Prime 248749 := by norm_num
theorem hc1248749 : (K28Cubic.c1 : ZMod 248749) ≠ 0 := by decide
theorem hpExp248749 : ¬ 248749 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 248749 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp248753 : Nat.Prime 248753 := by norm_num
theorem hc1248753 : (K28Cubic.c1 : ZMod 248753) ≠ 0 := by decide
theorem hpExp248753 : ¬ 248753 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 248753 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp248779 : Nat.Prime 248779 := by norm_num
theorem hc1248779 : (K28Cubic.c1 : ZMod 248779) ≠ 0 := by decide
theorem hpExp248779 : ¬ 248779 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 248779 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp248789 : Nat.Prime 248789 := by norm_num
theorem hc1248789 : (K28Cubic.c1 : ZMod 248789) ≠ 0 := by decide
theorem hpExp248789 : ¬ 248789 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 248789 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp248797 : Nat.Prime 248797 := by norm_num
theorem hc1248797 : (K28Cubic.c1 : ZMod 248797) ≠ 0 := by decide
theorem hpExp248797 : ¬ 248797 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 248797 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp248839 : Nat.Prime 248839 := by norm_num
theorem hc1248839 : (K28Cubic.c1 : ZMod 248839) ≠ 0 := by decide
theorem hpExp248839 : ¬ 248839 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 248839 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp248851 : Nat.Prime 248851 := by norm_num
theorem hc1248851 : (K28Cubic.c1 : ZMod 248851) ≠ 0 := by decide
theorem hpExp248851 : ¬ 248851 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 248851 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp248861 : Nat.Prime 248861 := by norm_num
theorem hc1248861 : (K28Cubic.c1 : ZMod 248861) ≠ 0 := by decide
theorem hpExp248861 : ¬ 248861 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 248861 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp248867 : Nat.Prime 248867 := by norm_num
theorem hc1248867 : (K28Cubic.c1 : ZMod 248867) ≠ 0 := by decide
theorem hpExp248867 : ¬ 248867 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 248867 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp248869 : Nat.Prime 248869 := by norm_num
theorem hc1248869 : (K28Cubic.c1 : ZMod 248869) ≠ 0 := by decide
theorem hpExp248869 : ¬ 248869 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 248869 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp248879 : Nat.Prime 248879 := by norm_num
theorem hc1248879 : (K28Cubic.c1 : ZMod 248879) ≠ 0 := by decide
theorem hpExp248879 : ¬ 248879 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 248879 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp248887 : Nat.Prime 248887 := by norm_num
theorem hc1248887 : (K28Cubic.c1 : ZMod 248887) ≠ 0 := by decide
theorem hpExp248887 : ¬ 248887 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 248887 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp248903 : Nat.Prime 248903 := by norm_num
theorem hc1248903 : (K28Cubic.c1 : ZMod 248903) ≠ 0 := by decide
theorem hpExp248903 : ¬ 248903 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 248903 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp248909 : Nat.Prime 248909 := by norm_num
theorem hc1248909 : (K28Cubic.c1 : ZMod 248909) ≠ 0 := by decide
theorem hpExp248909 : ¬ 248909 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 248909 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp248987 : Nat.Prime 248987 := by norm_num
theorem hc1248987 : (K28Cubic.c1 : ZMod 248987) ≠ 0 := by decide
theorem hpExp248987 : ¬ 248987 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 248987 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp249017 : Nat.Prime 249017 := by norm_num
theorem hc1249017 : (K28Cubic.c1 : ZMod 249017) ≠ 0 := by decide
theorem hpExp249017 : ¬ 249017 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 249017 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp249079 : Nat.Prime 249079 := by norm_num
theorem hc1249079 : (K28Cubic.c1 : ZMod 249079) ≠ 0 := by decide
theorem hpExp249079 : ¬ 249079 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 249079 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp249089 : Nat.Prime 249089 := by norm_num
theorem hc1249089 : (K28Cubic.c1 : ZMod 249089) ≠ 0 := by decide
theorem hpExp249089 : ¬ 249089 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 249089 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp249107 : Nat.Prime 249107 := by norm_num
theorem hc1249107 : (K28Cubic.c1 : ZMod 249107) ≠ 0 := by decide
theorem hpExp249107 : ¬ 249107 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 249107 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp249127 : Nat.Prime 249127 := by norm_num
theorem hc1249127 : (K28Cubic.c1 : ZMod 249127) ≠ 0 := by decide
theorem hpExp249127 : ¬ 249127 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 249127 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp249181 : Nat.Prime 249181 := by norm_num
theorem hc1249181 : (K28Cubic.c1 : ZMod 249181) ≠ 0 := by decide
theorem hpExp249181 : ¬ 249181 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 249181 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp249187 : Nat.Prime 249187 := by norm_num
theorem hc1249187 : (K28Cubic.c1 : ZMod 249187) ≠ 0 := by decide
theorem hpExp249187 : ¬ 249187 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 249187 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp249199 : Nat.Prime 249199 := by norm_num
theorem hc1249199 : (K28Cubic.c1 : ZMod 249199) ≠ 0 := by decide
theorem hpExp249199 : ¬ 249199 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 249199 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp249211 : Nat.Prime 249211 := by norm_num
theorem hc1249211 : (K28Cubic.c1 : ZMod 249211) ≠ 0 := by decide
theorem hpExp249211 : ¬ 249211 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 249211 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp249217 : Nat.Prime 249217 := by norm_num
theorem hc1249217 : (K28Cubic.c1 : ZMod 249217) ≠ 0 := by decide
theorem hpExp249217 : ¬ 249217 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 249217 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp249233 : Nat.Prime 249233 := by norm_num
theorem hc1249233 : (K28Cubic.c1 : ZMod 249233) ≠ 0 := by decide
theorem hpExp249233 : ¬ 249233 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 249233 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp249253 : Nat.Prime 249253 := by norm_num
theorem hc1249253 : (K28Cubic.c1 : ZMod 249253) ≠ 0 := by decide
theorem hpExp249253 : ¬ 249253 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 249253 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp249257 : Nat.Prime 249257 := by norm_num
theorem hc1249257 : (K28Cubic.c1 : ZMod 249257) ≠ 0 := by decide
theorem hpExp249257 : ¬ 249257 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 249257 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp249329 : Nat.Prime 249329 := by norm_num
theorem hc1249329 : (K28Cubic.c1 : ZMod 249329) ≠ 0 := by decide
theorem hpExp249329 : ¬ 249329 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 249329 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp249341 : Nat.Prime 249341 := by norm_num
theorem hc1249341 : (K28Cubic.c1 : ZMod 249341) ≠ 0 := by decide
theorem hpExp249341 : ¬ 249341 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 249341 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp249367 : Nat.Prime 249367 := by norm_num
theorem hc1249367 : (K28Cubic.c1 : ZMod 249367) ≠ 0 := by decide
theorem hpExp249367 : ¬ 249367 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 249367 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp249377 : Nat.Prime 249377 := by norm_num
theorem hc1249377 : (K28Cubic.c1 : ZMod 249377) ≠ 0 := by decide
theorem hpExp249377 : ¬ 249377 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 249377 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp249383 : Nat.Prime 249383 := by norm_num
theorem hc1249383 : (K28Cubic.c1 : ZMod 249383) ≠ 0 := by decide
theorem hpExp249383 : ¬ 249383 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 249383 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp249419 : Nat.Prime 249419 := by norm_num
theorem hc1249419 : (K28Cubic.c1 : ZMod 249419) ≠ 0 := by decide
theorem hpExp249419 : ¬ 249419 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 249419 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp249421 : Nat.Prime 249421 := by norm_num
theorem hc1249421 : (K28Cubic.c1 : ZMod 249421) ≠ 0 := by decide
theorem hpExp249421 : ¬ 249421 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 249421 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp249427 : Nat.Prime 249427 := by norm_num
theorem hc1249427 : (K28Cubic.c1 : ZMod 249427) ≠ 0 := by decide
theorem hpExp249427 : ¬ 249427 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 249427 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp249449 : Nat.Prime 249449 := by norm_num
theorem hc1249449 : (K28Cubic.c1 : ZMod 249449) ≠ 0 := by decide
theorem hpExp249449 : ¬ 249449 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 249449 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp249463 : Nat.Prime 249463 := by norm_num
theorem hc1249463 : (K28Cubic.c1 : ZMod 249463) ≠ 0 := by decide
theorem hpExp249463 : ¬ 249463 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 249463 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp249499 : Nat.Prime 249499 := by norm_num
theorem hc1249499 : (K28Cubic.c1 : ZMod 249499) ≠ 0 := by decide
theorem hpExp249499 : ¬ 249499 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 249499 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp249503 : Nat.Prime 249503 := by norm_num
theorem hc1249503 : (K28Cubic.c1 : ZMod 249503) ≠ 0 := by decide
theorem hpExp249503 : ¬ 249503 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 249503 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp249517 : Nat.Prime 249517 := by norm_num
theorem hc1249517 : (K28Cubic.c1 : ZMod 249517) ≠ 0 := by decide
theorem hpExp249517 : ¬ 249517 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 249517 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp249521 : Nat.Prime 249521 := by norm_num
theorem hc1249521 : (K28Cubic.c1 : ZMod 249521) ≠ 0 := by decide
theorem hpExp249521 : ¬ 249521 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 249521 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block21760

/-- Raw-root certificates 21760 through 22015; original columns are stored explicitly. -/
def cert21760 : Fin 256 → RootCert := ![
  { original := ⟨21777, by norm_num⟩, p := 246689, hp := Block21760.hp246689, r := 237950, t := 83059, hrt := by decide, hc1 := Block21760.hc1246689, hpExp := Block21760.hpExp246689, ht := by decide },
  { original := ⟨21778, by norm_num⟩, p := 246707, hp := Block21760.hp246707, r := 99270, t := 134477, hrt := by decide, hc1 := Block21760.hc1246707, hpExp := Block21760.hpExp246707, ht := by decide },
  { original := ⟨21779, by norm_num⟩, p := 246709, hp := Block21760.hp246709, r := 90988, t := 7868, hrt := by decide, hc1 := Block21760.hc1246709, hpExp := Block21760.hpExp246709, ht := by decide },
  { original := ⟨21780, by norm_num⟩, p := 246731, hp := Block21760.hp246731, r := 150570, t := 536, hrt := by decide, hc1 := Block21760.hc1246731, hpExp := Block21760.hpExp246731, ht := by decide },
  { original := ⟨21781, by norm_num⟩, p := 246773, hp := Block21760.hp246773, r := 193332, t := 138106, hrt := by decide, hc1 := Block21760.hc1246773, hpExp := Block21760.hpExp246773, ht := by decide },
  { original := ⟨21782, by norm_num⟩, p := 246793, hp := Block21760.hp246793, r := 2219, t := 178080, hrt := by decide, hc1 := Block21760.hc1246793, hpExp := Block21760.hpExp246793, ht := by decide },
  { original := ⟨21783, by norm_num⟩, p := 246793, hp := Block21760.hp246793, r := 174032, t := 29348, hrt := by decide, hc1 := Block21760.hc1246793, hpExp := Block21760.hpExp246793, ht := by decide },
  { original := ⟨21784, by norm_num⟩, p := 246793, hp := Block21760.hp246793, r := 176792, t := 39365, hrt := by decide, hc1 := Block21760.hc1246793, hpExp := Block21760.hpExp246793, ht := by decide },
  { original := ⟨21785, by norm_num⟩, p := 246803, hp := Block21760.hp246803, r := 123874, t := 140114, hrt := by decide, hc1 := Block21760.hc1246803, hpExp := Block21760.hpExp246803, ht := by decide },
  { original := ⟨21786, by norm_num⟩, p := 246809, hp := Block21760.hp246809, r := 181646, t := 108629, hrt := by decide, hc1 := Block21760.hc1246809, hpExp := Block21760.hpExp246809, ht := by decide },
  { original := ⟨21787, by norm_num⟩, p := 246809, hp := Block21760.hp246809, r := 198381, t := 236976, hrt := by decide, hc1 := Block21760.hc1246809, hpExp := Block21760.hpExp246809, ht := by decide },
  { original := ⟨21788, by norm_num⟩, p := 246809, hp := Block21760.hp246809, r := 227360, t := 148013, hrt := by decide, hc1 := Block21760.hc1246809, hpExp := Block21760.hpExp246809, ht := by decide },
  { original := ⟨21789, by norm_num⟩, p := 246817, hp := Block21760.hp246817, r := 49533, t := 47470, hrt := by decide, hc1 := Block21760.hc1246817, hpExp := Block21760.hpExp246817, ht := by decide },
  { original := ⟨21790, by norm_num⟩, p := 246833, hp := Block21760.hp246833, r := 43453, t := 226250, hrt := by decide, hc1 := Block21760.hc1246833, hpExp := Block21760.hpExp246833, ht := by decide },
  { original := ⟨21791, by norm_num⟩, p := 246839, hp := Block21760.hp246839, r := 106634, t := 135206, hrt := by decide, hc1 := Block21760.hc1246839, hpExp := Block21760.hpExp246839, ht := by decide },
  { original := ⟨21792, by norm_num⟩, p := 246889, hp := Block21760.hp246889, r := 63733, t := 56113, hrt := by decide, hc1 := Block21760.hc1246889, hpExp := Block21760.hpExp246889, ht := by decide },
  { original := ⟨21793, by norm_num⟩, p := 246913, hp := Block21760.hp246913, r := 138734, t := 14175, hrt := by decide, hc1 := Block21760.hc1246913, hpExp := Block21760.hpExp246913, ht := by decide },
  { original := ⟨21794, by norm_num⟩, p := 246919, hp := Block21760.hp246919, r := 75628, t := 50644, hrt := by decide, hc1 := Block21760.hc1246919, hpExp := Block21760.hpExp246919, ht := by decide },
  { original := ⟨21795, by norm_num⟩, p := 246923, hp := Block21760.hp246923, r := 28512, t := 98518, hrt := by decide, hc1 := Block21760.hc1246923, hpExp := Block21760.hpExp246923, ht := by decide },
  { original := ⟨21796, by norm_num⟩, p := 246923, hp := Block21760.hp246923, r := 145522, t := 150810, hrt := by decide, hc1 := Block21760.hc1246923, hpExp := Block21760.hpExp246923, ht := by decide },
  { original := ⟨21797, by norm_num⟩, p := 246923, hp := Block21760.hp246923, r := 199625, t := 244518, hrt := by decide, hc1 := Block21760.hc1246923, hpExp := Block21760.hpExp246923, ht := by decide },
  { original := ⟨21798, by norm_num⟩, p := 246931, hp := Block21760.hp246931, r := 217429, t := 47788, hrt := by decide, hc1 := Block21760.hc1246931, hpExp := Block21760.hpExp246931, ht := by decide },
  { original := ⟨21799, by norm_num⟩, p := 246937, hp := Block21760.hp246937, r := 226505, t := 201333, hrt := by decide, hc1 := Block21760.hc1246937, hpExp := Block21760.hpExp246937, ht := by decide },
  { original := ⟨21800, by norm_num⟩, p := 246941, hp := Block21760.hp246941, r := 106515, t := 26598, hrt := by decide, hc1 := Block21760.hc1246941, hpExp := Block21760.hpExp246941, ht := by decide },
  { original := ⟨21801, by norm_num⟩, p := 246947, hp := Block21760.hp246947, r := 100223, t := 141203, hrt := by decide, hc1 := Block21760.hc1246947, hpExp := Block21760.hpExp246947, ht := by decide },
  { original := ⟨21802, by norm_num⟩, p := 246947, hp := Block21760.hp246947, r := 197917, t := 136573, hrt := by decide, hc1 := Block21760.hc1246947, hpExp := Block21760.hpExp246947, ht := by decide },
  { original := ⟨21803, by norm_num⟩, p := 246947, hp := Block21760.hp246947, r := 218261, t := 216118, hrt := by decide, hc1 := Block21760.hc1246947, hpExp := Block21760.hpExp246947, ht := by decide },
  { original := ⟨21804, by norm_num⟩, p := 246971, hp := Block21760.hp246971, r := 89260, t := 8796, hrt := by decide, hc1 := Block21760.hc1246971, hpExp := Block21760.hpExp246971, ht := by decide },
  { original := ⟨21805, by norm_num⟩, p := 246979, hp := Block21760.hp246979, r := 89139, t := 98466, hrt := by decide, hc1 := Block21760.hc1246979, hpExp := Block21760.hpExp246979, ht := by decide },
  { original := ⟨21806, by norm_num⟩, p := 246979, hp := Block21760.hp246979, r := 190056, t := 137469, hrt := by decide, hc1 := Block21760.hc1246979, hpExp := Block21760.hpExp246979, ht := by decide },
  { original := ⟨21807, by norm_num⟩, p := 246979, hp := Block21760.hp246979, r := 238891, t := 11044, hrt := by decide, hc1 := Block21760.hc1246979, hpExp := Block21760.hpExp246979, ht := by decide },
  { original := ⟨21808, by norm_num⟩, p := 247001, hp := Block21760.hp247001, r := 89920, t := 242742, hrt := by decide, hc1 := Block21760.hc1247001, hpExp := Block21760.hpExp247001, ht := by decide },
  { original := ⟨21809, by norm_num⟩, p := 247007, hp := Block21760.hp247007, r := 92847, t := 235514, hrt := by decide, hc1 := Block21760.hc1247007, hpExp := Block21760.hpExp247007, ht := by decide },
  { original := ⟨21810, by norm_num⟩, p := 247007, hp := Block21760.hp247007, r := 146566, t := 196543, hrt := by decide, hc1 := Block21760.hc1247007, hpExp := Block21760.hpExp247007, ht := by decide },
  { original := ⟨21811, by norm_num⟩, p := 247007, hp := Block21760.hp247007, r := 162695, t := 61957, hrt := by decide, hc1 := Block21760.hc1247007, hpExp := Block21760.hpExp247007, ht := by decide },
  { original := ⟨21812, by norm_num⟩, p := 247031, hp := Block21760.hp247031, r := 174570, t := 79837, hrt := by decide, hc1 := Block21760.hc1247031, hpExp := Block21760.hpExp247031, ht := by decide },
  { original := ⟨21813, by norm_num⟩, p := 247067, hp := Block21760.hp247067, r := 86849, t := 184863, hrt := by decide, hc1 := Block21760.hc1247067, hpExp := Block21760.hpExp247067, ht := by decide },
  { original := ⟨21814, by norm_num⟩, p := 247067, hp := Block21760.hp247067, r := 108378, t := 141363, hrt := by decide, hc1 := Block21760.hc1247067, hpExp := Block21760.hpExp247067, ht := by decide },
  { original := ⟨21815, by norm_num⟩, p := 247067, hp := Block21760.hp247067, r := 162914, t := 167908, hrt := by decide, hc1 := Block21760.hc1247067, hpExp := Block21760.hpExp247067, ht := by decide },
  { original := ⟨21816, by norm_num⟩, p := 247069, hp := Block21760.hp247069, r := 131032, t := 107098, hrt := by decide, hc1 := Block21760.hc1247069, hpExp := Block21760.hpExp247069, ht := by decide },
  { original := ⟨21817, by norm_num⟩, p := 247069, hp := Block21760.hp247069, r := 134472, t := 73658, hrt := by decide, hc1 := Block21760.hc1247069, hpExp := Block21760.hpExp247069, ht := by decide },
  { original := ⟨21818, by norm_num⟩, p := 247069, hp := Block21760.hp247069, r := 178376, t := 66313, hrt := by decide, hc1 := Block21760.hc1247069, hpExp := Block21760.hpExp247069, ht := by decide },
  { original := ⟨21819, by norm_num⟩, p := 247087, hp := Block21760.hp247087, r := 62445, t := 128272, hrt := by decide, hc1 := Block21760.hc1247087, hpExp := Block21760.hpExp247087, ht := by decide },
  { original := ⟨21820, by norm_num⟩, p := 247099, hp := Block21760.hp247099, r := 49822, t := 171992, hrt := by decide, hc1 := Block21760.hc1247099, hpExp := Block21760.hpExp247099, ht := by decide },
  { original := ⟨21821, by norm_num⟩, p := 247099, hp := Block21760.hp247099, r := 100299, t := 55018, hrt := by decide, hc1 := Block21760.hc1247099, hpExp := Block21760.hpExp247099, ht := by decide },
  { original := ⟨21822, by norm_num⟩, p := 247099, hp := Block21760.hp247099, r := 226686, t := 20089, hrt := by decide, hc1 := Block21760.hc1247099, hpExp := Block21760.hpExp247099, ht := by decide },
  { original := ⟨21823, by norm_num⟩, p := 247141, hp := Block21760.hp247141, r := 4709, t := 175001, hrt := by decide, hc1 := Block21760.hc1247141, hpExp := Block21760.hpExp247141, ht := by decide },
  { original := ⟨21824, by norm_num⟩, p := 247141, hp := Block21760.hp247141, r := 133948, t := 129398, hrt := by decide, hc1 := Block21760.hc1247141, hpExp := Block21760.hpExp247141, ht := by decide },
  { original := ⟨21825, by norm_num⟩, p := 247141, hp := Block21760.hp247141, r := 162531, t := 189883, hrt := by decide, hc1 := Block21760.hc1247141, hpExp := Block21760.hpExp247141, ht := by decide },
  { original := ⟨21826, by norm_num⟩, p := 247183, hp := Block21760.hp247183, r := 13225, t := 45038, hrt := by decide, hc1 := Block21760.hc1247183, hpExp := Block21760.hpExp247183, ht := by decide },
  { original := ⟨21827, by norm_num⟩, p := 247183, hp := Block21760.hp247183, r := 41964, t := 244705, hrt := by decide, hc1 := Block21760.hc1247183, hpExp := Block21760.hpExp247183, ht := by decide },
  { original := ⟨21828, by norm_num⟩, p := 247183, hp := Block21760.hp247183, r := 168969, t := 204623, hrt := by decide, hc1 := Block21760.hc1247183, hpExp := Block21760.hpExp247183, ht := by decide },
  { original := ⟨21829, by norm_num⟩, p := 247193, hp := Block21760.hp247193, r := 56205, t := 26774, hrt := by decide, hc1 := Block21760.hc1247193, hpExp := Block21760.hpExp247193, ht := by decide },
  { original := ⟨21830, by norm_num⟩, p := 247193, hp := Block21760.hp247193, r := 100195, t := 56143, hrt := by decide, hc1 := Block21760.hc1247193, hpExp := Block21760.hpExp247193, ht := by decide },
  { original := ⟨21831, by norm_num⟩, p := 247193, hp := Block21760.hp247193, r := 228443, t := 164276, hrt := by decide, hc1 := Block21760.hc1247193, hpExp := Block21760.hpExp247193, ht := by decide },
  { original := ⟨21832, by norm_num⟩, p := 247201, hp := Block21760.hp247201, r := 98632, t := 172774, hrt := by decide, hc1 := Block21760.hc1247201, hpExp := Block21760.hpExp247201, ht := by decide },
  { original := ⟨21833, by norm_num⟩, p := 247249, hp := Block21760.hp247249, r := 152009, t := 16951, hrt := by decide, hc1 := Block21760.hc1247249, hpExp := Block21760.hpExp247249, ht := by decide },
  { original := ⟨21834, by norm_num⟩, p := 247259, hp := Block21760.hp247259, r := 73204, t := 198036, hrt := by decide, hc1 := Block21760.hc1247259, hpExp := Block21760.hpExp247259, ht := by decide },
  { original := ⟨21835, by norm_num⟩, p := 247279, hp := Block21760.hp247279, r := 29005, t := 124021, hrt := by decide, hc1 := Block21760.hc1247279, hpExp := Block21760.hpExp247279, ht := by decide },
  { original := ⟨21836, by norm_num⟩, p := 247343, hp := Block21760.hp247343, r := 203599, t := 25499, hrt := by decide, hc1 := Block21760.hc1247343, hpExp := Block21760.hpExp247343, ht := by decide },
  { original := ⟨21837, by norm_num⟩, p := 247391, hp := Block21760.hp247391, r := 147685, t := 156558, hrt := by decide, hc1 := Block21760.hc1247391, hpExp := Block21760.hpExp247391, ht := by decide },
  { original := ⟨21838, by norm_num⟩, p := 247393, hp := Block21760.hp247393, r := 167590, t := 224063, hrt := by decide, hc1 := Block21760.hc1247393, hpExp := Block21760.hpExp247393, ht := by decide },
  { original := ⟨21839, by norm_num⟩, p := 247409, hp := Block21760.hp247409, r := 146557, t := 94621, hrt := by decide, hc1 := Block21760.hc1247409, hpExp := Block21760.hpExp247409, ht := by decide },
  { original := ⟨21840, by norm_num⟩, p := 247439, hp := Block21760.hp247439, r := 140430, t := 205788, hrt := by decide, hc1 := Block21760.hc1247439, hpExp := Block21760.hpExp247439, ht := by decide },
  { original := ⟨21841, by norm_num⟩, p := 247439, hp := Block21760.hp247439, r := 148949, t := 78022, hrt := by decide, hc1 := Block21760.hc1247439, hpExp := Block21760.hpExp247439, ht := by decide },
  { original := ⟨21842, by norm_num⟩, p := 247439, hp := Block21760.hp247439, r := 211804, t := 211068, hrt := by decide, hc1 := Block21760.hc1247439, hpExp := Block21760.hpExp247439, ht := by decide },
  { original := ⟨21843, by norm_num⟩, p := 247463, hp := Block21760.hp247463, r := 89741, t := 30178, hrt := by decide, hc1 := Block21760.hc1247463, hpExp := Block21760.hpExp247463, ht := by decide },
  { original := ⟨21844, by norm_num⟩, p := 247463, hp := Block21760.hp247463, r := 110861, t := 159162, hrt := by decide, hc1 := Block21760.hc1247463, hpExp := Block21760.hpExp247463, ht := by decide },
  { original := ⟨21845, by norm_num⟩, p := 247463, hp := Block21760.hp247463, r := 199515, t := 58123, hrt := by decide, hc1 := Block21760.hc1247463, hpExp := Block21760.hpExp247463, ht := by decide },
  { original := ⟨21846, by norm_num⟩, p := 247501, hp := Block21760.hp247501, r := 96816, t := 193543, hrt := by decide, hc1 := Block21760.hc1247501, hpExp := Block21760.hpExp247501, ht := by decide },
  { original := ⟨21847, by norm_num⟩, p := 247519, hp := Block21760.hp247519, r := 97212, t := 23878, hrt := by decide, hc1 := Block21760.hc1247519, hpExp := Block21760.hpExp247519, ht := by decide },
  { original := ⟨21848, by norm_num⟩, p := 247529, hp := Block21760.hp247529, r := 166777, t := 231355, hrt := by decide, hc1 := Block21760.hc1247529, hpExp := Block21760.hpExp247529, ht := by decide },
  { original := ⟨21849, by norm_num⟩, p := 247531, hp := Block21760.hp247531, r := 20746, t := 112321, hrt := by decide, hc1 := Block21760.hc1247531, hpExp := Block21760.hpExp247531, ht := by decide },
  { original := ⟨21850, by norm_num⟩, p := 247547, hp := Block21760.hp247547, r := 142639, t := 18333, hrt := by decide, hc1 := Block21760.hc1247547, hpExp := Block21760.hpExp247547, ht := by decide },
  { original := ⟨21851, by norm_num⟩, p := 247553, hp := Block21760.hp247553, r := 84439, t := 72801, hrt := by decide, hc1 := Block21760.hc1247553, hpExp := Block21760.hpExp247553, ht := by decide },
  { original := ⟨21852, by norm_num⟩, p := 247579, hp := Block21760.hp247579, r := 118862, t := 50290, hrt := by decide, hc1 := Block21760.hc1247579, hpExp := Block21760.hpExp247579, ht := by decide },
  { original := ⟨21853, by norm_num⟩, p := 247591, hp := Block21760.hp247591, r := 8125, t := 12212, hrt := by decide, hc1 := Block21760.hc1247591, hpExp := Block21760.hpExp247591, ht := by decide },
  { original := ⟨21854, by norm_num⟩, p := 247601, hp := Block21760.hp247601, r := 119496, t := 200290, hrt := by decide, hc1 := Block21760.hc1247601, hpExp := Block21760.hpExp247601, ht := by decide },
  { original := ⟨21855, by norm_num⟩, p := 247603, hp := Block21760.hp247603, r := 147495, t := 240587, hrt := by decide, hc1 := Block21760.hc1247603, hpExp := Block21760.hpExp247603, ht := by decide },
  { original := ⟨21856, by norm_num⟩, p := 247607, hp := Block21760.hp247607, r := 130213, t := 143511, hrt := by decide, hc1 := Block21760.hc1247607, hpExp := Block21760.hpExp247607, ht := by decide },
  { original := ⟨21857, by norm_num⟩, p := 247609, hp := Block21760.hp247609, r := 192893, t := 13460, hrt := by decide, hc1 := Block21760.hc1247609, hpExp := Block21760.hpExp247609, ht := by decide },
  { original := ⟨21858, by norm_num⟩, p := 247613, hp := Block21760.hp247613, r := 105906, t := 176863, hrt := by decide, hc1 := Block21760.hc1247613, hpExp := Block21760.hpExp247613, ht := by decide },
  { original := ⟨21859, by norm_num⟩, p := 247613, hp := Block21760.hp247613, r := 136981, t := 182515, hrt := by decide, hc1 := Block21760.hc1247613, hpExp := Block21760.hpExp247613, ht := by decide },
  { original := ⟨21860, by norm_num⟩, p := 247613, hp := Block21760.hp247613, r := 219535, t := 135848, hrt := by decide, hc1 := Block21760.hc1247613, hpExp := Block21760.hpExp247613, ht := by decide },
  { original := ⟨21861, by norm_num⟩, p := 247633, hp := Block21760.hp247633, r := 23311, t := 209375, hrt := by decide, hc1 := Block21760.hc1247633, hpExp := Block21760.hpExp247633, ht := by decide },
  { original := ⟨21862, by norm_num⟩, p := 247633, hp := Block21760.hp247633, r := 98220, t := 96583, hrt := by decide, hc1 := Block21760.hc1247633, hpExp := Block21760.hpExp247633, ht := by decide },
  { original := ⟨21863, by norm_num⟩, p := 247633, hp := Block21760.hp247633, r := 176923, t := 189308, hrt := by decide, hc1 := Block21760.hc1247633, hpExp := Block21760.hpExp247633, ht := by decide },
  { original := ⟨21864, by norm_num⟩, p := 247649, hp := Block21760.hp247649, r := 182152, t := 149815, hrt := by decide, hc1 := Block21760.hc1247649, hpExp := Block21760.hpExp247649, ht := by decide },
  { original := ⟨21865, by norm_num⟩, p := 247651, hp := Block21760.hp247651, r := 61320, t := 54496, hrt := by decide, hc1 := Block21760.hc1247651, hpExp := Block21760.hpExp247651, ht := by decide },
  { original := ⟨21866, by norm_num⟩, p := 247691, hp := Block21760.hp247691, r := 183862, t := 141654, hrt := by decide, hc1 := Block21760.hc1247691, hpExp := Block21760.hpExp247691, ht := by decide },
  { original := ⟨21867, by norm_num⟩, p := 247693, hp := Block21760.hp247693, r := 158552, t := 119048, hrt := by decide, hc1 := Block21760.hc1247693, hpExp := Block21760.hpExp247693, ht := by decide },
  { original := ⟨21868, by norm_num⟩, p := 247711, hp := Block21760.hp247711, r := 159341, t := 214584, hrt := by decide, hc1 := Block21760.hc1247711, hpExp := Block21760.hpExp247711, ht := by decide },
  { original := ⟨21869, by norm_num⟩, p := 247717, hp := Block21760.hp247717, r := 8265, t := 200389, hrt := by decide, hc1 := Block21760.hc1247717, hpExp := Block21760.hpExp247717, ht := by decide },
  { original := ⟨21870, by norm_num⟩, p := 247717, hp := Block21760.hp247717, r := 51710, t := 152271, hrt := by decide, hc1 := Block21760.hc1247717, hpExp := Block21760.hpExp247717, ht := by decide },
  { original := ⟨21871, by norm_num⟩, p := 247717, hp := Block21760.hp247717, r := 214445, t := 142774, hrt := by decide, hc1 := Block21760.hc1247717, hpExp := Block21760.hpExp247717, ht := by decide },
  { original := ⟨21872, by norm_num⟩, p := 247729, hp := Block21760.hp247729, r := 118254, t := 24461, hrt := by decide, hc1 := Block21760.hc1247729, hpExp := Block21760.hpExp247729, ht := by decide },
  { original := ⟨21873, by norm_num⟩, p := 247759, hp := Block21760.hp247759, r := 122574, t := 195012, hrt := by decide, hc1 := Block21760.hc1247759, hpExp := Block21760.hpExp247759, ht := by decide },
  { original := ⟨21874, by norm_num⟩, p := 247769, hp := Block21760.hp247769, r := 102814, t := 123025, hrt := by decide, hc1 := Block21760.hc1247769, hpExp := Block21760.hpExp247769, ht := by decide },
  { original := ⟨21875, by norm_num⟩, p := 247771, hp := Block21760.hp247771, r := 16315, t := 18571, hrt := by decide, hc1 := Block21760.hc1247771, hpExp := Block21760.hpExp247771, ht := by decide },
  { original := ⟨21876, by norm_num⟩, p := 247771, hp := Block21760.hp247771, r := 129973, t := 35201, hrt := by decide, hc1 := Block21760.hc1247771, hpExp := Block21760.hpExp247771, ht := by decide },
  { original := ⟨21877, by norm_num⟩, p := 247771, hp := Block21760.hp247771, r := 222051, t := 193999, hrt := by decide, hc1 := Block21760.hc1247771, hpExp := Block21760.hpExp247771, ht := by decide },
  { original := ⟨21878, by norm_num⟩, p := 247781, hp := Block21760.hp247781, r := 58787, t := 32803, hrt := by decide, hc1 := Block21760.hc1247781, hpExp := Block21760.hpExp247781, ht := by decide },
  { original := ⟨21879, by norm_num⟩, p := 247799, hp := Block21760.hp247799, r := 243800, t := 166623, hrt := by decide, hc1 := Block21760.hc1247799, hpExp := Block21760.hpExp247799, ht := by decide },
  { original := ⟨21880, by norm_num⟩, p := 247811, hp := Block21760.hp247811, r := 90712, t := 128551, hrt := by decide, hc1 := Block21760.hc1247811, hpExp := Block21760.hpExp247811, ht := by decide },
  { original := ⟨21881, by norm_num⟩, p := 247813, hp := Block21760.hp247813, r := 228596, t := 161593, hrt := by decide, hc1 := Block21760.hc1247813, hpExp := Block21760.hpExp247813, ht := by decide },
  { original := ⟨21882, by norm_num⟩, p := 247847, hp := Block21760.hp247847, r := 157185, t := 27886, hrt := by decide, hc1 := Block21760.hc1247847, hpExp := Block21760.hpExp247847, ht := by decide },
  { original := ⟨21883, by norm_num⟩, p := 247873, hp := Block21760.hp247873, r := 80770, t := 175634, hrt := by decide, hc1 := Block21760.hc1247873, hpExp := Block21760.hpExp247873, ht := by decide },
  { original := ⟨21884, by norm_num⟩, p := 247879, hp := Block21760.hp247879, r := 59388, t := 83004, hrt := by decide, hc1 := Block21760.hc1247879, hpExp := Block21760.hpExp247879, ht := by decide },
  { original := ⟨21885, by norm_num⟩, p := 247879, hp := Block21760.hp247879, r := 86204, t := 193047, hrt := by decide, hc1 := Block21760.hc1247879, hpExp := Block21760.hpExp247879, ht := by decide },
  { original := ⟨21886, by norm_num⟩, p := 247879, hp := Block21760.hp247879, r := 145672, t := 219707, hrt := by decide, hc1 := Block21760.hc1247879, hpExp := Block21760.hpExp247879, ht := by decide },
  { original := ⟨21887, by norm_num⟩, p := 247889, hp := Block21760.hp247889, r := 29450, t := 96273, hrt := by decide, hc1 := Block21760.hc1247889, hpExp := Block21760.hpExp247889, ht := by decide },
  { original := ⟨21888, by norm_num⟩, p := 247889, hp := Block21760.hp247889, r := 112313, t := 23210, hrt := by decide, hc1 := Block21760.hc1247889, hpExp := Block21760.hpExp247889, ht := by decide },
  { original := ⟨21889, by norm_num⟩, p := 247889, hp := Block21760.hp247889, r := 217662, t := 128406, hrt := by decide, hc1 := Block21760.hc1247889, hpExp := Block21760.hpExp247889, ht := by decide },
  { original := ⟨21890, by norm_num⟩, p := 247901, hp := Block21760.hp247901, r := 74477, t := 196394, hrt := by decide, hc1 := Block21760.hc1247901, hpExp := Block21760.hpExp247901, ht := by decide },
  { original := ⟨21891, by norm_num⟩, p := 247901, hp := Block21760.hp247901, r := 102908, t := 14128, hrt := by decide, hc1 := Block21760.hc1247901, hpExp := Block21760.hpExp247901, ht := by decide },
  { original := ⟨21892, by norm_num⟩, p := 247901, hp := Block21760.hp247901, r := 190989, t := 37379, hrt := by decide, hc1 := Block21760.hc1247901, hpExp := Block21760.hpExp247901, ht := by decide },
  { original := ⟨21893, by norm_num⟩, p := 247913, hp := Block21760.hp247913, r := 198179, t := 115585, hrt := by decide, hc1 := Block21760.hc1247913, hpExp := Block21760.hpExp247913, ht := by decide },
  { original := ⟨21894, by norm_num⟩, p := 247939, hp := Block21760.hp247939, r := 66587, t := 195961, hrt := by decide, hc1 := Block21760.hc1247939, hpExp := Block21760.hpExp247939, ht := by decide },
  { original := ⟨21895, by norm_num⟩, p := 247939, hp := Block21760.hp247939, r := 73106, t := 189984, hrt := by decide, hc1 := Block21760.hc1247939, hpExp := Block21760.hpExp247939, ht := by decide },
  { original := ⟨21896, by norm_num⟩, p := 247939, hp := Block21760.hp247939, r := 110596, t := 109933, hrt := by decide, hc1 := Block21760.hc1247939, hpExp := Block21760.hpExp247939, ht := by decide },
  { original := ⟨21897, by norm_num⟩, p := 247943, hp := Block21760.hp247943, r := 57550, t := 31139, hrt := by decide, hc1 := Block21760.hc1247943, hpExp := Block21760.hpExp247943, ht := by decide },
  { original := ⟨21898, by norm_num⟩, p := 247957, hp := Block21760.hp247957, r := 156460, t := 239139, hrt := by decide, hc1 := Block21760.hc1247957, hpExp := Block21760.hpExp247957, ht := by decide },
  { original := ⟨21899, by norm_num⟩, p := 247991, hp := Block21760.hp247991, r := 15557, t := 83, hrt := by decide, hc1 := Block21760.hc1247991, hpExp := Block21760.hpExp247991, ht := by decide },
  { original := ⟨21900, by norm_num⟩, p := 247991, hp := Block21760.hp247991, r := 66430, t := 101240, hrt := by decide, hc1 := Block21760.hc1247991, hpExp := Block21760.hpExp247991, ht := by decide },
  { original := ⟨21901, by norm_num⟩, p := 247991, hp := Block21760.hp247991, r := 87999, t := 146668, hrt := by decide, hc1 := Block21760.hc1247991, hpExp := Block21760.hpExp247991, ht := by decide },
  { original := ⟨21902, by norm_num⟩, p := 247999, hp := Block21760.hp247999, r := 207458, t := 179972, hrt := by decide, hc1 := Block21760.hc1247999, hpExp := Block21760.hpExp247999, ht := by decide },
  { original := ⟨21903, by norm_num⟩, p := 248021, hp := Block21760.hp248021, r := 94406, t := 166397, hrt := by decide, hc1 := Block21760.hc1248021, hpExp := Block21760.hpExp248021, ht := by decide },
  { original := ⟨21904, by norm_num⟩, p := 248041, hp := Block21760.hp248041, r := 160011, t := 26306, hrt := by decide, hc1 := Block21760.hc1248041, hpExp := Block21760.hpExp248041, ht := by decide },
  { original := ⟨21905, by norm_num⟩, p := 248071, hp := Block21760.hp248071, r := 177163, t := 53479, hrt := by decide, hc1 := Block21760.hc1248071, hpExp := Block21760.hpExp248071, ht := by decide },
  { original := ⟨21906, by norm_num⟩, p := 248077, hp := Block21760.hp248077, r := 4437, t := 98404, hrt := by decide, hc1 := Block21760.hc1248077, hpExp := Block21760.hpExp248077, ht := by decide },
  { original := ⟨21907, by norm_num⟩, p := 248089, hp := Block21760.hp248089, r := 16218, t := 14015, hrt := by decide, hc1 := Block21760.hc1248089, hpExp := Block21760.hpExp248089, ht := by decide },
  { original := ⟨21908, by norm_num⟩, p := 248099, hp := Block21760.hp248099, r := 52, t := 2386, hrt := by decide, hc1 := Block21760.hc1248099, hpExp := Block21760.hpExp248099, ht := by decide },
  { original := ⟨21909, by norm_num⟩, p := 248099, hp := Block21760.hp248099, r := 22905, t := 129646, hrt := by decide, hc1 := Block21760.hc1248099, hpExp := Block21760.hpExp248099, ht := by decide },
  { original := ⟨21910, by norm_num⟩, p := 248099, hp := Block21760.hp248099, r := 109742, t := 116067, hrt := by decide, hc1 := Block21760.hc1248099, hpExp := Block21760.hpExp248099, ht := by decide },
  { original := ⟨21911, by norm_num⟩, p := 248119, hp := Block21760.hp248119, r := 139587, t := 192441, hrt := by decide, hc1 := Block21760.hc1248119, hpExp := Block21760.hpExp248119, ht := by decide },
  { original := ⟨21912, by norm_num⟩, p := 248137, hp := Block21760.hp248137, r := 247287, t := 61223, hrt := by decide, hc1 := Block21760.hc1248137, hpExp := Block21760.hpExp248137, ht := by decide },
  { original := ⟨21913, by norm_num⟩, p := 248141, hp := Block21760.hp248141, r := 93760, t := 244753, hrt := by decide, hc1 := Block21760.hc1248141, hpExp := Block21760.hpExp248141, ht := by decide },
  { original := ⟨21914, by norm_num⟩, p := 248141, hp := Block21760.hp248141, r := 201527, t := 47045, hrt := by decide, hc1 := Block21760.hc1248141, hpExp := Block21760.hpExp248141, ht := by decide },
  { original := ⟨21915, by norm_num⟩, p := 248141, hp := Block21760.hp248141, r := 222479, t := 204484, hrt := by decide, hc1 := Block21760.hc1248141, hpExp := Block21760.hpExp248141, ht := by decide },
  { original := ⟨21916, by norm_num⟩, p := 248161, hp := Block21760.hp248161, r := 144538, t := 246934, hrt := by decide, hc1 := Block21760.hc1248161, hpExp := Block21760.hpExp248161, ht := by decide },
  { original := ⟨21917, by norm_num⟩, p := 248167, hp := Block21760.hp248167, r := 197277, t := 218317, hrt := by decide, hc1 := Block21760.hc1248167, hpExp := Block21760.hpExp248167, ht := by decide },
  { original := ⟨21918, by norm_num⟩, p := 248177, hp := Block21760.hp248177, r := 40134, t := 193889, hrt := by decide, hc1 := Block21760.hc1248177, hpExp := Block21760.hpExp248177, ht := by decide },
  { original := ⟨21919, by norm_num⟩, p := 248177, hp := Block21760.hp248177, r := 93501, t := 187123, hrt := by decide, hc1 := Block21760.hc1248177, hpExp := Block21760.hpExp248177, ht := by decide },
  { original := ⟨21920, by norm_num⟩, p := 248177, hp := Block21760.hp248177, r := 216911, t := 115342, hrt := by decide, hc1 := Block21760.hc1248177, hpExp := Block21760.hpExp248177, ht := by decide },
  { original := ⟨21921, by norm_num⟩, p := 248179, hp := Block21760.hp248179, r := 5567, t := 242432, hrt := by decide, hc1 := Block21760.hc1248179, hpExp := Block21760.hpExp248179, ht := by decide },
  { original := ⟨21922, by norm_num⟩, p := 248179, hp := Block21760.hp248179, r := 114180, t := 58093, hrt := by decide, hc1 := Block21760.hc1248179, hpExp := Block21760.hpExp248179, ht := by decide },
  { original := ⟨21923, by norm_num⟩, p := 248179, hp := Block21760.hp248179, r := 188589, t := 195833, hrt := by decide, hc1 := Block21760.hc1248179, hpExp := Block21760.hpExp248179, ht := by decide },
  { original := ⟨21924, by norm_num⟩, p := 248189, hp := Block21760.hp248189, r := 69972, t := 206868, hrt := by decide, hc1 := Block21760.hc1248189, hpExp := Block21760.hpExp248189, ht := by decide },
  { original := ⟨21925, by norm_num⟩, p := 248189, hp := Block21760.hp248189, r := 137291, t := 192501, hrt := by decide, hc1 := Block21760.hc1248189, hpExp := Block21760.hpExp248189, ht := by decide },
  { original := ⟨21926, by norm_num⟩, p := 248189, hp := Block21760.hp248189, r := 144915, t := 97009, hrt := by decide, hc1 := Block21760.hc1248189, hpExp := Block21760.hpExp248189, ht := by decide },
  { original := ⟨21927, by norm_num⟩, p := 248203, hp := Block21760.hp248203, r := 156689, t := 2989, hrt := by decide, hc1 := Block21760.hc1248203, hpExp := Block21760.hpExp248203, ht := by decide },
  { original := ⟨21928, by norm_num⟩, p := 248243, hp := Block21760.hp248243, r := 231592, t := 128578, hrt := by decide, hc1 := Block21760.hc1248243, hpExp := Block21760.hpExp248243, ht := by decide },
  { original := ⟨21929, by norm_num⟩, p := 248257, hp := Block21760.hp248257, r := 110060, t := 163715, hrt := by decide, hc1 := Block21760.hc1248257, hpExp := Block21760.hpExp248257, ht := by decide },
  { original := ⟨21930, by norm_num⟩, p := 248291, hp := Block21760.hp248291, r := 13580, t := 125305, hrt := by decide, hc1 := Block21760.hc1248291, hpExp := Block21760.hpExp248291, ht := by decide },
  { original := ⟨21931, by norm_num⟩, p := 248299, hp := Block21760.hp248299, r := 131399, t := 53048, hrt := by decide, hc1 := Block21760.hc1248299, hpExp := Block21760.hpExp248299, ht := by decide },
  { original := ⟨21932, by norm_num⟩, p := 248309, hp := Block21760.hp248309, r := 207529, t := 208596, hrt := by decide, hc1 := Block21760.hc1248309, hpExp := Block21760.hpExp248309, ht := by decide },
  { original := ⟨21933, by norm_num⟩, p := 248317, hp := Block21760.hp248317, r := 230618, t := 70379, hrt := by decide, hc1 := Block21760.hc1248317, hpExp := Block21760.hpExp248317, ht := by decide },
  { original := ⟨21934, by norm_num⟩, p := 248323, hp := Block21760.hp248323, r := 47547, t := 76972, hrt := by decide, hc1 := Block21760.hc1248323, hpExp := Block21760.hpExp248323, ht := by decide },
  { original := ⟨21935, by norm_num⟩, p := 248357, hp := Block21760.hp248357, r := 132279, t := 23518, hrt := by decide, hc1 := Block21760.hc1248357, hpExp := Block21760.hpExp248357, ht := by decide },
  { original := ⟨21936, by norm_num⟩, p := 248407, hp := Block21760.hp248407, r := 50650, t := 18868, hrt := by decide, hc1 := Block21760.hc1248407, hpExp := Block21760.hpExp248407, ht := by decide },
  { original := ⟨21937, by norm_num⟩, p := 248431, hp := Block21760.hp248431, r := 44894, t := 168140, hrt := by decide, hc1 := Block21760.hc1248431, hpExp := Block21760.hpExp248431, ht := by decide },
  { original := ⟨21938, by norm_num⟩, p := 248441, hp := Block21760.hp248441, r := 15090, t := 206217, hrt := by decide, hc1 := Block21760.hc1248441, hpExp := Block21760.hpExp248441, ht := by decide },
  { original := ⟨21939, by norm_num⟩, p := 248447, hp := Block21760.hp248447, r := 4708, t := 68974, hrt := by decide, hc1 := Block21760.hc1248447, hpExp := Block21760.hpExp248447, ht := by decide },
  { original := ⟨21940, by norm_num⟩, p := 248447, hp := Block21760.hp248447, r := 11988, t := 145375, hrt := by decide, hc1 := Block21760.hc1248447, hpExp := Block21760.hpExp248447, ht := by decide },
  { original := ⟨21941, by norm_num⟩, p := 248447, hp := Block21760.hp248447, r := 97686, t := 34098, hrt := by decide, hc1 := Block21760.hc1248447, hpExp := Block21760.hpExp248447, ht := by decide },
  { original := ⟨21942, by norm_num⟩, p := 248461, hp := Block21760.hp248461, r := 172624, t := 182691, hrt := by decide, hc1 := Block21760.hc1248461, hpExp := Block21760.hpExp248461, ht := by decide },
  { original := ⟨21943, by norm_num⟩, p := 248473, hp := Block21760.hp248473, r := 165249, t := 243724, hrt := by decide, hc1 := Block21760.hc1248473, hpExp := Block21760.hpExp248473, ht := by decide },
  { original := ⟨21944, by norm_num⟩, p := 248477, hp := Block21760.hp248477, r := 154427, t := 106820, hrt := by decide, hc1 := Block21760.hc1248477, hpExp := Block21760.hpExp248477, ht := by decide },
  { original := ⟨21945, by norm_num⟩, p := 248483, hp := Block21760.hp248483, r := 123364, t := 201324, hrt := by decide, hc1 := Block21760.hc1248483, hpExp := Block21760.hpExp248483, ht := by decide },
  { original := ⟨21946, by norm_num⟩, p := 248543, hp := Block21760.hp248543, r := 48952, t := 139836, hrt := by decide, hc1 := Block21760.hc1248543, hpExp := Block21760.hpExp248543, ht := by decide },
  { original := ⟨21947, by norm_num⟩, p := 248543, hp := Block21760.hp248543, r := 91513, t := 242396, hrt := by decide, hc1 := Block21760.hc1248543, hpExp := Block21760.hpExp248543, ht := by decide },
  { original := ⟨21948, by norm_num⟩, p := 248543, hp := Block21760.hp248543, r := 203167, t := 114854, hrt := by decide, hc1 := Block21760.hc1248543, hpExp := Block21760.hpExp248543, ht := by decide },
  { original := ⟨21949, by norm_num⟩, p := 248569, hp := Block21760.hp248569, r := 94891, t := 215469, hrt := by decide, hc1 := Block21760.hc1248569, hpExp := Block21760.hpExp248569, ht := by decide },
  { original := ⟨21950, by norm_num⟩, p := 248579, hp := Block21760.hp248579, r := 112043, t := 45185, hrt := by decide, hc1 := Block21760.hc1248579, hpExp := Block21760.hpExp248579, ht := by decide },
  { original := ⟨21951, by norm_num⟩, p := 248587, hp := Block21760.hp248587, r := 66120, t := 101270, hrt := by decide, hc1 := Block21760.hc1248587, hpExp := Block21760.hpExp248587, ht := by decide },
  { original := ⟨21952, by norm_num⟩, p := 248593, hp := Block21760.hp248593, r := 52090, t := 228904, hrt := by decide, hc1 := Block21760.hc1248593, hpExp := Block21760.hpExp248593, ht := by decide },
  { original := ⟨21953, by norm_num⟩, p := 248593, hp := Block21760.hp248593, r := 68242, t := 11129, hrt := by decide, hc1 := Block21760.hc1248593, hpExp := Block21760.hpExp248593, ht := by decide },
  { original := ⟨21954, by norm_num⟩, p := 248593, hp := Block21760.hp248593, r := 122151, t := 8560, hrt := by decide, hc1 := Block21760.hc1248593, hpExp := Block21760.hpExp248593, ht := by decide },
  { original := ⟨21955, by norm_num⟩, p := 248597, hp := Block21760.hp248597, r := 37394, t := 74106, hrt := by decide, hc1 := Block21760.hc1248597, hpExp := Block21760.hpExp248597, ht := by decide },
  { original := ⟨21956, by norm_num⟩, p := 248597, hp := Block21760.hp248597, r := 48322, t := 68656, hrt := by decide, hc1 := Block21760.hc1248597, hpExp := Block21760.hpExp248597, ht := by decide },
  { original := ⟨21957, by norm_num⟩, p := 248597, hp := Block21760.hp248597, r := 210784, t := 105835, hrt := by decide, hc1 := Block21760.hc1248597, hpExp := Block21760.hpExp248597, ht := by decide },
  { original := ⟨21958, by norm_num⟩, p := 248609, hp := Block21760.hp248609, r := 203084, t := 144424, hrt := by decide, hc1 := Block21760.hc1248609, hpExp := Block21760.hpExp248609, ht := by decide },
  { original := ⟨21959, by norm_num⟩, p := 248621, hp := Block21760.hp248621, r := 47875, t := 53508, hrt := by decide, hc1 := Block21760.hc1248621, hpExp := Block21760.hpExp248621, ht := by decide },
  { original := ⟨21960, by norm_num⟩, p := 248627, hp := Block21760.hp248627, r := 139254, t := 176868, hrt := by decide, hc1 := Block21760.hc1248627, hpExp := Block21760.hpExp248627, ht := by decide },
  { original := ⟨21961, by norm_num⟩, p := 248639, hp := Block21760.hp248639, r := 292, t := 100132, hrt := by decide, hc1 := Block21760.hc1248639, hpExp := Block21760.hpExp248639, ht := by decide },
  { original := ⟨21962, by norm_num⟩, p := 248641, hp := Block21760.hp248641, r := 33993, t := 106498, hrt := by decide, hc1 := Block21760.hc1248641, hpExp := Block21760.hpExp248641, ht := by decide },
  { original := ⟨21963, by norm_num⟩, p := 248707, hp := Block21760.hp248707, r := 40467, t := 191109, hrt := by decide, hc1 := Block21760.hc1248707, hpExp := Block21760.hpExp248707, ht := by decide },
  { original := ⟨21964, by norm_num⟩, p := 248719, hp := Block21760.hp248719, r := 111096, t := 146575, hrt := by decide, hc1 := Block21760.hc1248719, hpExp := Block21760.hpExp248719, ht := by decide },
  { original := ⟨21965, by norm_num⟩, p := 248719, hp := Block21760.hp248719, r := 200106, t := 95247, hrt := by decide, hc1 := Block21760.hc1248719, hpExp := Block21760.hpExp248719, ht := by decide },
  { original := ⟨21966, by norm_num⟩, p := 248719, hp := Block21760.hp248719, r := 215138, t := 6897, hrt := by decide, hc1 := Block21760.hc1248719, hpExp := Block21760.hpExp248719, ht := by decide },
  { original := ⟨21967, by norm_num⟩, p := 248737, hp := Block21760.hp248737, r := 42222, t := 41123, hrt := by decide, hc1 := Block21760.hc1248737, hpExp := Block21760.hpExp248737, ht := by decide },
  { original := ⟨21968, by norm_num⟩, p := 248749, hp := Block21760.hp248749, r := 19844, t := 92022, hrt := by decide, hc1 := Block21760.hc1248749, hpExp := Block21760.hpExp248749, ht := by decide },
  { original := ⟨21969, by norm_num⟩, p := 248753, hp := Block21760.hp248753, r := 70121, t := 138199, hrt := by decide, hc1 := Block21760.hc1248753, hpExp := Block21760.hpExp248753, ht := by decide },
  { original := ⟨21970, by norm_num⟩, p := 248779, hp := Block21760.hp248779, r := 83969, t := 227808, hrt := by decide, hc1 := Block21760.hc1248779, hpExp := Block21760.hpExp248779, ht := by decide },
  { original := ⟨21971, by norm_num⟩, p := 248789, hp := Block21760.hp248789, r := 1762, t := 125976, hrt := by decide, hc1 := Block21760.hc1248789, hpExp := Block21760.hpExp248789, ht := by decide },
  { original := ⟨21972, by norm_num⟩, p := 248789, hp := Block21760.hp248789, r := 42684, t := 230613, hrt := by decide, hc1 := Block21760.hc1248789, hpExp := Block21760.hpExp248789, ht := by decide },
  { original := ⟨21973, by norm_num⟩, p := 248789, hp := Block21760.hp248789, r := 231091, t := 140989, hrt := by decide, hc1 := Block21760.hc1248789, hpExp := Block21760.hpExp248789, ht := by decide },
  { original := ⟨21974, by norm_num⟩, p := 248797, hp := Block21760.hp248797, r := 88200, t := 37041, hrt := by decide, hc1 := Block21760.hc1248797, hpExp := Block21760.hpExp248797, ht := by decide },
  { original := ⟨21975, by norm_num⟩, p := 248797, hp := Block21760.hp248797, r := 160150, t := 209282, hrt := by decide, hc1 := Block21760.hc1248797, hpExp := Block21760.hpExp248797, ht := by decide },
  { original := ⟨21976, by norm_num⟩, p := 248797, hp := Block21760.hp248797, r := 239431, t := 2474, hrt := by decide, hc1 := Block21760.hc1248797, hpExp := Block21760.hpExp248797, ht := by decide },
  { original := ⟨21977, by norm_num⟩, p := 248839, hp := Block21760.hp248839, r := 45451, t := 76761, hrt := by decide, hc1 := Block21760.hc1248839, hpExp := Block21760.hpExp248839, ht := by decide },
  { original := ⟨21978, by norm_num⟩, p := 248851, hp := Block21760.hp248851, r := 107729, t := 95264, hrt := by decide, hc1 := Block21760.hc1248851, hpExp := Block21760.hpExp248851, ht := by decide },
  { original := ⟨21979, by norm_num⟩, p := 248861, hp := Block21760.hp248861, r := 205366, t := 103329, hrt := by decide, hc1 := Block21760.hc1248861, hpExp := Block21760.hpExp248861, ht := by decide },
  { original := ⟨21980, by norm_num⟩, p := 248867, hp := Block21760.hp248867, r := 113954, t := 231394, hrt := by decide, hc1 := Block21760.hc1248867, hpExp := Block21760.hpExp248867, ht := by decide },
  { original := ⟨21981, by norm_num⟩, p := 248869, hp := Block21760.hp248869, r := 21963, t := 143616, hrt := by decide, hc1 := Block21760.hc1248869, hpExp := Block21760.hpExp248869, ht := by decide },
  { original := ⟨21982, by norm_num⟩, p := 248879, hp := Block21760.hp248879, r := 128843, t := 214742, hrt := by decide, hc1 := Block21760.hc1248879, hpExp := Block21760.hpExp248879, ht := by decide },
  { original := ⟨21983, by norm_num⟩, p := 248887, hp := Block21760.hp248887, r := 195480, t := 33032, hrt := by decide, hc1 := Block21760.hc1248887, hpExp := Block21760.hpExp248887, ht := by decide },
  { original := ⟨21984, by norm_num⟩, p := 248903, hp := Block21760.hp248903, r := 92844, t := 234594, hrt := by decide, hc1 := Block21760.hc1248903, hpExp := Block21760.hpExp248903, ht := by decide },
  { original := ⟨21985, by norm_num⟩, p := 248903, hp := Block21760.hp248903, r := 214043, t := 243480, hrt := by decide, hc1 := Block21760.hc1248903, hpExp := Block21760.hpExp248903, ht := by decide },
  { original := ⟨21986, by norm_num⟩, p := 248903, hp := Block21760.hp248903, r := 237230, t := 19732, hrt := by decide, hc1 := Block21760.hc1248903, hpExp := Block21760.hpExp248903, ht := by decide },
  { original := ⟨21987, by norm_num⟩, p := 248909, hp := Block21760.hp248909, r := 183971, t := 41624, hrt := by decide, hc1 := Block21760.hc1248909, hpExp := Block21760.hpExp248909, ht := by decide },
  { original := ⟨21988, by norm_num⟩, p := 248987, hp := Block21760.hp248987, r := 130721, t := 204992, hrt := by decide, hc1 := Block21760.hc1248987, hpExp := Block21760.hpExp248987, ht := by decide },
  { original := ⟨21989, by norm_num⟩, p := 248987, hp := Block21760.hp248987, r := 153451, t := 153850, hrt := by decide, hc1 := Block21760.hc1248987, hpExp := Block21760.hpExp248987, ht := by decide },
  { original := ⟨21990, by norm_num⟩, p := 248987, hp := Block21760.hp248987, r := 188376, t := 139132, hrt := by decide, hc1 := Block21760.hc1248987, hpExp := Block21760.hpExp248987, ht := by decide },
  { original := ⟨21991, by norm_num⟩, p := 249017, hp := Block21760.hp249017, r := 44442, t := 34437, hrt := by decide, hc1 := Block21760.hc1249017, hpExp := Block21760.hpExp249017, ht := by decide },
  { original := ⟨21992, by norm_num⟩, p := 249079, hp := Block21760.hp249079, r := 110157, t := 93828, hrt := by decide, hc1 := Block21760.hc1249079, hpExp := Block21760.hpExp249079, ht := by decide },
  { original := ⟨21993, by norm_num⟩, p := 249089, hp := Block21760.hp249089, r := 55891, t := 248814, hrt := by decide, hc1 := Block21760.hc1249089, hpExp := Block21760.hpExp249089, ht := by decide },
  { original := ⟨21994, by norm_num⟩, p := 249089, hp := Block21760.hp249089, r := 223882, t := 188251, hrt := by decide, hc1 := Block21760.hc1249089, hpExp := Block21760.hpExp249089, ht := by decide },
  { original := ⟨21995, by norm_num⟩, p := 249089, hp := Block21760.hp249089, r := 224740, t := 61113, hrt := by decide, hc1 := Block21760.hc1249089, hpExp := Block21760.hpExp249089, ht := by decide },
  { original := ⟨21996, by norm_num⟩, p := 249107, hp := Block21760.hp249107, r := 73192, t := 45507, hrt := by decide, hc1 := Block21760.hc1249107, hpExp := Block21760.hpExp249107, ht := by decide },
  { original := ⟨21997, by norm_num⟩, p := 249127, hp := Block21760.hp249127, r := 53868, t := 44731, hrt := by decide, hc1 := Block21760.hc1249127, hpExp := Block21760.hpExp249127, ht := by decide },
  { original := ⟨21998, by norm_num⟩, p := 249181, hp := Block21760.hp249181, r := 23199, t := 138039, hrt := by decide, hc1 := Block21760.hc1249181, hpExp := Block21760.hpExp249181, ht := by decide },
  { original := ⟨21999, by norm_num⟩, p := 249181, hp := Block21760.hp249181, r := 81571, t := 217668, hrt := by decide, hc1 := Block21760.hc1249181, hpExp := Block21760.hpExp249181, ht := by decide },
  { original := ⟨22000, by norm_num⟩, p := 249181, hp := Block21760.hp249181, r := 182236, t := 142655, hrt := by decide, hc1 := Block21760.hc1249181, hpExp := Block21760.hpExp249181, ht := by decide },
  { original := ⟨22001, by norm_num⟩, p := 249187, hp := Block21760.hp249187, r := 191716, t := 226174, hrt := by decide, hc1 := Block21760.hc1249187, hpExp := Block21760.hpExp249187, ht := by decide },
  { original := ⟨22002, by norm_num⟩, p := 249199, hp := Block21760.hp249199, r := 221699, t := 85541, hrt := by decide, hc1 := Block21760.hc1249199, hpExp := Block21760.hpExp249199, ht := by decide },
  { original := ⟨22003, by norm_num⟩, p := 249211, hp := Block21760.hp249211, r := 173028, t := 121474, hrt := by decide, hc1 := Block21760.hc1249211, hpExp := Block21760.hpExp249211, ht := by decide },
  { original := ⟨22004, by norm_num⟩, p := 249217, hp := Block21760.hp249217, r := 7185, t := 130401, hrt := by decide, hc1 := Block21760.hc1249217, hpExp := Block21760.hpExp249217, ht := by decide },
  { original := ⟨22005, by norm_num⟩, p := 249217, hp := Block21760.hp249217, r := 41450, t := 33469, hrt := by decide, hc1 := Block21760.hc1249217, hpExp := Block21760.hpExp249217, ht := by decide },
  { original := ⟨22006, by norm_num⟩, p := 249217, hp := Block21760.hp249217, r := 100320, t := 85347, hrt := by decide, hc1 := Block21760.hc1249217, hpExp := Block21760.hpExp249217, ht := by decide },
  { original := ⟨22007, by norm_num⟩, p := 249233, hp := Block21760.hp249233, r := 1292, t := 113569, hrt := by decide, hc1 := Block21760.hc1249233, hpExp := Block21760.hpExp249233, ht := by decide },
  { original := ⟨22008, by norm_num⟩, p := 249253, hp := Block21760.hp249253, r := 233650, t := 126198, hrt := by decide, hc1 := Block21760.hc1249253, hpExp := Block21760.hpExp249253, ht := by decide },
  { original := ⟨22009, by norm_num⟩, p := 249257, hp := Block21760.hp249257, r := 58344, t := 121810, hrt := by decide, hc1 := Block21760.hc1249257, hpExp := Block21760.hpExp249257, ht := by decide },
  { original := ⟨22010, by norm_num⟩, p := 249257, hp := Block21760.hp249257, r := 144062, t := 168496, hrt := by decide, hc1 := Block21760.hc1249257, hpExp := Block21760.hpExp249257, ht := by decide },
  { original := ⟨22011, by norm_num⟩, p := 249257, hp := Block21760.hp249257, r := 222592, t := 208208, hrt := by decide, hc1 := Block21760.hc1249257, hpExp := Block21760.hpExp249257, ht := by decide },
  { original := ⟨22012, by norm_num⟩, p := 249329, hp := Block21760.hp249329, r := 66100, t := 114243, hrt := by decide, hc1 := Block21760.hc1249329, hpExp := Block21760.hpExp249329, ht := by decide },
  { original := ⟨22013, by norm_num⟩, p := 249341, hp := Block21760.hp249341, r := 80165, t := 152598, hrt := by decide, hc1 := Block21760.hc1249341, hpExp := Block21760.hpExp249341, ht := by decide },
  { original := ⟨22014, by norm_num⟩, p := 249367, hp := Block21760.hp249367, r := 211374, t := 32775, hrt := by decide, hc1 := Block21760.hc1249367, hpExp := Block21760.hpExp249367, ht := by decide },
  { original := ⟨22015, by norm_num⟩, p := 249377, hp := Block21760.hp249377, r := 94072, t := 78237, hrt := by decide, hc1 := Block21760.hc1249377, hpExp := Block21760.hpExp249377, ht := by decide },
  { original := ⟨22016, by norm_num⟩, p := 249383, hp := Block21760.hp249383, r := 179166, t := 93399, hrt := by decide, hc1 := Block21760.hc1249383, hpExp := Block21760.hpExp249383, ht := by decide },
  { original := ⟨22017, by norm_num⟩, p := 249419, hp := Block21760.hp249419, r := 70523, t := 41262, hrt := by decide, hc1 := Block21760.hc1249419, hpExp := Block21760.hpExp249419, ht := by decide },
  { original := ⟨22018, by norm_num⟩, p := 249421, hp := Block21760.hp249421, r := 231204, t := 232274, hrt := by decide, hc1 := Block21760.hc1249421, hpExp := Block21760.hpExp249421, ht := by decide },
  { original := ⟨22019, by norm_num⟩, p := 249427, hp := Block21760.hp249427, r := 8163, t := 111399, hrt := by decide, hc1 := Block21760.hc1249427, hpExp := Block21760.hpExp249427, ht := by decide },
  { original := ⟨22020, by norm_num⟩, p := 249427, hp := Block21760.hp249427, r := 86281, t := 129740, hrt := by decide, hc1 := Block21760.hc1249427, hpExp := Block21760.hpExp249427, ht := by decide },
  { original := ⟨22021, by norm_num⟩, p := 249427, hp := Block21760.hp249427, r := 123305, t := 8288, hrt := by decide, hc1 := Block21760.hc1249427, hpExp := Block21760.hpExp249427, ht := by decide },
  { original := ⟨22022, by norm_num⟩, p := 249449, hp := Block21760.hp249449, r := 4270, t := 58480, hrt := by decide, hc1 := Block21760.hc1249449, hpExp := Block21760.hpExp249449, ht := by decide },
  { original := ⟨22023, by norm_num⟩, p := 249463, hp := Block21760.hp249463, r := 46461, t := 228927, hrt := by decide, hc1 := Block21760.hc1249463, hpExp := Block21760.hpExp249463, ht := by decide },
  { original := ⟨22024, by norm_num⟩, p := 249499, hp := Block21760.hp249499, r := 105804, t := 226672, hrt := by decide, hc1 := Block21760.hc1249499, hpExp := Block21760.hpExp249499, ht := by decide },
  { original := ⟨22025, by norm_num⟩, p := 249499, hp := Block21760.hp249499, r := 175724, t := 132327, hrt := by decide, hc1 := Block21760.hc1249499, hpExp := Block21760.hpExp249499, ht := by decide },
  { original := ⟨22026, by norm_num⟩, p := 249499, hp := Block21760.hp249499, r := 182970, t := 139999, hrt := by decide, hc1 := Block21760.hc1249499, hpExp := Block21760.hpExp249499, ht := by decide },
  { original := ⟨22027, by norm_num⟩, p := 249503, hp := Block21760.hp249503, r := 43348, t := 28516, hrt := by decide, hc1 := Block21760.hc1249503, hpExp := Block21760.hpExp249503, ht := by decide },
  { original := ⟨22028, by norm_num⟩, p := 249517, hp := Block21760.hp249517, r := 209246, t := 184276, hrt := by decide, hc1 := Block21760.hc1249517, hpExp := Block21760.hpExp249517, ht := by decide },
  { original := ⟨22029, by norm_num⟩, p := 249517, hp := Block21760.hp249517, r := 232269, t := 137148, hrt := by decide, hc1 := Block21760.hc1249517, hpExp := Block21760.hpExp249517, ht := by decide },
  { original := ⟨22030, by norm_num⟩, p := 249517, hp := Block21760.hp249517, r := 238350, t := 177610, hrt := by decide, hc1 := Block21760.hc1249517, hpExp := Block21760.hpExp249517, ht := by decide },
  { original := ⟨22031, by norm_num⟩, p := 249521, hp := Block21760.hp249521, r := 179224, t := 54947, hrt := by decide, hc1 := Block21760.hc1249521, hpExp := Block21760.hpExp249521, ht := by decide },
  { original := ⟨22032, by norm_num⟩, p := 249521, hp := Block21760.hp249521, r := 199269, t := 190387, hrt := by decide, hc1 := Block21760.hc1249521, hpExp := Block21760.hpExp249521, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime21760 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert21760 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert21760_original : CertSeq 21760 cert21760 := by intro i; fin_cases i <;> rfl

theorem cert21760_rawRoot (i : Fin 256) : rawEval (cert21760 i).p (cert21760 i).r = 0 := by
  exact cert_rawRoot (cert21760 i)

@[simp] theorem prime21760_absNorm (i : Fin 256) :
    (prime21760 i).asIdeal.absNorm = (cert21760 i).p := by
  simp [prime21760]

@[simp] theorem prime21760_inertiaDeg (i : Fin 256) :
    (prime21760 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime21760]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert21760_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert21760_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime21760_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime21760_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
