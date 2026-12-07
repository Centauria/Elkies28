import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block35840
theorem hp426787 : Nat.Prime 426787 := by norm_num
theorem hc1426787 : (K28Cubic.c1 : ZMod 426787) ≠ 0 := by decide
theorem hpExp426787 : ¬ 426787 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 426787 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp426799 : Nat.Prime 426799 := by norm_num
theorem hc1426799 : (K28Cubic.c1 : ZMod 426799) ≠ 0 := by decide
theorem hpExp426799 : ¬ 426799 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 426799 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp426859 : Nat.Prime 426859 := by norm_num
theorem hc1426859 : (K28Cubic.c1 : ZMod 426859) ≠ 0 := by decide
theorem hpExp426859 : ¬ 426859 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 426859 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp426863 : Nat.Prime 426863 := by norm_num
theorem hc1426863 : (K28Cubic.c1 : ZMod 426863) ≠ 0 := by decide
theorem hpExp426863 : ¬ 426863 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 426863 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp426889 : Nat.Prime 426889 := by norm_num
theorem hc1426889 : (K28Cubic.c1 : ZMod 426889) ≠ 0 := by decide
theorem hpExp426889 : ¬ 426889 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 426889 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp426893 : Nat.Prime 426893 := by norm_num
theorem hc1426893 : (K28Cubic.c1 : ZMod 426893) ≠ 0 := by decide
theorem hpExp426893 : ¬ 426893 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 426893 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp426919 : Nat.Prime 426919 := by norm_num
theorem hc1426919 : (K28Cubic.c1 : ZMod 426919) ≠ 0 := by decide
theorem hpExp426919 : ¬ 426919 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 426919 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp426973 : Nat.Prime 426973 := by norm_num
theorem hc1426973 : (K28Cubic.c1 : ZMod 426973) ≠ 0 := by decide
theorem hpExp426973 : ¬ 426973 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 426973 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp426997 : Nat.Prime 426997 := by norm_num
theorem hc1426997 : (K28Cubic.c1 : ZMod 426997) ≠ 0 := by decide
theorem hpExp426997 : ¬ 426997 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 426997 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp427001 : Nat.Prime 427001 := by norm_num
theorem hc1427001 : (K28Cubic.c1 : ZMod 427001) ≠ 0 := by decide
theorem hpExp427001 : ¬ 427001 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 427001 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp427013 : Nat.Prime 427013 := by norm_num
theorem hc1427013 : (K28Cubic.c1 : ZMod 427013) ≠ 0 := by decide
theorem hpExp427013 : ¬ 427013 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 427013 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp427039 : Nat.Prime 427039 := by norm_num
theorem hc1427039 : (K28Cubic.c1 : ZMod 427039) ≠ 0 := by decide
theorem hpExp427039 : ¬ 427039 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 427039 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp427067 : Nat.Prime 427067 := by norm_num
theorem hc1427067 : (K28Cubic.c1 : ZMod 427067) ≠ 0 := by decide
theorem hpExp427067 : ¬ 427067 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 427067 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp427069 : Nat.Prime 427069 := by norm_num
theorem hc1427069 : (K28Cubic.c1 : ZMod 427069) ≠ 0 := by decide
theorem hpExp427069 : ¬ 427069 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 427069 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp427073 : Nat.Prime 427073 := by norm_num
theorem hc1427073 : (K28Cubic.c1 : ZMod 427073) ≠ 0 := by decide
theorem hpExp427073 : ¬ 427073 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 427073 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp427079 : Nat.Prime 427079 := by norm_num
theorem hc1427079 : (K28Cubic.c1 : ZMod 427079) ≠ 0 := by decide
theorem hpExp427079 : ¬ 427079 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 427079 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp427103 : Nat.Prime 427103 := by norm_num
theorem hc1427103 : (K28Cubic.c1 : ZMod 427103) ≠ 0 := by decide
theorem hpExp427103 : ¬ 427103 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 427103 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp427117 : Nat.Prime 427117 := by norm_num
theorem hc1427117 : (K28Cubic.c1 : ZMod 427117) ≠ 0 := by decide
theorem hpExp427117 : ¬ 427117 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 427117 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp427169 : Nat.Prime 427169 := by norm_num
theorem hc1427169 : (K28Cubic.c1 : ZMod 427169) ≠ 0 := by decide
theorem hpExp427169 : ¬ 427169 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 427169 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp427237 : Nat.Prime 427237 := by norm_num
theorem hc1427237 : (K28Cubic.c1 : ZMod 427237) ≠ 0 := by decide
theorem hpExp427237 : ¬ 427237 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 427237 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp427241 : Nat.Prime 427241 := by norm_num
theorem hc1427241 : (K28Cubic.c1 : ZMod 427241) ≠ 0 := by decide
theorem hpExp427241 : ¬ 427241 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 427241 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp427243 : Nat.Prime 427243 := by norm_num
theorem hc1427243 : (K28Cubic.c1 : ZMod 427243) ≠ 0 := by decide
theorem hpExp427243 : ¬ 427243 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 427243 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp427247 : Nat.Prime 427247 := by norm_num
theorem hc1427247 : (K28Cubic.c1 : ZMod 427247) ≠ 0 := by decide
theorem hpExp427247 : ¬ 427247 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 427247 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp427249 : Nat.Prime 427249 := by norm_num
theorem hc1427249 : (K28Cubic.c1 : ZMod 427249) ≠ 0 := by decide
theorem hpExp427249 : ¬ 427249 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 427249 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp427279 : Nat.Prime 427279 := by norm_num
theorem hc1427279 : (K28Cubic.c1 : ZMod 427279) ≠ 0 := by decide
theorem hpExp427279 : ¬ 427279 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 427279 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp427283 : Nat.Prime 427283 := by norm_num
theorem hc1427283 : (K28Cubic.c1 : ZMod 427283) ≠ 0 := by decide
theorem hpExp427283 : ¬ 427283 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 427283 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp427307 : Nat.Prime 427307 := by norm_num
theorem hc1427307 : (K28Cubic.c1 : ZMod 427307) ≠ 0 := by decide
theorem hpExp427307 : ¬ 427307 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 427307 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp427327 : Nat.Prime 427327 := by norm_num
theorem hc1427327 : (K28Cubic.c1 : ZMod 427327) ≠ 0 := by decide
theorem hpExp427327 : ¬ 427327 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 427327 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp427333 : Nat.Prime 427333 := by norm_num
theorem hc1427333 : (K28Cubic.c1 : ZMod 427333) ≠ 0 := by decide
theorem hpExp427333 : ¬ 427333 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 427333 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp427351 : Nat.Prime 427351 := by norm_num
theorem hc1427351 : (K28Cubic.c1 : ZMod 427351) ≠ 0 := by decide
theorem hpExp427351 : ¬ 427351 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 427351 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp427369 : Nat.Prime 427369 := by norm_num
theorem hc1427369 : (K28Cubic.c1 : ZMod 427369) ≠ 0 := by decide
theorem hpExp427369 : ¬ 427369 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 427369 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp427381 : Nat.Prime 427381 := by norm_num
theorem hc1427381 : (K28Cubic.c1 : ZMod 427381) ≠ 0 := by decide
theorem hpExp427381 : ¬ 427381 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 427381 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp427417 : Nat.Prime 427417 := by norm_num
theorem hc1427417 : (K28Cubic.c1 : ZMod 427417) ≠ 0 := by decide
theorem hpExp427417 : ¬ 427417 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 427417 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp427421 : Nat.Prime 427421 := by norm_num
theorem hc1427421 : (K28Cubic.c1 : ZMod 427421) ≠ 0 := by decide
theorem hpExp427421 : ¬ 427421 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 427421 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp427429 : Nat.Prime 427429 := by norm_num
theorem hc1427429 : (K28Cubic.c1 : ZMod 427429) ≠ 0 := by decide
theorem hpExp427429 : ¬ 427429 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 427429 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp427433 : Nat.Prime 427433 := by norm_num
theorem hc1427433 : (K28Cubic.c1 : ZMod 427433) ≠ 0 := by decide
theorem hpExp427433 : ¬ 427433 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 427433 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp427439 : Nat.Prime 427439 := by norm_num
theorem hc1427439 : (K28Cubic.c1 : ZMod 427439) ≠ 0 := by decide
theorem hpExp427439 : ¬ 427439 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 427439 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp427451 : Nat.Prime 427451 := by norm_num
theorem hc1427451 : (K28Cubic.c1 : ZMod 427451) ≠ 0 := by decide
theorem hpExp427451 : ¬ 427451 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 427451 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp427477 : Nat.Prime 427477 := by norm_num
theorem hc1427477 : (K28Cubic.c1 : ZMod 427477) ≠ 0 := by decide
theorem hpExp427477 : ¬ 427477 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 427477 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp427517 : Nat.Prime 427517 := by norm_num
theorem hc1427517 : (K28Cubic.c1 : ZMod 427517) ≠ 0 := by decide
theorem hpExp427517 : ¬ 427517 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 427517 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp427523 : Nat.Prime 427523 := by norm_num
theorem hc1427523 : (K28Cubic.c1 : ZMod 427523) ≠ 0 := by decide
theorem hpExp427523 : ¬ 427523 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 427523 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp427529 : Nat.Prime 427529 := by norm_num
theorem hc1427529 : (K28Cubic.c1 : ZMod 427529) ≠ 0 := by decide
theorem hpExp427529 : ¬ 427529 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 427529 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp427541 : Nat.Prime 427541 := by norm_num
theorem hc1427541 : (K28Cubic.c1 : ZMod 427541) ≠ 0 := by decide
theorem hpExp427541 : ¬ 427541 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 427541 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp427591 : Nat.Prime 427591 := by norm_num
theorem hc1427591 : (K28Cubic.c1 : ZMod 427591) ≠ 0 := by decide
theorem hpExp427591 : ¬ 427591 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 427591 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp427597 : Nat.Prime 427597 := by norm_num
theorem hc1427597 : (K28Cubic.c1 : ZMod 427597) ≠ 0 := by decide
theorem hpExp427597 : ¬ 427597 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 427597 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp427681 : Nat.Prime 427681 := by norm_num
theorem hc1427681 : (K28Cubic.c1 : ZMod 427681) ≠ 0 := by decide
theorem hpExp427681 : ¬ 427681 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 427681 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp427711 : Nat.Prime 427711 := by norm_num
theorem hc1427711 : (K28Cubic.c1 : ZMod 427711) ≠ 0 := by decide
theorem hpExp427711 : ¬ 427711 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 427711 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp427717 : Nat.Prime 427717 := by norm_num
theorem hc1427717 : (K28Cubic.c1 : ZMod 427717) ≠ 0 := by decide
theorem hpExp427717 : ¬ 427717 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 427717 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp427723 : Nat.Prime 427723 := by norm_num
theorem hc1427723 : (K28Cubic.c1 : ZMod 427723) ≠ 0 := by decide
theorem hpExp427723 : ¬ 427723 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 427723 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp427733 : Nat.Prime 427733 := by norm_num
theorem hc1427733 : (K28Cubic.c1 : ZMod 427733) ≠ 0 := by decide
theorem hpExp427733 : ¬ 427733 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 427733 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp427781 : Nat.Prime 427781 := by norm_num
theorem hc1427781 : (K28Cubic.c1 : ZMod 427781) ≠ 0 := by decide
theorem hpExp427781 : ¬ 427781 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 427781 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp427787 : Nat.Prime 427787 := by norm_num
theorem hc1427787 : (K28Cubic.c1 : ZMod 427787) ≠ 0 := by decide
theorem hpExp427787 : ¬ 427787 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 427787 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp427813 : Nat.Prime 427813 := by norm_num
theorem hc1427813 : (K28Cubic.c1 : ZMod 427813) ≠ 0 := by decide
theorem hpExp427813 : ¬ 427813 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 427813 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp427859 : Nat.Prime 427859 := by norm_num
theorem hc1427859 : (K28Cubic.c1 : ZMod 427859) ≠ 0 := by decide
theorem hpExp427859 : ¬ 427859 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 427859 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp427879 : Nat.Prime 427879 := by norm_num
theorem hc1427879 : (K28Cubic.c1 : ZMod 427879) ≠ 0 := by decide
theorem hpExp427879 : ¬ 427879 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 427879 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp427883 : Nat.Prime 427883 := by norm_num
theorem hc1427883 : (K28Cubic.c1 : ZMod 427883) ≠ 0 := by decide
theorem hpExp427883 : ¬ 427883 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 427883 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp427913 : Nat.Prime 427913 := by norm_num
theorem hc1427913 : (K28Cubic.c1 : ZMod 427913) ≠ 0 := by decide
theorem hpExp427913 : ¬ 427913 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 427913 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp427939 : Nat.Prime 427939 := by norm_num
theorem hc1427939 : (K28Cubic.c1 : ZMod 427939) ≠ 0 := by decide
theorem hpExp427939 : ¬ 427939 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 427939 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp427949 : Nat.Prime 427949 := by norm_num
theorem hc1427949 : (K28Cubic.c1 : ZMod 427949) ≠ 0 := by decide
theorem hpExp427949 : ¬ 427949 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 427949 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp427967 : Nat.Prime 427967 := by norm_num
theorem hc1427967 : (K28Cubic.c1 : ZMod 427967) ≠ 0 := by decide
theorem hpExp427967 : ¬ 427967 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 427967 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp427969 : Nat.Prime 427969 := by norm_num
theorem hc1427969 : (K28Cubic.c1 : ZMod 427969) ≠ 0 := by decide
theorem hpExp427969 : ¬ 427969 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 427969 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp427991 : Nat.Prime 427991 := by norm_num
theorem hc1427991 : (K28Cubic.c1 : ZMod 427991) ≠ 0 := by decide
theorem hpExp427991 : ¬ 427991 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 427991 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp427993 : Nat.Prime 427993 := by norm_num
theorem hc1427993 : (K28Cubic.c1 : ZMod 427993) ≠ 0 := by decide
theorem hpExp427993 : ¬ 427993 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 427993 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp427997 : Nat.Prime 427997 := by norm_num
theorem hc1427997 : (K28Cubic.c1 : ZMod 427997) ≠ 0 := by decide
theorem hpExp427997 : ¬ 427997 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 427997 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp428033 : Nat.Prime 428033 := by norm_num
theorem hc1428033 : (K28Cubic.c1 : ZMod 428033) ≠ 0 := by decide
theorem hpExp428033 : ¬ 428033 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 428033 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp428039 : Nat.Prime 428039 := by norm_num
theorem hc1428039 : (K28Cubic.c1 : ZMod 428039) ≠ 0 := by decide
theorem hpExp428039 : ¬ 428039 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 428039 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp428041 : Nat.Prime 428041 := by norm_num
theorem hc1428041 : (K28Cubic.c1 : ZMod 428041) ≠ 0 := by decide
theorem hpExp428041 : ¬ 428041 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 428041 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp428093 : Nat.Prime 428093 := by norm_num
theorem hc1428093 : (K28Cubic.c1 : ZMod 428093) ≠ 0 := by decide
theorem hpExp428093 : ¬ 428093 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 428093 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp428143 : Nat.Prime 428143 := by norm_num
theorem hc1428143 : (K28Cubic.c1 : ZMod 428143) ≠ 0 := by decide
theorem hpExp428143 : ¬ 428143 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 428143 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp428147 : Nat.Prime 428147 := by norm_num
theorem hc1428147 : (K28Cubic.c1 : ZMod 428147) ≠ 0 := by decide
theorem hpExp428147 : ¬ 428147 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 428147 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp428149 : Nat.Prime 428149 := by norm_num
theorem hc1428149 : (K28Cubic.c1 : ZMod 428149) ≠ 0 := by decide
theorem hpExp428149 : ¬ 428149 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 428149 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp428161 : Nat.Prime 428161 := by norm_num
theorem hc1428161 : (K28Cubic.c1 : ZMod 428161) ≠ 0 := by decide
theorem hpExp428161 : ¬ 428161 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 428161 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp428173 : Nat.Prime 428173 := by norm_num
theorem hc1428173 : (K28Cubic.c1 : ZMod 428173) ≠ 0 := by decide
theorem hpExp428173 : ¬ 428173 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 428173 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp428177 : Nat.Prime 428177 := by norm_num
theorem hc1428177 : (K28Cubic.c1 : ZMod 428177) ≠ 0 := by decide
theorem hpExp428177 : ¬ 428177 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 428177 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp428221 : Nat.Prime 428221 := by norm_num
theorem hc1428221 : (K28Cubic.c1 : ZMod 428221) ≠ 0 := by decide
theorem hpExp428221 : ¬ 428221 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 428221 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp428227 : Nat.Prime 428227 := by norm_num
theorem hc1428227 : (K28Cubic.c1 : ZMod 428227) ≠ 0 := by decide
theorem hpExp428227 : ¬ 428227 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 428227 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp428231 : Nat.Prime 428231 := by norm_num
theorem hc1428231 : (K28Cubic.c1 : ZMod 428231) ≠ 0 := by decide
theorem hpExp428231 : ¬ 428231 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 428231 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp428273 : Nat.Prime 428273 := by norm_num
theorem hc1428273 : (K28Cubic.c1 : ZMod 428273) ≠ 0 := by decide
theorem hpExp428273 : ¬ 428273 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 428273 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp428297 : Nat.Prime 428297 := by norm_num
theorem hc1428297 : (K28Cubic.c1 : ZMod 428297) ≠ 0 := by decide
theorem hpExp428297 : ¬ 428297 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 428297 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp428299 : Nat.Prime 428299 := by norm_num
theorem hc1428299 : (K28Cubic.c1 : ZMod 428299) ≠ 0 := by decide
theorem hpExp428299 : ¬ 428299 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 428299 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp428303 : Nat.Prime 428303 := by norm_num
theorem hc1428303 : (K28Cubic.c1 : ZMod 428303) ≠ 0 := by decide
theorem hpExp428303 : ¬ 428303 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 428303 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp428353 : Nat.Prime 428353 := by norm_num
theorem hc1428353 : (K28Cubic.c1 : ZMod 428353) ≠ 0 := by decide
theorem hpExp428353 : ¬ 428353 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 428353 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp428369 : Nat.Prime 428369 := by norm_num
theorem hc1428369 : (K28Cubic.c1 : ZMod 428369) ≠ 0 := by decide
theorem hpExp428369 : ¬ 428369 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 428369 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp428401 : Nat.Prime 428401 := by norm_num
theorem hc1428401 : (K28Cubic.c1 : ZMod 428401) ≠ 0 := by decide
theorem hpExp428401 : ¬ 428401 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 428401 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp428411 : Nat.Prime 428411 := by norm_num
theorem hc1428411 : (K28Cubic.c1 : ZMod 428411) ≠ 0 := by decide
theorem hpExp428411 : ¬ 428411 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 428411 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp428473 : Nat.Prime 428473 := by norm_num
theorem hc1428473 : (K28Cubic.c1 : ZMod 428473) ≠ 0 := by decide
theorem hpExp428473 : ¬ 428473 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 428473 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp428489 : Nat.Prime 428489 := by norm_num
theorem hc1428489 : (K28Cubic.c1 : ZMod 428489) ≠ 0 := by decide
theorem hpExp428489 : ¬ 428489 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 428489 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp428503 : Nat.Prime 428503 := by norm_num
theorem hc1428503 : (K28Cubic.c1 : ZMod 428503) ≠ 0 := by decide
theorem hpExp428503 : ¬ 428503 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 428503 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp428531 : Nat.Prime 428531 := by norm_num
theorem hc1428531 : (K28Cubic.c1 : ZMod 428531) ≠ 0 := by decide
theorem hpExp428531 : ¬ 428531 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 428531 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp428539 : Nat.Prime 428539 := by norm_num
theorem hc1428539 : (K28Cubic.c1 : ZMod 428539) ≠ 0 := by decide
theorem hpExp428539 : ¬ 428539 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 428539 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp428557 : Nat.Prime 428557 := by norm_num
theorem hc1428557 : (K28Cubic.c1 : ZMod 428557) ≠ 0 := by decide
theorem hpExp428557 : ¬ 428557 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 428557 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp428563 : Nat.Prime 428563 := by norm_num
theorem hc1428563 : (K28Cubic.c1 : ZMod 428563) ≠ 0 := by decide
theorem hpExp428563 : ¬ 428563 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 428563 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp428579 : Nat.Prime 428579 := by norm_num
theorem hc1428579 : (K28Cubic.c1 : ZMod 428579) ≠ 0 := by decide
theorem hpExp428579 : ¬ 428579 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 428579 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp428633 : Nat.Prime 428633 := by norm_num
theorem hc1428633 : (K28Cubic.c1 : ZMod 428633) ≠ 0 := by decide
theorem hpExp428633 : ¬ 428633 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 428633 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp428657 : Nat.Prime 428657 := by norm_num
theorem hc1428657 : (K28Cubic.c1 : ZMod 428657) ≠ 0 := by decide
theorem hpExp428657 : ¬ 428657 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 428657 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp428663 : Nat.Prime 428663 := by norm_num
theorem hc1428663 : (K28Cubic.c1 : ZMod 428663) ≠ 0 := by decide
theorem hpExp428663 : ¬ 428663 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 428663 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp428671 : Nat.Prime 428671 := by norm_num
theorem hc1428671 : (K28Cubic.c1 : ZMod 428671) ≠ 0 := by decide
theorem hpExp428671 : ¬ 428671 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 428671 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp428677 : Nat.Prime 428677 := by norm_num
theorem hc1428677 : (K28Cubic.c1 : ZMod 428677) ≠ 0 := by decide
theorem hpExp428677 : ¬ 428677 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 428677 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp428683 : Nat.Prime 428683 := by norm_num
theorem hc1428683 : (K28Cubic.c1 : ZMod 428683) ≠ 0 := by decide
theorem hpExp428683 : ¬ 428683 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 428683 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp428693 : Nat.Prime 428693 := by norm_num
theorem hc1428693 : (K28Cubic.c1 : ZMod 428693) ≠ 0 := by decide
theorem hpExp428693 : ¬ 428693 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 428693 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp428731 : Nat.Prime 428731 := by norm_num
theorem hc1428731 : (K28Cubic.c1 : ZMod 428731) ≠ 0 := by decide
theorem hpExp428731 : ¬ 428731 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 428731 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp428741 : Nat.Prime 428741 := by norm_num
theorem hc1428741 : (K28Cubic.c1 : ZMod 428741) ≠ 0 := by decide
theorem hpExp428741 : ¬ 428741 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 428741 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp428777 : Nat.Prime 428777 := by norm_num
theorem hc1428777 : (K28Cubic.c1 : ZMod 428777) ≠ 0 := by decide
theorem hpExp428777 : ¬ 428777 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 428777 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp428807 : Nat.Prime 428807 := by norm_num
theorem hc1428807 : (K28Cubic.c1 : ZMod 428807) ≠ 0 := by decide
theorem hpExp428807 : ¬ 428807 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 428807 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp428809 : Nat.Prime 428809 := by norm_num
theorem hc1428809 : (K28Cubic.c1 : ZMod 428809) ≠ 0 := by decide
theorem hpExp428809 : ¬ 428809 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 428809 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp428833 : Nat.Prime 428833 := by norm_num
theorem hc1428833 : (K28Cubic.c1 : ZMod 428833) ≠ 0 := by decide
theorem hpExp428833 : ¬ 428833 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 428833 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp428851 : Nat.Prime 428851 := by norm_num
theorem hc1428851 : (K28Cubic.c1 : ZMod 428851) ≠ 0 := by decide
theorem hpExp428851 : ¬ 428851 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 428851 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp428873 : Nat.Prime 428873 := by norm_num
theorem hc1428873 : (K28Cubic.c1 : ZMod 428873) ≠ 0 := by decide
theorem hpExp428873 : ¬ 428873 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 428873 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp428899 : Nat.Prime 428899 := by norm_num
theorem hc1428899 : (K28Cubic.c1 : ZMod 428899) ≠ 0 := by decide
theorem hpExp428899 : ¬ 428899 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 428899 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp428957 : Nat.Prime 428957 := by norm_num
theorem hc1428957 : (K28Cubic.c1 : ZMod 428957) ≠ 0 := by decide
theorem hpExp428957 : ¬ 428957 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 428957 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp428977 : Nat.Prime 428977 := by norm_num
theorem hc1428977 : (K28Cubic.c1 : ZMod 428977) ≠ 0 := by decide
theorem hpExp428977 : ¬ 428977 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 428977 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp429017 : Nat.Prime 429017 := by norm_num
theorem hc1429017 : (K28Cubic.c1 : ZMod 429017) ≠ 0 := by decide
theorem hpExp429017 : ¬ 429017 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 429017 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp429043 : Nat.Prime 429043 := by norm_num
theorem hc1429043 : (K28Cubic.c1 : ZMod 429043) ≠ 0 := by decide
theorem hpExp429043 : ¬ 429043 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 429043 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp429083 : Nat.Prime 429083 := by norm_num
theorem hc1429083 : (K28Cubic.c1 : ZMod 429083) ≠ 0 := by decide
theorem hpExp429083 : ¬ 429083 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 429083 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp429101 : Nat.Prime 429101 := by norm_num
theorem hc1429101 : (K28Cubic.c1 : ZMod 429101) ≠ 0 := by decide
theorem hpExp429101 : ¬ 429101 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 429101 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp429109 : Nat.Prime 429109 := by norm_num
theorem hc1429109 : (K28Cubic.c1 : ZMod 429109) ≠ 0 := by decide
theorem hpExp429109 : ¬ 429109 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 429109 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp429119 : Nat.Prime 429119 := by norm_num
theorem hc1429119 : (K28Cubic.c1 : ZMod 429119) ≠ 0 := by decide
theorem hpExp429119 : ¬ 429119 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 429119 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp429127 : Nat.Prime 429127 := by norm_num
theorem hc1429127 : (K28Cubic.c1 : ZMod 429127) ≠ 0 := by decide
theorem hpExp429127 : ¬ 429127 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 429127 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp429137 : Nat.Prime 429137 := by norm_num
theorem hc1429137 : (K28Cubic.c1 : ZMod 429137) ≠ 0 := by decide
theorem hpExp429137 : ¬ 429137 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 429137 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp429161 : Nat.Prime 429161 := by norm_num
theorem hc1429161 : (K28Cubic.c1 : ZMod 429161) ≠ 0 := by decide
theorem hpExp429161 : ¬ 429161 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 429161 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp429181 : Nat.Prime 429181 := by norm_num
theorem hc1429181 : (K28Cubic.c1 : ZMod 429181) ≠ 0 := by decide
theorem hpExp429181 : ¬ 429181 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 429181 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp429197 : Nat.Prime 429197 := by norm_num
theorem hc1429197 : (K28Cubic.c1 : ZMod 429197) ≠ 0 := by decide
theorem hpExp429197 : ¬ 429197 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 429197 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp429217 : Nat.Prime 429217 := by norm_num
theorem hc1429217 : (K28Cubic.c1 : ZMod 429217) ≠ 0 := by decide
theorem hpExp429217 : ¬ 429217 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 429217 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp429223 : Nat.Prime 429223 := by norm_num
theorem hc1429223 : (K28Cubic.c1 : ZMod 429223) ≠ 0 := by decide
theorem hpExp429223 : ¬ 429223 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 429223 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp429227 : Nat.Prime 429227 := by norm_num
theorem hc1429227 : (K28Cubic.c1 : ZMod 429227) ≠ 0 := by decide
theorem hpExp429227 : ¬ 429227 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 429227 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp429259 : Nat.Prime 429259 := by norm_num
theorem hc1429259 : (K28Cubic.c1 : ZMod 429259) ≠ 0 := by decide
theorem hpExp429259 : ¬ 429259 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 429259 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp429271 : Nat.Prime 429271 := by norm_num
theorem hc1429271 : (K28Cubic.c1 : ZMod 429271) ≠ 0 := by decide
theorem hpExp429271 : ¬ 429271 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 429271 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp429277 : Nat.Prime 429277 := by norm_num
theorem hc1429277 : (K28Cubic.c1 : ZMod 429277) ≠ 0 := by decide
theorem hpExp429277 : ¬ 429277 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 429277 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp429283 : Nat.Prime 429283 := by norm_num
theorem hc1429283 : (K28Cubic.c1 : ZMod 429283) ≠ 0 := by decide
theorem hpExp429283 : ¬ 429283 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 429283 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp429329 : Nat.Prime 429329 := by norm_num
theorem hc1429329 : (K28Cubic.c1 : ZMod 429329) ≠ 0 := by decide
theorem hpExp429329 : ¬ 429329 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 429329 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp429347 : Nat.Prime 429347 := by norm_num
theorem hc1429347 : (K28Cubic.c1 : ZMod 429347) ≠ 0 := by decide
theorem hpExp429347 : ¬ 429347 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 429347 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp429349 : Nat.Prime 429349 := by norm_num
theorem hc1429349 : (K28Cubic.c1 : ZMod 429349) ≠ 0 := by decide
theorem hpExp429349 : ¬ 429349 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 429349 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp429361 : Nat.Prime 429361 := by norm_num
theorem hc1429361 : (K28Cubic.c1 : ZMod 429361) ≠ 0 := by decide
theorem hpExp429361 : ¬ 429361 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 429361 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp429367 : Nat.Prime 429367 := by norm_num
theorem hc1429367 : (K28Cubic.c1 : ZMod 429367) ≠ 0 := by decide
theorem hpExp429367 : ¬ 429367 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 429367 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp429389 : Nat.Prime 429389 := by norm_num
theorem hc1429389 : (K28Cubic.c1 : ZMod 429389) ≠ 0 := by decide
theorem hpExp429389 : ¬ 429389 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 429389 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp429397 : Nat.Prime 429397 := by norm_num
theorem hc1429397 : (K28Cubic.c1 : ZMod 429397) ≠ 0 := by decide
theorem hpExp429397 : ¬ 429397 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 429397 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp429413 : Nat.Prime 429413 := by norm_num
theorem hc1429413 : (K28Cubic.c1 : ZMod 429413) ≠ 0 := by decide
theorem hpExp429413 : ¬ 429413 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 429413 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp429427 : Nat.Prime 429427 := by norm_num
theorem hc1429427 : (K28Cubic.c1 : ZMod 429427) ≠ 0 := by decide
theorem hpExp429427 : ¬ 429427 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 429427 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp429431 : Nat.Prime 429431 := by norm_num
theorem hc1429431 : (K28Cubic.c1 : ZMod 429431) ≠ 0 := by decide
theorem hpExp429431 : ¬ 429431 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 429431 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp429463 : Nat.Prime 429463 := by norm_num
theorem hc1429463 : (K28Cubic.c1 : ZMod 429463) ≠ 0 := by decide
theorem hpExp429463 : ¬ 429463 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 429463 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp429467 : Nat.Prime 429467 := by norm_num
theorem hc1429467 : (K28Cubic.c1 : ZMod 429467) ≠ 0 := by decide
theorem hpExp429467 : ¬ 429467 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 429467 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp429469 : Nat.Prime 429469 := by norm_num
theorem hc1429469 : (K28Cubic.c1 : ZMod 429469) ≠ 0 := by decide
theorem hpExp429469 : ¬ 429469 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 429469 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp429487 : Nat.Prime 429487 := by norm_num
theorem hc1429487 : (K28Cubic.c1 : ZMod 429487) ≠ 0 := by decide
theorem hpExp429487 : ¬ 429487 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 429487 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp429511 : Nat.Prime 429511 := by norm_num
theorem hc1429511 : (K28Cubic.c1 : ZMod 429511) ≠ 0 := by decide
theorem hpExp429511 : ¬ 429511 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 429511 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp429547 : Nat.Prime 429547 := by norm_num
theorem hc1429547 : (K28Cubic.c1 : ZMod 429547) ≠ 0 := by decide
theorem hpExp429547 : ¬ 429547 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 429547 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp429563 : Nat.Prime 429563 := by norm_num
theorem hc1429563 : (K28Cubic.c1 : ZMod 429563) ≠ 0 := by decide
theorem hpExp429563 : ¬ 429563 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 429563 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp429599 : Nat.Prime 429599 := by norm_num
theorem hc1429599 : (K28Cubic.c1 : ZMod 429599) ≠ 0 := by decide
theorem hpExp429599 : ¬ 429599 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 429599 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp429631 : Nat.Prime 429631 := by norm_num
theorem hc1429631 : (K28Cubic.c1 : ZMod 429631) ≠ 0 := by decide
theorem hpExp429631 : ¬ 429631 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 429631 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp429643 : Nat.Prime 429643 := by norm_num
theorem hc1429643 : (K28Cubic.c1 : ZMod 429643) ≠ 0 := by decide
theorem hpExp429643 : ¬ 429643 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 429643 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp429659 : Nat.Prime 429659 := by norm_num
theorem hc1429659 : (K28Cubic.c1 : ZMod 429659) ≠ 0 := by decide
theorem hpExp429659 : ¬ 429659 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 429659 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp429673 : Nat.Prime 429673 := by norm_num
theorem hc1429673 : (K28Cubic.c1 : ZMod 429673) ≠ 0 := by decide
theorem hpExp429673 : ¬ 429673 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 429673 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp429677 : Nat.Prime 429677 := by norm_num
theorem hc1429677 : (K28Cubic.c1 : ZMod 429677) ≠ 0 := by decide
theorem hpExp429677 : ¬ 429677 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 429677 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp429679 : Nat.Prime 429679 := by norm_num
theorem hc1429679 : (K28Cubic.c1 : ZMod 429679) ≠ 0 := by decide
theorem hpExp429679 : ¬ 429679 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 429679 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp429683 : Nat.Prime 429683 := by norm_num
theorem hc1429683 : (K28Cubic.c1 : ZMod 429683) ≠ 0 := by decide
theorem hpExp429683 : ¬ 429683 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 429683 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp429701 : Nat.Prime 429701 := by norm_num
theorem hc1429701 : (K28Cubic.c1 : ZMod 429701) ≠ 0 := by decide
theorem hpExp429701 : ¬ 429701 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 429701 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp429719 : Nat.Prime 429719 := by norm_num
theorem hc1429719 : (K28Cubic.c1 : ZMod 429719) ≠ 0 := by decide
theorem hpExp429719 : ¬ 429719 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 429719 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp429731 : Nat.Prime 429731 := by norm_num
theorem hc1429731 : (K28Cubic.c1 : ZMod 429731) ≠ 0 := by decide
theorem hpExp429731 : ¬ 429731 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 429731 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp429733 : Nat.Prime 429733 := by norm_num
theorem hc1429733 : (K28Cubic.c1 : ZMod 429733) ≠ 0 := by decide
theorem hpExp429733 : ¬ 429733 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 429733 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp429773 : Nat.Prime 429773 := by norm_num
theorem hc1429773 : (K28Cubic.c1 : ZMod 429773) ≠ 0 := by decide
theorem hpExp429773 : ¬ 429773 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 429773 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp429791 : Nat.Prime 429791 := by norm_num
theorem hc1429791 : (K28Cubic.c1 : ZMod 429791) ≠ 0 := by decide
theorem hpExp429791 : ¬ 429791 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 429791 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp429797 : Nat.Prime 429797 := by norm_num
theorem hc1429797 : (K28Cubic.c1 : ZMod 429797) ≠ 0 := by decide
theorem hpExp429797 : ¬ 429797 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 429797 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp429851 : Nat.Prime 429851 := by norm_num
theorem hc1429851 : (K28Cubic.c1 : ZMod 429851) ≠ 0 := by decide
theorem hpExp429851 : ¬ 429851 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 429851 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block35840

/-- Raw-root certificates 35840 through 36095; original columns are stored explicitly. -/
def cert35840 : Fin 256 → RootCert := ![
  { original := ⟨35857, by norm_num⟩, p := 426787, hp := Block35840.hp426787, r := 295501, t := 337949, hrt := by decide, hc1 := Block35840.hc1426787, hpExp := Block35840.hpExp426787, ht := by decide },
  { original := ⟨35858, by norm_num⟩, p := 426799, hp := Block35840.hp426799, r := 102809, t := 354507, hrt := by decide, hc1 := Block35840.hc1426799, hpExp := Block35840.hpExp426799, ht := by decide },
  { original := ⟨35859, by norm_num⟩, p := 426859, hp := Block35840.hp426859, r := 79478, t := 258001, hrt := by decide, hc1 := Block35840.hc1426859, hpExp := Block35840.hpExp426859, ht := by decide },
  { original := ⟨35860, by norm_num⟩, p := 426859, hp := Block35840.hp426859, r := 312942, t := 274516, hrt := by decide, hc1 := Block35840.hc1426859, hpExp := Block35840.hpExp426859, ht := by decide },
  { original := ⟨35861, by norm_num⟩, p := 426859, hp := Block35840.hp426859, r := 372613, t := 321201, hrt := by decide, hc1 := Block35840.hc1426859, hpExp := Block35840.hpExp426859, ht := by decide },
  { original := ⟨35862, by norm_num⟩, p := 426863, hp := Block35840.hp426863, r := 343386, t := 210777, hrt := by decide, hc1 := Block35840.hc1426863, hpExp := Block35840.hpExp426863, ht := by decide },
  { original := ⟨35863, by norm_num⟩, p := 426889, hp := Block35840.hp426889, r := 83086, t := 151634, hrt := by decide, hc1 := Block35840.hc1426889, hpExp := Block35840.hpExp426889, ht := by decide },
  { original := ⟨35864, by norm_num⟩, p := 426893, hp := Block35840.hp426893, r := 63190, t := 377215, hrt := by decide, hc1 := Block35840.hc1426893, hpExp := Block35840.hpExp426893, ht := by decide },
  { original := ⟨35865, by norm_num⟩, p := 426893, hp := Block35840.hp426893, r := 139329, t := 338379, hrt := by decide, hc1 := Block35840.hc1426893, hpExp := Block35840.hpExp426893, ht := by decide },
  { original := ⟨35866, by norm_num⟩, p := 426893, hp := Block35840.hp426893, r := 155461, t := 138192, hrt := by decide, hc1 := Block35840.hc1426893, hpExp := Block35840.hpExp426893, ht := by decide },
  { original := ⟨35867, by norm_num⟩, p := 426919, hp := Block35840.hp426919, r := 285799, t := 374444, hrt := by decide, hc1 := Block35840.hc1426919, hpExp := Block35840.hpExp426919, ht := by decide },
  { original := ⟨35868, by norm_num⟩, p := 426973, hp := Block35840.hp426973, r := 39011, t := 7786, hrt := by decide, hc1 := Block35840.hc1426973, hpExp := Block35840.hpExp426973, ht := by decide },
  { original := ⟨35869, by norm_num⟩, p := 426973, hp := Block35840.hp426973, r := 216796, t := 84901, hrt := by decide, hc1 := Block35840.hc1426973, hpExp := Block35840.hpExp426973, ht := by decide },
  { original := ⟨35870, by norm_num⟩, p := 426973, hp := Block35840.hp426973, r := 327284, t := 334286, hrt := by decide, hc1 := Block35840.hc1426973, hpExp := Block35840.hpExp426973, ht := by decide },
  { original := ⟨35871, by norm_num⟩, p := 426997, hp := Block35840.hp426997, r := 359954, t := 24528, hrt := by decide, hc1 := Block35840.hc1426997, hpExp := Block35840.hpExp426997, ht := by decide },
  { original := ⟨35872, by norm_num⟩, p := 427001, hp := Block35840.hp427001, r := 278659, t := 39506, hrt := by decide, hc1 := Block35840.hc1427001, hpExp := Block35840.hpExp427001, ht := by decide },
  { original := ⟨35873, by norm_num⟩, p := 427013, hp := Block35840.hp427013, r := 240580, t := 311245, hrt := by decide, hc1 := Block35840.hc1427013, hpExp := Block35840.hpExp427013, ht := by decide },
  { original := ⟨35874, by norm_num⟩, p := 427013, hp := Block35840.hp427013, r := 364646, t := 25628, hrt := by decide, hc1 := Block35840.hc1427013, hpExp := Block35840.hpExp427013, ht := by decide },
  { original := ⟨35875, by norm_num⟩, p := 427013, hp := Block35840.hp427013, r := 382982, t := 90140, hrt := by decide, hc1 := Block35840.hc1427013, hpExp := Block35840.hpExp427013, ht := by decide },
  { original := ⟨35876, by norm_num⟩, p := 427039, hp := Block35840.hp427039, r := 406639, t := 262685, hrt := by decide, hc1 := Block35840.hc1427039, hpExp := Block35840.hpExp427039, ht := by decide },
  { original := ⟨35877, by norm_num⟩, p := 427067, hp := Block35840.hp427067, r := 369749, t := 110359, hrt := by decide, hc1 := Block35840.hc1427067, hpExp := Block35840.hpExp427067, ht := by decide },
  { original := ⟨35878, by norm_num⟩, p := 427069, hp := Block35840.hp427069, r := 271969, t := 71169, hrt := by decide, hc1 := Block35840.hc1427069, hpExp := Block35840.hpExp427069, ht := by decide },
  { original := ⟨35879, by norm_num⟩, p := 427073, hp := Block35840.hp427073, r := 384478, t := 53934, hrt := by decide, hc1 := Block35840.hc1427073, hpExp := Block35840.hpExp427073, ht := by decide },
  { original := ⟨35880, by norm_num⟩, p := 427079, hp := Block35840.hp427079, r := 106228, t := 246740, hrt := by decide, hc1 := Block35840.hc1427079, hpExp := Block35840.hpExp427079, ht := by decide },
  { original := ⟨35881, by norm_num⟩, p := 427103, hp := Block35840.hp427103, r := 37419, t := 154389, hrt := by decide, hc1 := Block35840.hc1427103, hpExp := Block35840.hpExp427103, ht := by decide },
  { original := ⟨35882, by norm_num⟩, p := 427103, hp := Block35840.hp427103, r := 80952, t := 263251, hrt := by decide, hc1 := Block35840.hc1427103, hpExp := Block35840.hpExp427103, ht := by decide },
  { original := ⟨35883, by norm_num⟩, p := 427103, hp := Block35840.hp427103, r := 127853, t := 9463, hrt := by decide, hc1 := Block35840.hc1427103, hpExp := Block35840.hpExp427103, ht := by decide },
  { original := ⟨35884, by norm_num⟩, p := 427117, hp := Block35840.hp427117, r := 148891, t := 48407, hrt := by decide, hc1 := Block35840.hc1427117, hpExp := Block35840.hpExp427117, ht := by decide },
  { original := ⟨35885, by norm_num⟩, p := 427117, hp := Block35840.hp427117, r := 227533, t := 166556, hrt := by decide, hc1 := Block35840.hc1427117, hpExp := Block35840.hpExp427117, ht := by decide },
  { original := ⟨35886, by norm_num⟩, p := 427117, hp := Block35840.hp427117, r := 318617, t := 212154, hrt := by decide, hc1 := Block35840.hc1427117, hpExp := Block35840.hpExp427117, ht := by decide },
  { original := ⟨35887, by norm_num⟩, p := 427169, hp := Block35840.hp427169, r := 25794, t := 220570, hrt := by decide, hc1 := Block35840.hc1427169, hpExp := Block35840.hpExp427169, ht := by decide },
  { original := ⟨35888, by norm_num⟩, p := 427169, hp := Block35840.hp427169, r := 388299, t := 345088, hrt := by decide, hc1 := Block35840.hc1427169, hpExp := Block35840.hpExp427169, ht := by decide },
  { original := ⟨35889, by norm_num⟩, p := 427169, hp := Block35840.hp427169, r := 411143, t := 288680, hrt := by decide, hc1 := Block35840.hc1427169, hpExp := Block35840.hpExp427169, ht := by decide },
  { original := ⟨35890, by norm_num⟩, p := 427237, hp := Block35840.hp427237, r := 230396, t := 414156, hrt := by decide, hc1 := Block35840.hc1427237, hpExp := Block35840.hpExp427237, ht := by decide },
  { original := ⟨35891, by norm_num⟩, p := 427237, hp := Block35840.hp427237, r := 379334, t := 112005, hrt := by decide, hc1 := Block35840.hc1427237, hpExp := Block35840.hpExp427237, ht := by decide },
  { original := ⟨35892, by norm_num⟩, p := 427237, hp := Block35840.hp427237, r := 412296, t := 328313, hrt := by decide, hc1 := Block35840.hc1427237, hpExp := Block35840.hpExp427237, ht := by decide },
  { original := ⟨35893, by norm_num⟩, p := 427241, hp := Block35840.hp427241, r := 50998, t := 80340, hrt := by decide, hc1 := Block35840.hc1427241, hpExp := Block35840.hpExp427241, ht := by decide },
  { original := ⟨35894, by norm_num⟩, p := 427243, hp := Block35840.hp427243, r := 210901, t := 242977, hrt := by decide, hc1 := Block35840.hc1427243, hpExp := Block35840.hpExp427243, ht := by decide },
  { original := ⟨35895, by norm_num⟩, p := 427247, hp := Block35840.hp427247, r := 144478, t := 177424, hrt := by decide, hc1 := Block35840.hc1427247, hpExp := Block35840.hpExp427247, ht := by decide },
  { original := ⟨35896, by norm_num⟩, p := 427249, hp := Block35840.hp427249, r := 354025, t := 156485, hrt := by decide, hc1 := Block35840.hc1427249, hpExp := Block35840.hpExp427249, ht := by decide },
  { original := ⟨35897, by norm_num⟩, p := 427279, hp := Block35840.hp427279, r := 33936, t := 140007, hrt := by decide, hc1 := Block35840.hc1427279, hpExp := Block35840.hpExp427279, ht := by decide },
  { original := ⟨35898, by norm_num⟩, p := 427279, hp := Block35840.hp427279, r := 37062, t := 212162, hrt := by decide, hc1 := Block35840.hc1427279, hpExp := Block35840.hpExp427279, ht := by decide },
  { original := ⟨35899, by norm_num⟩, p := 427279, hp := Block35840.hp427279, r := 284531, t := 75110, hrt := by decide, hc1 := Block35840.hc1427279, hpExp := Block35840.hpExp427279, ht := by decide },
  { original := ⟨35900, by norm_num⟩, p := 427283, hp := Block35840.hp427283, r := 45511, t := 277633, hrt := by decide, hc1 := Block35840.hc1427283, hpExp := Block35840.hpExp427283, ht := by decide },
  { original := ⟨35901, by norm_num⟩, p := 427283, hp := Block35840.hp427283, r := 258146, t := 306169, hrt := by decide, hc1 := Block35840.hc1427283, hpExp := Block35840.hpExp427283, ht := by decide },
  { original := ⟨35902, by norm_num⟩, p := 427283, hp := Block35840.hp427283, r := 419289, t := 270764, hrt := by decide, hc1 := Block35840.hc1427283, hpExp := Block35840.hpExp427283, ht := by decide },
  { original := ⟨35903, by norm_num⟩, p := 427307, hp := Block35840.hp427307, r := 203629, t := 81323, hrt := by decide, hc1 := Block35840.hc1427307, hpExp := Block35840.hpExp427307, ht := by decide },
  { original := ⟨35904, by norm_num⟩, p := 427327, hp := Block35840.hp427327, r := 194252, t := 398119, hrt := by decide, hc1 := Block35840.hc1427327, hpExp := Block35840.hpExp427327, ht := by decide },
  { original := ⟨35905, by norm_num⟩, p := 427333, hp := Block35840.hp427333, r := 346640, t := 9191, hrt := by decide, hc1 := Block35840.hc1427333, hpExp := Block35840.hpExp427333, ht := by decide },
  { original := ⟨35906, by norm_num⟩, p := 427351, hp := Block35840.hp427351, r := 369736, t := 230691, hrt := by decide, hc1 := Block35840.hc1427351, hpExp := Block35840.hpExp427351, ht := by decide },
  { original := ⟨35907, by norm_num⟩, p := 427369, hp := Block35840.hp427369, r := 166492, t := 385214, hrt := by decide, hc1 := Block35840.hc1427369, hpExp := Block35840.hpExp427369, ht := by decide },
  { original := ⟨35908, by norm_num⟩, p := 427381, hp := Block35840.hp427381, r := 12180, t := 338535, hrt := by decide, hc1 := Block35840.hc1427381, hpExp := Block35840.hpExp427381, ht := by decide },
  { original := ⟨35909, by norm_num⟩, p := 427417, hp := Block35840.hp427417, r := 276339, t := 324398, hrt := by decide, hc1 := Block35840.hc1427417, hpExp := Block35840.hpExp427417, ht := by decide },
  { original := ⟨35910, by norm_num⟩, p := 427421, hp := Block35840.hp427421, r := 303139, t := 27549, hrt := by decide, hc1 := Block35840.hc1427421, hpExp := Block35840.hpExp427421, ht := by decide },
  { original := ⟨35911, by norm_num⟩, p := 427429, hp := Block35840.hp427429, r := 205744, t := 168802, hrt := by decide, hc1 := Block35840.hc1427429, hpExp := Block35840.hpExp427429, ht := by decide },
  { original := ⟨35912, by norm_num⟩, p := 427433, hp := Block35840.hp427433, r := 24866, t := 356224, hrt := by decide, hc1 := Block35840.hc1427433, hpExp := Block35840.hpExp427433, ht := by decide },
  { original := ⟨35913, by norm_num⟩, p := 427433, hp := Block35840.hp427433, r := 109281, t := 281687, hrt := by decide, hc1 := Block35840.hc1427433, hpExp := Block35840.hpExp427433, ht := by decide },
  { original := ⟨35914, by norm_num⟩, p := 427433, hp := Block35840.hp427433, r := 156901, t := 216955, hrt := by decide, hc1 := Block35840.hc1427433, hpExp := Block35840.hpExp427433, ht := by decide },
  { original := ⟨35915, by norm_num⟩, p := 427439, hp := Block35840.hp427439, r := 389921, t := 222309, hrt := by decide, hc1 := Block35840.hc1427439, hpExp := Block35840.hpExp427439, ht := by decide },
  { original := ⟨35916, by norm_num⟩, p := 427451, hp := Block35840.hp427451, r := 106396, t := 217474, hrt := by decide, hc1 := Block35840.hc1427451, hpExp := Block35840.hpExp427451, ht := by decide },
  { original := ⟨35917, by norm_num⟩, p := 427477, hp := Block35840.hp427477, r := 43090, t := 38001, hrt := by decide, hc1 := Block35840.hc1427477, hpExp := Block35840.hpExp427477, ht := by decide },
  { original := ⟨35918, by norm_num⟩, p := 427477, hp := Block35840.hp427477, r := 170703, t := 224755, hrt := by decide, hc1 := Block35840.hc1427477, hpExp := Block35840.hpExp427477, ht := by decide },
  { original := ⟨35919, by norm_num⟩, p := 427477, hp := Block35840.hp427477, r := 171839, t := 164721, hrt := by decide, hc1 := Block35840.hc1427477, hpExp := Block35840.hpExp427477, ht := by decide },
  { original := ⟨35920, by norm_num⟩, p := 427517, hp := Block35840.hp427517, r := 105472, t := 367955, hrt := by decide, hc1 := Block35840.hc1427517, hpExp := Block35840.hpExp427517, ht := by decide },
  { original := ⟨35921, by norm_num⟩, p := 427517, hp := Block35840.hp427517, r := 177984, t := 26119, hrt := by decide, hc1 := Block35840.hc1427517, hpExp := Block35840.hpExp427517, ht := by decide },
  { original := ⟨35922, by norm_num⟩, p := 427517, hp := Block35840.hp427517, r := 241144, t := 33443, hrt := by decide, hc1 := Block35840.hc1427517, hpExp := Block35840.hpExp427517, ht := by decide },
  { original := ⟨35923, by norm_num⟩, p := 427523, hp := Block35840.hp427523, r := 55833, t := 182721, hrt := by decide, hc1 := Block35840.hc1427523, hpExp := Block35840.hpExp427523, ht := by decide },
  { original := ⟨35924, by norm_num⟩, p := 427523, hp := Block35840.hp427523, r := 283288, t := 294668, hrt := by decide, hc1 := Block35840.hc1427523, hpExp := Block35840.hpExp427523, ht := by decide },
  { original := ⟨35925, by norm_num⟩, p := 427523, hp := Block35840.hp427523, r := 308931, t := 377657, hrt := by decide, hc1 := Block35840.hc1427523, hpExp := Block35840.hpExp427523, ht := by decide },
  { original := ⟨35926, by norm_num⟩, p := 427529, hp := Block35840.hp427529, r := 389265, t := 313998, hrt := by decide, hc1 := Block35840.hc1427529, hpExp := Block35840.hpExp427529, ht := by decide },
  { original := ⟨35927, by norm_num⟩, p := 427541, hp := Block35840.hp427541, r := 6270, t := 267473, hrt := by decide, hc1 := Block35840.hc1427541, hpExp := Block35840.hpExp427541, ht := by decide },
  { original := ⟨35928, by norm_num⟩, p := 427591, hp := Block35840.hp427591, r := 368816, t := 101367, hrt := by decide, hc1 := Block35840.hc1427591, hpExp := Block35840.hpExp427591, ht := by decide },
  { original := ⟨35929, by norm_num⟩, p := 427597, hp := Block35840.hp427597, r := 95122, t := 274354, hrt := by decide, hc1 := Block35840.hc1427597, hpExp := Block35840.hpExp427597, ht := by decide },
  { original := ⟨35930, by norm_num⟩, p := 427681, hp := Block35840.hp427681, r := 47227, t := 232629, hrt := by decide, hc1 := Block35840.hc1427681, hpExp := Block35840.hpExp427681, ht := by decide },
  { original := ⟨35931, by norm_num⟩, p := 427681, hp := Block35840.hp427681, r := 249657, t := 273814, hrt := by decide, hc1 := Block35840.hc1427681, hpExp := Block35840.hpExp427681, ht := by decide },
  { original := ⟨35932, by norm_num⟩, p := 427681, hp := Block35840.hp427681, r := 295231, t := 348919, hrt := by decide, hc1 := Block35840.hc1427681, hpExp := Block35840.hpExp427681, ht := by decide },
  { original := ⟨35933, by norm_num⟩, p := 427711, hp := Block35840.hp427711, r := 119189, t := 240563, hrt := by decide, hc1 := Block35840.hc1427711, hpExp := Block35840.hpExp427711, ht := by decide },
  { original := ⟨35934, by norm_num⟩, p := 427717, hp := Block35840.hp427717, r := 173037, t := 272740, hrt := by decide, hc1 := Block35840.hc1427717, hpExp := Block35840.hpExp427717, ht := by decide },
  { original := ⟨35935, by norm_num⟩, p := 427723, hp := Block35840.hp427723, r := 63256, t := 361550, hrt := by decide, hc1 := Block35840.hc1427723, hpExp := Block35840.hpExp427723, ht := by decide },
  { original := ⟨35936, by norm_num⟩, p := 427733, hp := Block35840.hp427733, r := 122083, t := 206092, hrt := by decide, hc1 := Block35840.hc1427733, hpExp := Block35840.hpExp427733, ht := by decide },
  { original := ⟨35937, by norm_num⟩, p := 427781, hp := Block35840.hp427781, r := 10801, t := 52495, hrt := by decide, hc1 := Block35840.hc1427781, hpExp := Block35840.hpExp427781, ht := by decide },
  { original := ⟨35938, by norm_num⟩, p := 427781, hp := Block35840.hp427781, r := 139321, t := 294714, hrt := by decide, hc1 := Block35840.hc1427781, hpExp := Block35840.hpExp427781, ht := by decide },
  { original := ⟨35939, by norm_num⟩, p := 427781, hp := Block35840.hp427781, r := 181655, t := 80572, hrt := by decide, hc1 := Block35840.hc1427781, hpExp := Block35840.hpExp427781, ht := by decide },
  { original := ⟨35940, by norm_num⟩, p := 427787, hp := Block35840.hp427787, r := 225877, t := 225460, hrt := by decide, hc1 := Block35840.hc1427787, hpExp := Block35840.hpExp427787, ht := by decide },
  { original := ⟨35941, by norm_num⟩, p := 427813, hp := Block35840.hp427813, r := 56132, t := 412766, hrt := by decide, hc1 := Block35840.hc1427813, hpExp := Block35840.hpExp427813, ht := by decide },
  { original := ⟨35942, by norm_num⟩, p := 427859, hp := Block35840.hp427859, r := 258356, t := 102146, hrt := by decide, hc1 := Block35840.hc1427859, hpExp := Block35840.hpExp427859, ht := by decide },
  { original := ⟨35943, by norm_num⟩, p := 427859, hp := Block35840.hp427859, r := 420971, t := 128554, hrt := by decide, hc1 := Block35840.hc1427859, hpExp := Block35840.hpExp427859, ht := by decide },
  { original := ⟨35944, by norm_num⟩, p := 427859, hp := Block35840.hp427859, r := 427735, t := 197159, hrt := by decide, hc1 := Block35840.hc1427859, hpExp := Block35840.hpExp427859, ht := by decide },
  { original := ⟨35945, by norm_num⟩, p := 427879, hp := Block35840.hp427879, r := 247136, t := 52845, hrt := by decide, hc1 := Block35840.hc1427879, hpExp := Block35840.hpExp427879, ht := by decide },
  { original := ⟨35946, by norm_num⟩, p := 427883, hp := Block35840.hp427883, r := 87038, t := 176653, hrt := by decide, hc1 := Block35840.hc1427883, hpExp := Block35840.hpExp427883, ht := by decide },
  { original := ⟨35947, by norm_num⟩, p := 427883, hp := Block35840.hp427883, r := 153680, t := 124511, hrt := by decide, hc1 := Block35840.hc1427883, hpExp := Block35840.hpExp427883, ht := by decide },
  { original := ⟨35948, by norm_num⟩, p := 427883, hp := Block35840.hp427883, r := 244621, t := 126719, hrt := by decide, hc1 := Block35840.hc1427883, hpExp := Block35840.hpExp427883, ht := by decide },
  { original := ⟨35949, by norm_num⟩, p := 427913, hp := Block35840.hp427913, r := 67234, t := 144221, hrt := by decide, hc1 := Block35840.hc1427913, hpExp := Block35840.hpExp427913, ht := by decide },
  { original := ⟨35950, by norm_num⟩, p := 427939, hp := Block35840.hp427939, r := 333546, t := 222083, hrt := by decide, hc1 := Block35840.hc1427939, hpExp := Block35840.hpExp427939, ht := by decide },
  { original := ⟨35951, by norm_num⟩, p := 427949, hp := Block35840.hp427949, r := 280420, t := 365120, hrt := by decide, hc1 := Block35840.hc1427949, hpExp := Block35840.hpExp427949, ht := by decide },
  { original := ⟨35952, by norm_num⟩, p := 427949, hp := Block35840.hp427949, r := 326536, t := 267514, hrt := by decide, hc1 := Block35840.hc1427949, hpExp := Block35840.hpExp427949, ht := by decide },
  { original := ⟨35953, by norm_num⟩, p := 427949, hp := Block35840.hp427949, r := 407808, t := 223264, hrt := by decide, hc1 := Block35840.hc1427949, hpExp := Block35840.hpExp427949, ht := by decide },
  { original := ⟨35954, by norm_num⟩, p := 427967, hp := Block35840.hp427967, r := 15441, t := 34779, hrt := by decide, hc1 := Block35840.hc1427967, hpExp := Block35840.hpExp427967, ht := by decide },
  { original := ⟨35955, by norm_num⟩, p := 427969, hp := Block35840.hp427969, r := 166803, t := 141716, hrt := by decide, hc1 := Block35840.hc1427969, hpExp := Block35840.hpExp427969, ht := by decide },
  { original := ⟨35956, by norm_num⟩, p := 427969, hp := Block35840.hp427969, r := 178386, t := 174316, hrt := by decide, hc1 := Block35840.hc1427969, hpExp := Block35840.hpExp427969, ht := by decide },
  { original := ⟨35957, by norm_num⟩, p := 427969, hp := Block35840.hp427969, r := 393220, t := 111937, hrt := by decide, hc1 := Block35840.hc1427969, hpExp := Block35840.hpExp427969, ht := by decide },
  { original := ⟨35958, by norm_num⟩, p := 427991, hp := Block35840.hp427991, r := 77513, t := 186634, hrt := by decide, hc1 := Block35840.hc1427991, hpExp := Block35840.hpExp427991, ht := by decide },
  { original := ⟨35959, by norm_num⟩, p := 427993, hp := Block35840.hp427993, r := 147238, t := 355279, hrt := by decide, hc1 := Block35840.hc1427993, hpExp := Block35840.hpExp427993, ht := by decide },
  { original := ⟨35960, by norm_num⟩, p := 427993, hp := Block35840.hp427993, r := 162776, t := 16646, hrt := by decide, hc1 := Block35840.hc1427993, hpExp := Block35840.hpExp427993, ht := by decide },
  { original := ⟨35961, by norm_num⟩, p := 427993, hp := Block35840.hp427993, r := 281840, t := 56068, hrt := by decide, hc1 := Block35840.hc1427993, hpExp := Block35840.hpExp427993, ht := by decide },
  { original := ⟨35962, by norm_num⟩, p := 427997, hp := Block35840.hp427997, r := 106481, t := 107070, hrt := by decide, hc1 := Block35840.hc1427997, hpExp := Block35840.hpExp427997, ht := by decide },
  { original := ⟨35963, by norm_num⟩, p := 428033, hp := Block35840.hp428033, r := 91059, t := 426227, hrt := by decide, hc1 := Block35840.hc1428033, hpExp := Block35840.hpExp428033, ht := by decide },
  { original := ⟨35964, by norm_num⟩, p := 428033, hp := Block35840.hp428033, r := 211725, t := 81910, hrt := by decide, hc1 := Block35840.hc1428033, hpExp := Block35840.hpExp428033, ht := by decide },
  { original := ⟨35965, by norm_num⟩, p := 428033, hp := Block35840.hp428033, r := 311810, t := 347929, hrt := by decide, hc1 := Block35840.hc1428033, hpExp := Block35840.hpExp428033, ht := by decide },
  { original := ⟨35966, by norm_num⟩, p := 428039, hp := Block35840.hp428039, r := 390440, t := 158316, hrt := by decide, hc1 := Block35840.hc1428039, hpExp := Block35840.hpExp428039, ht := by decide },
  { original := ⟨35967, by norm_num⟩, p := 428041, hp := Block35840.hp428041, r := 244849, t := 272420, hrt := by decide, hc1 := Block35840.hc1428041, hpExp := Block35840.hpExp428041, ht := by decide },
  { original := ⟨35968, by norm_num⟩, p := 428041, hp := Block35840.hp428041, r := 272166, t := 114394, hrt := by decide, hc1 := Block35840.hc1428041, hpExp := Block35840.hpExp428041, ht := by decide },
  { original := ⟨35969, by norm_num⟩, p := 428041, hp := Block35840.hp428041, r := 331953, t := 41227, hrt := by decide, hc1 := Block35840.hc1428041, hpExp := Block35840.hpExp428041, ht := by decide },
  { original := ⟨35970, by norm_num⟩, p := 428093, hp := Block35840.hp428093, r := 114511, t := 329212, hrt := by decide, hc1 := Block35840.hc1428093, hpExp := Block35840.hpExp428093, ht := by decide },
  { original := ⟨35971, by norm_num⟩, p := 428143, hp := Block35840.hp428143, r := 100274, t := 94319, hrt := by decide, hc1 := Block35840.hc1428143, hpExp := Block35840.hpExp428143, ht := by decide },
  { original := ⟨35972, by norm_num⟩, p := 428147, hp := Block35840.hp428147, r := 94528, t := 138145, hrt := by decide, hc1 := Block35840.hc1428147, hpExp := Block35840.hpExp428147, ht := by decide },
  { original := ⟨35973, by norm_num⟩, p := 428149, hp := Block35840.hp428149, r := 174689, t := 347045, hrt := by decide, hc1 := Block35840.hc1428149, hpExp := Block35840.hpExp428149, ht := by decide },
  { original := ⟨35974, by norm_num⟩, p := 428161, hp := Block35840.hp428161, r := 282077, t := 132555, hrt := by decide, hc1 := Block35840.hc1428161, hpExp := Block35840.hpExp428161, ht := by decide },
  { original := ⟨35975, by norm_num⟩, p := 428173, hp := Block35840.hp428173, r := 17066, t := 61923, hrt := by decide, hc1 := Block35840.hc1428173, hpExp := Block35840.hpExp428173, ht := by decide },
  { original := ⟨35976, by norm_num⟩, p := 428177, hp := Block35840.hp428177, r := 351987, t := 158461, hrt := by decide, hc1 := Block35840.hc1428177, hpExp := Block35840.hpExp428177, ht := by decide },
  { original := ⟨35977, by norm_num⟩, p := 428221, hp := Block35840.hp428221, r := 58168, t := 110031, hrt := by decide, hc1 := Block35840.hc1428221, hpExp := Block35840.hpExp428221, ht := by decide },
  { original := ⟨35978, by norm_num⟩, p := 428221, hp := Block35840.hp428221, r := 73431, t := 392948, hrt := by decide, hc1 := Block35840.hc1428221, hpExp := Block35840.hpExp428221, ht := by decide },
  { original := ⟨35979, by norm_num⟩, p := 428221, hp := Block35840.hp428221, r := 336570, t := 353463, hrt := by decide, hc1 := Block35840.hc1428221, hpExp := Block35840.hpExp428221, ht := by decide },
  { original := ⟨35980, by norm_num⟩, p := 428227, hp := Block35840.hp428227, r := 9016, t := 321544, hrt := by decide, hc1 := Block35840.hc1428227, hpExp := Block35840.hpExp428227, ht := by decide },
  { original := ⟨35981, by norm_num⟩, p := 428227, hp := Block35840.hp428227, r := 286787, t := 269209, hrt := by decide, hc1 := Block35840.hc1428227, hpExp := Block35840.hpExp428227, ht := by decide },
  { original := ⟨35982, by norm_num⟩, p := 428227, hp := Block35840.hp428227, r := 347349, t := 265701, hrt := by decide, hc1 := Block35840.hc1428227, hpExp := Block35840.hpExp428227, ht := by decide },
  { original := ⟨35983, by norm_num⟩, p := 428231, hp := Block35840.hp428231, r := 262259, t := 180471, hrt := by decide, hc1 := Block35840.hc1428231, hpExp := Block35840.hpExp428231, ht := by decide },
  { original := ⟨35984, by norm_num⟩, p := 428273, hp := Block35840.hp428273, r := 268587, t := 386333, hrt := by decide, hc1 := Block35840.hc1428273, hpExp := Block35840.hpExp428273, ht := by decide },
  { original := ⟨35985, by norm_num⟩, p := 428273, hp := Block35840.hp428273, r := 328976, t := 317590, hrt := by decide, hc1 := Block35840.hc1428273, hpExp := Block35840.hpExp428273, ht := by decide },
  { original := ⟨35986, by norm_num⟩, p := 428273, hp := Block35840.hp428273, r := 390668, t := 152623, hrt := by decide, hc1 := Block35840.hc1428273, hpExp := Block35840.hpExp428273, ht := by decide },
  { original := ⟨35987, by norm_num⟩, p := 428297, hp := Block35840.hp428297, r := 337803, t := 29309, hrt := by decide, hc1 := Block35840.hc1428297, hpExp := Block35840.hpExp428297, ht := by decide },
  { original := ⟨35988, by norm_num⟩, p := 428299, hp := Block35840.hp428299, r := 379216, t := 270811, hrt := by decide, hc1 := Block35840.hc1428299, hpExp := Block35840.hpExp428299, ht := by decide },
  { original := ⟨35989, by norm_num⟩, p := 428303, hp := Block35840.hp428303, r := 53479, t := 156751, hrt := by decide, hc1 := Block35840.hc1428303, hpExp := Block35840.hpExp428303, ht := by decide },
  { original := ⟨35990, by norm_num⟩, p := 428353, hp := Block35840.hp428353, r := 232996, t := 170181, hrt := by decide, hc1 := Block35840.hc1428353, hpExp := Block35840.hpExp428353, ht := by decide },
  { original := ⟨35991, by norm_num⟩, p := 428369, hp := Block35840.hp428369, r := 398355, t := 219492, hrt := by decide, hc1 := Block35840.hc1428369, hpExp := Block35840.hpExp428369, ht := by decide },
  { original := ⟨35992, by norm_num⟩, p := 428401, hp := Block35840.hp428401, r := 260187, t := 167109, hrt := by decide, hc1 := Block35840.hc1428401, hpExp := Block35840.hpExp428401, ht := by decide },
  { original := ⟨35993, by norm_num⟩, p := 428411, hp := Block35840.hp428411, r := 188853, t := 376321, hrt := by decide, hc1 := Block35840.hc1428411, hpExp := Block35840.hpExp428411, ht := by decide },
  { original := ⟨35994, by norm_num⟩, p := 428473, hp := Block35840.hp428473, r := 52664, t := 108214, hrt := by decide, hc1 := Block35840.hc1428473, hpExp := Block35840.hpExp428473, ht := by decide },
  { original := ⟨35995, by norm_num⟩, p := 428489, hp := Block35840.hp428489, r := 193838, t := 195670, hrt := by decide, hc1 := Block35840.hc1428489, hpExp := Block35840.hpExp428489, ht := by decide },
  { original := ⟨35996, by norm_num⟩, p := 428503, hp := Block35840.hp428503, r := 354764, t := 379270, hrt := by decide, hc1 := Block35840.hc1428503, hpExp := Block35840.hpExp428503, ht := by decide },
  { original := ⟨35997, by norm_num⟩, p := 428531, hp := Block35840.hp428531, r := 143302, t := 336843, hrt := by decide, hc1 := Block35840.hc1428531, hpExp := Block35840.hpExp428531, ht := by decide },
  { original := ⟨35998, by norm_num⟩, p := 428539, hp := Block35840.hp428539, r := 116405, t := 293418, hrt := by decide, hc1 := Block35840.hc1428539, hpExp := Block35840.hpExp428539, ht := by decide },
  { original := ⟨35999, by norm_num⟩, p := 428557, hp := Block35840.hp428557, r := 49062, t := 2374, hrt := by decide, hc1 := Block35840.hc1428557, hpExp := Block35840.hpExp428557, ht := by decide },
  { original := ⟨36000, by norm_num⟩, p := 428563, hp := Block35840.hp428563, r := 133424, t := 367888, hrt := by decide, hc1 := Block35840.hc1428563, hpExp := Block35840.hpExp428563, ht := by decide },
  { original := ⟨36001, by norm_num⟩, p := 428579, hp := Block35840.hp428579, r := 21008, t := 69559, hrt := by decide, hc1 := Block35840.hc1428579, hpExp := Block35840.hpExp428579, ht := by decide },
  { original := ⟨36002, by norm_num⟩, p := 428579, hp := Block35840.hp428579, r := 76610, t := 44805, hrt := by decide, hc1 := Block35840.hc1428579, hpExp := Block35840.hpExp428579, ht := by decide },
  { original := ⟨36003, by norm_num⟩, p := 428579, hp := Block35840.hp428579, r := 100778, t := 314215, hrt := by decide, hc1 := Block35840.hc1428579, hpExp := Block35840.hpExp428579, ht := by decide },
  { original := ⟨36004, by norm_num⟩, p := 428633, hp := Block35840.hp428633, r := 61963, t := 319495, hrt := by decide, hc1 := Block35840.hc1428633, hpExp := Block35840.hpExp428633, ht := by decide },
  { original := ⟨36005, by norm_num⟩, p := 428633, hp := Block35840.hp428633, r := 281680, t := 8489, hrt := by decide, hc1 := Block35840.hc1428633, hpExp := Block35840.hpExp428633, ht := by decide },
  { original := ⟨36006, by norm_num⟩, p := 428633, hp := Block35840.hp428633, r := 316018, t := 100649, hrt := by decide, hc1 := Block35840.hc1428633, hpExp := Block35840.hpExp428633, ht := by decide },
  { original := ⟨36007, by norm_num⟩, p := 428657, hp := Block35840.hp428657, r := 249643, t := 209506, hrt := by decide, hc1 := Block35840.hc1428657, hpExp := Block35840.hpExp428657, ht := by decide },
  { original := ⟨36008, by norm_num⟩, p := 428663, hp := Block35840.hp428663, r := 13659, t := 416035, hrt := by decide, hc1 := Block35840.hc1428663, hpExp := Block35840.hpExp428663, ht := by decide },
  { original := ⟨36009, by norm_num⟩, p := 428663, hp := Block35840.hp428663, r := 347181, t := 163404, hrt := by decide, hc1 := Block35840.hc1428663, hpExp := Block35840.hpExp428663, ht := by decide },
  { original := ⟨36010, by norm_num⟩, p := 428663, hp := Block35840.hp428663, r := 362434, t := 277887, hrt := by decide, hc1 := Block35840.hc1428663, hpExp := Block35840.hpExp428663, ht := by decide },
  { original := ⟨36011, by norm_num⟩, p := 428671, hp := Block35840.hp428671, r := 260101, t := 67593, hrt := by decide, hc1 := Block35840.hc1428671, hpExp := Block35840.hpExp428671, ht := by decide },
  { original := ⟨36012, by norm_num⟩, p := 428677, hp := Block35840.hp428677, r := 51648, t := 186948, hrt := by decide, hc1 := Block35840.hc1428677, hpExp := Block35840.hpExp428677, ht := by decide },
  { original := ⟨36013, by norm_num⟩, p := 428683, hp := Block35840.hp428683, r := 363863, t := 128763, hrt := by decide, hc1 := Block35840.hc1428683, hpExp := Block35840.hpExp428683, ht := by decide },
  { original := ⟨36014, by norm_num⟩, p := 428693, hp := Block35840.hp428693, r := 20357, t := 45148, hrt := by decide, hc1 := Block35840.hc1428693, hpExp := Block35840.hpExp428693, ht := by decide },
  { original := ⟨36015, by norm_num⟩, p := 428731, hp := Block35840.hp428731, r := 116106, t := 172235, hrt := by decide, hc1 := Block35840.hc1428731, hpExp := Block35840.hpExp428731, ht := by decide },
  { original := ⟨36016, by norm_num⟩, p := 428741, hp := Block35840.hp428741, r := 139172, t := 196649, hrt := by decide, hc1 := Block35840.hc1428741, hpExp := Block35840.hpExp428741, ht := by decide },
  { original := ⟨36017, by norm_num⟩, p := 428741, hp := Block35840.hp428741, r := 247367, t := 23990, hrt := by decide, hc1 := Block35840.hc1428741, hpExp := Block35840.hpExp428741, ht := by decide },
  { original := ⟨36018, by norm_num⟩, p := 428741, hp := Block35840.hp428741, r := 394210, t := 208102, hrt := by decide, hc1 := Block35840.hc1428741, hpExp := Block35840.hpExp428741, ht := by decide },
  { original := ⟨36019, by norm_num⟩, p := 428777, hp := Block35840.hp428777, r := 97398, t := 167245, hrt := by decide, hc1 := Block35840.hc1428777, hpExp := Block35840.hpExp428777, ht := by decide },
  { original := ⟨36020, by norm_num⟩, p := 428777, hp := Block35840.hp428777, r := 166444, t := 90199, hrt := by decide, hc1 := Block35840.hc1428777, hpExp := Block35840.hpExp428777, ht := by decide },
  { original := ⟨36021, by norm_num⟩, p := 428777, hp := Block35840.hp428777, r := 166750, t := 171333, hrt := by decide, hc1 := Block35840.hc1428777, hpExp := Block35840.hpExp428777, ht := by decide },
  { original := ⟨36022, by norm_num⟩, p := 428807, hp := Block35840.hp428807, r := 153952, t := 335181, hrt := by decide, hc1 := Block35840.hc1428807, hpExp := Block35840.hpExp428807, ht := by decide },
  { original := ⟨36023, by norm_num⟩, p := 428809, hp := Block35840.hp428809, r := 151450, t := 83352, hrt := by decide, hc1 := Block35840.hc1428809, hpExp := Block35840.hpExp428809, ht := by decide },
  { original := ⟨36024, by norm_num⟩, p := 428833, hp := Block35840.hp428833, r := 114908, t := 51302, hrt := by decide, hc1 := Block35840.hc1428833, hpExp := Block35840.hpExp428833, ht := by decide },
  { original := ⟨36025, by norm_num⟩, p := 428851, hp := Block35840.hp428851, r := 351155, t := 46409, hrt := by decide, hc1 := Block35840.hc1428851, hpExp := Block35840.hpExp428851, ht := by decide },
  { original := ⟨36026, by norm_num⟩, p := 428873, hp := Block35840.hp428873, r := 71748, t := 294540, hrt := by decide, hc1 := Block35840.hc1428873, hpExp := Block35840.hpExp428873, ht := by decide },
  { original := ⟨36027, by norm_num⟩, p := 428899, hp := Block35840.hp428899, r := 346647, t := 392976, hrt := by decide, hc1 := Block35840.hc1428899, hpExp := Block35840.hpExp428899, ht := by decide },
  { original := ⟨36028, by norm_num⟩, p := 428957, hp := Block35840.hp428957, r := 327974, t := 121086, hrt := by decide, hc1 := Block35840.hc1428957, hpExp := Block35840.hpExp428957, ht := by decide },
  { original := ⟨36029, by norm_num⟩, p := 428977, hp := Block35840.hp428977, r := 284583, t := 225828, hrt := by decide, hc1 := Block35840.hc1428977, hpExp := Block35840.hpExp428977, ht := by decide },
  { original := ⟨36030, by norm_num⟩, p := 429017, hp := Block35840.hp429017, r := 67925, t := 393632, hrt := by decide, hc1 := Block35840.hc1429017, hpExp := Block35840.hpExp429017, ht := by decide },
  { original := ⟨36031, by norm_num⟩, p := 429017, hp := Block35840.hp429017, r := 319473, t := 367267, hrt := by decide, hc1 := Block35840.hc1429017, hpExp := Block35840.hpExp429017, ht := by decide },
  { original := ⟨36032, by norm_num⟩, p := 429017, hp := Block35840.hp429017, r := 401323, t := 97135, hrt := by decide, hc1 := Block35840.hc1429017, hpExp := Block35840.hpExp429017, ht := by decide },
  { original := ⟨36033, by norm_num⟩, p := 429043, hp := Block35840.hp429043, r := 189702, t := 114591, hrt := by decide, hc1 := Block35840.hc1429043, hpExp := Block35840.hpExp429043, ht := by decide },
  { original := ⟨36034, by norm_num⟩, p := 429043, hp := Block35840.hp429043, r := 256968, t := 341974, hrt := by decide, hc1 := Block35840.hc1429043, hpExp := Block35840.hpExp429043, ht := by decide },
  { original := ⟨36035, by norm_num⟩, p := 429043, hp := Block35840.hp429043, r := 320195, t := 401521, hrt := by decide, hc1 := Block35840.hc1429043, hpExp := Block35840.hpExp429043, ht := by decide },
  { original := ⟨36036, by norm_num⟩, p := 429083, hp := Block35840.hp429083, r := 114796, t := 231941, hrt := by decide, hc1 := Block35840.hc1429083, hpExp := Block35840.hpExp429083, ht := by decide },
  { original := ⟨36037, by norm_num⟩, p := 429101, hp := Block35840.hp429101, r := 183679, t := 263031, hrt := by decide, hc1 := Block35840.hc1429101, hpExp := Block35840.hpExp429101, ht := by decide },
  { original := ⟨36038, by norm_num⟩, p := 429109, hp := Block35840.hp429109, r := 87591, t := 338883, hrt := by decide, hc1 := Block35840.hc1429109, hpExp := Block35840.hpExp429109, ht := by decide },
  { original := ⟨36039, by norm_num⟩, p := 429119, hp := Block35840.hp429119, r := 103878, t := 57311, hrt := by decide, hc1 := Block35840.hc1429119, hpExp := Block35840.hpExp429119, ht := by decide },
  { original := ⟨36040, by norm_num⟩, p := 429119, hp := Block35840.hp429119, r := 107958, t := 39345, hrt := by decide, hc1 := Block35840.hc1429119, hpExp := Block35840.hpExp429119, ht := by decide },
  { original := ⟨36041, by norm_num⟩, p := 429119, hp := Block35840.hp429119, r := 122267, t := 332463, hrt := by decide, hc1 := Block35840.hc1429119, hpExp := Block35840.hpExp429119, ht := by decide },
  { original := ⟨36042, by norm_num⟩, p := 429127, hp := Block35840.hp429127, r := 245985, t := 359272, hrt := by decide, hc1 := Block35840.hc1429127, hpExp := Block35840.hpExp429127, ht := by decide },
  { original := ⟨36043, by norm_num⟩, p := 429137, hp := Block35840.hp429137, r := 324256, t := 19078, hrt := by decide, hc1 := Block35840.hc1429137, hpExp := Block35840.hpExp429137, ht := by decide },
  { original := ⟨36044, by norm_num⟩, p := 429161, hp := Block35840.hp429161, r := 141324, t := 391796, hrt := by decide, hc1 := Block35840.hc1429161, hpExp := Block35840.hpExp429161, ht := by decide },
  { original := ⟨36045, by norm_num⟩, p := 429161, hp := Block35840.hp429161, r := 364134, t := 28315, hrt := by decide, hc1 := Block35840.hc1429161, hpExp := Block35840.hpExp429161, ht := by decide },
  { original := ⟨36046, by norm_num⟩, p := 429161, hp := Block35840.hp429161, r := 371505, t := 9050, hrt := by decide, hc1 := Block35840.hc1429161, hpExp := Block35840.hpExp429161, ht := by decide },
  { original := ⟨36047, by norm_num⟩, p := 429181, hp := Block35840.hp429181, r := 128918, t := 174919, hrt := by decide, hc1 := Block35840.hc1429181, hpExp := Block35840.hpExp429181, ht := by decide },
  { original := ⟨36048, by norm_num⟩, p := 429197, hp := Block35840.hp429197, r := 51117, t := 17834, hrt := by decide, hc1 := Block35840.hc1429197, hpExp := Block35840.hpExp429197, ht := by decide },
  { original := ⟨36049, by norm_num⟩, p := 429217, hp := Block35840.hp429217, r := 281293, t := 378837, hrt := by decide, hc1 := Block35840.hc1429217, hpExp := Block35840.hpExp429217, ht := by decide },
  { original := ⟨36050, by norm_num⟩, p := 429223, hp := Block35840.hp429223, r := 180466, t := 285285, hrt := by decide, hc1 := Block35840.hc1429223, hpExp := Block35840.hpExp429223, ht := by decide },
  { original := ⟨36051, by norm_num⟩, p := 429227, hp := Block35840.hp429227, r := 87772, t := 282489, hrt := by decide, hc1 := Block35840.hc1429227, hpExp := Block35840.hpExp429227, ht := by decide },
  { original := ⟨36052, by norm_num⟩, p := 429259, hp := Block35840.hp429259, r := 272627, t := 308741, hrt := by decide, hc1 := Block35840.hc1429259, hpExp := Block35840.hpExp429259, ht := by decide },
  { original := ⟨36053, by norm_num⟩, p := 429271, hp := Block35840.hp429271, r := 427379, t := 133562, hrt := by decide, hc1 := Block35840.hc1429271, hpExp := Block35840.hpExp429271, ht := by decide },
  { original := ⟨36054, by norm_num⟩, p := 429277, hp := Block35840.hp429277, r := 31358, t := 98912, hrt := by decide, hc1 := Block35840.hc1429277, hpExp := Block35840.hpExp429277, ht := by decide },
  { original := ⟨36055, by norm_num⟩, p := 429277, hp := Block35840.hp429277, r := 274750, t := 193667, hrt := by decide, hc1 := Block35840.hc1429277, hpExp := Block35840.hpExp429277, ht := by decide },
  { original := ⟨36056, by norm_num⟩, p := 429277, hp := Block35840.hp429277, r := 377629, t := 136698, hrt := by decide, hc1 := Block35840.hc1429277, hpExp := Block35840.hpExp429277, ht := by decide },
  { original := ⟨36057, by norm_num⟩, p := 429283, hp := Block35840.hp429283, r := 262088, t := 112938, hrt := by decide, hc1 := Block35840.hc1429283, hpExp := Block35840.hpExp429283, ht := by decide },
  { original := ⟨36058, by norm_num⟩, p := 429329, hp := Block35840.hp429329, r := 3373, t := 623, hrt := by decide, hc1 := Block35840.hc1429329, hpExp := Block35840.hpExp429329, ht := by decide },
  { original := ⟨36059, by norm_num⟩, p := 429329, hp := Block35840.hp429329, r := 9450, t := 40926, hrt := by decide, hc1 := Block35840.hc1429329, hpExp := Block35840.hpExp429329, ht := by decide },
  { original := ⟨36060, by norm_num⟩, p := 429329, hp := Block35840.hp429329, r := 23784, t := 387780, hrt := by decide, hc1 := Block35840.hc1429329, hpExp := Block35840.hpExp429329, ht := by decide },
  { original := ⟨36061, by norm_num⟩, p := 429347, hp := Block35840.hp429347, r := 112286, t := 133859, hrt := by decide, hc1 := Block35840.hc1429347, hpExp := Block35840.hpExp429347, ht := by decide },
  { original := ⟨36062, by norm_num⟩, p := 429347, hp := Block35840.hp429347, r := 316445, t := 337485, hrt := by decide, hc1 := Block35840.hc1429347, hpExp := Block35840.hpExp429347, ht := by decide },
  { original := ⟨36063, by norm_num⟩, p := 429347, hp := Block35840.hp429347, r := 324749, t := 387350, hrt := by decide, hc1 := Block35840.hc1429347, hpExp := Block35840.hpExp429347, ht := by decide },
  { original := ⟨36064, by norm_num⟩, p := 429349, hp := Block35840.hp429349, r := 10068, t := 137483, hrt := by decide, hc1 := Block35840.hc1429349, hpExp := Block35840.hpExp429349, ht := by decide },
  { original := ⟨36065, by norm_num⟩, p := 429349, hp := Block35840.hp429349, r := 159285, t := 152690, hrt := by decide, hc1 := Block35840.hc1429349, hpExp := Block35840.hpExp429349, ht := by decide },
  { original := ⟨36066, by norm_num⟩, p := 429349, hp := Block35840.hp429349, r := 357861, t := 139176, hrt := by decide, hc1 := Block35840.hc1429349, hpExp := Block35840.hpExp429349, ht := by decide },
  { original := ⟨36067, by norm_num⟩, p := 429361, hp := Block35840.hp429361, r := 92828, t := 10320, hrt := by decide, hc1 := Block35840.hc1429361, hpExp := Block35840.hpExp429361, ht := by decide },
  { original := ⟨36068, by norm_num⟩, p := 429361, hp := Block35840.hp429361, r := 202377, t := 419991, hrt := by decide, hc1 := Block35840.hc1429361, hpExp := Block35840.hpExp429361, ht := by decide },
  { original := ⟨36069, by norm_num⟩, p := 429361, hp := Block35840.hp429361, r := 268268, t := 428411, hrt := by decide, hc1 := Block35840.hc1429361, hpExp := Block35840.hpExp429361, ht := by decide },
  { original := ⟨36070, by norm_num⟩, p := 429367, hp := Block35840.hp429367, r := 223487, t := 184975, hrt := by decide, hc1 := Block35840.hc1429367, hpExp := Block35840.hpExp429367, ht := by decide },
  { original := ⟨36071, by norm_num⟩, p := 429367, hp := Block35840.hp429367, r := 240073, t := 160373, hrt := by decide, hc1 := Block35840.hc1429367, hpExp := Block35840.hpExp429367, ht := by decide },
  { original := ⟨36072, by norm_num⟩, p := 429367, hp := Block35840.hp429367, r := 398079, t := 84019, hrt := by decide, hc1 := Block35840.hc1429367, hpExp := Block35840.hpExp429367, ht := by decide },
  { original := ⟨36073, by norm_num⟩, p := 429389, hp := Block35840.hp429389, r := 396145, t := 78893, hrt := by decide, hc1 := Block35840.hc1429389, hpExp := Block35840.hpExp429389, ht := by decide },
  { original := ⟨36074, by norm_num⟩, p := 429397, hp := Block35840.hp429397, r := 43670, t := 142991, hrt := by decide, hc1 := Block35840.hc1429397, hpExp := Block35840.hpExp429397, ht := by decide },
  { original := ⟨36075, by norm_num⟩, p := 429413, hp := Block35840.hp429413, r := 260931, t := 288919, hrt := by decide, hc1 := Block35840.hc1429413, hpExp := Block35840.hpExp429413, ht := by decide },
  { original := ⟨36076, by norm_num⟩, p := 429427, hp := Block35840.hp429427, r := 52802, t := 77759, hrt := by decide, hc1 := Block35840.hc1429427, hpExp := Block35840.hpExp429427, ht := by decide },
  { original := ⟨36077, by norm_num⟩, p := 429431, hp := Block35840.hp429431, r := 51036, t := 410639, hrt := by decide, hc1 := Block35840.hc1429431, hpExp := Block35840.hpExp429431, ht := by decide },
  { original := ⟨36078, by norm_num⟩, p := 429431, hp := Block35840.hp429431, r := 395995, t := 251436, hrt := by decide, hc1 := Block35840.hc1429431, hpExp := Block35840.hpExp429431, ht := by decide },
  { original := ⟨36079, by norm_num⟩, p := 429431, hp := Block35840.hp429431, r := 396570, t := 196787, hrt := by decide, hc1 := Block35840.hc1429431, hpExp := Block35840.hpExp429431, ht := by decide },
  { original := ⟨36080, by norm_num⟩, p := 429463, hp := Block35840.hp429463, r := 302223, t := 95682, hrt := by decide, hc1 := Block35840.hc1429463, hpExp := Block35840.hpExp429463, ht := by decide },
  { original := ⟨36081, by norm_num⟩, p := 429467, hp := Block35840.hp429467, r := 392595, t := 113714, hrt := by decide, hc1 := Block35840.hc1429467, hpExp := Block35840.hpExp429467, ht := by decide },
  { original := ⟨36082, by norm_num⟩, p := 429469, hp := Block35840.hp429469, r := 109261, t := 376897, hrt := by decide, hc1 := Block35840.hc1429469, hpExp := Block35840.hpExp429469, ht := by decide },
  { original := ⟨36083, by norm_num⟩, p := 429487, hp := Block35840.hp429487, r := 17320, t := 78253, hrt := by decide, hc1 := Block35840.hc1429487, hpExp := Block35840.hpExp429487, ht := by decide },
  { original := ⟨36084, by norm_num⟩, p := 429511, hp := Block35840.hp429511, r := 41342, t := 18975, hrt := by decide, hc1 := Block35840.hc1429511, hpExp := Block35840.hpExp429511, ht := by decide },
  { original := ⟨36085, by norm_num⟩, p := 429547, hp := Block35840.hp429547, r := 72241, t := 318895, hrt := by decide, hc1 := Block35840.hc1429547, hpExp := Block35840.hpExp429547, ht := by decide },
  { original := ⟨36086, by norm_num⟩, p := 429563, hp := Block35840.hp429563, r := 322299, t := 186838, hrt := by decide, hc1 := Block35840.hc1429563, hpExp := Block35840.hpExp429563, ht := by decide },
  { original := ⟨36087, by norm_num⟩, p := 429563, hp := Block35840.hp429563, r := 344265, t := 73555, hrt := by decide, hc1 := Block35840.hc1429563, hpExp := Block35840.hpExp429563, ht := by decide },
  { original := ⟨36088, by norm_num⟩, p := 429563, hp := Block35840.hp429563, r := 425673, t := 169170, hrt := by decide, hc1 := Block35840.hc1429563, hpExp := Block35840.hpExp429563, ht := by decide },
  { original := ⟨36089, by norm_num⟩, p := 429599, hp := Block35840.hp429599, r := 217046, t := 418518, hrt := by decide, hc1 := Block35840.hc1429599, hpExp := Block35840.hpExp429599, ht := by decide },
  { original := ⟨36090, by norm_num⟩, p := 429631, hp := Block35840.hp429631, r := 429231, t := 70774, hrt := by decide, hc1 := Block35840.hc1429631, hpExp := Block35840.hpExp429631, ht := by decide },
  { original := ⟨36091, by norm_num⟩, p := 429643, hp := Block35840.hp429643, r := 107980, t := 116472, hrt := by decide, hc1 := Block35840.hc1429643, hpExp := Block35840.hpExp429643, ht := by decide },
  { original := ⟨36092, by norm_num⟩, p := 429643, hp := Block35840.hp429643, r := 179158, t := 404711, hrt := by decide, hc1 := Block35840.hc1429643, hpExp := Block35840.hpExp429643, ht := by decide },
  { original := ⟨36093, by norm_num⟩, p := 429643, hp := Block35840.hp429643, r := 290117, t := 338103, hrt := by decide, hc1 := Block35840.hc1429643, hpExp := Block35840.hpExp429643, ht := by decide },
  { original := ⟨36094, by norm_num⟩, p := 429659, hp := Block35840.hp429659, r := 97411, t := 278489, hrt := by decide, hc1 := Block35840.hc1429659, hpExp := Block35840.hpExp429659, ht := by decide },
  { original := ⟨36095, by norm_num⟩, p := 429659, hp := Block35840.hp429659, r := 139428, t := 110099, hrt := by decide, hc1 := Block35840.hc1429659, hpExp := Block35840.hpExp429659, ht := by decide },
  { original := ⟨36096, by norm_num⟩, p := 429659, hp := Block35840.hp429659, r := 374648, t := 41071, hrt := by decide, hc1 := Block35840.hc1429659, hpExp := Block35840.hpExp429659, ht := by decide },
  { original := ⟨36097, by norm_num⟩, p := 429673, hp := Block35840.hp429673, r := 359691, t := 50545, hrt := by decide, hc1 := Block35840.hc1429673, hpExp := Block35840.hpExp429673, ht := by decide },
  { original := ⟨36098, by norm_num⟩, p := 429677, hp := Block35840.hp429677, r := 196347, t := 114196, hrt := by decide, hc1 := Block35840.hc1429677, hpExp := Block35840.hpExp429677, ht := by decide },
  { original := ⟨36099, by norm_num⟩, p := 429679, hp := Block35840.hp429679, r := 32558, t := 170121, hrt := by decide, hc1 := Block35840.hc1429679, hpExp := Block35840.hpExp429679, ht := by decide },
  { original := ⟨36100, by norm_num⟩, p := 429679, hp := Block35840.hp429679, r := 235068, t := 21293, hrt := by decide, hc1 := Block35840.hc1429679, hpExp := Block35840.hpExp429679, ht := by decide },
  { original := ⟨36101, by norm_num⟩, p := 429679, hp := Block35840.hp429679, r := 361372, t := 238265, hrt := by decide, hc1 := Block35840.hc1429679, hpExp := Block35840.hpExp429679, ht := by decide },
  { original := ⟨36102, by norm_num⟩, p := 429683, hp := Block35840.hp429683, r := 222868, t := 320523, hrt := by decide, hc1 := Block35840.hc1429683, hpExp := Block35840.hpExp429683, ht := by decide },
  { original := ⟨36103, by norm_num⟩, p := 429701, hp := Block35840.hp429701, r := 145854, t := 53744, hrt := by decide, hc1 := Block35840.hc1429701, hpExp := Block35840.hpExp429701, ht := by decide },
  { original := ⟨36104, by norm_num⟩, p := 429719, hp := Block35840.hp429719, r := 114783, t := 417274, hrt := by decide, hc1 := Block35840.hc1429719, hpExp := Block35840.hpExp429719, ht := by decide },
  { original := ⟨36105, by norm_num⟩, p := 429731, hp := Block35840.hp429731, r := 396395, t := 210711, hrt := by decide, hc1 := Block35840.hc1429731, hpExp := Block35840.hpExp429731, ht := by decide },
  { original := ⟨36106, by norm_num⟩, p := 429733, hp := Block35840.hp429733, r := 38054, t := 364010, hrt := by decide, hc1 := Block35840.hc1429733, hpExp := Block35840.hpExp429733, ht := by decide },
  { original := ⟨36107, by norm_num⟩, p := 429773, hp := Block35840.hp429773, r := 41466, t := 316227, hrt := by decide, hc1 := Block35840.hc1429773, hpExp := Block35840.hpExp429773, ht := by decide },
  { original := ⟨36108, by norm_num⟩, p := 429791, hp := Block35840.hp429791, r := 42481, t := 29462, hrt := by decide, hc1 := Block35840.hc1429791, hpExp := Block35840.hpExp429791, ht := by decide },
  { original := ⟨36109, by norm_num⟩, p := 429797, hp := Block35840.hp429797, r := 355082, t := 328072, hrt := by decide, hc1 := Block35840.hc1429797, hpExp := Block35840.hpExp429797, ht := by decide },
  { original := ⟨36110, by norm_num⟩, p := 429851, hp := Block35840.hp429851, r := 70171, t := 358433, hrt := by decide, hc1 := Block35840.hc1429851, hpExp := Block35840.hpExp429851, ht := by decide },
  { original := ⟨36111, by norm_num⟩, p := 429851, hp := Block35840.hp429851, r := 241941, t := 88102, hrt := by decide, hc1 := Block35840.hc1429851, hpExp := Block35840.hpExp429851, ht := by decide },
  { original := ⟨36112, by norm_num⟩, p := 429851, hp := Block35840.hp429851, r := 323716, t := 413167, hrt := by decide, hc1 := Block35840.hc1429851, hpExp := Block35840.hpExp429851, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime35840 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert35840 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert35840_original : CertSeq 35840 cert35840 := by intro i; fin_cases i <;> rfl

theorem cert35840_rawRoot (i : Fin 256) : rawEval (cert35840 i).p (cert35840 i).r = 0 := by
  exact cert_rawRoot (cert35840 i)

@[simp] theorem prime35840_absNorm (i : Fin 256) :
    (prime35840 i).asIdeal.absNorm = (cert35840 i).p := by
  simp [prime35840]

@[simp] theorem prime35840_inertiaDeg (i : Fin 256) :
    (prime35840 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime35840]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert35840_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert35840_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime35840_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime35840_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
