import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block64000
theorem hp803717 : Nat.Prime 803717 := by norm_num
theorem hc1803717 : (K28Cubic.c1 : ZMod 803717) ≠ 0 := by decide
theorem hpExp803717 : ¬ 803717 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 803717 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp803729 : Nat.Prime 803729 := by norm_num
theorem hc1803729 : (K28Cubic.c1 : ZMod 803729) ≠ 0 := by decide
theorem hpExp803729 : ¬ 803729 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 803729 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp803741 : Nat.Prime 803741 := by norm_num
theorem hc1803741 : (K28Cubic.c1 : ZMod 803741) ≠ 0 := by decide
theorem hpExp803741 : ¬ 803741 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 803741 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp803749 : Nat.Prime 803749 := by norm_num
theorem hc1803749 : (K28Cubic.c1 : ZMod 803749) ≠ 0 := by decide
theorem hpExp803749 : ¬ 803749 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 803749 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp803849 : Nat.Prime 803849 := by norm_num
theorem hc1803849 : (K28Cubic.c1 : ZMod 803849) ≠ 0 := by decide
theorem hpExp803849 : ¬ 803849 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 803849 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp803893 : Nat.Prime 803893 := by norm_num
theorem hc1803893 : (K28Cubic.c1 : ZMod 803893) ≠ 0 := by decide
theorem hpExp803893 : ¬ 803893 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 803893 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp803911 : Nat.Prime 803911 := by norm_num
theorem hc1803911 : (K28Cubic.c1 : ZMod 803911) ≠ 0 := by decide
theorem hpExp803911 : ¬ 803911 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 803911 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp803963 : Nat.Prime 803963 := by norm_num
theorem hc1803963 : (K28Cubic.c1 : ZMod 803963) ≠ 0 := by decide
theorem hpExp803963 : ¬ 803963 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 803963 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp803977 : Nat.Prime 803977 := by norm_num
theorem hc1803977 : (K28Cubic.c1 : ZMod 803977) ≠ 0 := by decide
theorem hpExp803977 : ¬ 803977 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 803977 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp803987 : Nat.Prime 803987 := by norm_num
theorem hc1803987 : (K28Cubic.c1 : ZMod 803987) ≠ 0 := by decide
theorem hpExp803987 : ¬ 803987 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 803987 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp803989 : Nat.Prime 803989 := by norm_num
theorem hc1803989 : (K28Cubic.c1 : ZMod 803989) ≠ 0 := by decide
theorem hpExp803989 : ¬ 803989 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 803989 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp804017 : Nat.Prime 804017 := by norm_num
theorem hc1804017 : (K28Cubic.c1 : ZMod 804017) ≠ 0 := by decide
theorem hpExp804017 : ¬ 804017 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 804017 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp804031 : Nat.Prime 804031 := by norm_num
theorem hc1804031 : (K28Cubic.c1 : ZMod 804031) ≠ 0 := by decide
theorem hpExp804031 : ¬ 804031 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 804031 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp804073 : Nat.Prime 804073 := by norm_num
theorem hc1804073 : (K28Cubic.c1 : ZMod 804073) ≠ 0 := by decide
theorem hpExp804073 : ¬ 804073 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 804073 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp804077 : Nat.Prime 804077 := by norm_num
theorem hc1804077 : (K28Cubic.c1 : ZMod 804077) ≠ 0 := by decide
theorem hpExp804077 : ¬ 804077 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 804077 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp804091 : Nat.Prime 804091 := by norm_num
theorem hc1804091 : (K28Cubic.c1 : ZMod 804091) ≠ 0 := by decide
theorem hpExp804091 : ¬ 804091 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 804091 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp804113 : Nat.Prime 804113 := by norm_num
theorem hc1804113 : (K28Cubic.c1 : ZMod 804113) ≠ 0 := by decide
theorem hpExp804113 : ¬ 804113 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 804113 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp804127 : Nat.Prime 804127 := by norm_num
theorem hc1804127 : (K28Cubic.c1 : ZMod 804127) ≠ 0 := by decide
theorem hpExp804127 : ¬ 804127 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 804127 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp804161 : Nat.Prime 804161 := by norm_num
theorem hc1804161 : (K28Cubic.c1 : ZMod 804161) ≠ 0 := by decide
theorem hpExp804161 : ¬ 804161 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 804161 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp804179 : Nat.Prime 804179 := by norm_num
theorem hc1804179 : (K28Cubic.c1 : ZMod 804179) ≠ 0 := by decide
theorem hpExp804179 : ¬ 804179 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 804179 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp804191 : Nat.Prime 804191 := by norm_num
theorem hc1804191 : (K28Cubic.c1 : ZMod 804191) ≠ 0 := by decide
theorem hpExp804191 : ¬ 804191 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 804191 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp804197 : Nat.Prime 804197 := by norm_num
theorem hc1804197 : (K28Cubic.c1 : ZMod 804197) ≠ 0 := by decide
theorem hpExp804197 : ¬ 804197 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 804197 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp804211 : Nat.Prime 804211 := by norm_num
theorem hc1804211 : (K28Cubic.c1 : ZMod 804211) ≠ 0 := by decide
theorem hpExp804211 : ¬ 804211 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 804211 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp804283 : Nat.Prime 804283 := by norm_num
theorem hc1804283 : (K28Cubic.c1 : ZMod 804283) ≠ 0 := by decide
theorem hpExp804283 : ¬ 804283 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 804283 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp804317 : Nat.Prime 804317 := by norm_num
theorem hc1804317 : (K28Cubic.c1 : ZMod 804317) ≠ 0 := by decide
theorem hpExp804317 : ¬ 804317 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 804317 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp804337 : Nat.Prime 804337 := by norm_num
theorem hc1804337 : (K28Cubic.c1 : ZMod 804337) ≠ 0 := by decide
theorem hpExp804337 : ¬ 804337 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 804337 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp804367 : Nat.Prime 804367 := by norm_num
theorem hc1804367 : (K28Cubic.c1 : ZMod 804367) ≠ 0 := by decide
theorem hpExp804367 : ¬ 804367 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 804367 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp804371 : Nat.Prime 804371 := by norm_num
theorem hc1804371 : (K28Cubic.c1 : ZMod 804371) ≠ 0 := by decide
theorem hpExp804371 : ¬ 804371 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 804371 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp804383 : Nat.Prime 804383 := by norm_num
theorem hc1804383 : (K28Cubic.c1 : ZMod 804383) ≠ 0 := by decide
theorem hpExp804383 : ¬ 804383 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 804383 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp804409 : Nat.Prime 804409 := by norm_num
theorem hc1804409 : (K28Cubic.c1 : ZMod 804409) ≠ 0 := by decide
theorem hpExp804409 : ¬ 804409 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 804409 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp804443 : Nat.Prime 804443 := by norm_num
theorem hc1804443 : (K28Cubic.c1 : ZMod 804443) ≠ 0 := by decide
theorem hpExp804443 : ¬ 804443 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 804443 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp804449 : Nat.Prime 804449 := by norm_num
theorem hc1804449 : (K28Cubic.c1 : ZMod 804449) ≠ 0 := by decide
theorem hpExp804449 : ¬ 804449 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 804449 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp804497 : Nat.Prime 804497 := by norm_num
theorem hc1804497 : (K28Cubic.c1 : ZMod 804497) ≠ 0 := by decide
theorem hpExp804497 : ¬ 804497 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 804497 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp804511 : Nat.Prime 804511 := by norm_num
theorem hc1804511 : (K28Cubic.c1 : ZMod 804511) ≠ 0 := by decide
theorem hpExp804511 : ¬ 804511 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 804511 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp804521 : Nat.Prime 804521 := by norm_num
theorem hc1804521 : (K28Cubic.c1 : ZMod 804521) ≠ 0 := by decide
theorem hpExp804521 : ¬ 804521 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 804521 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp804523 : Nat.Prime 804523 := by norm_num
theorem hc1804523 : (K28Cubic.c1 : ZMod 804523) ≠ 0 := by decide
theorem hpExp804523 : ¬ 804523 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 804523 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp804541 : Nat.Prime 804541 := by norm_num
theorem hc1804541 : (K28Cubic.c1 : ZMod 804541) ≠ 0 := by decide
theorem hpExp804541 : ¬ 804541 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 804541 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp804553 : Nat.Prime 804553 := by norm_num
theorem hc1804553 : (K28Cubic.c1 : ZMod 804553) ≠ 0 := by decide
theorem hpExp804553 : ¬ 804553 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 804553 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp804571 : Nat.Prime 804571 := by norm_num
theorem hc1804571 : (K28Cubic.c1 : ZMod 804571) ≠ 0 := by decide
theorem hpExp804571 : ¬ 804571 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 804571 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp804581 : Nat.Prime 804581 := by norm_num
theorem hc1804581 : (K28Cubic.c1 : ZMod 804581) ≠ 0 := by decide
theorem hpExp804581 : ¬ 804581 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 804581 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp804607 : Nat.Prime 804607 := by norm_num
theorem hc1804607 : (K28Cubic.c1 : ZMod 804607) ≠ 0 := by decide
theorem hpExp804607 : ¬ 804607 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 804607 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp804613 : Nat.Prime 804613 := by norm_num
theorem hc1804613 : (K28Cubic.c1 : ZMod 804613) ≠ 0 := by decide
theorem hpExp804613 : ¬ 804613 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 804613 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp804619 : Nat.Prime 804619 := by norm_num
theorem hc1804619 : (K28Cubic.c1 : ZMod 804619) ≠ 0 := by decide
theorem hpExp804619 : ¬ 804619 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 804619 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp804653 : Nat.Prime 804653 := by norm_num
theorem hc1804653 : (K28Cubic.c1 : ZMod 804653) ≠ 0 := by decide
theorem hpExp804653 : ¬ 804653 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 804653 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp804697 : Nat.Prime 804697 := by norm_num
theorem hc1804697 : (K28Cubic.c1 : ZMod 804697) ≠ 0 := by decide
theorem hpExp804697 : ¬ 804697 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 804697 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp804703 : Nat.Prime 804703 := by norm_num
theorem hc1804703 : (K28Cubic.c1 : ZMod 804703) ≠ 0 := by decide
theorem hpExp804703 : ¬ 804703 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 804703 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp804709 : Nat.Prime 804709 := by norm_num
theorem hc1804709 : (K28Cubic.c1 : ZMod 804709) ≠ 0 := by decide
theorem hpExp804709 : ¬ 804709 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 804709 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp804743 : Nat.Prime 804743 := by norm_num
theorem hc1804743 : (K28Cubic.c1 : ZMod 804743) ≠ 0 := by decide
theorem hpExp804743 : ¬ 804743 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 804743 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp804757 : Nat.Prime 804757 := by norm_num
theorem hc1804757 : (K28Cubic.c1 : ZMod 804757) ≠ 0 := by decide
theorem hpExp804757 : ¬ 804757 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 804757 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp804767 : Nat.Prime 804767 := by norm_num
theorem hc1804767 : (K28Cubic.c1 : ZMod 804767) ≠ 0 := by decide
theorem hpExp804767 : ¬ 804767 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 804767 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp804823 : Nat.Prime 804823 := by norm_num
theorem hc1804823 : (K28Cubic.c1 : ZMod 804823) ≠ 0 := by decide
theorem hpExp804823 : ¬ 804823 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 804823 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp804829 : Nat.Prime 804829 := by norm_num
theorem hc1804829 : (K28Cubic.c1 : ZMod 804829) ≠ 0 := by decide
theorem hpExp804829 : ¬ 804829 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 804829 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp804847 : Nat.Prime 804847 := by norm_num
theorem hc1804847 : (K28Cubic.c1 : ZMod 804847) ≠ 0 := by decide
theorem hpExp804847 : ¬ 804847 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 804847 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp804857 : Nat.Prime 804857 := by norm_num
theorem hc1804857 : (K28Cubic.c1 : ZMod 804857) ≠ 0 := by decide
theorem hpExp804857 : ¬ 804857 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 804857 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp804889 : Nat.Prime 804889 := by norm_num
theorem hc1804889 : (K28Cubic.c1 : ZMod 804889) ≠ 0 := by decide
theorem hpExp804889 : ¬ 804889 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 804889 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp804901 : Nat.Prime 804901 := by norm_num
theorem hc1804901 : (K28Cubic.c1 : ZMod 804901) ≠ 0 := by decide
theorem hpExp804901 : ¬ 804901 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 804901 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp804919 : Nat.Prime 804919 := by norm_num
theorem hc1804919 : (K28Cubic.c1 : ZMod 804919) ≠ 0 := by decide
theorem hpExp804919 : ¬ 804919 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 804919 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp804941 : Nat.Prime 804941 := by norm_num
theorem hc1804941 : (K28Cubic.c1 : ZMod 804941) ≠ 0 := by decide
theorem hpExp804941 : ¬ 804941 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 804941 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp804943 : Nat.Prime 804943 := by norm_num
theorem hc1804943 : (K28Cubic.c1 : ZMod 804943) ≠ 0 := by decide
theorem hpExp804943 : ¬ 804943 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 804943 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp804983 : Nat.Prime 804983 := by norm_num
theorem hc1804983 : (K28Cubic.c1 : ZMod 804983) ≠ 0 := by decide
theorem hpExp804983 : ¬ 804983 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 804983 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp804989 : Nat.Prime 804989 := by norm_num
theorem hc1804989 : (K28Cubic.c1 : ZMod 804989) ≠ 0 := by decide
theorem hpExp804989 : ¬ 804989 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 804989 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp804997 : Nat.Prime 804997 := by norm_num
theorem hc1804997 : (K28Cubic.c1 : ZMod 804997) ≠ 0 := by decide
theorem hpExp804997 : ¬ 804997 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 804997 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp805019 : Nat.Prime 805019 := by norm_num
theorem hc1805019 : (K28Cubic.c1 : ZMod 805019) ≠ 0 := by decide
theorem hpExp805019 : ¬ 805019 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 805019 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp805027 : Nat.Prime 805027 := by norm_num
theorem hc1805027 : (K28Cubic.c1 : ZMod 805027) ≠ 0 := by decide
theorem hpExp805027 : ¬ 805027 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 805027 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp805033 : Nat.Prime 805033 := by norm_num
theorem hc1805033 : (K28Cubic.c1 : ZMod 805033) ≠ 0 := by decide
theorem hpExp805033 : ¬ 805033 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 805033 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp805067 : Nat.Prime 805067 := by norm_num
theorem hc1805067 : (K28Cubic.c1 : ZMod 805067) ≠ 0 := by decide
theorem hpExp805067 : ¬ 805067 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 805067 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp805073 : Nat.Prime 805073 := by norm_num
theorem hc1805073 : (K28Cubic.c1 : ZMod 805073) ≠ 0 := by decide
theorem hpExp805073 : ¬ 805073 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 805073 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp805081 : Nat.Prime 805081 := by norm_num
theorem hc1805081 : (K28Cubic.c1 : ZMod 805081) ≠ 0 := by decide
theorem hpExp805081 : ¬ 805081 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 805081 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp805097 : Nat.Prime 805097 := by norm_num
theorem hc1805097 : (K28Cubic.c1 : ZMod 805097) ≠ 0 := by decide
theorem hpExp805097 : ¬ 805097 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 805097 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp805099 : Nat.Prime 805099 := by norm_num
theorem hc1805099 : (K28Cubic.c1 : ZMod 805099) ≠ 0 := by decide
theorem hpExp805099 : ¬ 805099 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 805099 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp805109 : Nat.Prime 805109 := by norm_num
theorem hc1805109 : (K28Cubic.c1 : ZMod 805109) ≠ 0 := by decide
theorem hpExp805109 : ¬ 805109 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 805109 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp805121 : Nat.Prime 805121 := by norm_num
theorem hc1805121 : (K28Cubic.c1 : ZMod 805121) ≠ 0 := by decide
theorem hpExp805121 : ¬ 805121 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 805121 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp805153 : Nat.Prime 805153 := by norm_num
theorem hc1805153 : (K28Cubic.c1 : ZMod 805153) ≠ 0 := by decide
theorem hpExp805153 : ¬ 805153 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 805153 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp805159 : Nat.Prime 805159 := by norm_num
theorem hc1805159 : (K28Cubic.c1 : ZMod 805159) ≠ 0 := by decide
theorem hpExp805159 : ¬ 805159 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 805159 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp805177 : Nat.Prime 805177 := by norm_num
theorem hc1805177 : (K28Cubic.c1 : ZMod 805177) ≠ 0 := by decide
theorem hpExp805177 : ¬ 805177 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 805177 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp805213 : Nat.Prime 805213 := by norm_num
theorem hc1805213 : (K28Cubic.c1 : ZMod 805213) ≠ 0 := by decide
theorem hpExp805213 : ¬ 805213 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 805213 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp805241 : Nat.Prime 805241 := by norm_num
theorem hc1805241 : (K28Cubic.c1 : ZMod 805241) ≠ 0 := by decide
theorem hpExp805241 : ¬ 805241 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 805241 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp805249 : Nat.Prime 805249 := by norm_num
theorem hc1805249 : (K28Cubic.c1 : ZMod 805249) ≠ 0 := by decide
theorem hpExp805249 : ¬ 805249 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 805249 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp805267 : Nat.Prime 805267 := by norm_num
theorem hc1805267 : (K28Cubic.c1 : ZMod 805267) ≠ 0 := by decide
theorem hpExp805267 : ¬ 805267 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 805267 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp805279 : Nat.Prime 805279 := by norm_num
theorem hc1805279 : (K28Cubic.c1 : ZMod 805279) ≠ 0 := by decide
theorem hpExp805279 : ¬ 805279 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 805279 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp805297 : Nat.Prime 805297 := by norm_num
theorem hc1805297 : (K28Cubic.c1 : ZMod 805297) ≠ 0 := by decide
theorem hpExp805297 : ¬ 805297 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 805297 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp805309 : Nat.Prime 805309 := by norm_num
theorem hc1805309 : (K28Cubic.c1 : ZMod 805309) ≠ 0 := by decide
theorem hpExp805309 : ¬ 805309 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 805309 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp805327 : Nat.Prime 805327 := by norm_num
theorem hc1805327 : (K28Cubic.c1 : ZMod 805327) ≠ 0 := by decide
theorem hpExp805327 : ¬ 805327 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 805327 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp805331 : Nat.Prime 805331 := by norm_num
theorem hc1805331 : (K28Cubic.c1 : ZMod 805331) ≠ 0 := by decide
theorem hpExp805331 : ¬ 805331 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 805331 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp805339 : Nat.Prime 805339 := by norm_num
theorem hc1805339 : (K28Cubic.c1 : ZMod 805339) ≠ 0 := by decide
theorem hpExp805339 : ¬ 805339 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 805339 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp805369 : Nat.Prime 805369 := by norm_num
theorem hc1805369 : (K28Cubic.c1 : ZMod 805369) ≠ 0 := by decide
theorem hpExp805369 : ¬ 805369 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 805369 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp805403 : Nat.Prime 805403 := by norm_num
theorem hc1805403 : (K28Cubic.c1 : ZMod 805403) ≠ 0 := by decide
theorem hpExp805403 : ¬ 805403 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 805403 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp805487 : Nat.Prime 805487 := by norm_num
theorem hc1805487 : (K28Cubic.c1 : ZMod 805487) ≠ 0 := by decide
theorem hpExp805487 : ¬ 805487 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 805487 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp805499 : Nat.Prime 805499 := by norm_num
theorem hc1805499 : (K28Cubic.c1 : ZMod 805499) ≠ 0 := by decide
theorem hpExp805499 : ¬ 805499 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 805499 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp805501 : Nat.Prime 805501 := by norm_num
theorem hc1805501 : (K28Cubic.c1 : ZMod 805501) ≠ 0 := by decide
theorem hpExp805501 : ¬ 805501 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 805501 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp805523 : Nat.Prime 805523 := by norm_num
theorem hc1805523 : (K28Cubic.c1 : ZMod 805523) ≠ 0 := by decide
theorem hpExp805523 : ¬ 805523 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 805523 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp805531 : Nat.Prime 805531 := by norm_num
theorem hc1805531 : (K28Cubic.c1 : ZMod 805531) ≠ 0 := by decide
theorem hpExp805531 : ¬ 805531 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 805531 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp805573 : Nat.Prime 805573 := by norm_num
theorem hc1805573 : (K28Cubic.c1 : ZMod 805573) ≠ 0 := by decide
theorem hpExp805573 : ¬ 805573 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 805573 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp805583 : Nat.Prime 805583 := by norm_num
theorem hc1805583 : (K28Cubic.c1 : ZMod 805583) ≠ 0 := by decide
theorem hpExp805583 : ¬ 805583 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 805583 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp805589 : Nat.Prime 805589 := by norm_num
theorem hc1805589 : (K28Cubic.c1 : ZMod 805589) ≠ 0 := by decide
theorem hpExp805589 : ¬ 805589 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 805589 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp805639 : Nat.Prime 805639 := by norm_num
theorem hc1805639 : (K28Cubic.c1 : ZMod 805639) ≠ 0 := by decide
theorem hpExp805639 : ¬ 805639 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 805639 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp805687 : Nat.Prime 805687 := by norm_num
theorem hc1805687 : (K28Cubic.c1 : ZMod 805687) ≠ 0 := by decide
theorem hpExp805687 : ¬ 805687 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 805687 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp805711 : Nat.Prime 805711 := by norm_num
theorem hc1805711 : (K28Cubic.c1 : ZMod 805711) ≠ 0 := by decide
theorem hpExp805711 : ¬ 805711 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 805711 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp805723 : Nat.Prime 805723 := by norm_num
theorem hc1805723 : (K28Cubic.c1 : ZMod 805723) ≠ 0 := by decide
theorem hpExp805723 : ¬ 805723 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 805723 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp805729 : Nat.Prime 805729 := by norm_num
theorem hc1805729 : (K28Cubic.c1 : ZMod 805729) ≠ 0 := by decide
theorem hpExp805729 : ¬ 805729 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 805729 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp805741 : Nat.Prime 805741 := by norm_num
theorem hc1805741 : (K28Cubic.c1 : ZMod 805741) ≠ 0 := by decide
theorem hpExp805741 : ¬ 805741 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 805741 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp805757 : Nat.Prime 805757 := by norm_num
theorem hc1805757 : (K28Cubic.c1 : ZMod 805757) ≠ 0 := by decide
theorem hpExp805757 : ¬ 805757 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 805757 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp805799 : Nat.Prime 805799 := by norm_num
theorem hc1805799 : (K28Cubic.c1 : ZMod 805799) ≠ 0 := by decide
theorem hpExp805799 : ¬ 805799 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 805799 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp805807 : Nat.Prime 805807 := by norm_num
theorem hc1805807 : (K28Cubic.c1 : ZMod 805807) ≠ 0 := by decide
theorem hpExp805807 : ¬ 805807 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 805807 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp805853 : Nat.Prime 805853 := by norm_num
theorem hc1805853 : (K28Cubic.c1 : ZMod 805853) ≠ 0 := by decide
theorem hpExp805853 : ¬ 805853 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 805853 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp805859 : Nat.Prime 805859 := by norm_num
theorem hc1805859 : (K28Cubic.c1 : ZMod 805859) ≠ 0 := by decide
theorem hpExp805859 : ¬ 805859 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 805859 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp805867 : Nat.Prime 805867 := by norm_num
theorem hc1805867 : (K28Cubic.c1 : ZMod 805867) ≠ 0 := by decide
theorem hpExp805867 : ¬ 805867 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 805867 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp805873 : Nat.Prime 805873 := by norm_num
theorem hc1805873 : (K28Cubic.c1 : ZMod 805873) ≠ 0 := by decide
theorem hpExp805873 : ¬ 805873 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 805873 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp805877 : Nat.Prime 805877 := by norm_num
theorem hc1805877 : (K28Cubic.c1 : ZMod 805877) ≠ 0 := by decide
theorem hpExp805877 : ¬ 805877 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 805877 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp805901 : Nat.Prime 805901 := by norm_num
theorem hc1805901 : (K28Cubic.c1 : ZMod 805901) ≠ 0 := by decide
theorem hpExp805901 : ¬ 805901 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 805901 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp805933 : Nat.Prime 805933 := by norm_num
theorem hc1805933 : (K28Cubic.c1 : ZMod 805933) ≠ 0 := by decide
theorem hpExp805933 : ¬ 805933 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 805933 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp805967 : Nat.Prime 805967 := by norm_num
theorem hc1805967 : (K28Cubic.c1 : ZMod 805967) ≠ 0 := by decide
theorem hpExp805967 : ¬ 805967 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 805967 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp805991 : Nat.Prime 805991 := by norm_num
theorem hc1805991 : (K28Cubic.c1 : ZMod 805991) ≠ 0 := by decide
theorem hpExp805991 : ¬ 805991 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 805991 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp806017 : Nat.Prime 806017 := by norm_num
theorem hc1806017 : (K28Cubic.c1 : ZMod 806017) ≠ 0 := by decide
theorem hpExp806017 : ¬ 806017 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 806017 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp806023 : Nat.Prime 806023 := by norm_num
theorem hc1806023 : (K28Cubic.c1 : ZMod 806023) ≠ 0 := by decide
theorem hpExp806023 : ¬ 806023 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 806023 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp806027 : Nat.Prime 806027 := by norm_num
theorem hc1806027 : (K28Cubic.c1 : ZMod 806027) ≠ 0 := by decide
theorem hpExp806027 : ¬ 806027 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 806027 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp806051 : Nat.Prime 806051 := by norm_num
theorem hc1806051 : (K28Cubic.c1 : ZMod 806051) ≠ 0 := by decide
theorem hpExp806051 : ¬ 806051 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 806051 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp806059 : Nat.Prime 806059 := by norm_num
theorem hc1806059 : (K28Cubic.c1 : ZMod 806059) ≠ 0 := by decide
theorem hpExp806059 : ¬ 806059 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 806059 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp806087 : Nat.Prime 806087 := by norm_num
theorem hc1806087 : (K28Cubic.c1 : ZMod 806087) ≠ 0 := by decide
theorem hpExp806087 : ¬ 806087 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 806087 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp806107 : Nat.Prime 806107 := by norm_num
theorem hc1806107 : (K28Cubic.c1 : ZMod 806107) ≠ 0 := by decide
theorem hpExp806107 : ¬ 806107 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 806107 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp806111 : Nat.Prime 806111 := by norm_num
theorem hc1806111 : (K28Cubic.c1 : ZMod 806111) ≠ 0 := by decide
theorem hpExp806111 : ¬ 806111 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 806111 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp806137 : Nat.Prime 806137 := by norm_num
theorem hc1806137 : (K28Cubic.c1 : ZMod 806137) ≠ 0 := by decide
theorem hpExp806137 : ¬ 806137 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 806137 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp806203 : Nat.Prime 806203 := by norm_num
theorem hc1806203 : (K28Cubic.c1 : ZMod 806203) ≠ 0 := by decide
theorem hpExp806203 : ¬ 806203 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 806203 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp806213 : Nat.Prime 806213 := by norm_num
theorem hc1806213 : (K28Cubic.c1 : ZMod 806213) ≠ 0 := by decide
theorem hpExp806213 : ¬ 806213 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 806213 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp806233 : Nat.Prime 806233 := by norm_num
theorem hc1806233 : (K28Cubic.c1 : ZMod 806233) ≠ 0 := by decide
theorem hpExp806233 : ¬ 806233 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 806233 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp806257 : Nat.Prime 806257 := by norm_num
theorem hc1806257 : (K28Cubic.c1 : ZMod 806257) ≠ 0 := by decide
theorem hpExp806257 : ¬ 806257 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 806257 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp806261 : Nat.Prime 806261 := by norm_num
theorem hc1806261 : (K28Cubic.c1 : ZMod 806261) ≠ 0 := by decide
theorem hpExp806261 : ¬ 806261 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 806261 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp806291 : Nat.Prime 806291 := by norm_num
theorem hc1806291 : (K28Cubic.c1 : ZMod 806291) ≠ 0 := by decide
theorem hpExp806291 : ¬ 806291 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 806291 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp806297 : Nat.Prime 806297 := by norm_num
theorem hc1806297 : (K28Cubic.c1 : ZMod 806297) ≠ 0 := by decide
theorem hpExp806297 : ¬ 806297 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 806297 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp806329 : Nat.Prime 806329 := by norm_num
theorem hc1806329 : (K28Cubic.c1 : ZMod 806329) ≠ 0 := by decide
theorem hpExp806329 : ¬ 806329 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 806329 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp806363 : Nat.Prime 806363 := by norm_num
theorem hc1806363 : (K28Cubic.c1 : ZMod 806363) ≠ 0 := by decide
theorem hpExp806363 : ¬ 806363 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 806363 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp806369 : Nat.Prime 806369 := by norm_num
theorem hc1806369 : (K28Cubic.c1 : ZMod 806369) ≠ 0 := by decide
theorem hpExp806369 : ¬ 806369 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 806369 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp806371 : Nat.Prime 806371 := by norm_num
theorem hc1806371 : (K28Cubic.c1 : ZMod 806371) ≠ 0 := by decide
theorem hpExp806371 : ¬ 806371 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 806371 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp806381 : Nat.Prime 806381 := by norm_num
theorem hc1806381 : (K28Cubic.c1 : ZMod 806381) ≠ 0 := by decide
theorem hpExp806381 : ¬ 806381 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 806381 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp806383 : Nat.Prime 806383 := by norm_num
theorem hc1806383 : (K28Cubic.c1 : ZMod 806383) ≠ 0 := by decide
theorem hpExp806383 : ¬ 806383 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 806383 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp806389 : Nat.Prime 806389 := by norm_num
theorem hc1806389 : (K28Cubic.c1 : ZMod 806389) ≠ 0 := by decide
theorem hpExp806389 : ¬ 806389 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 806389 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp806453 : Nat.Prime 806453 := by norm_num
theorem hc1806453 : (K28Cubic.c1 : ZMod 806453) ≠ 0 := by decide
theorem hpExp806453 : ¬ 806453 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 806453 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp806483 : Nat.Prime 806483 := by norm_num
theorem hc1806483 : (K28Cubic.c1 : ZMod 806483) ≠ 0 := by decide
theorem hpExp806483 : ¬ 806483 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 806483 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp806503 : Nat.Prime 806503 := by norm_num
theorem hc1806503 : (K28Cubic.c1 : ZMod 806503) ≠ 0 := by decide
theorem hpExp806503 : ¬ 806503 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 806503 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp806513 : Nat.Prime 806513 := by norm_num
theorem hc1806513 : (K28Cubic.c1 : ZMod 806513) ≠ 0 := by decide
theorem hpExp806513 : ¬ 806513 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 806513 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp806543 : Nat.Prime 806543 := by norm_num
theorem hc1806543 : (K28Cubic.c1 : ZMod 806543) ≠ 0 := by decide
theorem hpExp806543 : ¬ 806543 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 806543 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp806549 : Nat.Prime 806549 := by norm_num
theorem hc1806549 : (K28Cubic.c1 : ZMod 806549) ≠ 0 := by decide
theorem hpExp806549 : ¬ 806549 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 806549 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp806579 : Nat.Prime 806579 := by norm_num
theorem hc1806579 : (K28Cubic.c1 : ZMod 806579) ≠ 0 := by decide
theorem hpExp806579 : ¬ 806579 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 806579 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp806581 : Nat.Prime 806581 := by norm_num
theorem hc1806581 : (K28Cubic.c1 : ZMod 806581) ≠ 0 := by decide
theorem hpExp806581 : ¬ 806581 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 806581 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp806609 : Nat.Prime 806609 := by norm_num
theorem hc1806609 : (K28Cubic.c1 : ZMod 806609) ≠ 0 := by decide
theorem hpExp806609 : ¬ 806609 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 806609 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp806639 : Nat.Prime 806639 := by norm_num
theorem hc1806639 : (K28Cubic.c1 : ZMod 806639) ≠ 0 := by decide
theorem hpExp806639 : ¬ 806639 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 806639 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp806671 : Nat.Prime 806671 := by norm_num
theorem hc1806671 : (K28Cubic.c1 : ZMod 806671) ≠ 0 := by decide
theorem hpExp806671 : ¬ 806671 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 806671 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp806719 : Nat.Prime 806719 := by norm_num
theorem hc1806719 : (K28Cubic.c1 : ZMod 806719) ≠ 0 := by decide
theorem hpExp806719 : ¬ 806719 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 806719 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp806761 : Nat.Prime 806761 := by norm_num
theorem hc1806761 : (K28Cubic.c1 : ZMod 806761) ≠ 0 := by decide
theorem hpExp806761 : ¬ 806761 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 806761 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp806783 : Nat.Prime 806783 := by norm_num
theorem hc1806783 : (K28Cubic.c1 : ZMod 806783) ≠ 0 := by decide
theorem hpExp806783 : ¬ 806783 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 806783 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp806789 : Nat.Prime 806789 := by norm_num
theorem hc1806789 : (K28Cubic.c1 : ZMod 806789) ≠ 0 := by decide
theorem hpExp806789 : ¬ 806789 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 806789 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp806791 : Nat.Prime 806791 := by norm_num
theorem hc1806791 : (K28Cubic.c1 : ZMod 806791) ≠ 0 := by decide
theorem hpExp806791 : ¬ 806791 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 806791 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp806801 : Nat.Prime 806801 := by norm_num
theorem hc1806801 : (K28Cubic.c1 : ZMod 806801) ≠ 0 := by decide
theorem hpExp806801 : ¬ 806801 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 806801 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp806807 : Nat.Prime 806807 := by norm_num
theorem hc1806807 : (K28Cubic.c1 : ZMod 806807) ≠ 0 := by decide
theorem hpExp806807 : ¬ 806807 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 806807 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp806821 : Nat.Prime 806821 := by norm_num
theorem hc1806821 : (K28Cubic.c1 : ZMod 806821) ≠ 0 := by decide
theorem hpExp806821 : ¬ 806821 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 806821 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp806857 : Nat.Prime 806857 := by norm_num
theorem hc1806857 : (K28Cubic.c1 : ZMod 806857) ≠ 0 := by decide
theorem hpExp806857 : ¬ 806857 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 806857 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp806893 : Nat.Prime 806893 := by norm_num
theorem hc1806893 : (K28Cubic.c1 : ZMod 806893) ≠ 0 := by decide
theorem hpExp806893 : ¬ 806893 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 806893 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp806903 : Nat.Prime 806903 := by norm_num
theorem hc1806903 : (K28Cubic.c1 : ZMod 806903) ≠ 0 := by decide
theorem hpExp806903 : ¬ 806903 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 806903 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp806917 : Nat.Prime 806917 := by norm_num
theorem hc1806917 : (K28Cubic.c1 : ZMod 806917) ≠ 0 := by decide
theorem hpExp806917 : ¬ 806917 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 806917 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp806929 : Nat.Prime 806929 := by norm_num
theorem hc1806929 : (K28Cubic.c1 : ZMod 806929) ≠ 0 := by decide
theorem hpExp806929 : ¬ 806929 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 806929 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp806941 : Nat.Prime 806941 := by norm_num
theorem hc1806941 : (K28Cubic.c1 : ZMod 806941) ≠ 0 := by decide
theorem hpExp806941 : ¬ 806941 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 806941 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp806951 : Nat.Prime 806951 := by norm_num
theorem hc1806951 : (K28Cubic.c1 : ZMod 806951) ≠ 0 := by decide
theorem hpExp806951 : ¬ 806951 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 806951 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp807011 : Nat.Prime 807011 := by norm_num
theorem hc1807011 : (K28Cubic.c1 : ZMod 807011) ≠ 0 := by decide
theorem hpExp807011 : ¬ 807011 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 807011 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp807017 : Nat.Prime 807017 := by norm_num
theorem hc1807017 : (K28Cubic.c1 : ZMod 807017) ≠ 0 := by decide
theorem hpExp807017 : ¬ 807017 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 807017 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp807077 : Nat.Prime 807077 := by norm_num
theorem hc1807077 : (K28Cubic.c1 : ZMod 807077) ≠ 0 := by decide
theorem hpExp807077 : ¬ 807077 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 807077 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp807089 : Nat.Prime 807089 := by norm_num
theorem hc1807089 : (K28Cubic.c1 : ZMod 807089) ≠ 0 := by decide
theorem hpExp807089 : ¬ 807089 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 807089 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp807113 : Nat.Prime 807113 := by norm_num
theorem hc1807113 : (K28Cubic.c1 : ZMod 807113) ≠ 0 := by decide
theorem hpExp807113 : ¬ 807113 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 807113 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp807119 : Nat.Prime 807119 := by norm_num
theorem hc1807119 : (K28Cubic.c1 : ZMod 807119) ≠ 0 := by decide
theorem hpExp807119 : ¬ 807119 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 807119 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block64000

/-- Raw-root certificates 64000 through 64255; original columns are stored explicitly. -/
def cert64000 : Fin 256 → RootCert := ![
  { original := ⟨64017, by norm_num⟩, p := 803717, hp := Block64000.hp803717, r := 576102, t := 48815, hrt := by decide, hc1 := Block64000.hc1803717, hpExp := Block64000.hpExp803717, ht := by decide },
  { original := ⟨64018, by norm_num⟩, p := 803729, hp := Block64000.hp803729, r := 58279, t := 333359, hrt := by decide, hc1 := Block64000.hc1803729, hpExp := Block64000.hpExp803729, ht := by decide },
  { original := ⟨64019, by norm_num⟩, p := 803729, hp := Block64000.hp803729, r := 318147, t := 327860, hrt := by decide, hc1 := Block64000.hc1803729, hpExp := Block64000.hpExp803729, ht := by decide },
  { original := ⟨64020, by norm_num⟩, p := 803729, hp := Block64000.hp803729, r := 517190, t := 142510, hrt := by decide, hc1 := Block64000.hc1803729, hpExp := Block64000.hpExp803729, ht := by decide },
  { original := ⟨64021, by norm_num⟩, p := 803741, hp := Block64000.hp803741, r := 228222, t := 84175, hrt := by decide, hc1 := Block64000.hc1803741, hpExp := Block64000.hpExp803741, ht := by decide },
  { original := ⟨64022, by norm_num⟩, p := 803749, hp := Block64000.hp803749, r := 318803, t := 34908, hrt := by decide, hc1 := Block64000.hc1803749, hpExp := Block64000.hpExp803749, ht := by decide },
  { original := ⟨64023, by norm_num⟩, p := 803849, hp := Block64000.hp803849, r := 109532, t := 492323, hrt := by decide, hc1 := Block64000.hc1803849, hpExp := Block64000.hpExp803849, ht := by decide },
  { original := ⟨64024, by norm_num⟩, p := 803893, hp := Block64000.hp803893, r := 210238, t := 337340, hrt := by decide, hc1 := Block64000.hc1803893, hpExp := Block64000.hpExp803893, ht := by decide },
  { original := ⟨64025, by norm_num⟩, p := 803911, hp := Block64000.hp803911, r := 540455, t := 656687, hrt := by decide, hc1 := Block64000.hc1803911, hpExp := Block64000.hpExp803911, ht := by decide },
  { original := ⟨64026, by norm_num⟩, p := 803963, hp := Block64000.hp803963, r := 488466, t := 212780, hrt := by decide, hc1 := Block64000.hc1803963, hpExp := Block64000.hpExp803963, ht := by decide },
  { original := ⟨64027, by norm_num⟩, p := 803977, hp := Block64000.hp803977, r := 339181, t := 298296, hrt := by decide, hc1 := Block64000.hc1803977, hpExp := Block64000.hpExp803977, ht := by decide },
  { original := ⟨64028, by norm_num⟩, p := 803977, hp := Block64000.hp803977, r := 449669, t := 671135, hrt := by decide, hc1 := Block64000.hc1803977, hpExp := Block64000.hpExp803977, ht := by decide },
  { original := ⟨64029, by norm_num⟩, p := 803977, hp := Block64000.hp803977, r := 697755, t := 638523, hrt := by decide, hc1 := Block64000.hc1803977, hpExp := Block64000.hpExp803977, ht := by decide },
  { original := ⟨64030, by norm_num⟩, p := 803987, hp := Block64000.hp803987, r := 241672, t := 333989, hrt := by decide, hc1 := Block64000.hc1803987, hpExp := Block64000.hpExp803987, ht := by decide },
  { original := ⟨64031, by norm_num⟩, p := 803989, hp := Block64000.hp803989, r := 717351, t := 169141, hrt := by decide, hc1 := Block64000.hc1803989, hpExp := Block64000.hpExp803989, ht := by decide },
  { original := ⟨64032, by norm_num⟩, p := 804017, hp := Block64000.hp804017, r := 141268, t := 579731, hrt := by decide, hc1 := Block64000.hc1804017, hpExp := Block64000.hpExp804017, ht := by decide },
  { original := ⟨64033, by norm_num⟩, p := 804017, hp := Block64000.hp804017, r := 151532, t := 532971, hrt := by decide, hc1 := Block64000.hc1804017, hpExp := Block64000.hpExp804017, ht := by decide },
  { original := ⟨64034, by norm_num⟩, p := 804017, hp := Block64000.hp804017, r := 643167, t := 495332, hrt := by decide, hc1 := Block64000.hc1804017, hpExp := Block64000.hpExp804017, ht := by decide },
  { original := ⟨64035, by norm_num⟩, p := 804031, hp := Block64000.hp804031, r := 277176, t := 504736, hrt := by decide, hc1 := Block64000.hc1804031, hpExp := Block64000.hpExp804031, ht := by decide },
  { original := ⟨64036, by norm_num⟩, p := 804073, hp := Block64000.hp804073, r := 610840, t := 246521, hrt := by decide, hc1 := Block64000.hc1804073, hpExp := Block64000.hpExp804073, ht := by decide },
  { original := ⟨64037, by norm_num⟩, p := 804077, hp := Block64000.hp804077, r := 11096, t := 76113, hrt := by decide, hc1 := Block64000.hc1804077, hpExp := Block64000.hpExp804077, ht := by decide },
  { original := ⟨64038, by norm_num⟩, p := 804077, hp := Block64000.hp804077, r := 296990, t := 508022, hrt := by decide, hc1 := Block64000.hc1804077, hpExp := Block64000.hpExp804077, ht := by decide },
  { original := ⟨64039, by norm_num⟩, p := 804077, hp := Block64000.hp804077, r := 393065, t := 219942, hrt := by decide, hc1 := Block64000.hc1804077, hpExp := Block64000.hpExp804077, ht := by decide },
  { original := ⟨64040, by norm_num⟩, p := 804091, hp := Block64000.hp804091, r := 86188, t := 750645, hrt := by decide, hc1 := Block64000.hc1804091, hpExp := Block64000.hpExp804091, ht := by decide },
  { original := ⟨64041, by norm_num⟩, p := 804091, hp := Block64000.hp804091, r := 151142, t := 433407, hrt := by decide, hc1 := Block64000.hc1804091, hpExp := Block64000.hpExp804091, ht := by decide },
  { original := ⟨64042, by norm_num⟩, p := 804091, hp := Block64000.hp804091, r := 255092, t := 424130, hrt := by decide, hc1 := Block64000.hc1804091, hpExp := Block64000.hpExp804091, ht := by decide },
  { original := ⟨64043, by norm_num⟩, p := 804113, hp := Block64000.hp804113, r := 797367, t := 606529, hrt := by decide, hc1 := Block64000.hc1804113, hpExp := Block64000.hpExp804113, ht := by decide },
  { original := ⟨64044, by norm_num⟩, p := 804127, hp := Block64000.hp804127, r := 155037, t := 339367, hrt := by decide, hc1 := Block64000.hc1804127, hpExp := Block64000.hpExp804127, ht := by decide },
  { original := ⟨64045, by norm_num⟩, p := 804161, hp := Block64000.hp804161, r := 545806, t := 669714, hrt := by decide, hc1 := Block64000.hc1804161, hpExp := Block64000.hpExp804161, ht := by decide },
  { original := ⟨64046, by norm_num⟩, p := 804179, hp := Block64000.hp804179, r := 289432, t := 497298, hrt := by decide, hc1 := Block64000.hc1804179, hpExp := Block64000.hpExp804179, ht := by decide },
  { original := ⟨64047, by norm_num⟩, p := 804191, hp := Block64000.hp804191, r := 168837, t := 501654, hrt := by decide, hc1 := Block64000.hc1804191, hpExp := Block64000.hpExp804191, ht := by decide },
  { original := ⟨64048, by norm_num⟩, p := 804197, hp := Block64000.hp804197, r := 218167, t := 394181, hrt := by decide, hc1 := Block64000.hc1804197, hpExp := Block64000.hpExp804197, ht := by decide },
  { original := ⟨64049, by norm_num⟩, p := 804211, hp := Block64000.hp804211, r := 84234, t := 92420, hrt := by decide, hc1 := Block64000.hc1804211, hpExp := Block64000.hpExp804211, ht := by decide },
  { original := ⟨64050, by norm_num⟩, p := 804283, hp := Block64000.hp804283, r := 237158, t := 751571, hrt := by decide, hc1 := Block64000.hc1804283, hpExp := Block64000.hpExp804283, ht := by decide },
  { original := ⟨64051, by norm_num⟩, p := 804317, hp := Block64000.hp804317, r := 749700, t := 328295, hrt := by decide, hc1 := Block64000.hc1804317, hpExp := Block64000.hpExp804317, ht := by decide },
  { original := ⟨64052, by norm_num⟩, p := 804337, hp := Block64000.hp804337, r := 244460, t := 41440, hrt := by decide, hc1 := Block64000.hc1804337, hpExp := Block64000.hpExp804337, ht := by decide },
  { original := ⟨64053, by norm_num⟩, p := 804367, hp := Block64000.hp804367, r := 540512, t := 528275, hrt := by decide, hc1 := Block64000.hc1804367, hpExp := Block64000.hpExp804367, ht := by decide },
  { original := ⟨64054, by norm_num⟩, p := 804367, hp := Block64000.hp804367, r := 628915, t := 592935, hrt := by decide, hc1 := Block64000.hc1804367, hpExp := Block64000.hpExp804367, ht := by decide },
  { original := ⟨64055, by norm_num⟩, p := 804367, hp := Block64000.hp804367, r := 695020, t := 487524, hrt := by decide, hc1 := Block64000.hc1804367, hpExp := Block64000.hpExp804367, ht := by decide },
  { original := ⟨64056, by norm_num⟩, p := 804371, hp := Block64000.hp804371, r := 582757, t := 198745, hrt := by decide, hc1 := Block64000.hc1804371, hpExp := Block64000.hpExp804371, ht := by decide },
  { original := ⟨64057, by norm_num⟩, p := 804383, hp := Block64000.hp804383, r := 218570, t := 95463, hrt := by decide, hc1 := Block64000.hc1804383, hpExp := Block64000.hpExp804383, ht := by decide },
  { original := ⟨64058, by norm_num⟩, p := 804409, hp := Block64000.hp804409, r := 581409, t := 249186, hrt := by decide, hc1 := Block64000.hc1804409, hpExp := Block64000.hpExp804409, ht := by decide },
  { original := ⟨64059, by norm_num⟩, p := 804443, hp := Block64000.hp804443, r := 422751, t := 156521, hrt := by decide, hc1 := Block64000.hc1804443, hpExp := Block64000.hpExp804443, ht := by decide },
  { original := ⟨64060, by norm_num⟩, p := 804443, hp := Block64000.hp804443, r := 445068, t := 591383, hrt := by decide, hc1 := Block64000.hc1804443, hpExp := Block64000.hpExp804443, ht := by decide },
  { original := ⟨64061, by norm_num⟩, p := 804443, hp := Block64000.hp804443, r := 706268, t := 56539, hrt := by decide, hc1 := Block64000.hc1804443, hpExp := Block64000.hpExp804443, ht := by decide },
  { original := ⟨64062, by norm_num⟩, p := 804449, hp := Block64000.hp804449, r := 52374, t := 7109, hrt := by decide, hc1 := Block64000.hc1804449, hpExp := Block64000.hpExp804449, ht := by decide },
  { original := ⟨64063, by norm_num⟩, p := 804449, hp := Block64000.hp804449, r := 162836, t := 83692, hrt := by decide, hc1 := Block64000.hc1804449, hpExp := Block64000.hpExp804449, ht := by decide },
  { original := ⟨64064, by norm_num⟩, p := 804449, hp := Block64000.hp804449, r := 300964, t := 713648, hrt := by decide, hc1 := Block64000.hc1804449, hpExp := Block64000.hpExp804449, ht := by decide },
  { original := ⟨64065, by norm_num⟩, p := 804497, hp := Block64000.hp804497, r := 431066, t := 505023, hrt := by decide, hc1 := Block64000.hc1804497, hpExp := Block64000.hpExp804497, ht := by decide },
  { original := ⟨64066, by norm_num⟩, p := 804497, hp := Block64000.hp804497, r := 467544, t := 144555, hrt := by decide, hc1 := Block64000.hc1804497, hpExp := Block64000.hpExp804497, ht := by decide },
  { original := ⟨64067, by norm_num⟩, p := 804497, hp := Block64000.hp804497, r := 596717, t := 154919, hrt := by decide, hc1 := Block64000.hc1804497, hpExp := Block64000.hpExp804497, ht := by decide },
  { original := ⟨64068, by norm_num⟩, p := 804511, hp := Block64000.hp804511, r := 733098, t := 654637, hrt := by decide, hc1 := Block64000.hc1804511, hpExp := Block64000.hpExp804511, ht := by decide },
  { original := ⟨64069, by norm_num⟩, p := 804521, hp := Block64000.hp804521, r := 725545, t := 204080, hrt := by decide, hc1 := Block64000.hc1804521, hpExp := Block64000.hpExp804521, ht := by decide },
  { original := ⟨64070, by norm_num⟩, p := 804523, hp := Block64000.hp804523, r := 581388, t := 607622, hrt := by decide, hc1 := Block64000.hc1804523, hpExp := Block64000.hpExp804523, ht := by decide },
  { original := ⟨64071, by norm_num⟩, p := 804523, hp := Block64000.hp804523, r := 631791, t := 539934, hrt := by decide, hc1 := Block64000.hc1804523, hpExp := Block64000.hpExp804523, ht := by decide },
  { original := ⟨64072, by norm_num⟩, p := 804523, hp := Block64000.hp804523, r := 639570, t := 461490, hrt := by decide, hc1 := Block64000.hc1804523, hpExp := Block64000.hpExp804523, ht := by decide },
  { original := ⟨64073, by norm_num⟩, p := 804541, hp := Block64000.hp804541, r := 115550, t := 337553, hrt := by decide, hc1 := Block64000.hc1804541, hpExp := Block64000.hpExp804541, ht := by decide },
  { original := ⟨64074, by norm_num⟩, p := 804553, hp := Block64000.hp804553, r := 127593, t := 273995, hrt := by decide, hc1 := Block64000.hc1804553, hpExp := Block64000.hpExp804553, ht := by decide },
  { original := ⟨64075, by norm_num⟩, p := 804553, hp := Block64000.hp804553, r := 557401, t := 159597, hrt := by decide, hc1 := Block64000.hc1804553, hpExp := Block64000.hpExp804553, ht := by decide },
  { original := ⟨64076, by norm_num⟩, p := 804553, hp := Block64000.hp804553, r := 716213, t := 370961, hrt := by decide, hc1 := Block64000.hc1804553, hpExp := Block64000.hpExp804553, ht := by decide },
  { original := ⟨64077, by norm_num⟩, p := 804571, hp := Block64000.hp804571, r := 338553, t := 645568, hrt := by decide, hc1 := Block64000.hc1804571, hpExp := Block64000.hpExp804571, ht := by decide },
  { original := ⟨64078, by norm_num⟩, p := 804581, hp := Block64000.hp804581, r := 299770, t := 110195, hrt := by decide, hc1 := Block64000.hc1804581, hpExp := Block64000.hpExp804581, ht := by decide },
  { original := ⟨64079, by norm_num⟩, p := 804581, hp := Block64000.hp804581, r := 304513, t := 139842, hrt := by decide, hc1 := Block64000.hc1804581, hpExp := Block64000.hpExp804581, ht := by decide },
  { original := ⟨64080, by norm_num⟩, p := 804581, hp := Block64000.hp804581, r := 365566, t := 554544, hrt := by decide, hc1 := Block64000.hc1804581, hpExp := Block64000.hpExp804581, ht := by decide },
  { original := ⟨64081, by norm_num⟩, p := 804607, hp := Block64000.hp804607, r := 271306, t := 507049, hrt := by decide, hc1 := Block64000.hc1804607, hpExp := Block64000.hpExp804607, ht := by decide },
  { original := ⟨64082, by norm_num⟩, p := 804613, hp := Block64000.hp804613, r := 84056, t := 721820, hrt := by decide, hc1 := Block64000.hc1804613, hpExp := Block64000.hpExp804613, ht := by decide },
  { original := ⟨64083, by norm_num⟩, p := 804613, hp := Block64000.hp804613, r := 262365, t := 555391, hrt := by decide, hc1 := Block64000.hc1804613, hpExp := Block64000.hpExp804613, ht := by decide },
  { original := ⟨64084, by norm_num⟩, p := 804613, hp := Block64000.hp804613, r := 699507, t := 332015, hrt := by decide, hc1 := Block64000.hc1804613, hpExp := Block64000.hpExp804613, ht := by decide },
  { original := ⟨64085, by norm_num⟩, p := 804619, hp := Block64000.hp804619, r := 543592, t := 245843, hrt := by decide, hc1 := Block64000.hc1804619, hpExp := Block64000.hpExp804619, ht := by decide },
  { original := ⟨64086, by norm_num⟩, p := 804653, hp := Block64000.hp804653, r := 362357, t := 745693, hrt := by decide, hc1 := Block64000.hc1804653, hpExp := Block64000.hpExp804653, ht := by decide },
  { original := ⟨64087, by norm_num⟩, p := 804697, hp := Block64000.hp804697, r := 168814, t := 57820, hrt := by decide, hc1 := Block64000.hc1804697, hpExp := Block64000.hpExp804697, ht := by decide },
  { original := ⟨64088, by norm_num⟩, p := 804703, hp := Block64000.hp804703, r := 272293, t := 83760, hrt := by decide, hc1 := Block64000.hc1804703, hpExp := Block64000.hpExp804703, ht := by decide },
  { original := ⟨64089, by norm_num⟩, p := 804703, hp := Block64000.hp804703, r := 294642, t := 318726, hrt := by decide, hc1 := Block64000.hc1804703, hpExp := Block64000.hpExp804703, ht := by decide },
  { original := ⟨64090, by norm_num⟩, p := 804703, hp := Block64000.hp804703, r := 670468, t := 402217, hrt := by decide, hc1 := Block64000.hc1804703, hpExp := Block64000.hpExp804703, ht := by decide },
  { original := ⟨64091, by norm_num⟩, p := 804709, hp := Block64000.hp804709, r := 386905, t := 161650, hrt := by decide, hc1 := Block64000.hc1804709, hpExp := Block64000.hpExp804709, ht := by decide },
  { original := ⟨64092, by norm_num⟩, p := 804743, hp := Block64000.hp804743, r := 177245, t := 660404, hrt := by decide, hc1 := Block64000.hc1804743, hpExp := Block64000.hpExp804743, ht := by decide },
  { original := ⟨64093, by norm_num⟩, p := 804743, hp := Block64000.hp804743, r := 233589, t := 43689, hrt := by decide, hc1 := Block64000.hc1804743, hpExp := Block64000.hpExp804743, ht := by decide },
  { original := ⟨64094, by norm_num⟩, p := 804743, hp := Block64000.hp804743, r := 273153, t := 100650, hrt := by decide, hc1 := Block64000.hc1804743, hpExp := Block64000.hpExp804743, ht := by decide },
  { original := ⟨64095, by norm_num⟩, p := 804757, hp := Block64000.hp804757, r := 769087, t := 706548, hrt := by decide, hc1 := Block64000.hc1804757, hpExp := Block64000.hpExp804757, ht := by decide },
  { original := ⟨64096, by norm_num⟩, p := 804767, hp := Block64000.hp804767, r := 428509, t := 283559, hrt := by decide, hc1 := Block64000.hc1804767, hpExp := Block64000.hpExp804767, ht := by decide },
  { original := ⟨64097, by norm_num⟩, p := 804823, hp := Block64000.hp804823, r := 591288, t := 39313, hrt := by decide, hc1 := Block64000.hc1804823, hpExp := Block64000.hpExp804823, ht := by decide },
  { original := ⟨64098, by norm_num⟩, p := 804829, hp := Block64000.hp804829, r := 521703, t := 583400, hrt := by decide, hc1 := Block64000.hc1804829, hpExp := Block64000.hpExp804829, ht := by decide },
  { original := ⟨64099, by norm_num⟩, p := 804847, hp := Block64000.hp804847, r := 340965, t := 92813, hrt := by decide, hc1 := Block64000.hc1804847, hpExp := Block64000.hpExp804847, ht := by decide },
  { original := ⟨64100, by norm_num⟩, p := 804857, hp := Block64000.hp804857, r := 618108, t := 719431, hrt := by decide, hc1 := Block64000.hc1804857, hpExp := Block64000.hpExp804857, ht := by decide },
  { original := ⟨64101, by norm_num⟩, p := 804889, hp := Block64000.hp804889, r := 317571, t := 318071, hrt := by decide, hc1 := Block64000.hc1804889, hpExp := Block64000.hpExp804889, ht := by decide },
  { original := ⟨64102, by norm_num⟩, p := 804901, hp := Block64000.hp804901, r := 677872, t := 112214, hrt := by decide, hc1 := Block64000.hc1804901, hpExp := Block64000.hpExp804901, ht := by decide },
  { original := ⟨64103, by norm_num⟩, p := 804919, hp := Block64000.hp804919, r := 364776, t := 316385, hrt := by decide, hc1 := Block64000.hc1804919, hpExp := Block64000.hpExp804919, ht := by decide },
  { original := ⟨64104, by norm_num⟩, p := 804941, hp := Block64000.hp804941, r := 685421, t := 672586, hrt := by decide, hc1 := Block64000.hc1804941, hpExp := Block64000.hpExp804941, ht := by decide },
  { original := ⟨64105, by norm_num⟩, p := 804943, hp := Block64000.hp804943, r := 510071, t := 568033, hrt := by decide, hc1 := Block64000.hc1804943, hpExp := Block64000.hpExp804943, ht := by decide },
  { original := ⟨64106, by norm_num⟩, p := 804943, hp := Block64000.hp804943, r := 566480, t := 528661, hrt := by decide, hc1 := Block64000.hc1804943, hpExp := Block64000.hpExp804943, ht := by decide },
  { original := ⟨64107, by norm_num⟩, p := 804943, hp := Block64000.hp804943, r := 763505, t := 513192, hrt := by decide, hc1 := Block64000.hc1804943, hpExp := Block64000.hpExp804943, ht := by decide },
  { original := ⟨64108, by norm_num⟩, p := 804983, hp := Block64000.hp804983, r := 320343, t := 31009, hrt := by decide, hc1 := Block64000.hc1804983, hpExp := Block64000.hpExp804983, ht := by decide },
  { original := ⟨64109, by norm_num⟩, p := 804983, hp := Block64000.hp804983, r := 444311, t := 22081, hrt := by decide, hc1 := Block64000.hc1804983, hpExp := Block64000.hpExp804983, ht := by decide },
  { original := ⟨64110, by norm_num⟩, p := 804983, hp := Block64000.hp804983, r := 561920, t := 751893, hrt := by decide, hc1 := Block64000.hc1804983, hpExp := Block64000.hpExp804983, ht := by decide },
  { original := ⟨64111, by norm_num⟩, p := 804989, hp := Block64000.hp804989, r := 775021, t := 738672, hrt := by decide, hc1 := Block64000.hc1804989, hpExp := Block64000.hpExp804989, ht := by decide },
  { original := ⟨64112, by norm_num⟩, p := 804997, hp := Block64000.hp804997, r := 11193, t := 149194, hrt := by decide, hc1 := Block64000.hc1804997, hpExp := Block64000.hpExp804997, ht := by decide },
  { original := ⟨64113, by norm_num⟩, p := 804997, hp := Block64000.hp804997, r := 425223, t := 533017, hrt := by decide, hc1 := Block64000.hc1804997, hpExp := Block64000.hpExp804997, ht := by decide },
  { original := ⟨64114, by norm_num⟩, p := 804997, hp := Block64000.hp804997, r := 530571, t := 122786, hrt := by decide, hc1 := Block64000.hc1804997, hpExp := Block64000.hpExp804997, ht := by decide },
  { original := ⟨64115, by norm_num⟩, p := 805019, hp := Block64000.hp805019, r := 105292, t := 446617, hrt := by decide, hc1 := Block64000.hc1805019, hpExp := Block64000.hpExp805019, ht := by decide },
  { original := ⟨64116, by norm_num⟩, p := 805019, hp := Block64000.hp805019, r := 516442, t := 363897, hrt := by decide, hc1 := Block64000.hc1805019, hpExp := Block64000.hpExp805019, ht := by decide },
  { original := ⟨64117, by norm_num⟩, p := 805019, hp := Block64000.hp805019, r := 672354, t := 799524, hrt := by decide, hc1 := Block64000.hc1805019, hpExp := Block64000.hpExp805019, ht := by decide },
  { original := ⟨64118, by norm_num⟩, p := 805027, hp := Block64000.hp805027, r := 140081, t := 413231, hrt := by decide, hc1 := Block64000.hc1805027, hpExp := Block64000.hpExp805027, ht := by decide },
  { original := ⟨64119, by norm_num⟩, p := 805027, hp := Block64000.hp805027, r := 338408, t := 37951, hrt := by decide, hc1 := Block64000.hc1805027, hpExp := Block64000.hpExp805027, ht := by decide },
  { original := ⟨64120, by norm_num⟩, p := 805027, hp := Block64000.hp805027, r := 632099, t := 353845, hrt := by decide, hc1 := Block64000.hc1805027, hpExp := Block64000.hpExp805027, ht := by decide },
  { original := ⟨64121, by norm_num⟩, p := 805033, hp := Block64000.hp805033, r := 11842, t := 535101, hrt := by decide, hc1 := Block64000.hc1805033, hpExp := Block64000.hpExp805033, ht := by decide },
  { original := ⟨64122, by norm_num⟩, p := 805033, hp := Block64000.hp805033, r := 291472, t := 655249, hrt := by decide, hc1 := Block64000.hc1805033, hpExp := Block64000.hpExp805033, ht := by decide },
  { original := ⟨64123, by norm_num⟩, p := 805033, hp := Block64000.hp805033, r := 600660, t := 419716, hrt := by decide, hc1 := Block64000.hc1805033, hpExp := Block64000.hpExp805033, ht := by decide },
  { original := ⟨64124, by norm_num⟩, p := 805067, hp := Block64000.hp805067, r := 128442, t := 276767, hrt := by decide, hc1 := Block64000.hc1805067, hpExp := Block64000.hpExp805067, ht := by decide },
  { original := ⟨64125, by norm_num⟩, p := 805073, hp := Block64000.hp805073, r := 530074, t := 690768, hrt := by decide, hc1 := Block64000.hc1805073, hpExp := Block64000.hpExp805073, ht := by decide },
  { original := ⟨64126, by norm_num⟩, p := 805081, hp := Block64000.hp805081, r := 761495, t := 287684, hrt := by decide, hc1 := Block64000.hc1805081, hpExp := Block64000.hpExp805081, ht := by decide },
  { original := ⟨64127, by norm_num⟩, p := 805097, hp := Block64000.hp805097, r := 765044, t := 172213, hrt := by decide, hc1 := Block64000.hc1805097, hpExp := Block64000.hpExp805097, ht := by decide },
  { original := ⟨64128, by norm_num⟩, p := 805099, hp := Block64000.hp805099, r := 692444, t := 506485, hrt := by decide, hc1 := Block64000.hc1805099, hpExp := Block64000.hpExp805099, ht := by decide },
  { original := ⟨64129, by norm_num⟩, p := 805109, hp := Block64000.hp805109, r := 53767, t := 548968, hrt := by decide, hc1 := Block64000.hc1805109, hpExp := Block64000.hpExp805109, ht := by decide },
  { original := ⟨64130, by norm_num⟩, p := 805109, hp := Block64000.hp805109, r := 146774, t := 4812, hrt := by decide, hc1 := Block64000.hc1805109, hpExp := Block64000.hpExp805109, ht := by decide },
  { original := ⟨64131, by norm_num⟩, p := 805109, hp := Block64000.hp805109, r := 481096, t := 251329, hrt := by decide, hc1 := Block64000.hc1805109, hpExp := Block64000.hpExp805109, ht := by decide },
  { original := ⟨64132, by norm_num⟩, p := 805121, hp := Block64000.hp805121, r := 774726, t := 42732, hrt := by decide, hc1 := Block64000.hc1805121, hpExp := Block64000.hpExp805121, ht := by decide },
  { original := ⟨64133, by norm_num⟩, p := 805153, hp := Block64000.hp805153, r := 53515, t := 524943, hrt := by decide, hc1 := Block64000.hc1805153, hpExp := Block64000.hpExp805153, ht := by decide },
  { original := ⟨64134, by norm_num⟩, p := 805159, hp := Block64000.hp805159, r := 414385, t := 407562, hrt := by decide, hc1 := Block64000.hc1805159, hpExp := Block64000.hpExp805159, ht := by decide },
  { original := ⟨64135, by norm_num⟩, p := 805177, hp := Block64000.hp805177, r := 303256, t := 69327, hrt := by decide, hc1 := Block64000.hc1805177, hpExp := Block64000.hpExp805177, ht := by decide },
  { original := ⟨64136, by norm_num⟩, p := 805177, hp := Block64000.hp805177, r := 362830, t := 770724, hrt := by decide, hc1 := Block64000.hc1805177, hpExp := Block64000.hpExp805177, ht := by decide },
  { original := ⟨64137, by norm_num⟩, p := 805177, hp := Block64000.hp805177, r := 699775, t := 770303, hrt := by decide, hc1 := Block64000.hc1805177, hpExp := Block64000.hpExp805177, ht := by decide },
  { original := ⟨64138, by norm_num⟩, p := 805213, hp := Block64000.hp805213, r := 734235, t := 797574, hrt := by decide, hc1 := Block64000.hc1805213, hpExp := Block64000.hpExp805213, ht := by decide },
  { original := ⟨64139, by norm_num⟩, p := 805241, hp := Block64000.hp805241, r := 82614, t := 680495, hrt := by decide, hc1 := Block64000.hc1805241, hpExp := Block64000.hpExp805241, ht := by decide },
  { original := ⟨64140, by norm_num⟩, p := 805241, hp := Block64000.hp805241, r := 256985, t := 598406, hrt := by decide, hc1 := Block64000.hc1805241, hpExp := Block64000.hpExp805241, ht := by decide },
  { original := ⟨64141, by norm_num⟩, p := 805241, hp := Block64000.hp805241, r := 456455, t := 331581, hrt := by decide, hc1 := Block64000.hc1805241, hpExp := Block64000.hpExp805241, ht := by decide },
  { original := ⟨64142, by norm_num⟩, p := 805249, hp := Block64000.hp805249, r := 402984, t := 721740, hrt := by decide, hc1 := Block64000.hc1805249, hpExp := Block64000.hpExp805249, ht := by decide },
  { original := ⟨64143, by norm_num⟩, p := 805249, hp := Block64000.hp805249, r := 448224, t := 334335, hrt := by decide, hc1 := Block64000.hc1805249, hpExp := Block64000.hpExp805249, ht := by decide },
  { original := ⟨64144, by norm_num⟩, p := 805249, hp := Block64000.hp805249, r := 550542, t := 554423, hrt := by decide, hc1 := Block64000.hc1805249, hpExp := Block64000.hpExp805249, ht := by decide },
  { original := ⟨64145, by norm_num⟩, p := 805267, hp := Block64000.hp805267, r := 789833, t := 374633, hrt := by decide, hc1 := Block64000.hc1805267, hpExp := Block64000.hpExp805267, ht := by decide },
  { original := ⟨64146, by norm_num⟩, p := 805279, hp := Block64000.hp805279, r := 701367, t := 370188, hrt := by decide, hc1 := Block64000.hc1805279, hpExp := Block64000.hpExp805279, ht := by decide },
  { original := ⟨64147, by norm_num⟩, p := 805297, hp := Block64000.hp805297, r := 349546, t := 802222, hrt := by decide, hc1 := Block64000.hc1805297, hpExp := Block64000.hpExp805297, ht := by decide },
  { original := ⟨64148, by norm_num⟩, p := 805309, hp := Block64000.hp805309, r := 109794, t := 477625, hrt := by decide, hc1 := Block64000.hc1805309, hpExp := Block64000.hpExp805309, ht := by decide },
  { original := ⟨64149, by norm_num⟩, p := 805327, hp := Block64000.hp805327, r := 268642, t := 240420, hrt := by decide, hc1 := Block64000.hc1805327, hpExp := Block64000.hpExp805327, ht := by decide },
  { original := ⟨64150, by norm_num⟩, p := 805331, hp := Block64000.hp805331, r := 326479, t := 768964, hrt := by decide, hc1 := Block64000.hc1805331, hpExp := Block64000.hpExp805331, ht := by decide },
  { original := ⟨64151, by norm_num⟩, p := 805339, hp := Block64000.hp805339, r := 85895, t := 743778, hrt := by decide, hc1 := Block64000.hc1805339, hpExp := Block64000.hpExp805339, ht := by decide },
  { original := ⟨64152, by norm_num⟩, p := 805369, hp := Block64000.hp805369, r := 750601, t := 759825, hrt := by decide, hc1 := Block64000.hc1805369, hpExp := Block64000.hpExp805369, ht := by decide },
  { original := ⟨64153, by norm_num⟩, p := 805403, hp := Block64000.hp805403, r := 12986, t := 219341, hrt := by decide, hc1 := Block64000.hc1805403, hpExp := Block64000.hpExp805403, ht := by decide },
  { original := ⟨64154, by norm_num⟩, p := 805403, hp := Block64000.hp805403, r := 714673, t := 505238, hrt := by decide, hc1 := Block64000.hc1805403, hpExp := Block64000.hpExp805403, ht := by decide },
  { original := ⟨64155, by norm_num⟩, p := 805403, hp := Block64000.hp805403, r := 797513, t := 80824, hrt := by decide, hc1 := Block64000.hc1805403, hpExp := Block64000.hpExp805403, ht := by decide },
  { original := ⟨64156, by norm_num⟩, p := 805487, hp := Block64000.hp805487, r := 639014, t := 220175, hrt := by decide, hc1 := Block64000.hc1805487, hpExp := Block64000.hpExp805487, ht := by decide },
  { original := ⟨64157, by norm_num⟩, p := 805499, hp := Block64000.hp805499, r := 52033, t := 482876, hrt := by decide, hc1 := Block64000.hc1805499, hpExp := Block64000.hpExp805499, ht := by decide },
  { original := ⟨64158, by norm_num⟩, p := 805499, hp := Block64000.hp805499, r := 413681, t := 488934, hrt := by decide, hc1 := Block64000.hc1805499, hpExp := Block64000.hpExp805499, ht := by decide },
  { original := ⟨64159, by norm_num⟩, p := 805499, hp := Block64000.hp805499, r := 626706, t := 639188, hrt := by decide, hc1 := Block64000.hc1805499, hpExp := Block64000.hpExp805499, ht := by decide },
  { original := ⟨64160, by norm_num⟩, p := 805501, hp := Block64000.hp805501, r := 335024, t := 140629, hrt := by decide, hc1 := Block64000.hc1805501, hpExp := Block64000.hpExp805501, ht := by decide },
  { original := ⟨64161, by norm_num⟩, p := 805523, hp := Block64000.hp805523, r := 37716, t := 90695, hrt := by decide, hc1 := Block64000.hc1805523, hpExp := Block64000.hpExp805523, ht := by decide },
  { original := ⟨64162, by norm_num⟩, p := 805531, hp := Block64000.hp805531, r := 42392, t := 604768, hrt := by decide, hc1 := Block64000.hc1805531, hpExp := Block64000.hpExp805531, ht := by decide },
  { original := ⟨64163, by norm_num⟩, p := 805573, hp := Block64000.hp805573, r := 25071, t := 496346, hrt := by decide, hc1 := Block64000.hc1805573, hpExp := Block64000.hpExp805573, ht := by decide },
  { original := ⟨64164, by norm_num⟩, p := 805573, hp := Block64000.hp805573, r := 382636, t := 65145, hrt := by decide, hc1 := Block64000.hc1805573, hpExp := Block64000.hpExp805573, ht := by decide },
  { original := ⟨64165, by norm_num⟩, p := 805573, hp := Block64000.hp805573, r := 455321, t := 244082, hrt := by decide, hc1 := Block64000.hc1805573, hpExp := Block64000.hpExp805573, ht := by decide },
  { original := ⟨64166, by norm_num⟩, p := 805583, hp := Block64000.hp805583, r := 101915, t := 101528, hrt := by decide, hc1 := Block64000.hc1805583, hpExp := Block64000.hpExp805583, ht := by decide },
  { original := ⟨64167, by norm_num⟩, p := 805589, hp := Block64000.hp805589, r := 563015, t := 294482, hrt := by decide, hc1 := Block64000.hc1805589, hpExp := Block64000.hpExp805589, ht := by decide },
  { original := ⟨64168, by norm_num⟩, p := 805639, hp := Block64000.hp805639, r := 410568, t := 59224, hrt := by decide, hc1 := Block64000.hc1805639, hpExp := Block64000.hpExp805639, ht := by decide },
  { original := ⟨64169, by norm_num⟩, p := 805687, hp := Block64000.hp805687, r := 32779, t := 116109, hrt := by decide, hc1 := Block64000.hc1805687, hpExp := Block64000.hpExp805687, ht := by decide },
  { original := ⟨64170, by norm_num⟩, p := 805687, hp := Block64000.hp805687, r := 533550, t := 737022, hrt := by decide, hc1 := Block64000.hc1805687, hpExp := Block64000.hpExp805687, ht := by decide },
  { original := ⟨64171, by norm_num⟩, p := 805687, hp := Block64000.hp805687, r := 750755, t := 758243, hrt := by decide, hc1 := Block64000.hc1805687, hpExp := Block64000.hpExp805687, ht := by decide },
  { original := ⟨64172, by norm_num⟩, p := 805711, hp := Block64000.hp805711, r := 71452, t := 601653, hrt := by decide, hc1 := Block64000.hc1805711, hpExp := Block64000.hpExp805711, ht := by decide },
  { original := ⟨64173, by norm_num⟩, p := 805723, hp := Block64000.hp805723, r := 312033, t := 511046, hrt := by decide, hc1 := Block64000.hc1805723, hpExp := Block64000.hpExp805723, ht := by decide },
  { original := ⟨64174, by norm_num⟩, p := 805729, hp := Block64000.hp805729, r := 45884, t := 332510, hrt := by decide, hc1 := Block64000.hc1805729, hpExp := Block64000.hpExp805729, ht := by decide },
  { original := ⟨64175, by norm_num⟩, p := 805741, hp := Block64000.hp805741, r := 361912, t := 489715, hrt := by decide, hc1 := Block64000.hc1805741, hpExp := Block64000.hpExp805741, ht := by decide },
  { original := ⟨64176, by norm_num⟩, p := 805757, hp := Block64000.hp805757, r := 568954, t := 455160, hrt := by decide, hc1 := Block64000.hc1805757, hpExp := Block64000.hpExp805757, ht := by decide },
  { original := ⟨64177, by norm_num⟩, p := 805799, hp := Block64000.hp805799, r := 500843, t := 174667, hrt := by decide, hc1 := Block64000.hc1805799, hpExp := Block64000.hpExp805799, ht := by decide },
  { original := ⟨64178, by norm_num⟩, p := 805799, hp := Block64000.hp805799, r := 641857, t := 759570, hrt := by decide, hc1 := Block64000.hc1805799, hpExp := Block64000.hpExp805799, ht := by decide },
  { original := ⟨64179, by norm_num⟩, p := 805799, hp := Block64000.hp805799, r := 714320, t := 677361, hrt := by decide, hc1 := Block64000.hc1805799, hpExp := Block64000.hpExp805799, ht := by decide },
  { original := ⟨64180, by norm_num⟩, p := 805807, hp := Block64000.hp805807, r := 685661, t := 527128, hrt := by decide, hc1 := Block64000.hc1805807, hpExp := Block64000.hpExp805807, ht := by decide },
  { original := ⟨64181, by norm_num⟩, p := 805853, hp := Block64000.hp805853, r := 247658, t := 488283, hrt := by decide, hc1 := Block64000.hc1805853, hpExp := Block64000.hpExp805853, ht := by decide },
  { original := ⟨64182, by norm_num⟩, p := 805859, hp := Block64000.hp805859, r := 26166, t := 423452, hrt := by decide, hc1 := Block64000.hc1805859, hpExp := Block64000.hpExp805859, ht := by decide },
  { original := ⟨64183, by norm_num⟩, p := 805867, hp := Block64000.hp805867, r := 142367, t := 63105, hrt := by decide, hc1 := Block64000.hc1805867, hpExp := Block64000.hpExp805867, ht := by decide },
  { original := ⟨64184, by norm_num⟩, p := 805873, hp := Block64000.hp805873, r := 262847, t := 350817, hrt := by decide, hc1 := Block64000.hc1805873, hpExp := Block64000.hpExp805873, ht := by decide },
  { original := ⟨64185, by norm_num⟩, p := 805877, hp := Block64000.hp805877, r := 139109, t := 595156, hrt := by decide, hc1 := Block64000.hc1805877, hpExp := Block64000.hpExp805877, ht := by decide },
  { original := ⟨64186, by norm_num⟩, p := 805877, hp := Block64000.hp805877, r := 387087, t := 367417, hrt := by decide, hc1 := Block64000.hc1805877, hpExp := Block64000.hpExp805877, ht := by decide },
  { original := ⟨64187, by norm_num⟩, p := 805877, hp := Block64000.hp805877, r := 658681, t := 649181, hrt := by decide, hc1 := Block64000.hc1805877, hpExp := Block64000.hpExp805877, ht := by decide },
  { original := ⟨64188, by norm_num⟩, p := 805901, hp := Block64000.hp805901, r := 679133, t := 489439, hrt := by decide, hc1 := Block64000.hc1805901, hpExp := Block64000.hpExp805901, ht := by decide },
  { original := ⟨64189, by norm_num⟩, p := 805933, hp := Block64000.hp805933, r := 603183, t := 371312, hrt := by decide, hc1 := Block64000.hc1805933, hpExp := Block64000.hpExp805933, ht := by decide },
  { original := ⟨64190, by norm_num⟩, p := 805967, hp := Block64000.hp805967, r := 248801, t := 465471, hrt := by decide, hc1 := Block64000.hc1805967, hpExp := Block64000.hpExp805967, ht := by decide },
  { original := ⟨64191, by norm_num⟩, p := 805967, hp := Block64000.hp805967, r := 439899, t := 463657, hrt := by decide, hc1 := Block64000.hc1805967, hpExp := Block64000.hpExp805967, ht := by decide },
  { original := ⟨64192, by norm_num⟩, p := 805967, hp := Block64000.hp805967, r := 793074, t := 682806, hrt := by decide, hc1 := Block64000.hc1805967, hpExp := Block64000.hpExp805967, ht := by decide },
  { original := ⟨64193, by norm_num⟩, p := 805991, hp := Block64000.hp805991, r := 240844, t := 574204, hrt := by decide, hc1 := Block64000.hc1805991, hpExp := Block64000.hpExp805991, ht := by decide },
  { original := ⟨64194, by norm_num⟩, p := 806017, hp := Block64000.hp806017, r := 332809, t := 797312, hrt := by decide, hc1 := Block64000.hc1806017, hpExp := Block64000.hpExp806017, ht := by decide },
  { original := ⟨64195, by norm_num⟩, p := 806023, hp := Block64000.hp806023, r := 187980, t := 289292, hrt := by decide, hc1 := Block64000.hc1806023, hpExp := Block64000.hpExp806023, ht := by decide },
  { original := ⟨64196, by norm_num⟩, p := 806023, hp := Block64000.hp806023, r := 461139, t := 311111, hrt := by decide, hc1 := Block64000.hc1806023, hpExp := Block64000.hpExp806023, ht := by decide },
  { original := ⟨64197, by norm_num⟩, p := 806023, hp := Block64000.hp806023, r := 649000, t := 205620, hrt := by decide, hc1 := Block64000.hc1806023, hpExp := Block64000.hpExp806023, ht := by decide },
  { original := ⟨64198, by norm_num⟩, p := 806027, hp := Block64000.hp806027, r := 346107, t := 2655, hrt := by decide, hc1 := Block64000.hc1806027, hpExp := Block64000.hpExp806027, ht := by decide },
  { original := ⟨64199, by norm_num⟩, p := 806027, hp := Block64000.hp806027, r := 644245, t := 14614, hrt := by decide, hc1 := Block64000.hc1806027, hpExp := Block64000.hpExp806027, ht := by decide },
  { original := ⟨64200, by norm_num⟩, p := 806027, hp := Block64000.hp806027, r := 660753, t := 788758, hrt := by decide, hc1 := Block64000.hc1806027, hpExp := Block64000.hpExp806027, ht := by decide },
  { original := ⟨64201, by norm_num⟩, p := 806051, hp := Block64000.hp806051, r := 502829, t := 260914, hrt := by decide, hc1 := Block64000.hc1806051, hpExp := Block64000.hpExp806051, ht := by decide },
  { original := ⟨64202, by norm_num⟩, p := 806051, hp := Block64000.hp806051, r := 554989, t := 654705, hrt := by decide, hc1 := Block64000.hc1806051, hpExp := Block64000.hpExp806051, ht := by decide },
  { original := ⟨64203, by norm_num⟩, p := 806051, hp := Block64000.hp806051, r := 732358, t := 696483, hrt := by decide, hc1 := Block64000.hc1806051, hpExp := Block64000.hpExp806051, ht := by decide },
  { original := ⟨64204, by norm_num⟩, p := 806059, hp := Block64000.hp806059, r := 664988, t := 736651, hrt := by decide, hc1 := Block64000.hc1806059, hpExp := Block64000.hpExp806059, ht := by decide },
  { original := ⟨64205, by norm_num⟩, p := 806087, hp := Block64000.hp806087, r := 508626, t := 661248, hrt := by decide, hc1 := Block64000.hc1806087, hpExp := Block64000.hpExp806087, ht := by decide },
  { original := ⟨64206, by norm_num⟩, p := 806107, hp := Block64000.hp806107, r := 368101, t := 273508, hrt := by decide, hc1 := Block64000.hc1806107, hpExp := Block64000.hpExp806107, ht := by decide },
  { original := ⟨64207, by norm_num⟩, p := 806111, hp := Block64000.hp806111, r := 45463, t := 256927, hrt := by decide, hc1 := Block64000.hc1806111, hpExp := Block64000.hpExp806111, ht := by decide },
  { original := ⟨64208, by norm_num⟩, p := 806137, hp := Block64000.hp806137, r := 226168, t := 205256, hrt := by decide, hc1 := Block64000.hc1806137, hpExp := Block64000.hpExp806137, ht := by decide },
  { original := ⟨64209, by norm_num⟩, p := 806137, hp := Block64000.hp806137, r := 723952, t := 53512, hrt := by decide, hc1 := Block64000.hc1806137, hpExp := Block64000.hpExp806137, ht := by decide },
  { original := ⟨64210, by norm_num⟩, p := 806137, hp := Block64000.hp806137, r := 794325, t := 547369, hrt := by decide, hc1 := Block64000.hc1806137, hpExp := Block64000.hpExp806137, ht := by decide },
  { original := ⟨64211, by norm_num⟩, p := 806203, hp := Block64000.hp806203, r := 235756, t := 448276, hrt := by decide, hc1 := Block64000.hc1806203, hpExp := Block64000.hpExp806203, ht := by decide },
  { original := ⟨64212, by norm_num⟩, p := 806213, hp := Block64000.hp806213, r := 162309, t := 32861, hrt := by decide, hc1 := Block64000.hc1806213, hpExp := Block64000.hpExp806213, ht := by decide },
  { original := ⟨64213, by norm_num⟩, p := 806233, hp := Block64000.hp806233, r := 357956, t := 650665, hrt := by decide, hc1 := Block64000.hc1806233, hpExp := Block64000.hpExp806233, ht := by decide },
  { original := ⟨64214, by norm_num⟩, p := 806257, hp := Block64000.hp806257, r := 49678, t := 329557, hrt := by decide, hc1 := Block64000.hc1806257, hpExp := Block64000.hpExp806257, ht := by decide },
  { original := ⟨64215, by norm_num⟩, p := 806261, hp := Block64000.hp806261, r := 731046, t := 519195, hrt := by decide, hc1 := Block64000.hc1806261, hpExp := Block64000.hpExp806261, ht := by decide },
  { original := ⟨64216, by norm_num⟩, p := 806291, hp := Block64000.hp806291, r := 608517, t := 748816, hrt := by decide, hc1 := Block64000.hc1806291, hpExp := Block64000.hpExp806291, ht := by decide },
  { original := ⟨64217, by norm_num⟩, p := 806297, hp := Block64000.hp806297, r := 276660, t := 547884, hrt := by decide, hc1 := Block64000.hc1806297, hpExp := Block64000.hpExp806297, ht := by decide },
  { original := ⟨64218, by norm_num⟩, p := 806329, hp := Block64000.hp806329, r := 527919, t := 302004, hrt := by decide, hc1 := Block64000.hc1806329, hpExp := Block64000.hpExp806329, ht := by decide },
  { original := ⟨64219, by norm_num⟩, p := 806363, hp := Block64000.hp806363, r := 687213, t := 624966, hrt := by decide, hc1 := Block64000.hc1806363, hpExp := Block64000.hpExp806363, ht := by decide },
  { original := ⟨64220, by norm_num⟩, p := 806369, hp := Block64000.hp806369, r := 415211, t := 436049, hrt := by decide, hc1 := Block64000.hc1806369, hpExp := Block64000.hpExp806369, ht := by decide },
  { original := ⟨64221, by norm_num⟩, p := 806369, hp := Block64000.hp806369, r := 473004, t := 97703, hrt := by decide, hc1 := Block64000.hc1806369, hpExp := Block64000.hpExp806369, ht := by decide },
  { original := ⟨64222, by norm_num⟩, p := 806369, hp := Block64000.hp806369, r := 483304, t := 272617, hrt := by decide, hc1 := Block64000.hc1806369, hpExp := Block64000.hpExp806369, ht := by decide },
  { original := ⟨64223, by norm_num⟩, p := 806371, hp := Block64000.hp806371, r := 797574, t := 745088, hrt := by decide, hc1 := Block64000.hc1806371, hpExp := Block64000.hpExp806371, ht := by decide },
  { original := ⟨64224, by norm_num⟩, p := 806381, hp := Block64000.hp806381, r := 494796, t := 712482, hrt := by decide, hc1 := Block64000.hc1806381, hpExp := Block64000.hpExp806381, ht := by decide },
  { original := ⟨64225, by norm_num⟩, p := 806383, hp := Block64000.hp806383, r := 418223, t := 471473, hrt := by decide, hc1 := Block64000.hc1806383, hpExp := Block64000.hpExp806383, ht := by decide },
  { original := ⟨64226, by norm_num⟩, p := 806389, hp := Block64000.hp806389, r := 43686, t := 358083, hrt := by decide, hc1 := Block64000.hc1806389, hpExp := Block64000.hpExp806389, ht := by decide },
  { original := ⟨64227, by norm_num⟩, p := 806453, hp := Block64000.hp806453, r := 677331, t := 395134, hrt := by decide, hc1 := Block64000.hc1806453, hpExp := Block64000.hpExp806453, ht := by decide },
  { original := ⟨64228, by norm_num⟩, p := 806483, hp := Block64000.hp806483, r := 561123, t := 735126, hrt := by decide, hc1 := Block64000.hc1806483, hpExp := Block64000.hpExp806483, ht := by decide },
  { original := ⟨64229, by norm_num⟩, p := 806503, hp := Block64000.hp806503, r := 795592, t := 800834, hrt := by decide, hc1 := Block64000.hc1806503, hpExp := Block64000.hpExp806503, ht := by decide },
  { original := ⟨64230, by norm_num⟩, p := 806513, hp := Block64000.hp806513, r := 789954, t := 437510, hrt := by decide, hc1 := Block64000.hc1806513, hpExp := Block64000.hpExp806513, ht := by decide },
  { original := ⟨64231, by norm_num⟩, p := 806543, hp := Block64000.hp806543, r := 366543, t := 41236, hrt := by decide, hc1 := Block64000.hc1806543, hpExp := Block64000.hpExp806543, ht := by decide },
  { original := ⟨64232, by norm_num⟩, p := 806543, hp := Block64000.hp806543, r := 509319, t := 731361, hrt := by decide, hc1 := Block64000.hc1806543, hpExp := Block64000.hpExp806543, ht := by decide },
  { original := ⟨64233, by norm_num⟩, p := 806543, hp := Block64000.hp806543, r := 593549, t := 33946, hrt := by decide, hc1 := Block64000.hc1806543, hpExp := Block64000.hpExp806543, ht := by decide },
  { original := ⟨64234, by norm_num⟩, p := 806549, hp := Block64000.hp806549, r := 136632, t := 154049, hrt := by decide, hc1 := Block64000.hc1806549, hpExp := Block64000.hpExp806549, ht := by decide },
  { original := ⟨64235, by norm_num⟩, p := 806579, hp := Block64000.hp806579, r := 642015, t := 620478, hrt := by decide, hc1 := Block64000.hc1806579, hpExp := Block64000.hpExp806579, ht := by decide },
  { original := ⟨64236, by norm_num⟩, p := 806581, hp := Block64000.hp806581, r := 774310, t := 162566, hrt := by decide, hc1 := Block64000.hc1806581, hpExp := Block64000.hpExp806581, ht := by decide },
  { original := ⟨64237, by norm_num⟩, p := 806609, hp := Block64000.hp806609, r := 106395, t := 47731, hrt := by decide, hc1 := Block64000.hc1806609, hpExp := Block64000.hpExp806609, ht := by decide },
  { original := ⟨64238, by norm_num⟩, p := 806639, hp := Block64000.hp806639, r := 159436, t := 111153, hrt := by decide, hc1 := Block64000.hc1806639, hpExp := Block64000.hpExp806639, ht := by decide },
  { original := ⟨64239, by norm_num⟩, p := 806671, hp := Block64000.hp806671, r := 645021, t := 506771, hrt := by decide, hc1 := Block64000.hc1806671, hpExp := Block64000.hpExp806671, ht := by decide },
  { original := ⟨64240, by norm_num⟩, p := 806719, hp := Block64000.hp806719, r := 554601, t := 159701, hrt := by decide, hc1 := Block64000.hc1806719, hpExp := Block64000.hpExp806719, ht := by decide },
  { original := ⟨64241, by norm_num⟩, p := 806761, hp := Block64000.hp806761, r := 128028, t := 398991, hrt := by decide, hc1 := Block64000.hc1806761, hpExp := Block64000.hpExp806761, ht := by decide },
  { original := ⟨64242, by norm_num⟩, p := 806761, hp := Block64000.hp806761, r := 490856, t := 110069, hrt := by decide, hc1 := Block64000.hc1806761, hpExp := Block64000.hpExp806761, ht := by decide },
  { original := ⟨64243, by norm_num⟩, p := 806761, hp := Block64000.hp806761, r := 710269, t := 297701, hrt := by decide, hc1 := Block64000.hc1806761, hpExp := Block64000.hpExp806761, ht := by decide },
  { original := ⟨64244, by norm_num⟩, p := 806783, hp := Block64000.hp806783, r := 101524, t := 395665, hrt := by decide, hc1 := Block64000.hc1806783, hpExp := Block64000.hpExp806783, ht := by decide },
  { original := ⟨64245, by norm_num⟩, p := 806789, hp := Block64000.hp806789, r := 245396, t := 571988, hrt := by decide, hc1 := Block64000.hc1806789, hpExp := Block64000.hpExp806789, ht := by decide },
  { original := ⟨64246, by norm_num⟩, p := 806791, hp := Block64000.hp806791, r := 449520, t := 105549, hrt := by decide, hc1 := Block64000.hc1806791, hpExp := Block64000.hpExp806791, ht := by decide },
  { original := ⟨64247, by norm_num⟩, p := 806801, hp := Block64000.hp806801, r := 473312, t := 345040, hrt := by decide, hc1 := Block64000.hc1806801, hpExp := Block64000.hpExp806801, ht := by decide },
  { original := ⟨64248, by norm_num⟩, p := 806807, hp := Block64000.hp806807, r := 421908, t := 542603, hrt := by decide, hc1 := Block64000.hc1806807, hpExp := Block64000.hpExp806807, ht := by decide },
  { original := ⟨64249, by norm_num⟩, p := 806807, hp := Block64000.hp806807, r := 495278, t := 666550, hrt := by decide, hc1 := Block64000.hc1806807, hpExp := Block64000.hpExp806807, ht := by decide },
  { original := ⟨64250, by norm_num⟩, p := 806807, hp := Block64000.hp806807, r := 698999, t := 404461, hrt := by decide, hc1 := Block64000.hc1806807, hpExp := Block64000.hpExp806807, ht := by decide },
  { original := ⟨64251, by norm_num⟩, p := 806821, hp := Block64000.hp806821, r := 423633, t := 270681, hrt := by decide, hc1 := Block64000.hc1806821, hpExp := Block64000.hpExp806821, ht := by decide },
  { original := ⟨64252, by norm_num⟩, p := 806857, hp := Block64000.hp806857, r := 25402, t := 267611, hrt := by decide, hc1 := Block64000.hc1806857, hpExp := Block64000.hpExp806857, ht := by decide },
  { original := ⟨64253, by norm_num⟩, p := 806893, hp := Block64000.hp806893, r := 307211, t := 643946, hrt := by decide, hc1 := Block64000.hc1806893, hpExp := Block64000.hpExp806893, ht := by decide },
  { original := ⟨64254, by norm_num⟩, p := 806893, hp := Block64000.hp806893, r := 498637, t := 230424, hrt := by decide, hc1 := Block64000.hc1806893, hpExp := Block64000.hpExp806893, ht := by decide },
  { original := ⟨64255, by norm_num⟩, p := 806893, hp := Block64000.hp806893, r := 705420, t := 739416, hrt := by decide, hc1 := Block64000.hc1806893, hpExp := Block64000.hpExp806893, ht := by decide },
  { original := ⟨64256, by norm_num⟩, p := 806903, hp := Block64000.hp806903, r := 2608, t := 73369, hrt := by decide, hc1 := Block64000.hc1806903, hpExp := Block64000.hpExp806903, ht := by decide },
  { original := ⟨64257, by norm_num⟩, p := 806917, hp := Block64000.hp806917, r := 528200, t := 317270, hrt := by decide, hc1 := Block64000.hc1806917, hpExp := Block64000.hpExp806917, ht := by decide },
  { original := ⟨64258, by norm_num⟩, p := 806929, hp := Block64000.hp806929, r := 255819, t := 247102, hrt := by decide, hc1 := Block64000.hc1806929, hpExp := Block64000.hpExp806929, ht := by decide },
  { original := ⟨64259, by norm_num⟩, p := 806941, hp := Block64000.hp806941, r := 576831, t := 273044, hrt := by decide, hc1 := Block64000.hc1806941, hpExp := Block64000.hpExp806941, ht := by decide },
  { original := ⟨64260, by norm_num⟩, p := 806951, hp := Block64000.hp806951, r := 140823, t := 79955, hrt := by decide, hc1 := Block64000.hc1806951, hpExp := Block64000.hpExp806951, ht := by decide },
  { original := ⟨64261, by norm_num⟩, p := 806951, hp := Block64000.hp806951, r := 233644, t := 525885, hrt := by decide, hc1 := Block64000.hc1806951, hpExp := Block64000.hpExp806951, ht := by decide },
  { original := ⟨64262, by norm_num⟩, p := 806951, hp := Block64000.hp806951, r := 707153, t := 201111, hrt := by decide, hc1 := Block64000.hc1806951, hpExp := Block64000.hpExp806951, ht := by decide },
  { original := ⟨64263, by norm_num⟩, p := 807011, hp := Block64000.hp807011, r := 40349, t := 615122, hrt := by decide, hc1 := Block64000.hc1807011, hpExp := Block64000.hpExp807011, ht := by decide },
  { original := ⟨64264, by norm_num⟩, p := 807011, hp := Block64000.hp807011, r := 57988, t := 657005, hrt := by decide, hc1 := Block64000.hc1807011, hpExp := Block64000.hpExp807011, ht := by decide },
  { original := ⟨64265, by norm_num⟩, p := 807011, hp := Block64000.hp807011, r := 299719, t := 341895, hrt := by decide, hc1 := Block64000.hc1807011, hpExp := Block64000.hpExp807011, ht := by decide },
  { original := ⟨64266, by norm_num⟩, p := 807017, hp := Block64000.hp807017, r := 282101, t := 79596, hrt := by decide, hc1 := Block64000.hc1807017, hpExp := Block64000.hpExp807017, ht := by decide },
  { original := ⟨64267, by norm_num⟩, p := 807077, hp := Block64000.hp807077, r := 264393, t := 427451, hrt := by decide, hc1 := Block64000.hc1807077, hpExp := Block64000.hpExp807077, ht := by decide },
  { original := ⟨64268, by norm_num⟩, p := 807077, hp := Block64000.hp807077, r := 479590, t := 411062, hrt := by decide, hc1 := Block64000.hc1807077, hpExp := Block64000.hpExp807077, ht := by decide },
  { original := ⟨64269, by norm_num⟩, p := 807077, hp := Block64000.hp807077, r := 695902, t := 775641, hrt := by decide, hc1 := Block64000.hc1807077, hpExp := Block64000.hpExp807077, ht := by decide },
  { original := ⟨64270, by norm_num⟩, p := 807089, hp := Block64000.hp807089, r := 369321, t := 761560, hrt := by decide, hc1 := Block64000.hc1807089, hpExp := Block64000.hpExp807089, ht := by decide },
  { original := ⟨64271, by norm_num⟩, p := 807113, hp := Block64000.hp807113, r := 359864, t := 19591, hrt := by decide, hc1 := Block64000.hc1807113, hpExp := Block64000.hpExp807113, ht := by decide },
  { original := ⟨64272, by norm_num⟩, p := 807119, hp := Block64000.hp807119, r := 804290, t := 268756, hrt := by decide, hc1 := Block64000.hc1807119, hpExp := Block64000.hpExp807119, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime64000 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert64000 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert64000_original : CertSeq 64000 cert64000 := by intro i; fin_cases i <;> rfl

theorem cert64000_rawRoot (i : Fin 256) : rawEval (cert64000 i).p (cert64000 i).r = 0 := by
  exact cert_rawRoot (cert64000 i)

@[simp] theorem prime64000_absNorm (i : Fin 256) :
    (prime64000 i).asIdeal.absNorm = (cert64000 i).p := by
  simp [prime64000]

@[simp] theorem prime64000_inertiaDeg (i : Fin 256) :
    (prime64000 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime64000]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert64000_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert64000_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime64000_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime64000_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
