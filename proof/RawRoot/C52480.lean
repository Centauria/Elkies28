import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block52480
theorem hp647359 : Nat.Prime 647359 := by norm_num
theorem hc1647359 : (K28Cubic.c1 : ZMod 647359) ≠ 0 := by decide
theorem hpExp647359 : ¬ 647359 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 647359 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp647371 : Nat.Prime 647371 := by norm_num
theorem hc1647371 : (K28Cubic.c1 : ZMod 647371) ≠ 0 := by decide
theorem hpExp647371 : ¬ 647371 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 647371 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp647399 : Nat.Prime 647399 := by norm_num
theorem hc1647399 : (K28Cubic.c1 : ZMod 647399) ≠ 0 := by decide
theorem hpExp647399 : ¬ 647399 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 647399 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp647417 : Nat.Prime 647417 := by norm_num
theorem hc1647417 : (K28Cubic.c1 : ZMod 647417) ≠ 0 := by decide
theorem hpExp647417 : ¬ 647417 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 647417 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp647429 : Nat.Prime 647429 := by norm_num
theorem hc1647429 : (K28Cubic.c1 : ZMod 647429) ≠ 0 := by decide
theorem hpExp647429 : ¬ 647429 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 647429 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp647453 : Nat.Prime 647453 := by norm_num
theorem hc1647453 : (K28Cubic.c1 : ZMod 647453) ≠ 0 := by decide
theorem hpExp647453 : ¬ 647453 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 647453 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp647527 : Nat.Prime 647527 := by norm_num
theorem hc1647527 : (K28Cubic.c1 : ZMod 647527) ≠ 0 := by decide
theorem hpExp647527 : ¬ 647527 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 647527 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp647531 : Nat.Prime 647531 := by norm_num
theorem hc1647531 : (K28Cubic.c1 : ZMod 647531) ≠ 0 := by decide
theorem hpExp647531 : ¬ 647531 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 647531 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp647557 : Nat.Prime 647557 := by norm_num
theorem hc1647557 : (K28Cubic.c1 : ZMod 647557) ≠ 0 := by decide
theorem hpExp647557 : ¬ 647557 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 647557 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp647579 : Nat.Prime 647579 := by norm_num
theorem hc1647579 : (K28Cubic.c1 : ZMod 647579) ≠ 0 := by decide
theorem hpExp647579 : ¬ 647579 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 647579 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp647587 : Nat.Prime 647587 := by norm_num
theorem hc1647587 : (K28Cubic.c1 : ZMod 647587) ≠ 0 := by decide
theorem hpExp647587 : ¬ 647587 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 647587 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp647593 : Nat.Prime 647593 := by norm_num
theorem hc1647593 : (K28Cubic.c1 : ZMod 647593) ≠ 0 := by decide
theorem hpExp647593 : ¬ 647593 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 647593 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp647617 : Nat.Prime 647617 := by norm_num
theorem hc1647617 : (K28Cubic.c1 : ZMod 647617) ≠ 0 := by decide
theorem hpExp647617 : ¬ 647617 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 647617 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp647627 : Nat.Prime 647627 := by norm_num
theorem hc1647627 : (K28Cubic.c1 : ZMod 647627) ≠ 0 := by decide
theorem hpExp647627 : ¬ 647627 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 647627 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp647659 : Nat.Prime 647659 := by norm_num
theorem hc1647659 : (K28Cubic.c1 : ZMod 647659) ≠ 0 := by decide
theorem hpExp647659 : ¬ 647659 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 647659 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp647693 : Nat.Prime 647693 := by norm_num
theorem hc1647693 : (K28Cubic.c1 : ZMod 647693) ≠ 0 := by decide
theorem hpExp647693 : ¬ 647693 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 647693 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp647723 : Nat.Prime 647723 := by norm_num
theorem hc1647723 : (K28Cubic.c1 : ZMod 647723) ≠ 0 := by decide
theorem hpExp647723 : ¬ 647723 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 647723 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp647743 : Nat.Prime 647743 := by norm_num
theorem hc1647743 : (K28Cubic.c1 : ZMod 647743) ≠ 0 := by decide
theorem hpExp647743 : ¬ 647743 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 647743 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp647753 : Nat.Prime 647753 := by norm_num
theorem hc1647753 : (K28Cubic.c1 : ZMod 647753) ≠ 0 := by decide
theorem hpExp647753 : ¬ 647753 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 647753 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp647783 : Nat.Prime 647783 := by norm_num
theorem hc1647783 : (K28Cubic.c1 : ZMod 647783) ≠ 0 := by decide
theorem hpExp647783 : ¬ 647783 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 647783 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp647789 : Nat.Prime 647789 := by norm_num
theorem hc1647789 : (K28Cubic.c1 : ZMod 647789) ≠ 0 := by decide
theorem hpExp647789 : ¬ 647789 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 647789 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp647809 : Nat.Prime 647809 := by norm_num
theorem hc1647809 : (K28Cubic.c1 : ZMod 647809) ≠ 0 := by decide
theorem hpExp647809 : ¬ 647809 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 647809 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp647821 : Nat.Prime 647821 := by norm_num
theorem hc1647821 : (K28Cubic.c1 : ZMod 647821) ≠ 0 := by decide
theorem hpExp647821 : ¬ 647821 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 647821 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp647839 : Nat.Prime 647839 := by norm_num
theorem hc1647839 : (K28Cubic.c1 : ZMod 647839) ≠ 0 := by decide
theorem hpExp647839 : ¬ 647839 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 647839 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp647851 : Nat.Prime 647851 := by norm_num
theorem hc1647851 : (K28Cubic.c1 : ZMod 647851) ≠ 0 := by decide
theorem hpExp647851 : ¬ 647851 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 647851 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp647861 : Nat.Prime 647861 := by norm_num
theorem hc1647861 : (K28Cubic.c1 : ZMod 647861) ≠ 0 := by decide
theorem hpExp647861 : ¬ 647861 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 647861 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp647893 : Nat.Prime 647893 := by norm_num
theorem hc1647893 : (K28Cubic.c1 : ZMod 647893) ≠ 0 := by decide
theorem hpExp647893 : ¬ 647893 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 647893 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp647917 : Nat.Prime 647917 := by norm_num
theorem hc1647917 : (K28Cubic.c1 : ZMod 647917) ≠ 0 := by decide
theorem hpExp647917 : ¬ 647917 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 647917 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp647951 : Nat.Prime 647951 := by norm_num
theorem hc1647951 : (K28Cubic.c1 : ZMod 647951) ≠ 0 := by decide
theorem hpExp647951 : ¬ 647951 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 647951 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp647953 : Nat.Prime 647953 := by norm_num
theorem hc1647953 : (K28Cubic.c1 : ZMod 647953) ≠ 0 := by decide
theorem hpExp647953 : ¬ 647953 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 647953 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp647963 : Nat.Prime 647963 := by norm_num
theorem hc1647963 : (K28Cubic.c1 : ZMod 647963) ≠ 0 := by decide
theorem hpExp647963 : ¬ 647963 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 647963 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp647987 : Nat.Prime 647987 := by norm_num
theorem hc1647987 : (K28Cubic.c1 : ZMod 647987) ≠ 0 := by decide
theorem hpExp647987 : ¬ 647987 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 647987 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp648019 : Nat.Prime 648019 := by norm_num
theorem hc1648019 : (K28Cubic.c1 : ZMod 648019) ≠ 0 := by decide
theorem hpExp648019 : ¬ 648019 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 648019 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp648041 : Nat.Prime 648041 := by norm_num
theorem hc1648041 : (K28Cubic.c1 : ZMod 648041) ≠ 0 := by decide
theorem hpExp648041 : ¬ 648041 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 648041 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp648059 : Nat.Prime 648059 := by norm_num
theorem hc1648059 : (K28Cubic.c1 : ZMod 648059) ≠ 0 := by decide
theorem hpExp648059 : ¬ 648059 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 648059 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp648073 : Nat.Prime 648073 := by norm_num
theorem hc1648073 : (K28Cubic.c1 : ZMod 648073) ≠ 0 := by decide
theorem hpExp648073 : ¬ 648073 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 648073 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp648079 : Nat.Prime 648079 := by norm_num
theorem hc1648079 : (K28Cubic.c1 : ZMod 648079) ≠ 0 := by decide
theorem hpExp648079 : ¬ 648079 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 648079 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp648097 : Nat.Prime 648097 := by norm_num
theorem hc1648097 : (K28Cubic.c1 : ZMod 648097) ≠ 0 := by decide
theorem hpExp648097 : ¬ 648097 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 648097 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp648107 : Nat.Prime 648107 := by norm_num
theorem hc1648107 : (K28Cubic.c1 : ZMod 648107) ≠ 0 := by decide
theorem hpExp648107 : ¬ 648107 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 648107 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp648173 : Nat.Prime 648173 := by norm_num
theorem hc1648173 : (K28Cubic.c1 : ZMod 648173) ≠ 0 := by decide
theorem hpExp648173 : ¬ 648173 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 648173 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp648181 : Nat.Prime 648181 := by norm_num
theorem hc1648181 : (K28Cubic.c1 : ZMod 648181) ≠ 0 := by decide
theorem hpExp648181 : ¬ 648181 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 648181 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp648191 : Nat.Prime 648191 := by norm_num
theorem hc1648191 : (K28Cubic.c1 : ZMod 648191) ≠ 0 := by decide
theorem hpExp648191 : ¬ 648191 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 648191 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp648199 : Nat.Prime 648199 := by norm_num
theorem hc1648199 : (K28Cubic.c1 : ZMod 648199) ≠ 0 := by decide
theorem hpExp648199 : ¬ 648199 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 648199 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp648217 : Nat.Prime 648217 := by norm_num
theorem hc1648217 : (K28Cubic.c1 : ZMod 648217) ≠ 0 := by decide
theorem hpExp648217 : ¬ 648217 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 648217 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp648229 : Nat.Prime 648229 := by norm_num
theorem hc1648229 : (K28Cubic.c1 : ZMod 648229) ≠ 0 := by decide
theorem hpExp648229 : ¬ 648229 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 648229 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp648239 : Nat.Prime 648239 := by norm_num
theorem hc1648239 : (K28Cubic.c1 : ZMod 648239) ≠ 0 := by decide
theorem hpExp648239 : ¬ 648239 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 648239 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp648257 : Nat.Prime 648257 := by norm_num
theorem hc1648257 : (K28Cubic.c1 : ZMod 648257) ≠ 0 := by decide
theorem hpExp648257 : ¬ 648257 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 648257 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp648259 : Nat.Prime 648259 := by norm_num
theorem hc1648259 : (K28Cubic.c1 : ZMod 648259) ≠ 0 := by decide
theorem hpExp648259 : ¬ 648259 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 648259 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp648283 : Nat.Prime 648283 := by norm_num
theorem hc1648283 : (K28Cubic.c1 : ZMod 648283) ≠ 0 := by decide
theorem hpExp648283 : ¬ 648283 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 648283 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp648293 : Nat.Prime 648293 := by norm_num
theorem hc1648293 : (K28Cubic.c1 : ZMod 648293) ≠ 0 := by decide
theorem hpExp648293 : ¬ 648293 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 648293 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp648317 : Nat.Prime 648317 := by norm_num
theorem hc1648317 : (K28Cubic.c1 : ZMod 648317) ≠ 0 := by decide
theorem hpExp648317 : ¬ 648317 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 648317 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp648331 : Nat.Prime 648331 := by norm_num
theorem hc1648331 : (K28Cubic.c1 : ZMod 648331) ≠ 0 := by decide
theorem hpExp648331 : ¬ 648331 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 648331 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp648341 : Nat.Prime 648341 := by norm_num
theorem hc1648341 : (K28Cubic.c1 : ZMod 648341) ≠ 0 := by decide
theorem hpExp648341 : ¬ 648341 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 648341 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp648371 : Nat.Prime 648371 := by norm_num
theorem hc1648371 : (K28Cubic.c1 : ZMod 648371) ≠ 0 := by decide
theorem hpExp648371 : ¬ 648371 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 648371 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp648383 : Nat.Prime 648383 := by norm_num
theorem hc1648383 : (K28Cubic.c1 : ZMod 648383) ≠ 0 := by decide
theorem hpExp648383 : ¬ 648383 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 648383 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp648433 : Nat.Prime 648433 := by norm_num
theorem hc1648433 : (K28Cubic.c1 : ZMod 648433) ≠ 0 := by decide
theorem hpExp648433 : ¬ 648433 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 648433 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp648481 : Nat.Prime 648481 := by norm_num
theorem hc1648481 : (K28Cubic.c1 : ZMod 648481) ≠ 0 := by decide
theorem hpExp648481 : ¬ 648481 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 648481 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp648509 : Nat.Prime 648509 := by norm_num
theorem hc1648509 : (K28Cubic.c1 : ZMod 648509) ≠ 0 := by decide
theorem hpExp648509 : ¬ 648509 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 648509 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp648563 : Nat.Prime 648563 := by norm_num
theorem hc1648563 : (K28Cubic.c1 : ZMod 648563) ≠ 0 := by decide
theorem hpExp648563 : ¬ 648563 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 648563 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp648607 : Nat.Prime 648607 := by norm_num
theorem hc1648607 : (K28Cubic.c1 : ZMod 648607) ≠ 0 := by decide
theorem hpExp648607 : ¬ 648607 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 648607 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp648629 : Nat.Prime 648629 := by norm_num
theorem hc1648629 : (K28Cubic.c1 : ZMod 648629) ≠ 0 := by decide
theorem hpExp648629 : ¬ 648629 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 648629 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp648631 : Nat.Prime 648631 := by norm_num
theorem hc1648631 : (K28Cubic.c1 : ZMod 648631) ≠ 0 := by decide
theorem hpExp648631 : ¬ 648631 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 648631 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp648671 : Nat.Prime 648671 := by norm_num
theorem hc1648671 : (K28Cubic.c1 : ZMod 648671) ≠ 0 := by decide
theorem hpExp648671 : ¬ 648671 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 648671 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp648677 : Nat.Prime 648677 := by norm_num
theorem hc1648677 : (K28Cubic.c1 : ZMod 648677) ≠ 0 := by decide
theorem hpExp648677 : ¬ 648677 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 648677 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp648689 : Nat.Prime 648689 := by norm_num
theorem hc1648689 : (K28Cubic.c1 : ZMod 648689) ≠ 0 := by decide
theorem hpExp648689 : ¬ 648689 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 648689 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp648719 : Nat.Prime 648719 := by norm_num
theorem hc1648719 : (K28Cubic.c1 : ZMod 648719) ≠ 0 := by decide
theorem hpExp648719 : ¬ 648719 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 648719 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp648731 : Nat.Prime 648731 := by norm_num
theorem hc1648731 : (K28Cubic.c1 : ZMod 648731) ≠ 0 := by decide
theorem hpExp648731 : ¬ 648731 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 648731 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp648779 : Nat.Prime 648779 := by norm_num
theorem hc1648779 : (K28Cubic.c1 : ZMod 648779) ≠ 0 := by decide
theorem hpExp648779 : ¬ 648779 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 648779 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp648803 : Nat.Prime 648803 := by norm_num
theorem hc1648803 : (K28Cubic.c1 : ZMod 648803) ≠ 0 := by decide
theorem hpExp648803 : ¬ 648803 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 648803 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp648841 : Nat.Prime 648841 := by norm_num
theorem hc1648841 : (K28Cubic.c1 : ZMod 648841) ≠ 0 := by decide
theorem hpExp648841 : ¬ 648841 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 648841 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp648859 : Nat.Prime 648859 := by norm_num
theorem hc1648859 : (K28Cubic.c1 : ZMod 648859) ≠ 0 := by decide
theorem hpExp648859 : ¬ 648859 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 648859 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp648863 : Nat.Prime 648863 := by norm_num
theorem hc1648863 : (K28Cubic.c1 : ZMod 648863) ≠ 0 := by decide
theorem hpExp648863 : ¬ 648863 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 648863 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp648871 : Nat.Prime 648871 := by norm_num
theorem hc1648871 : (K28Cubic.c1 : ZMod 648871) ≠ 0 := by decide
theorem hpExp648871 : ¬ 648871 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 648871 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp648887 : Nat.Prime 648887 := by norm_num
theorem hc1648887 : (K28Cubic.c1 : ZMod 648887) ≠ 0 := by decide
theorem hpExp648887 : ¬ 648887 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 648887 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp648889 : Nat.Prime 648889 := by norm_num
theorem hc1648889 : (K28Cubic.c1 : ZMod 648889) ≠ 0 := by decide
theorem hpExp648889 : ¬ 648889 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 648889 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp648911 : Nat.Prime 648911 := by norm_num
theorem hc1648911 : (K28Cubic.c1 : ZMod 648911) ≠ 0 := by decide
theorem hpExp648911 : ¬ 648911 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 648911 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp648931 : Nat.Prime 648931 := by norm_num
theorem hc1648931 : (K28Cubic.c1 : ZMod 648931) ≠ 0 := by decide
theorem hpExp648931 : ¬ 648931 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 648931 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp648937 : Nat.Prime 648937 := by norm_num
theorem hc1648937 : (K28Cubic.c1 : ZMod 648937) ≠ 0 := by decide
theorem hpExp648937 : ¬ 648937 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 648937 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp648961 : Nat.Prime 648961 := by norm_num
theorem hc1648961 : (K28Cubic.c1 : ZMod 648961) ≠ 0 := by decide
theorem hpExp648961 : ¬ 648961 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 648961 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp648997 : Nat.Prime 648997 := by norm_num
theorem hc1648997 : (K28Cubic.c1 : ZMod 648997) ≠ 0 := by decide
theorem hpExp648997 : ¬ 648997 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 648997 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp649001 : Nat.Prime 649001 := by norm_num
theorem hc1649001 : (K28Cubic.c1 : ZMod 649001) ≠ 0 := by decide
theorem hpExp649001 : ¬ 649001 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 649001 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp649007 : Nat.Prime 649007 := by norm_num
theorem hc1649007 : (K28Cubic.c1 : ZMod 649007) ≠ 0 := by decide
theorem hpExp649007 : ¬ 649007 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 649007 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp649039 : Nat.Prime 649039 := by norm_num
theorem hc1649039 : (K28Cubic.c1 : ZMod 649039) ≠ 0 := by decide
theorem hpExp649039 : ¬ 649039 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 649039 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp649063 : Nat.Prime 649063 := by norm_num
theorem hc1649063 : (K28Cubic.c1 : ZMod 649063) ≠ 0 := by decide
theorem hpExp649063 : ¬ 649063 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 649063 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp649069 : Nat.Prime 649069 := by norm_num
theorem hc1649069 : (K28Cubic.c1 : ZMod 649069) ≠ 0 := by decide
theorem hpExp649069 : ¬ 649069 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 649069 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp649079 : Nat.Prime 649079 := by norm_num
theorem hc1649079 : (K28Cubic.c1 : ZMod 649079) ≠ 0 := by decide
theorem hpExp649079 : ¬ 649079 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 649079 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp649081 : Nat.Prime 649081 := by norm_num
theorem hc1649081 : (K28Cubic.c1 : ZMod 649081) ≠ 0 := by decide
theorem hpExp649081 : ¬ 649081 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 649081 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp649093 : Nat.Prime 649093 := by norm_num
theorem hc1649093 : (K28Cubic.c1 : ZMod 649093) ≠ 0 := by decide
theorem hpExp649093 : ¬ 649093 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 649093 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp649123 : Nat.Prime 649123 := by norm_num
theorem hc1649123 : (K28Cubic.c1 : ZMod 649123) ≠ 0 := by decide
theorem hpExp649123 : ¬ 649123 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 649123 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp649141 : Nat.Prime 649141 := by norm_num
theorem hc1649141 : (K28Cubic.c1 : ZMod 649141) ≠ 0 := by decide
theorem hpExp649141 : ¬ 649141 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 649141 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp649147 : Nat.Prime 649147 := by norm_num
theorem hc1649147 : (K28Cubic.c1 : ZMod 649147) ≠ 0 := by decide
theorem hpExp649147 : ¬ 649147 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 649147 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp649151 : Nat.Prime 649151 := by norm_num
theorem hc1649151 : (K28Cubic.c1 : ZMod 649151) ≠ 0 := by decide
theorem hpExp649151 : ¬ 649151 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 649151 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp649157 : Nat.Prime 649157 := by norm_num
theorem hc1649157 : (K28Cubic.c1 : ZMod 649157) ≠ 0 := by decide
theorem hpExp649157 : ¬ 649157 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 649157 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp649183 : Nat.Prime 649183 := by norm_num
theorem hc1649183 : (K28Cubic.c1 : ZMod 649183) ≠ 0 := by decide
theorem hpExp649183 : ¬ 649183 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 649183 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp649261 : Nat.Prime 649261 := by norm_num
theorem hc1649261 : (K28Cubic.c1 : ZMod 649261) ≠ 0 := by decide
theorem hpExp649261 : ¬ 649261 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 649261 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp649277 : Nat.Prime 649277 := by norm_num
theorem hc1649277 : (K28Cubic.c1 : ZMod 649277) ≠ 0 := by decide
theorem hpExp649277 : ¬ 649277 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 649277 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp649279 : Nat.Prime 649279 := by norm_num
theorem hc1649279 : (K28Cubic.c1 : ZMod 649279) ≠ 0 := by decide
theorem hpExp649279 : ¬ 649279 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 649279 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp649283 : Nat.Prime 649283 := by norm_num
theorem hc1649283 : (K28Cubic.c1 : ZMod 649283) ≠ 0 := by decide
theorem hpExp649283 : ¬ 649283 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 649283 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp649291 : Nat.Prime 649291 := by norm_num
theorem hc1649291 : (K28Cubic.c1 : ZMod 649291) ≠ 0 := by decide
theorem hpExp649291 : ¬ 649291 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 649291 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp649307 : Nat.Prime 649307 := by norm_num
theorem hc1649307 : (K28Cubic.c1 : ZMod 649307) ≠ 0 := by decide
theorem hpExp649307 : ¬ 649307 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 649307 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp649321 : Nat.Prime 649321 := by norm_num
theorem hc1649321 : (K28Cubic.c1 : ZMod 649321) ≠ 0 := by decide
theorem hpExp649321 : ¬ 649321 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 649321 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp649361 : Nat.Prime 649361 := by norm_num
theorem hc1649361 : (K28Cubic.c1 : ZMod 649361) ≠ 0 := by decide
theorem hpExp649361 : ¬ 649361 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 649361 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp649379 : Nat.Prime 649379 := by norm_num
theorem hc1649379 : (K28Cubic.c1 : ZMod 649379) ≠ 0 := by decide
theorem hpExp649379 : ¬ 649379 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 649379 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp649421 : Nat.Prime 649421 := by norm_num
theorem hc1649421 : (K28Cubic.c1 : ZMod 649421) ≠ 0 := by decide
theorem hpExp649421 : ¬ 649421 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 649421 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp649427 : Nat.Prime 649427 := by norm_num
theorem hc1649427 : (K28Cubic.c1 : ZMod 649427) ≠ 0 := by decide
theorem hpExp649427 : ¬ 649427 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 649427 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp649457 : Nat.Prime 649457 := by norm_num
theorem hc1649457 : (K28Cubic.c1 : ZMod 649457) ≠ 0 := by decide
theorem hpExp649457 : ¬ 649457 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 649457 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp649471 : Nat.Prime 649471 := by norm_num
theorem hc1649471 : (K28Cubic.c1 : ZMod 649471) ≠ 0 := by decide
theorem hpExp649471 : ¬ 649471 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 649471 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp649483 : Nat.Prime 649483 := by norm_num
theorem hc1649483 : (K28Cubic.c1 : ZMod 649483) ≠ 0 := by decide
theorem hpExp649483 : ¬ 649483 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 649483 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp649499 : Nat.Prime 649499 := by norm_num
theorem hc1649499 : (K28Cubic.c1 : ZMod 649499) ≠ 0 := by decide
theorem hpExp649499 : ¬ 649499 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 649499 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp649507 : Nat.Prime 649507 := by norm_num
theorem hc1649507 : (K28Cubic.c1 : ZMod 649507) ≠ 0 := by decide
theorem hpExp649507 : ¬ 649507 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 649507 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp649511 : Nat.Prime 649511 := by norm_num
theorem hc1649511 : (K28Cubic.c1 : ZMod 649511) ≠ 0 := by decide
theorem hpExp649511 : ¬ 649511 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 649511 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp649529 : Nat.Prime 649529 := by norm_num
theorem hc1649529 : (K28Cubic.c1 : ZMod 649529) ≠ 0 := by decide
theorem hpExp649529 : ¬ 649529 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 649529 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp649541 : Nat.Prime 649541 := by norm_num
theorem hc1649541 : (K28Cubic.c1 : ZMod 649541) ≠ 0 := by decide
theorem hpExp649541 : ¬ 649541 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 649541 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp649567 : Nat.Prime 649567 := by norm_num
theorem hc1649567 : (K28Cubic.c1 : ZMod 649567) ≠ 0 := by decide
theorem hpExp649567 : ¬ 649567 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 649567 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp649577 : Nat.Prime 649577 := by norm_num
theorem hc1649577 : (K28Cubic.c1 : ZMod 649577) ≠ 0 := by decide
theorem hpExp649577 : ¬ 649577 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 649577 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp649613 : Nat.Prime 649613 := by norm_num
theorem hc1649613 : (K28Cubic.c1 : ZMod 649613) ≠ 0 := by decide
theorem hpExp649613 : ¬ 649613 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 649613 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp649619 : Nat.Prime 649619 := by norm_num
theorem hc1649619 : (K28Cubic.c1 : ZMod 649619) ≠ 0 := by decide
theorem hpExp649619 : ¬ 649619 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 649619 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp649631 : Nat.Prime 649631 := by norm_num
theorem hc1649631 : (K28Cubic.c1 : ZMod 649631) ≠ 0 := by decide
theorem hpExp649631 : ¬ 649631 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 649631 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp649633 : Nat.Prime 649633 := by norm_num
theorem hc1649633 : (K28Cubic.c1 : ZMod 649633) ≠ 0 := by decide
theorem hpExp649633 : ¬ 649633 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 649633 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp649651 : Nat.Prime 649651 := by norm_num
theorem hc1649651 : (K28Cubic.c1 : ZMod 649651) ≠ 0 := by decide
theorem hpExp649651 : ¬ 649651 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 649651 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp649661 : Nat.Prime 649661 := by norm_num
theorem hc1649661 : (K28Cubic.c1 : ZMod 649661) ≠ 0 := by decide
theorem hpExp649661 : ¬ 649661 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 649661 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp649697 : Nat.Prime 649697 := by norm_num
theorem hc1649697 : (K28Cubic.c1 : ZMod 649697) ≠ 0 := by decide
theorem hpExp649697 : ¬ 649697 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 649697 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp649709 : Nat.Prime 649709 := by norm_num
theorem hc1649709 : (K28Cubic.c1 : ZMod 649709) ≠ 0 := by decide
theorem hpExp649709 : ¬ 649709 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 649709 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp649717 : Nat.Prime 649717 := by norm_num
theorem hc1649717 : (K28Cubic.c1 : ZMod 649717) ≠ 0 := by decide
theorem hpExp649717 : ¬ 649717 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 649717 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp649739 : Nat.Prime 649739 := by norm_num
theorem hc1649739 : (K28Cubic.c1 : ZMod 649739) ≠ 0 := by decide
theorem hpExp649739 : ¬ 649739 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 649739 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp649769 : Nat.Prime 649769 := by norm_num
theorem hc1649769 : (K28Cubic.c1 : ZMod 649769) ≠ 0 := by decide
theorem hpExp649769 : ¬ 649769 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 649769 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp649771 : Nat.Prime 649771 := by norm_num
theorem hc1649771 : (K28Cubic.c1 : ZMod 649771) ≠ 0 := by decide
theorem hpExp649771 : ¬ 649771 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 649771 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp649777 : Nat.Prime 649777 := by norm_num
theorem hc1649777 : (K28Cubic.c1 : ZMod 649777) ≠ 0 := by decide
theorem hpExp649777 : ¬ 649777 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 649777 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp649783 : Nat.Prime 649783 := by norm_num
theorem hc1649783 : (K28Cubic.c1 : ZMod 649783) ≠ 0 := by decide
theorem hpExp649783 : ¬ 649783 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 649783 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp649787 : Nat.Prime 649787 := by norm_num
theorem hc1649787 : (K28Cubic.c1 : ZMod 649787) ≠ 0 := by decide
theorem hpExp649787 : ¬ 649787 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 649787 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp649801 : Nat.Prime 649801 := by norm_num
theorem hc1649801 : (K28Cubic.c1 : ZMod 649801) ≠ 0 := by decide
theorem hpExp649801 : ¬ 649801 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 649801 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp649829 : Nat.Prime 649829 := by norm_num
theorem hc1649829 : (K28Cubic.c1 : ZMod 649829) ≠ 0 := by decide
theorem hpExp649829 : ¬ 649829 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 649829 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp649849 : Nat.Prime 649849 := by norm_num
theorem hc1649849 : (K28Cubic.c1 : ZMod 649849) ≠ 0 := by decide
theorem hpExp649849 : ¬ 649849 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 649849 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp649879 : Nat.Prime 649879 := by norm_num
theorem hc1649879 : (K28Cubic.c1 : ZMod 649879) ≠ 0 := by decide
theorem hpExp649879 : ¬ 649879 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 649879 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp649897 : Nat.Prime 649897 := by norm_num
theorem hc1649897 : (K28Cubic.c1 : ZMod 649897) ≠ 0 := by decide
theorem hpExp649897 : ¬ 649897 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 649897 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp649907 : Nat.Prime 649907 := by norm_num
theorem hc1649907 : (K28Cubic.c1 : ZMod 649907) ≠ 0 := by decide
theorem hpExp649907 : ¬ 649907 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 649907 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp649969 : Nat.Prime 649969 := by norm_num
theorem hc1649969 : (K28Cubic.c1 : ZMod 649969) ≠ 0 := by decide
theorem hpExp649969 : ¬ 649969 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 649969 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp649981 : Nat.Prime 649981 := by norm_num
theorem hc1649981 : (K28Cubic.c1 : ZMod 649981) ≠ 0 := by decide
theorem hpExp649981 : ¬ 649981 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 649981 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp650011 : Nat.Prime 650011 := by norm_num
theorem hc1650011 : (K28Cubic.c1 : ZMod 650011) ≠ 0 := by decide
theorem hpExp650011 : ¬ 650011 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 650011 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp650017 : Nat.Prime 650017 := by norm_num
theorem hc1650017 : (K28Cubic.c1 : ZMod 650017) ≠ 0 := by decide
theorem hpExp650017 : ¬ 650017 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 650017 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp650059 : Nat.Prime 650059 := by norm_num
theorem hc1650059 : (K28Cubic.c1 : ZMod 650059) ≠ 0 := by decide
theorem hpExp650059 : ¬ 650059 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 650059 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp650071 : Nat.Prime 650071 := by norm_num
theorem hc1650071 : (K28Cubic.c1 : ZMod 650071) ≠ 0 := by decide
theorem hpExp650071 : ¬ 650071 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 650071 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp650099 : Nat.Prime 650099 := by norm_num
theorem hc1650099 : (K28Cubic.c1 : ZMod 650099) ≠ 0 := by decide
theorem hpExp650099 : ¬ 650099 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 650099 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp650107 : Nat.Prime 650107 := by norm_num
theorem hc1650107 : (K28Cubic.c1 : ZMod 650107) ≠ 0 := by decide
theorem hpExp650107 : ¬ 650107 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 650107 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp650179 : Nat.Prime 650179 := by norm_num
theorem hc1650179 : (K28Cubic.c1 : ZMod 650179) ≠ 0 := by decide
theorem hpExp650179 : ¬ 650179 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 650179 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp650189 : Nat.Prime 650189 := by norm_num
theorem hc1650189 : (K28Cubic.c1 : ZMod 650189) ≠ 0 := by decide
theorem hpExp650189 : ¬ 650189 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 650189 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp650261 : Nat.Prime 650261 := by norm_num
theorem hc1650261 : (K28Cubic.c1 : ZMod 650261) ≠ 0 := by decide
theorem hpExp650261 : ¬ 650261 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 650261 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp650269 : Nat.Prime 650269 := by norm_num
theorem hc1650269 : (K28Cubic.c1 : ZMod 650269) ≠ 0 := by decide
theorem hpExp650269 : ¬ 650269 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 650269 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp650291 : Nat.Prime 650291 := by norm_num
theorem hc1650291 : (K28Cubic.c1 : ZMod 650291) ≠ 0 := by decide
theorem hpExp650291 : ¬ 650291 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 650291 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp650317 : Nat.Prime 650317 := by norm_num
theorem hc1650317 : (K28Cubic.c1 : ZMod 650317) ≠ 0 := by decide
theorem hpExp650317 : ¬ 650317 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 650317 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp650347 : Nat.Prime 650347 := by norm_num
theorem hc1650347 : (K28Cubic.c1 : ZMod 650347) ≠ 0 := by decide
theorem hpExp650347 : ¬ 650347 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 650347 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp650359 : Nat.Prime 650359 := by norm_num
theorem hc1650359 : (K28Cubic.c1 : ZMod 650359) ≠ 0 := by decide
theorem hpExp650359 : ¬ 650359 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 650359 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp650413 : Nat.Prime 650413 := by norm_num
theorem hc1650413 : (K28Cubic.c1 : ZMod 650413) ≠ 0 := by decide
theorem hpExp650413 : ¬ 650413 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 650413 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp650479 : Nat.Prime 650479 := by norm_num
theorem hc1650479 : (K28Cubic.c1 : ZMod 650479) ≠ 0 := by decide
theorem hpExp650479 : ¬ 650479 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 650479 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp650519 : Nat.Prime 650519 := by norm_num
theorem hc1650519 : (K28Cubic.c1 : ZMod 650519) ≠ 0 := by decide
theorem hpExp650519 : ¬ 650519 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 650519 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp650543 : Nat.Prime 650543 := by norm_num
theorem hc1650543 : (K28Cubic.c1 : ZMod 650543) ≠ 0 := by decide
theorem hpExp650543 : ¬ 650543 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 650543 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp650549 : Nat.Prime 650549 := by norm_num
theorem hc1650549 : (K28Cubic.c1 : ZMod 650549) ≠ 0 := by decide
theorem hpExp650549 : ¬ 650549 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 650549 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp650563 : Nat.Prime 650563 := by norm_num
theorem hc1650563 : (K28Cubic.c1 : ZMod 650563) ≠ 0 := by decide
theorem hpExp650563 : ¬ 650563 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 650563 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp650567 : Nat.Prime 650567 := by norm_num
theorem hc1650567 : (K28Cubic.c1 : ZMod 650567) ≠ 0 := by decide
theorem hpExp650567 : ¬ 650567 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 650567 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp650591 : Nat.Prime 650591 := by norm_num
theorem hc1650591 : (K28Cubic.c1 : ZMod 650591) ≠ 0 := by decide
theorem hpExp650591 : ¬ 650591 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 650591 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp650627 : Nat.Prime 650627 := by norm_num
theorem hc1650627 : (K28Cubic.c1 : ZMod 650627) ≠ 0 := by decide
theorem hpExp650627 : ¬ 650627 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 650627 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp650701 : Nat.Prime 650701 := by norm_num
theorem hc1650701 : (K28Cubic.c1 : ZMod 650701) ≠ 0 := by decide
theorem hpExp650701 : ¬ 650701 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 650701 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp650759 : Nat.Prime 650759 := by norm_num
theorem hc1650759 : (K28Cubic.c1 : ZMod 650759) ≠ 0 := by decide
theorem hpExp650759 : ¬ 650759 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 650759 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp650761 : Nat.Prime 650761 := by norm_num
theorem hc1650761 : (K28Cubic.c1 : ZMod 650761) ≠ 0 := by decide
theorem hpExp650761 : ¬ 650761 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 650761 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp650779 : Nat.Prime 650779 := by norm_num
theorem hc1650779 : (K28Cubic.c1 : ZMod 650779) ≠ 0 := by decide
theorem hpExp650779 : ¬ 650779 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 650779 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp650813 : Nat.Prime 650813 := by norm_num
theorem hc1650813 : (K28Cubic.c1 : ZMod 650813) ≠ 0 := by decide
theorem hpExp650813 : ¬ 650813 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 650813 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp650827 : Nat.Prime 650827 := by norm_num
theorem hc1650827 : (K28Cubic.c1 : ZMod 650827) ≠ 0 := by decide
theorem hpExp650827 : ¬ 650827 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 650827 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp650851 : Nat.Prime 650851 := by norm_num
theorem hc1650851 : (K28Cubic.c1 : ZMod 650851) ≠ 0 := by decide
theorem hpExp650851 : ¬ 650851 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 650851 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block52480

/-- Raw-root certificates 52480 through 52735; original columns are stored explicitly. -/
def cert52480 : Fin 256 → RootCert := ![
  { original := ⟨52497, by norm_num⟩, p := 647359, hp := Block52480.hp647359, r := 559149, t := 573829, hrt := by decide, hc1 := Block52480.hc1647359, hpExp := Block52480.hpExp647359, ht := by decide },
  { original := ⟨52498, by norm_num⟩, p := 647371, hp := Block52480.hp647371, r := 604262, t := 285421, hrt := by decide, hc1 := Block52480.hc1647371, hpExp := Block52480.hpExp647371, ht := by decide },
  { original := ⟨52499, by norm_num⟩, p := 647399, hp := Block52480.hp647399, r := 101952, t := 104071, hrt := by decide, hc1 := Block52480.hc1647399, hpExp := Block52480.hpExp647399, ht := by decide },
  { original := ⟨52500, by norm_num⟩, p := 647417, hp := Block52480.hp647417, r := 415624, t := 513609, hrt := by decide, hc1 := Block52480.hc1647417, hpExp := Block52480.hpExp647417, ht := by decide },
  { original := ⟨52501, by norm_num⟩, p := 647429, hp := Block52480.hp647429, r := 86870, t := 453154, hrt := by decide, hc1 := Block52480.hc1647429, hpExp := Block52480.hpExp647429, ht := by decide },
  { original := ⟨52502, by norm_num⟩, p := 647453, hp := Block52480.hp647453, r := 93944, t := 485418, hrt := by decide, hc1 := Block52480.hc1647453, hpExp := Block52480.hpExp647453, ht := by decide },
  { original := ⟨52503, by norm_num⟩, p := 647453, hp := Block52480.hp647453, r := 169173, t := 311683, hrt := by decide, hc1 := Block52480.hc1647453, hpExp := Block52480.hpExp647453, ht := by decide },
  { original := ⟨52504, by norm_num⟩, p := 647453, hp := Block52480.hp647453, r := 395643, t := 497805, hrt := by decide, hc1 := Block52480.hc1647453, hpExp := Block52480.hpExp647453, ht := by decide },
  { original := ⟨52505, by norm_num⟩, p := 647527, hp := Block52480.hp647527, r := 122563, t := 498554, hrt := by decide, hc1 := Block52480.hc1647527, hpExp := Block52480.hpExp647527, ht := by decide },
  { original := ⟨52506, by norm_num⟩, p := 647531, hp := Block52480.hp647531, r := 962, t := 267549, hrt := by decide, hc1 := Block52480.hc1647531, hpExp := Block52480.hpExp647531, ht := by decide },
  { original := ⟨52507, by norm_num⟩, p := 647557, hp := Block52480.hp647557, r := 77366, t := 518202, hrt := by decide, hc1 := Block52480.hc1647557, hpExp := Block52480.hpExp647557, ht := by decide },
  { original := ⟨52508, by norm_num⟩, p := 647557, hp := Block52480.hp647557, r := 408367, t := 212536, hrt := by decide, hc1 := Block52480.hc1647557, hpExp := Block52480.hpExp647557, ht := by decide },
  { original := ⟨52509, by norm_num⟩, p := 647557, hp := Block52480.hp647557, r := 508445, t := 564376, hrt := by decide, hc1 := Block52480.hc1647557, hpExp := Block52480.hpExp647557, ht := by decide },
  { original := ⟨52510, by norm_num⟩, p := 647579, hp := Block52480.hp647579, r := 56322, t := 54113, hrt := by decide, hc1 := Block52480.hc1647579, hpExp := Block52480.hpExp647579, ht := by decide },
  { original := ⟨52511, by norm_num⟩, p := 647587, hp := Block52480.hp647587, r := 209219, t := 193608, hrt := by decide, hc1 := Block52480.hc1647587, hpExp := Block52480.hpExp647587, ht := by decide },
  { original := ⟨52512, by norm_num⟩, p := 647593, hp := Block52480.hp647593, r := 19621, t := 645606, hrt := by decide, hc1 := Block52480.hc1647593, hpExp := Block52480.hpExp647593, ht := by decide },
  { original := ⟨52513, by norm_num⟩, p := 647617, hp := Block52480.hp647617, r := 95380, t := 323206, hrt := by decide, hc1 := Block52480.hc1647617, hpExp := Block52480.hpExp647617, ht := by decide },
  { original := ⟨52514, by norm_num⟩, p := 647617, hp := Block52480.hp647617, r := 136932, t := 45326, hrt := by decide, hc1 := Block52480.hc1647617, hpExp := Block52480.hpExp647617, ht := by decide },
  { original := ⟨52515, by norm_num⟩, p := 647617, hp := Block52480.hp647617, r := 555934, t := 279085, hrt := by decide, hc1 := Block52480.hc1647617, hpExp := Block52480.hpExp647617, ht := by decide },
  { original := ⟨52516, by norm_num⟩, p := 647627, hp := Block52480.hp647627, r := 127087, t := 431747, hrt := by decide, hc1 := Block52480.hc1647627, hpExp := Block52480.hpExp647627, ht := by decide },
  { original := ⟨52517, by norm_num⟩, p := 647627, hp := Block52480.hp647627, r := 425332, t := 367967, hrt := by decide, hc1 := Block52480.hc1647627, hpExp := Block52480.hpExp647627, ht := by decide },
  { original := ⟨52518, by norm_num⟩, p := 647627, hp := Block52480.hp647627, r := 619733, t := 495540, hrt := by decide, hc1 := Block52480.hc1647627, hpExp := Block52480.hpExp647627, ht := by decide },
  { original := ⟨52519, by norm_num⟩, p := 647659, hp := Block52480.hp647659, r := 3245, t := 273390, hrt := by decide, hc1 := Block52480.hc1647659, hpExp := Block52480.hpExp647659, ht := by decide },
  { original := ⟨52520, by norm_num⟩, p := 647693, hp := Block52480.hp647693, r := 387813, t := 264003, hrt := by decide, hc1 := Block52480.hc1647693, hpExp := Block52480.hpExp647693, ht := by decide },
  { original := ⟨52521, by norm_num⟩, p := 647723, hp := Block52480.hp647723, r := 553461, t := 305199, hrt := by decide, hc1 := Block52480.hc1647723, hpExp := Block52480.hpExp647723, ht := by decide },
  { original := ⟨52522, by norm_num⟩, p := 647743, hp := Block52480.hp647743, r := 292981, t := 247452, hrt := by decide, hc1 := Block52480.hc1647743, hpExp := Block52480.hpExp647743, ht := by decide },
  { original := ⟨52523, by norm_num⟩, p := 647753, hp := Block52480.hp647753, r := 172430, t := 443517, hrt := by decide, hc1 := Block52480.hc1647753, hpExp := Block52480.hpExp647753, ht := by decide },
  { original := ⟨52524, by norm_num⟩, p := 647753, hp := Block52480.hp647753, r := 209765, t := 499572, hrt := by decide, hc1 := Block52480.hc1647753, hpExp := Block52480.hpExp647753, ht := by decide },
  { original := ⟨52525, by norm_num⟩, p := 647753, hp := Block52480.hp647753, r := 430690, t := 352417, hrt := by decide, hc1 := Block52480.hc1647753, hpExp := Block52480.hpExp647753, ht := by decide },
  { original := ⟨52526, by norm_num⟩, p := 647783, hp := Block52480.hp647783, r := 184249, t := 484788, hrt := by decide, hc1 := Block52480.hc1647783, hpExp := Block52480.hpExp647783, ht := by decide },
  { original := ⟨52527, by norm_num⟩, p := 647783, hp := Block52480.hp647783, r := 339368, t := 561713, hrt := by decide, hc1 := Block52480.hc1647783, hpExp := Block52480.hpExp647783, ht := by decide },
  { original := ⟨52528, by norm_num⟩, p := 647783, hp := Block52480.hp647783, r := 515340, t := 249065, hrt := by decide, hc1 := Block52480.hc1647783, hpExp := Block52480.hpExp647783, ht := by decide },
  { original := ⟨52529, by norm_num⟩, p := 647789, hp := Block52480.hp647789, r := 95835, t := 164747, hrt := by decide, hc1 := Block52480.hc1647789, hpExp := Block52480.hpExp647789, ht := by decide },
  { original := ⟨52530, by norm_num⟩, p := 647809, hp := Block52480.hp647809, r := 44118, t := 309066, hrt := by decide, hc1 := Block52480.hc1647809, hpExp := Block52480.hpExp647809, ht := by decide },
  { original := ⟨52531, by norm_num⟩, p := 647821, hp := Block52480.hp647821, r := 231349, t := 521608, hrt := by decide, hc1 := Block52480.hc1647821, hpExp := Block52480.hpExp647821, ht := by decide },
  { original := ⟨52532, by norm_num⟩, p := 647839, hp := Block52480.hp647839, r := 558860, t := 160427, hrt := by decide, hc1 := Block52480.hc1647839, hpExp := Block52480.hpExp647839, ht := by decide },
  { original := ⟨52533, by norm_num⟩, p := 647851, hp := Block52480.hp647851, r := 482410, t := 571730, hrt := by decide, hc1 := Block52480.hc1647851, hpExp := Block52480.hpExp647851, ht := by decide },
  { original := ⟨52534, by norm_num⟩, p := 647861, hp := Block52480.hp647861, r := 64003, t := 182870, hrt := by decide, hc1 := Block52480.hc1647861, hpExp := Block52480.hpExp647861, ht := by decide },
  { original := ⟨52535, by norm_num⟩, p := 647861, hp := Block52480.hp647861, r := 208061, t := 8356, hrt := by decide, hc1 := Block52480.hc1647861, hpExp := Block52480.hpExp647861, ht := by decide },
  { original := ⟨52536, by norm_num⟩, p := 647861, hp := Block52480.hp647861, r := 645627, t := 456635, hrt := by decide, hc1 := Block52480.hc1647861, hpExp := Block52480.hpExp647861, ht := by decide },
  { original := ⟨52537, by norm_num⟩, p := 647893, hp := Block52480.hp647893, r := 199643, t := 623019, hrt := by decide, hc1 := Block52480.hc1647893, hpExp := Block52480.hpExp647893, ht := by decide },
  { original := ⟨52538, by norm_num⟩, p := 647917, hp := Block52480.hp647917, r := 328573, t := 193302, hrt := by decide, hc1 := Block52480.hc1647917, hpExp := Block52480.hpExp647917, ht := by decide },
  { original := ⟨52539, by norm_num⟩, p := 647951, hp := Block52480.hp647951, r := 13071, t := 210782, hrt := by decide, hc1 := Block52480.hc1647951, hpExp := Block52480.hpExp647951, ht := by decide },
  { original := ⟨52540, by norm_num⟩, p := 647951, hp := Block52480.hp647951, r := 55180, t := 617542, hrt := by decide, hc1 := Block52480.hc1647951, hpExp := Block52480.hpExp647951, ht := by decide },
  { original := ⟨52541, by norm_num⟩, p := 647951, hp := Block52480.hp647951, r := 329567, t := 467578, hrt := by decide, hc1 := Block52480.hc1647951, hpExp := Block52480.hpExp647951, ht := by decide },
  { original := ⟨52542, by norm_num⟩, p := 647953, hp := Block52480.hp647953, r := 180279, t := 637363, hrt := by decide, hc1 := Block52480.hc1647953, hpExp := Block52480.hpExp647953, ht := by decide },
  { original := ⟨52543, by norm_num⟩, p := 647963, hp := Block52480.hp647963, r := 362795, t := 546761, hrt := by decide, hc1 := Block52480.hc1647963, hpExp := Block52480.hpExp647963, ht := by decide },
  { original := ⟨52544, by norm_num⟩, p := 647963, hp := Block52480.hp647963, r := 555030, t := 539598, hrt := by decide, hc1 := Block52480.hc1647963, hpExp := Block52480.hpExp647963, ht := by decide },
  { original := ⟨52545, by norm_num⟩, p := 647963, hp := Block52480.hp647963, r := 601729, t := 209567, hrt := by decide, hc1 := Block52480.hc1647963, hpExp := Block52480.hpExp647963, ht := by decide },
  { original := ⟨52546, by norm_num⟩, p := 647987, hp := Block52480.hp647987, r := 251603, t := 308151, hrt := by decide, hc1 := Block52480.hc1647987, hpExp := Block52480.hpExp647987, ht := by decide },
  { original := ⟨52547, by norm_num⟩, p := 647987, hp := Block52480.hp647987, r := 375878, t := 87942, hrt := by decide, hc1 := Block52480.hc1647987, hpExp := Block52480.hpExp647987, ht := by decide },
  { original := ⟨52548, by norm_num⟩, p := 647987, hp := Block52480.hp647987, r := 424517, t := 251894, hrt := by decide, hc1 := Block52480.hc1647987, hpExp := Block52480.hpExp647987, ht := by decide },
  { original := ⟨52549, by norm_num⟩, p := 648019, hp := Block52480.hp648019, r := 613104, t := 174628, hrt := by decide, hc1 := Block52480.hc1648019, hpExp := Block52480.hpExp648019, ht := by decide },
  { original := ⟨52550, by norm_num⟩, p := 648041, hp := Block52480.hp648041, r := 523282, t := 124175, hrt := by decide, hc1 := Block52480.hc1648041, hpExp := Block52480.hpExp648041, ht := by decide },
  { original := ⟨52551, by norm_num⟩, p := 648059, hp := Block52480.hp648059, r := 292156, t := 358261, hrt := by decide, hc1 := Block52480.hc1648059, hpExp := Block52480.hpExp648059, ht := by decide },
  { original := ⟨52552, by norm_num⟩, p := 648073, hp := Block52480.hp648073, r := 503307, t := 590633, hrt := by decide, hc1 := Block52480.hc1648073, hpExp := Block52480.hpExp648073, ht := by decide },
  { original := ⟨52553, by norm_num⟩, p := 648079, hp := Block52480.hp648079, r := 120191, t := 98675, hrt := by decide, hc1 := Block52480.hc1648079, hpExp := Block52480.hpExp648079, ht := by decide },
  { original := ⟨52554, by norm_num⟩, p := 648079, hp := Block52480.hp648079, r := 176894, t := 362224, hrt := by decide, hc1 := Block52480.hc1648079, hpExp := Block52480.hpExp648079, ht := by decide },
  { original := ⟨52555, by norm_num⟩, p := 648079, hp := Block52480.hp648079, r := 333023, t := 187180, hrt := by decide, hc1 := Block52480.hc1648079, hpExp := Block52480.hpExp648079, ht := by decide },
  { original := ⟨52556, by norm_num⟩, p := 648097, hp := Block52480.hp648097, r := 147339, t := 4546, hrt := by decide, hc1 := Block52480.hc1648097, hpExp := Block52480.hpExp648097, ht := by decide },
  { original := ⟨52557, by norm_num⟩, p := 648107, hp := Block52480.hp648107, r := 150208, t := 619709, hrt := by decide, hc1 := Block52480.hc1648107, hpExp := Block52480.hpExp648107, ht := by decide },
  { original := ⟨52558, by norm_num⟩, p := 648173, hp := Block52480.hp648173, r := 49530, t := 480318, hrt := by decide, hc1 := Block52480.hc1648173, hpExp := Block52480.hpExp648173, ht := by decide },
  { original := ⟨52559, by norm_num⟩, p := 648181, hp := Block52480.hp648181, r := 13791, t := 449399, hrt := by decide, hc1 := Block52480.hc1648181, hpExp := Block52480.hpExp648181, ht := by decide },
  { original := ⟨52560, by norm_num⟩, p := 648191, hp := Block52480.hp648191, r := 142365, t := 231512, hrt := by decide, hc1 := Block52480.hc1648191, hpExp := Block52480.hpExp648191, ht := by decide },
  { original := ⟨52561, by norm_num⟩, p := 648199, hp := Block52480.hp648199, r := 273855, t := 481491, hrt := by decide, hc1 := Block52480.hc1648199, hpExp := Block52480.hpExp648199, ht := by decide },
  { original := ⟨52562, by norm_num⟩, p := 648217, hp := Block52480.hp648217, r := 199886, t := 413101, hrt := by decide, hc1 := Block52480.hc1648217, hpExp := Block52480.hpExp648217, ht := by decide },
  { original := ⟨52563, by norm_num⟩, p := 648229, hp := Block52480.hp648229, r := 103230, t := 547882, hrt := by decide, hc1 := Block52480.hc1648229, hpExp := Block52480.hpExp648229, ht := by decide },
  { original := ⟨52564, by norm_num⟩, p := 648229, hp := Block52480.hp648229, r := 177895, t := 203793, hrt := by decide, hc1 := Block52480.hc1648229, hpExp := Block52480.hpExp648229, ht := by decide },
  { original := ⟨52565, by norm_num⟩, p := 648229, hp := Block52480.hp648229, r := 527322, t := 544783, hrt := by decide, hc1 := Block52480.hc1648229, hpExp := Block52480.hpExp648229, ht := by decide },
  { original := ⟨52566, by norm_num⟩, p := 648239, hp := Block52480.hp648239, r := 523024, t := 265924, hrt := by decide, hc1 := Block52480.hc1648239, hpExp := Block52480.hpExp648239, ht := by decide },
  { original := ⟨52567, by norm_num⟩, p := 648257, hp := Block52480.hp648257, r := 97682, t := 133583, hrt := by decide, hc1 := Block52480.hc1648257, hpExp := Block52480.hpExp648257, ht := by decide },
  { original := ⟨52568, by norm_num⟩, p := 648257, hp := Block52480.hp648257, r := 292719, t := 292081, hrt := by decide, hc1 := Block52480.hc1648257, hpExp := Block52480.hpExp648257, ht := by decide },
  { original := ⟨52569, by norm_num⟩, p := 648257, hp := Block52480.hp648257, r := 526240, t := 222593, hrt := by decide, hc1 := Block52480.hc1648257, hpExp := Block52480.hpExp648257, ht := by decide },
  { original := ⟨52570, by norm_num⟩, p := 648259, hp := Block52480.hp648259, r := 102702, t := 166609, hrt := by decide, hc1 := Block52480.hc1648259, hpExp := Block52480.hpExp648259, ht := by decide },
  { original := ⟨52571, by norm_num⟩, p := 648259, hp := Block52480.hp648259, r := 127484, t := 337261, hrt := by decide, hc1 := Block52480.hc1648259, hpExp := Block52480.hpExp648259, ht := by decide },
  { original := ⟨52572, by norm_num⟩, p := 648259, hp := Block52480.hp648259, r := 524795, t := 144389, hrt := by decide, hc1 := Block52480.hc1648259, hpExp := Block52480.hpExp648259, ht := by decide },
  { original := ⟨52573, by norm_num⟩, p := 648283, hp := Block52480.hp648283, r := 257850, t := 113802, hrt := by decide, hc1 := Block52480.hc1648283, hpExp := Block52480.hpExp648283, ht := by decide },
  { original := ⟨52574, by norm_num⟩, p := 648293, hp := Block52480.hp648293, r := 241704, t := 465773, hrt := by decide, hc1 := Block52480.hc1648293, hpExp := Block52480.hpExp648293, ht := by decide },
  { original := ⟨52575, by norm_num⟩, p := 648317, hp := Block52480.hp648317, r := 469328, t := 451540, hrt := by decide, hc1 := Block52480.hc1648317, hpExp := Block52480.hpExp648317, ht := by decide },
  { original := ⟨52576, by norm_num⟩, p := 648331, hp := Block52480.hp648331, r := 445399, t := 535896, hrt := by decide, hc1 := Block52480.hc1648331, hpExp := Block52480.hpExp648331, ht := by decide },
  { original := ⟨52577, by norm_num⟩, p := 648341, hp := Block52480.hp648341, r := 185282, t := 301835, hrt := by decide, hc1 := Block52480.hc1648341, hpExp := Block52480.hpExp648341, ht := by decide },
  { original := ⟨52578, by norm_num⟩, p := 648371, hp := Block52480.hp648371, r := 447672, t := 345808, hrt := by decide, hc1 := Block52480.hc1648371, hpExp := Block52480.hpExp648371, ht := by decide },
  { original := ⟨52579, by norm_num⟩, p := 648383, hp := Block52480.hp648383, r := 640785, t := 511876, hrt := by decide, hc1 := Block52480.hc1648383, hpExp := Block52480.hpExp648383, ht := by decide },
  { original := ⟨52580, by norm_num⟩, p := 648433, hp := Block52480.hp648433, r := 617957, t := 42869, hrt := by decide, hc1 := Block52480.hc1648433, hpExp := Block52480.hpExp648433, ht := by decide },
  { original := ⟨52581, by norm_num⟩, p := 648481, hp := Block52480.hp648481, r := 628671, t := 585648, hrt := by decide, hc1 := Block52480.hc1648481, hpExp := Block52480.hpExp648481, ht := by decide },
  { original := ⟨52582, by norm_num⟩, p := 648509, hp := Block52480.hp648509, r := 448415, t := 599333, hrt := by decide, hc1 := Block52480.hc1648509, hpExp := Block52480.hpExp648509, ht := by decide },
  { original := ⟨52583, by norm_num⟩, p := 648563, hp := Block52480.hp648563, r := 438800, t := 99166, hrt := by decide, hc1 := Block52480.hc1648563, hpExp := Block52480.hpExp648563, ht := by decide },
  { original := ⟨52584, by norm_num⟩, p := 648607, hp := Block52480.hp648607, r := 366003, t := 142581, hrt := by decide, hc1 := Block52480.hc1648607, hpExp := Block52480.hpExp648607, ht := by decide },
  { original := ⟨52585, by norm_num⟩, p := 648629, hp := Block52480.hp648629, r := 51182, t := 523274, hrt := by decide, hc1 := Block52480.hc1648629, hpExp := Block52480.hpExp648629, ht := by decide },
  { original := ⟨52586, by norm_num⟩, p := 648631, hp := Block52480.hp648631, r := 102989, t := 617562, hrt := by decide, hc1 := Block52480.hc1648631, hpExp := Block52480.hpExp648631, ht := by decide },
  { original := ⟨52587, by norm_num⟩, p := 648631, hp := Block52480.hp648631, r := 110140, t := 109981, hrt := by decide, hc1 := Block52480.hc1648631, hpExp := Block52480.hpExp648631, ht := by decide },
  { original := ⟨52588, by norm_num⟩, p := 648631, hp := Block52480.hp648631, r := 336025, t := 569719, hrt := by decide, hc1 := Block52480.hc1648631, hpExp := Block52480.hpExp648631, ht := by decide },
  { original := ⟨52589, by norm_num⟩, p := 648671, hp := Block52480.hp648671, r := 226825, t := 560995, hrt := by decide, hc1 := Block52480.hc1648671, hpExp := Block52480.hpExp648671, ht := by decide },
  { original := ⟨52590, by norm_num⟩, p := 648677, hp := Block52480.hp648677, r := 220855, t := 156810, hrt := by decide, hc1 := Block52480.hc1648677, hpExp := Block52480.hpExp648677, ht := by decide },
  { original := ⟨52591, by norm_num⟩, p := 648689, hp := Block52480.hp648689, r := 93639, t := 534633, hrt := by decide, hc1 := Block52480.hc1648689, hpExp := Block52480.hpExp648689, ht := by decide },
  { original := ⟨52592, by norm_num⟩, p := 648719, hp := Block52480.hp648719, r := 148480, t := 20884, hrt := by decide, hc1 := Block52480.hc1648719, hpExp := Block52480.hpExp648719, ht := by decide },
  { original := ⟨52593, by norm_num⟩, p := 648731, hp := Block52480.hp648731, r := 627373, t := 249932, hrt := by decide, hc1 := Block52480.hc1648731, hpExp := Block52480.hpExp648731, ht := by decide },
  { original := ⟨52594, by norm_num⟩, p := 648779, hp := Block52480.hp648779, r := 307804, t := 357437, hrt := by decide, hc1 := Block52480.hc1648779, hpExp := Block52480.hpExp648779, ht := by decide },
  { original := ⟨52595, by norm_num⟩, p := 648803, hp := Block52480.hp648803, r := 68204, t := 59082, hrt := by decide, hc1 := Block52480.hc1648803, hpExp := Block52480.hpExp648803, ht := by decide },
  { original := ⟨52596, by norm_num⟩, p := 648803, hp := Block52480.hp648803, r := 342834, t := 564660, hrt := by decide, hc1 := Block52480.hc1648803, hpExp := Block52480.hpExp648803, ht := by decide },
  { original := ⟨52597, by norm_num⟩, p := 648803, hp := Block52480.hp648803, r := 474159, t := 25061, hrt := by decide, hc1 := Block52480.hc1648803, hpExp := Block52480.hpExp648803, ht := by decide },
  { original := ⟨52598, by norm_num⟩, p := 648841, hp := Block52480.hp648841, r := 208899, t := 253689, hrt := by decide, hc1 := Block52480.hc1648841, hpExp := Block52480.hpExp648841, ht := by decide },
  { original := ⟨52599, by norm_num⟩, p := 648859, hp := Block52480.hp648859, r := 480002, t := 513565, hrt := by decide, hc1 := Block52480.hc1648859, hpExp := Block52480.hpExp648859, ht := by decide },
  { original := ⟨52600, by norm_num⟩, p := 648863, hp := Block52480.hp648863, r := 30968, t := 51926, hrt := by decide, hc1 := Block52480.hc1648863, hpExp := Block52480.hpExp648863, ht := by decide },
  { original := ⟨52601, by norm_num⟩, p := 648871, hp := Block52480.hp648871, r := 6600, t := 507626, hrt := by decide, hc1 := Block52480.hc1648871, hpExp := Block52480.hpExp648871, ht := by decide },
  { original := ⟨52602, by norm_num⟩, p := 648871, hp := Block52480.hp648871, r := 129221, t := 592093, hrt := by decide, hc1 := Block52480.hc1648871, hpExp := Block52480.hpExp648871, ht := by decide },
  { original := ⟨52603, by norm_num⟩, p := 648871, hp := Block52480.hp648871, r := 473451, t := 198023, hrt := by decide, hc1 := Block52480.hc1648871, hpExp := Block52480.hpExp648871, ht := by decide },
  { original := ⟨52604, by norm_num⟩, p := 648887, hp := Block52480.hp648887, r := 376028, t := 137137, hrt := by decide, hc1 := Block52480.hc1648887, hpExp := Block52480.hpExp648887, ht := by decide },
  { original := ⟨52605, by norm_num⟩, p := 648887, hp := Block52480.hp648887, r := 379736, t := 44530, hrt := by decide, hc1 := Block52480.hc1648887, hpExp := Block52480.hpExp648887, ht := by decide },
  { original := ⟨52606, by norm_num⟩, p := 648887, hp := Block52480.hp648887, r := 416288, t := 467220, hrt := by decide, hc1 := Block52480.hc1648887, hpExp := Block52480.hpExp648887, ht := by decide },
  { original := ⟨52607, by norm_num⟩, p := 648889, hp := Block52480.hp648889, r := 53346, t := 430412, hrt := by decide, hc1 := Block52480.hc1648889, hpExp := Block52480.hpExp648889, ht := by decide },
  { original := ⟨52608, by norm_num⟩, p := 648889, hp := Block52480.hp648889, r := 100900, t := 239709, hrt := by decide, hc1 := Block52480.hc1648889, hpExp := Block52480.hpExp648889, ht := by decide },
  { original := ⟨52609, by norm_num⟩, p := 648889, hp := Block52480.hp648889, r := 499704, t := 627657, hrt := by decide, hc1 := Block52480.hc1648889, hpExp := Block52480.hpExp648889, ht := by decide },
  { original := ⟨52610, by norm_num⟩, p := 648911, hp := Block52480.hp648911, r := 293725, t := 244445, hrt := by decide, hc1 := Block52480.hc1648911, hpExp := Block52480.hpExp648911, ht := by decide },
  { original := ⟨52611, by norm_num⟩, p := 648931, hp := Block52480.hp648931, r := 540801, t := 47076, hrt := by decide, hc1 := Block52480.hc1648931, hpExp := Block52480.hpExp648931, ht := by decide },
  { original := ⟨52612, by norm_num⟩, p := 648937, hp := Block52480.hp648937, r := 458534, t := 87264, hrt := by decide, hc1 := Block52480.hc1648937, hpExp := Block52480.hpExp648937, ht := by decide },
  { original := ⟨52613, by norm_num⟩, p := 648961, hp := Block52480.hp648961, r := 119107, t := 6334, hrt := by decide, hc1 := Block52480.hc1648961, hpExp := Block52480.hpExp648961, ht := by decide },
  { original := ⟨52614, by norm_num⟩, p := 648961, hp := Block52480.hp648961, r := 321024, t := 459852, hrt := by decide, hc1 := Block52480.hc1648961, hpExp := Block52480.hpExp648961, ht := by decide },
  { original := ⟨52615, by norm_num⟩, p := 648961, hp := Block52480.hp648961, r := 425869, t := 182775, hrt := by decide, hc1 := Block52480.hc1648961, hpExp := Block52480.hpExp648961, ht := by decide },
  { original := ⟨52616, by norm_num⟩, p := 648997, hp := Block52480.hp648997, r := 129149, t := 406197, hrt := by decide, hc1 := Block52480.hc1648997, hpExp := Block52480.hpExp648997, ht := by decide },
  { original := ⟨52617, by norm_num⟩, p := 648997, hp := Block52480.hp648997, r := 203655, t := 624615, hrt := by decide, hc1 := Block52480.hc1648997, hpExp := Block52480.hpExp648997, ht := by decide },
  { original := ⟨52618, by norm_num⟩, p := 648997, hp := Block52480.hp648997, r := 564009, t := 267182, hrt := by decide, hc1 := Block52480.hc1648997, hpExp := Block52480.hpExp648997, ht := by decide },
  { original := ⟨52619, by norm_num⟩, p := 649001, hp := Block52480.hp649001, r := 7638, t := 300264, hrt := by decide, hc1 := Block52480.hc1649001, hpExp := Block52480.hpExp649001, ht := by decide },
  { original := ⟨52620, by norm_num⟩, p := 649001, hp := Block52480.hp649001, r := 111884, t := 39446, hrt := by decide, hc1 := Block52480.hc1649001, hpExp := Block52480.hpExp649001, ht := by decide },
  { original := ⟨52621, by norm_num⟩, p := 649001, hp := Block52480.hp649001, r := 183339, t := 309291, hrt := by decide, hc1 := Block52480.hc1649001, hpExp := Block52480.hpExp649001, ht := by decide },
  { original := ⟨52622, by norm_num⟩, p := 649007, hp := Block52480.hp649007, r := 116779, t := 236743, hrt := by decide, hc1 := Block52480.hc1649007, hpExp := Block52480.hpExp649007, ht := by decide },
  { original := ⟨52623, by norm_num⟩, p := 649039, hp := Block52480.hp649039, r := 26052, t := 399295, hrt := by decide, hc1 := Block52480.hc1649039, hpExp := Block52480.hpExp649039, ht := by decide },
  { original := ⟨52624, by norm_num⟩, p := 649063, hp := Block52480.hp649063, r := 70749, t := 602726, hrt := by decide, hc1 := Block52480.hc1649063, hpExp := Block52480.hpExp649063, ht := by decide },
  { original := ⟨52625, by norm_num⟩, p := 649063, hp := Block52480.hp649063, r := 167064, t := 136409, hrt := by decide, hc1 := Block52480.hc1649063, hpExp := Block52480.hpExp649063, ht := by decide },
  { original := ⟨52626, by norm_num⟩, p := 649063, hp := Block52480.hp649063, r := 546769, t := 558991, hrt := by decide, hc1 := Block52480.hc1649063, hpExp := Block52480.hpExp649063, ht := by decide },
  { original := ⟨52627, by norm_num⟩, p := 649069, hp := Block52480.hp649069, r := 411427, t := 500033, hrt := by decide, hc1 := Block52480.hc1649069, hpExp := Block52480.hpExp649069, ht := by decide },
  { original := ⟨52628, by norm_num⟩, p := 649069, hp := Block52480.hp649069, r := 580212, t := 550749, hrt := by decide, hc1 := Block52480.hc1649069, hpExp := Block52480.hpExp649069, ht := by decide },
  { original := ⟨52629, by norm_num⟩, p := 649069, hp := Block52480.hp649069, r := 586946, t := 247356, hrt := by decide, hc1 := Block52480.hc1649069, hpExp := Block52480.hpExp649069, ht := by decide },
  { original := ⟨52630, by norm_num⟩, p := 649079, hp := Block52480.hp649079, r := 423073, t := 122294, hrt := by decide, hc1 := Block52480.hc1649079, hpExp := Block52480.hpExp649079, ht := by decide },
  { original := ⟨52631, by norm_num⟩, p := 649081, hp := Block52480.hp649081, r := 456450, t := 225667, hrt := by decide, hc1 := Block52480.hc1649081, hpExp := Block52480.hpExp649081, ht := by decide },
  { original := ⟨52632, by norm_num⟩, p := 649093, hp := Block52480.hp649093, r := 102221, t := 211524, hrt := by decide, hc1 := Block52480.hc1649093, hpExp := Block52480.hpExp649093, ht := by decide },
  { original := ⟨52633, by norm_num⟩, p := 649123, hp := Block52480.hp649123, r := 542967, t := 128048, hrt := by decide, hc1 := Block52480.hc1649123, hpExp := Block52480.hpExp649123, ht := by decide },
  { original := ⟨52634, by norm_num⟩, p := 649141, hp := Block52480.hp649141, r := 206374, t := 594147, hrt := by decide, hc1 := Block52480.hc1649141, hpExp := Block52480.hpExp649141, ht := by decide },
  { original := ⟨52635, by norm_num⟩, p := 649141, hp := Block52480.hp649141, r := 600399, t := 176768, hrt := by decide, hc1 := Block52480.hc1649141, hpExp := Block52480.hpExp649141, ht := by decide },
  { original := ⟨52636, by norm_num⟩, p := 649141, hp := Block52480.hp649141, r := 621570, t := 527367, hrt := by decide, hc1 := Block52480.hc1649141, hpExp := Block52480.hpExp649141, ht := by decide },
  { original := ⟨52637, by norm_num⟩, p := 649147, hp := Block52480.hp649147, r := 626840, t := 214935, hrt := by decide, hc1 := Block52480.hc1649147, hpExp := Block52480.hpExp649147, ht := by decide },
  { original := ⟨52638, by norm_num⟩, p := 649151, hp := Block52480.hp649151, r := 569978, t := 333638, hrt := by decide, hc1 := Block52480.hc1649151, hpExp := Block52480.hpExp649151, ht := by decide },
  { original := ⟨52639, by norm_num⟩, p := 649157, hp := Block52480.hp649157, r := 76107, t := 360137, hrt := by decide, hc1 := Block52480.hc1649157, hpExp := Block52480.hpExp649157, ht := by decide },
  { original := ⟨52640, by norm_num⟩, p := 649183, hp := Block52480.hp649183, r := 118364, t := 249579, hrt := by decide, hc1 := Block52480.hc1649183, hpExp := Block52480.hpExp649183, ht := by decide },
  { original := ⟨52641, by norm_num⟩, p := 649183, hp := Block52480.hp649183, r := 378623, t := 255915, hrt := by decide, hc1 := Block52480.hc1649183, hpExp := Block52480.hpExp649183, ht := by decide },
  { original := ⟨52642, by norm_num⟩, p := 649183, hp := Block52480.hp649183, r := 578043, t := 143689, hrt := by decide, hc1 := Block52480.hc1649183, hpExp := Block52480.hpExp649183, ht := by decide },
  { original := ⟨52643, by norm_num⟩, p := 649261, hp := Block52480.hp649261, r := 198861, t := 249178, hrt := by decide, hc1 := Block52480.hc1649261, hpExp := Block52480.hpExp649261, ht := by decide },
  { original := ⟨52644, by norm_num⟩, p := 649277, hp := Block52480.hp649277, r := 638301, t := 613535, hrt := by decide, hc1 := Block52480.hc1649277, hpExp := Block52480.hpExp649277, ht := by decide },
  { original := ⟨52645, by norm_num⟩, p := 649279, hp := Block52480.hp649279, r := 360257, t := 122762, hrt := by decide, hc1 := Block52480.hc1649279, hpExp := Block52480.hpExp649279, ht := by decide },
  { original := ⟨52646, by norm_num⟩, p := 649279, hp := Block52480.hp649279, r := 447309, t := 506689, hrt := by decide, hc1 := Block52480.hc1649279, hpExp := Block52480.hpExp649279, ht := by decide },
  { original := ⟨52647, by norm_num⟩, p := 649279, hp := Block52480.hp649279, r := 622582, t := 19828, hrt := by decide, hc1 := Block52480.hc1649279, hpExp := Block52480.hpExp649279, ht := by decide },
  { original := ⟨52648, by norm_num⟩, p := 649283, hp := Block52480.hp649283, r := 476236, t := 141410, hrt := by decide, hc1 := Block52480.hc1649283, hpExp := Block52480.hpExp649283, ht := by decide },
  { original := ⟨52649, by norm_num⟩, p := 649291, hp := Block52480.hp649291, r := 15832, t := 624266, hrt := by decide, hc1 := Block52480.hc1649291, hpExp := Block52480.hpExp649291, ht := by decide },
  { original := ⟨52650, by norm_num⟩, p := 649307, hp := Block52480.hp649307, r := 199396, t := 412742, hrt := by decide, hc1 := Block52480.hc1649307, hpExp := Block52480.hpExp649307, ht := by decide },
  { original := ⟨52651, by norm_num⟩, p := 649321, hp := Block52480.hp649321, r := 50331, t := 84340, hrt := by decide, hc1 := Block52480.hc1649321, hpExp := Block52480.hpExp649321, ht := by decide },
  { original := ⟨52652, by norm_num⟩, p := 649321, hp := Block52480.hp649321, r := 245038, t := 256610, hrt := by decide, hc1 := Block52480.hc1649321, hpExp := Block52480.hpExp649321, ht := by decide },
  { original := ⟨52653, by norm_num⟩, p := 649321, hp := Block52480.hp649321, r := 448817, t := 308371, hrt := by decide, hc1 := Block52480.hc1649321, hpExp := Block52480.hpExp649321, ht := by decide },
  { original := ⟨52654, by norm_num⟩, p := 649361, hp := Block52480.hp649361, r := 142371, t := 423798, hrt := by decide, hc1 := Block52480.hc1649361, hpExp := Block52480.hpExp649361, ht := by decide },
  { original := ⟨52655, by norm_num⟩, p := 649361, hp := Block52480.hp649361, r := 169836, t := 576235, hrt := by decide, hc1 := Block52480.hc1649361, hpExp := Block52480.hpExp649361, ht := by decide },
  { original := ⟨52656, by norm_num⟩, p := 649361, hp := Block52480.hp649361, r := 259089, t := 298689, hrt := by decide, hc1 := Block52480.hc1649361, hpExp := Block52480.hpExp649361, ht := by decide },
  { original := ⟨52657, by norm_num⟩, p := 649379, hp := Block52480.hp649379, r := 399143, t := 566176, hrt := by decide, hc1 := Block52480.hc1649379, hpExp := Block52480.hpExp649379, ht := by decide },
  { original := ⟨52658, by norm_num⟩, p := 649421, hp := Block52480.hp649421, r := 374850, t := 303079, hrt := by decide, hc1 := Block52480.hc1649421, hpExp := Block52480.hpExp649421, ht := by decide },
  { original := ⟨52659, by norm_num⟩, p := 649427, hp := Block52480.hp649427, r := 540563, t := 567357, hrt := by decide, hc1 := Block52480.hc1649427, hpExp := Block52480.hpExp649427, ht := by decide },
  { original := ⟨52660, by norm_num⟩, p := 649457, hp := Block52480.hp649457, r := 235056, t := 649208, hrt := by decide, hc1 := Block52480.hc1649457, hpExp := Block52480.hpExp649457, ht := by decide },
  { original := ⟨52661, by norm_num⟩, p := 649457, hp := Block52480.hp649457, r := 299187, t := 442581, hrt := by decide, hc1 := Block52480.hc1649457, hpExp := Block52480.hpExp649457, ht := by decide },
  { original := ⟨52662, by norm_num⟩, p := 649457, hp := Block52480.hp649457, r := 348579, t := 207125, hrt := by decide, hc1 := Block52480.hc1649457, hpExp := Block52480.hpExp649457, ht := by decide },
  { original := ⟨52663, by norm_num⟩, p := 649471, hp := Block52480.hp649471, r := 251060, t := 228783, hrt := by decide, hc1 := Block52480.hc1649471, hpExp := Block52480.hpExp649471, ht := by decide },
  { original := ⟨52664, by norm_num⟩, p := 649483, hp := Block52480.hp649483, r := 56513, t := 601245, hrt := by decide, hc1 := Block52480.hc1649483, hpExp := Block52480.hpExp649483, ht := by decide },
  { original := ⟨52665, by norm_num⟩, p := 649499, hp := Block52480.hp649499, r := 63393, t := 512075, hrt := by decide, hc1 := Block52480.hc1649499, hpExp := Block52480.hpExp649499, ht := by decide },
  { original := ⟨52666, by norm_num⟩, p := 649499, hp := Block52480.hp649499, r := 200967, t := 637962, hrt := by decide, hc1 := Block52480.hc1649499, hpExp := Block52480.hpExp649499, ht := by decide },
  { original := ⟨52667, by norm_num⟩, p := 649499, hp := Block52480.hp649499, r := 254578, t := 148961, hrt := by decide, hc1 := Block52480.hc1649499, hpExp := Block52480.hpExp649499, ht := by decide },
  { original := ⟨52668, by norm_num⟩, p := 649507, hp := Block52480.hp649507, r := 114780, t := 377015, hrt := by decide, hc1 := Block52480.hc1649507, hpExp := Block52480.hpExp649507, ht := by decide },
  { original := ⟨52669, by norm_num⟩, p := 649511, hp := Block52480.hp649511, r := 212481, t := 130260, hrt := by decide, hc1 := Block52480.hc1649511, hpExp := Block52480.hpExp649511, ht := by decide },
  { original := ⟨52670, by norm_num⟩, p := 649529, hp := Block52480.hp649529, r := 206290, t := 60503, hrt := by decide, hc1 := Block52480.hc1649529, hpExp := Block52480.hpExp649529, ht := by decide },
  { original := ⟨52671, by norm_num⟩, p := 649541, hp := Block52480.hp649541, r := 239329, t := 381888, hrt := by decide, hc1 := Block52480.hc1649541, hpExp := Block52480.hpExp649541, ht := by decide },
  { original := ⟨52672, by norm_num⟩, p := 649541, hp := Block52480.hp649541, r := 265183, t := 240713, hrt := by decide, hc1 := Block52480.hc1649541, hpExp := Block52480.hpExp649541, ht := by decide },
  { original := ⟨52673, by norm_num⟩, p := 649541, hp := Block52480.hp649541, r := 342580, t := 26940, hrt := by decide, hc1 := Block52480.hc1649541, hpExp := Block52480.hpExp649541, ht := by decide },
  { original := ⟨52674, by norm_num⟩, p := 649567, hp := Block52480.hp649567, r := 616513, t := 284514, hrt := by decide, hc1 := Block52480.hc1649567, hpExp := Block52480.hpExp649567, ht := by decide },
  { original := ⟨52675, by norm_num⟩, p := 649577, hp := Block52480.hp649577, r := 542574, t := 520082, hrt := by decide, hc1 := Block52480.hc1649577, hpExp := Block52480.hpExp649577, ht := by decide },
  { original := ⟨52676, by norm_num⟩, p := 649613, hp := Block52480.hp649613, r := 301742, t := 319575, hrt := by decide, hc1 := Block52480.hc1649613, hpExp := Block52480.hpExp649613, ht := by decide },
  { original := ⟨52677, by norm_num⟩, p := 649619, hp := Block52480.hp649619, r := 171482, t := 450611, hrt := by decide, hc1 := Block52480.hc1649619, hpExp := Block52480.hpExp649619, ht := by decide },
  { original := ⟨52678, by norm_num⟩, p := 649631, hp := Block52480.hp649631, r := 508075, t := 200760, hrt := by decide, hc1 := Block52480.hc1649631, hpExp := Block52480.hpExp649631, ht := by decide },
  { original := ⟨52679, by norm_num⟩, p := 649633, hp := Block52480.hp649633, r := 614981, t := 560692, hrt := by decide, hc1 := Block52480.hc1649633, hpExp := Block52480.hpExp649633, ht := by decide },
  { original := ⟨52680, by norm_num⟩, p := 649651, hp := Block52480.hp649651, r := 69578, t := 503354, hrt := by decide, hc1 := Block52480.hc1649651, hpExp := Block52480.hpExp649651, ht := by decide },
  { original := ⟨52681, by norm_num⟩, p := 649651, hp := Block52480.hp649651, r := 288160, t := 451130, hrt := by decide, hc1 := Block52480.hc1649651, hpExp := Block52480.hpExp649651, ht := by decide },
  { original := ⟨52682, by norm_num⟩, p := 649651, hp := Block52480.hp649651, r := 424024, t := 344818, hrt := by decide, hc1 := Block52480.hc1649651, hpExp := Block52480.hpExp649651, ht := by decide },
  { original := ⟨52683, by norm_num⟩, p := 649661, hp := Block52480.hp649661, r := 126733, t := 15298, hrt := by decide, hc1 := Block52480.hc1649661, hpExp := Block52480.hpExp649661, ht := by decide },
  { original := ⟨52684, by norm_num⟩, p := 649697, hp := Block52480.hp649697, r := 37586, t := 159926, hrt := by decide, hc1 := Block52480.hc1649697, hpExp := Block52480.hpExp649697, ht := by decide },
  { original := ⟨52685, by norm_num⟩, p := 649709, hp := Block52480.hp649709, r := 164978, t := 540043, hrt := by decide, hc1 := Block52480.hc1649709, hpExp := Block52480.hpExp649709, ht := by decide },
  { original := ⟨52686, by norm_num⟩, p := 649717, hp := Block52480.hp649717, r := 483240, t := 266490, hrt := by decide, hc1 := Block52480.hc1649717, hpExp := Block52480.hpExp649717, ht := by decide },
  { original := ⟨52687, by norm_num⟩, p := 649739, hp := Block52480.hp649739, r := 13356, t := 205676, hrt := by decide, hc1 := Block52480.hc1649739, hpExp := Block52480.hpExp649739, ht := by decide },
  { original := ⟨52688, by norm_num⟩, p := 649739, hp := Block52480.hp649739, r := 70911, t := 281780, hrt := by decide, hc1 := Block52480.hc1649739, hpExp := Block52480.hpExp649739, ht := by decide },
  { original := ⟨52689, by norm_num⟩, p := 649739, hp := Block52480.hp649739, r := 91877, t := 162283, hrt := by decide, hc1 := Block52480.hc1649739, hpExp := Block52480.hpExp649739, ht := by decide },
  { original := ⟨52690, by norm_num⟩, p := 649769, hp := Block52480.hp649769, r := 354338, t := 602738, hrt := by decide, hc1 := Block52480.hc1649769, hpExp := Block52480.hpExp649769, ht := by decide },
  { original := ⟨52691, by norm_num⟩, p := 649771, hp := Block52480.hp649771, r := 12037, t := 300501, hrt := by decide, hc1 := Block52480.hc1649771, hpExp := Block52480.hpExp649771, ht := by decide },
  { original := ⟨52692, by norm_num⟩, p := 649771, hp := Block52480.hp649771, r := 123303, t := 362778, hrt := by decide, hc1 := Block52480.hc1649771, hpExp := Block52480.hpExp649771, ht := by decide },
  { original := ⟨52693, by norm_num⟩, p := 649771, hp := Block52480.hp649771, r := 268259, t := 636263, hrt := by decide, hc1 := Block52480.hc1649771, hpExp := Block52480.hpExp649771, ht := by decide },
  { original := ⟨52694, by norm_num⟩, p := 649777, hp := Block52480.hp649777, r := 552209, t := 387967, hrt := by decide, hc1 := Block52480.hc1649777, hpExp := Block52480.hpExp649777, ht := by decide },
  { original := ⟨52695, by norm_num⟩, p := 649783, hp := Block52480.hp649783, r := 209871, t := 39944, hrt := by decide, hc1 := Block52480.hc1649783, hpExp := Block52480.hpExp649783, ht := by decide },
  { original := ⟨52696, by norm_num⟩, p := 649787, hp := Block52480.hp649787, r := 170333, t := 126338, hrt := by decide, hc1 := Block52480.hc1649787, hpExp := Block52480.hpExp649787, ht := by decide },
  { original := ⟨52697, by norm_num⟩, p := 649787, hp := Block52480.hp649787, r := 425240, t := 383455, hrt := by decide, hc1 := Block52480.hc1649787, hpExp := Block52480.hpExp649787, ht := by decide },
  { original := ⟨52698, by norm_num⟩, p := 649787, hp := Block52480.hp649787, r := 578684, t := 139994, hrt := by decide, hc1 := Block52480.hc1649787, hpExp := Block52480.hpExp649787, ht := by decide },
  { original := ⟨52699, by norm_num⟩, p := 649801, hp := Block52480.hp649801, r := 327000, t := 441536, hrt := by decide, hc1 := Block52480.hc1649801, hpExp := Block52480.hpExp649801, ht := by decide },
  { original := ⟨52700, by norm_num⟩, p := 649829, hp := Block52480.hp649829, r := 270771, t := 367797, hrt := by decide, hc1 := Block52480.hc1649829, hpExp := Block52480.hpExp649829, ht := by decide },
  { original := ⟨52701, by norm_num⟩, p := 649849, hp := Block52480.hp649849, r := 218609, t := 297035, hrt := by decide, hc1 := Block52480.hc1649849, hpExp := Block52480.hpExp649849, ht := by decide },
  { original := ⟨52702, by norm_num⟩, p := 649849, hp := Block52480.hp649849, r := 225701, t := 123587, hrt := by decide, hc1 := Block52480.hc1649849, hpExp := Block52480.hpExp649849, ht := by decide },
  { original := ⟨52703, by norm_num⟩, p := 649849, hp := Block52480.hp649849, r := 586635, t := 229227, hrt := by decide, hc1 := Block52480.hc1649849, hpExp := Block52480.hpExp649849, ht := by decide },
  { original := ⟨52704, by norm_num⟩, p := 649879, hp := Block52480.hp649879, r := 83449, t := 168764, hrt := by decide, hc1 := Block52480.hc1649879, hpExp := Block52480.hpExp649879, ht := by decide },
  { original := ⟨52705, by norm_num⟩, p := 649897, hp := Block52480.hp649897, r := 388837, t := 420241, hrt := by decide, hc1 := Block52480.hc1649897, hpExp := Block52480.hpExp649897, ht := by decide },
  { original := ⟨52706, by norm_num⟩, p := 649907, hp := Block52480.hp649907, r := 107803, t := 267445, hrt := by decide, hc1 := Block52480.hc1649907, hpExp := Block52480.hpExp649907, ht := by decide },
  { original := ⟨52707, by norm_num⟩, p := 649969, hp := Block52480.hp649969, r := 442133, t := 316999, hrt := by decide, hc1 := Block52480.hc1649969, hpExp := Block52480.hpExp649969, ht := by decide },
  { original := ⟨52708, by norm_num⟩, p := 649981, hp := Block52480.hp649981, r := 495576, t := 38347, hrt := by decide, hc1 := Block52480.hc1649981, hpExp := Block52480.hpExp649981, ht := by decide },
  { original := ⟨52709, by norm_num⟩, p := 650011, hp := Block52480.hp650011, r := 124392, t := 179521, hrt := by decide, hc1 := Block52480.hc1650011, hpExp := Block52480.hpExp650011, ht := by decide },
  { original := ⟨52710, by norm_num⟩, p := 650017, hp := Block52480.hp650017, r := 84438, t := 384027, hrt := by decide, hc1 := Block52480.hc1650017, hpExp := Block52480.hpExp650017, ht := by decide },
  { original := ⟨52711, by norm_num⟩, p := 650017, hp := Block52480.hp650017, r := 456722, t := 515205, hrt := by decide, hc1 := Block52480.hc1650017, hpExp := Block52480.hpExp650017, ht := by decide },
  { original := ⟨52712, by norm_num⟩, p := 650017, hp := Block52480.hp650017, r := 550584, t := 400802, hrt := by decide, hc1 := Block52480.hc1650017, hpExp := Block52480.hpExp650017, ht := by decide },
  { original := ⟨52713, by norm_num⟩, p := 650059, hp := Block52480.hp650059, r := 610834, t := 579266, hrt := by decide, hc1 := Block52480.hc1650059, hpExp := Block52480.hpExp650059, ht := by decide },
  { original := ⟨52714, by norm_num⟩, p := 650071, hp := Block52480.hp650071, r := 492834, t := 360344, hrt := by decide, hc1 := Block52480.hc1650071, hpExp := Block52480.hpExp650071, ht := by decide },
  { original := ⟨52715, by norm_num⟩, p := 650099, hp := Block52480.hp650099, r := 546321, t := 86245, hrt := by decide, hc1 := Block52480.hc1650099, hpExp := Block52480.hpExp650099, ht := by decide },
  { original := ⟨52716, by norm_num⟩, p := 650107, hp := Block52480.hp650107, r := 372194, t := 554032, hrt := by decide, hc1 := Block52480.hc1650107, hpExp := Block52480.hpExp650107, ht := by decide },
  { original := ⟨52717, by norm_num⟩, p := 650179, hp := Block52480.hp650179, r := 323234, t := 8322, hrt := by decide, hc1 := Block52480.hc1650179, hpExp := Block52480.hpExp650179, ht := by decide },
  { original := ⟨52718, by norm_num⟩, p := 650189, hp := Block52480.hp650189, r := 27049, t := 289642, hrt := by decide, hc1 := Block52480.hc1650189, hpExp := Block52480.hpExp650189, ht := by decide },
  { original := ⟨52719, by norm_num⟩, p := 650189, hp := Block52480.hp650189, r := 152641, t := 482152, hrt := by decide, hc1 := Block52480.hc1650189, hpExp := Block52480.hpExp650189, ht := by decide },
  { original := ⟨52720, by norm_num⟩, p := 650189, hp := Block52480.hp650189, r := 531666, t := 528584, hrt := by decide, hc1 := Block52480.hc1650189, hpExp := Block52480.hpExp650189, ht := by decide },
  { original := ⟨52721, by norm_num⟩, p := 650261, hp := Block52480.hp650261, r := 226933, t := 416401, hrt := by decide, hc1 := Block52480.hc1650261, hpExp := Block52480.hpExp650261, ht := by decide },
  { original := ⟨52722, by norm_num⟩, p := 650269, hp := Block52480.hp650269, r := 465234, t := 318955, hrt := by decide, hc1 := Block52480.hc1650269, hpExp := Block52480.hpExp650269, ht := by decide },
  { original := ⟨52723, by norm_num⟩, p := 650291, hp := Block52480.hp650291, r := 57058, t := 262104, hrt := by decide, hc1 := Block52480.hc1650291, hpExp := Block52480.hpExp650291, ht := by decide },
  { original := ⟨52724, by norm_num⟩, p := 650317, hp := Block52480.hp650317, r := 175147, t := 198553, hrt := by decide, hc1 := Block52480.hc1650317, hpExp := Block52480.hpExp650317, ht := by decide },
  { original := ⟨52725, by norm_num⟩, p := 650347, hp := Block52480.hp650347, r := 527711, t := 467237, hrt := by decide, hc1 := Block52480.hc1650347, hpExp := Block52480.hpExp650347, ht := by decide },
  { original := ⟨52726, by norm_num⟩, p := 650359, hp := Block52480.hp650359, r := 4408, t := 153537, hrt := by decide, hc1 := Block52480.hc1650359, hpExp := Block52480.hpExp650359, ht := by decide },
  { original := ⟨52727, by norm_num⟩, p := 650413, hp := Block52480.hp650413, r := 23218, t := 393494, hrt := by decide, hc1 := Block52480.hc1650413, hpExp := Block52480.hpExp650413, ht := by decide },
  { original := ⟨52728, by norm_num⟩, p := 650413, hp := Block52480.hp650413, r := 126700, t := 259891, hrt := by decide, hc1 := Block52480.hc1650413, hpExp := Block52480.hpExp650413, ht := by decide },
  { original := ⟨52729, by norm_num⟩, p := 650413, hp := Block52480.hp650413, r := 273770, t := 647441, hrt := by decide, hc1 := Block52480.hc1650413, hpExp := Block52480.hpExp650413, ht := by decide },
  { original := ⟨52730, by norm_num⟩, p := 650479, hp := Block52480.hp650479, r := 590743, t := 223891, hrt := by decide, hc1 := Block52480.hc1650479, hpExp := Block52480.hpExp650479, ht := by decide },
  { original := ⟨52731, by norm_num⟩, p := 650519, hp := Block52480.hp650519, r := 605802, t := 461379, hrt := by decide, hc1 := Block52480.hc1650519, hpExp := Block52480.hpExp650519, ht := by decide },
  { original := ⟨52732, by norm_num⟩, p := 650543, hp := Block52480.hp650543, r := 58645, t := 327462, hrt := by decide, hc1 := Block52480.hc1650543, hpExp := Block52480.hpExp650543, ht := by decide },
  { original := ⟨52733, by norm_num⟩, p := 650543, hp := Block52480.hp650543, r := 135184, t := 382380, hrt := by decide, hc1 := Block52480.hc1650543, hpExp := Block52480.hpExp650543, ht := by decide },
  { original := ⟨52734, by norm_num⟩, p := 650543, hp := Block52480.hp650543, r := 291449, t := 591244, hrt := by decide, hc1 := Block52480.hc1650543, hpExp := Block52480.hpExp650543, ht := by decide },
  { original := ⟨52735, by norm_num⟩, p := 650549, hp := Block52480.hp650549, r := 517493, t := 528189, hrt := by decide, hc1 := Block52480.hc1650549, hpExp := Block52480.hpExp650549, ht := by decide },
  { original := ⟨52736, by norm_num⟩, p := 650563, hp := Block52480.hp650563, r := 629291, t := 624923, hrt := by decide, hc1 := Block52480.hc1650563, hpExp := Block52480.hpExp650563, ht := by decide },
  { original := ⟨52737, by norm_num⟩, p := 650567, hp := Block52480.hp650567, r := 497394, t := 554481, hrt := by decide, hc1 := Block52480.hc1650567, hpExp := Block52480.hpExp650567, ht := by decide },
  { original := ⟨52738, by norm_num⟩, p := 650591, hp := Block52480.hp650591, r := 491679, t := 423731, hrt := by decide, hc1 := Block52480.hc1650591, hpExp := Block52480.hpExp650591, ht := by decide },
  { original := ⟨52739, by norm_num⟩, p := 650627, hp := Block52480.hp650627, r := 92855, t := 285043, hrt := by decide, hc1 := Block52480.hc1650627, hpExp := Block52480.hpExp650627, ht := by decide },
  { original := ⟨52740, by norm_num⟩, p := 650627, hp := Block52480.hp650627, r := 94619, t := 375409, hrt := by decide, hc1 := Block52480.hc1650627, hpExp := Block52480.hpExp650627, ht := by decide },
  { original := ⟨52741, by norm_num⟩, p := 650627, hp := Block52480.hp650627, r := 610374, t := 640802, hrt := by decide, hc1 := Block52480.hc1650627, hpExp := Block52480.hpExp650627, ht := by decide },
  { original := ⟨52742, by norm_num⟩, p := 650701, hp := Block52480.hp650701, r := 172216, t := 599219, hrt := by decide, hc1 := Block52480.hc1650701, hpExp := Block52480.hpExp650701, ht := by decide },
  { original := ⟨52743, by norm_num⟩, p := 650759, hp := Block52480.hp650759, r := 69303, t := 148993, hrt := by decide, hc1 := Block52480.hc1650759, hpExp := Block52480.hpExp650759, ht := by decide },
  { original := ⟨52744, by norm_num⟩, p := 650759, hp := Block52480.hp650759, r := 548861, t := 629779, hrt := by decide, hc1 := Block52480.hc1650759, hpExp := Block52480.hpExp650759, ht := by decide },
  { original := ⟨52745, by norm_num⟩, p := 650759, hp := Block52480.hp650759, r := 621558, t := 522746, hrt := by decide, hc1 := Block52480.hc1650759, hpExp := Block52480.hpExp650759, ht := by decide },
  { original := ⟨52746, by norm_num⟩, p := 650761, hp := Block52480.hp650761, r := 170235, t := 583070, hrt := by decide, hc1 := Block52480.hc1650761, hpExp := Block52480.hpExp650761, ht := by decide },
  { original := ⟨52747, by norm_num⟩, p := 650779, hp := Block52480.hp650779, r := 259457, t := 76959, hrt := by decide, hc1 := Block52480.hc1650779, hpExp := Block52480.hpExp650779, ht := by decide },
  { original := ⟨52748, by norm_num⟩, p := 650813, hp := Block52480.hp650813, r := 11265, t := 492135, hrt := by decide, hc1 := Block52480.hc1650813, hpExp := Block52480.hpExp650813, ht := by decide },
  { original := ⟨52749, by norm_num⟩, p := 650813, hp := Block52480.hp650813, r := 168119, t := 48337, hrt := by decide, hc1 := Block52480.hc1650813, hpExp := Block52480.hpExp650813, ht := by decide },
  { original := ⟨52750, by norm_num⟩, p := 650813, hp := Block52480.hp650813, r := 320127, t := 110341, hrt := by decide, hc1 := Block52480.hc1650813, hpExp := Block52480.hpExp650813, ht := by decide },
  { original := ⟨52751, by norm_num⟩, p := 650827, hp := Block52480.hp650827, r := 179386, t := 230811, hrt := by decide, hc1 := Block52480.hc1650827, hpExp := Block52480.hpExp650827, ht := by decide },
  { original := ⟨52752, by norm_num⟩, p := 650851, hp := Block52480.hp650851, r := 146822, t := 57492, hrt := by decide, hc1 := Block52480.hc1650851, hpExp := Block52480.hpExp650851, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime52480 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert52480 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert52480_original : CertSeq 52480 cert52480 := by intro i; fin_cases i <;> rfl

theorem cert52480_rawRoot (i : Fin 256) : rawEval (cert52480 i).p (cert52480 i).r = 0 := by
  exact cert_rawRoot (cert52480 i)

@[simp] theorem prime52480_absNorm (i : Fin 256) :
    (prime52480 i).asIdeal.absNorm = (cert52480 i).p := by
  simp [prime52480]

@[simp] theorem prime52480_inertiaDeg (i : Fin 256) :
    (prime52480 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime52480]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert52480_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert52480_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime52480_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime52480_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
