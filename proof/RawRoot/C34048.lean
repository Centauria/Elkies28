import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block34048
theorem hp404497 : Nat.Prime 404497 := by norm_num
theorem hc1404497 : (K28Cubic.c1 : ZMod 404497) ≠ 0 := by decide
theorem hpExp404497 : ¬ 404497 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 404497 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp404513 : Nat.Prime 404513 := by norm_num
theorem hc1404513 : (K28Cubic.c1 : ZMod 404513) ≠ 0 := by decide
theorem hpExp404513 : ¬ 404513 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 404513 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp404531 : Nat.Prime 404531 := by norm_num
theorem hc1404531 : (K28Cubic.c1 : ZMod 404531) ≠ 0 := by decide
theorem hpExp404531 : ¬ 404531 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 404531 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp404533 : Nat.Prime 404533 := by norm_num
theorem hc1404533 : (K28Cubic.c1 : ZMod 404533) ≠ 0 := by decide
theorem hpExp404533 : ¬ 404533 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 404533 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp404539 : Nat.Prime 404539 := by norm_num
theorem hc1404539 : (K28Cubic.c1 : ZMod 404539) ≠ 0 := by decide
theorem hpExp404539 : ¬ 404539 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 404539 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp404557 : Nat.Prime 404557 := by norm_num
theorem hc1404557 : (K28Cubic.c1 : ZMod 404557) ≠ 0 := by decide
theorem hpExp404557 : ¬ 404557 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 404557 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp404671 : Nat.Prime 404671 := by norm_num
theorem hc1404671 : (K28Cubic.c1 : ZMod 404671) ≠ 0 := by decide
theorem hpExp404671 : ¬ 404671 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 404671 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp404693 : Nat.Prime 404693 := by norm_num
theorem hc1404693 : (K28Cubic.c1 : ZMod 404693) ≠ 0 := by decide
theorem hpExp404693 : ¬ 404693 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 404693 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp404779 : Nat.Prime 404779 := by norm_num
theorem hc1404779 : (K28Cubic.c1 : ZMod 404779) ≠ 0 := by decide
theorem hpExp404779 : ¬ 404779 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 404779 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp404783 : Nat.Prime 404783 := by norm_num
theorem hc1404783 : (K28Cubic.c1 : ZMod 404783) ≠ 0 := by decide
theorem hpExp404783 : ¬ 404783 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 404783 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp404819 : Nat.Prime 404819 := by norm_num
theorem hc1404819 : (K28Cubic.c1 : ZMod 404819) ≠ 0 := by decide
theorem hpExp404819 : ¬ 404819 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 404819 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp404827 : Nat.Prime 404827 := by norm_num
theorem hc1404827 : (K28Cubic.c1 : ZMod 404827) ≠ 0 := by decide
theorem hpExp404827 : ¬ 404827 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 404827 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp404843 : Nat.Prime 404843 := by norm_num
theorem hc1404843 : (K28Cubic.c1 : ZMod 404843) ≠ 0 := by decide
theorem hpExp404843 : ¬ 404843 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 404843 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp404851 : Nat.Prime 404851 := by norm_num
theorem hc1404851 : (K28Cubic.c1 : ZMod 404851) ≠ 0 := by decide
theorem hpExp404851 : ¬ 404851 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 404851 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp404941 : Nat.Prime 404941 := by norm_num
theorem hc1404941 : (K28Cubic.c1 : ZMod 404941) ≠ 0 := by decide
theorem hpExp404941 : ¬ 404941 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 404941 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp404959 : Nat.Prime 404959 := by norm_num
theorem hc1404959 : (K28Cubic.c1 : ZMod 404959) ≠ 0 := by decide
theorem hpExp404959 : ¬ 404959 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 404959 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp404977 : Nat.Prime 404977 := by norm_num
theorem hc1404977 : (K28Cubic.c1 : ZMod 404977) ≠ 0 := by decide
theorem hpExp404977 : ¬ 404977 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 404977 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp404981 : Nat.Prime 404981 := by norm_num
theorem hc1404981 : (K28Cubic.c1 : ZMod 404981) ≠ 0 := by decide
theorem hpExp404981 : ¬ 404981 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 404981 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp404983 : Nat.Prime 404983 := by norm_num
theorem hc1404983 : (K28Cubic.c1 : ZMod 404983) ≠ 0 := by decide
theorem hpExp404983 : ¬ 404983 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 404983 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp405011 : Nat.Prime 405011 := by norm_num
theorem hc1405011 : (K28Cubic.c1 : ZMod 405011) ≠ 0 := by decide
theorem hpExp405011 : ¬ 405011 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 405011 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp405047 : Nat.Prime 405047 := by norm_num
theorem hc1405047 : (K28Cubic.c1 : ZMod 405047) ≠ 0 := by decide
theorem hpExp405047 : ¬ 405047 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 405047 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp405049 : Nat.Prime 405049 := by norm_num
theorem hc1405049 : (K28Cubic.c1 : ZMod 405049) ≠ 0 := by decide
theorem hpExp405049 : ¬ 405049 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 405049 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp405071 : Nat.Prime 405071 := by norm_num
theorem hc1405071 : (K28Cubic.c1 : ZMod 405071) ≠ 0 := by decide
theorem hpExp405071 : ¬ 405071 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 405071 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp405073 : Nat.Prime 405073 := by norm_num
theorem hc1405073 : (K28Cubic.c1 : ZMod 405073) ≠ 0 := by decide
theorem hpExp405073 : ¬ 405073 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 405073 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp405091 : Nat.Prime 405091 := by norm_num
theorem hc1405091 : (K28Cubic.c1 : ZMod 405091) ≠ 0 := by decide
theorem hpExp405091 : ¬ 405091 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 405091 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp405157 : Nat.Prime 405157 := by norm_num
theorem hc1405157 : (K28Cubic.c1 : ZMod 405157) ≠ 0 := by decide
theorem hpExp405157 : ¬ 405157 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 405157 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp405179 : Nat.Prime 405179 := by norm_num
theorem hc1405179 : (K28Cubic.c1 : ZMod 405179) ≠ 0 := by decide
theorem hpExp405179 : ¬ 405179 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 405179 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp405199 : Nat.Prime 405199 := by norm_num
theorem hc1405199 : (K28Cubic.c1 : ZMod 405199) ≠ 0 := by decide
theorem hpExp405199 : ¬ 405199 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 405199 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp405211 : Nat.Prime 405211 := by norm_num
theorem hc1405211 : (K28Cubic.c1 : ZMod 405211) ≠ 0 := by decide
theorem hpExp405211 : ¬ 405211 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 405211 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp405221 : Nat.Prime 405221 := by norm_num
theorem hc1405221 : (K28Cubic.c1 : ZMod 405221) ≠ 0 := by decide
theorem hpExp405221 : ¬ 405221 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 405221 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp405227 : Nat.Prime 405227 := by norm_num
theorem hc1405227 : (K28Cubic.c1 : ZMod 405227) ≠ 0 := by decide
theorem hpExp405227 : ¬ 405227 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 405227 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp405239 : Nat.Prime 405239 := by norm_num
theorem hc1405239 : (K28Cubic.c1 : ZMod 405239) ≠ 0 := by decide
theorem hpExp405239 : ¬ 405239 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 405239 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp405241 : Nat.Prime 405241 := by norm_num
theorem hc1405241 : (K28Cubic.c1 : ZMod 405241) ≠ 0 := by decide
theorem hpExp405241 : ¬ 405241 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 405241 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp405253 : Nat.Prime 405253 := by norm_num
theorem hc1405253 : (K28Cubic.c1 : ZMod 405253) ≠ 0 := by decide
theorem hpExp405253 : ¬ 405253 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 405253 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp405287 : Nat.Prime 405287 := by norm_num
theorem hc1405287 : (K28Cubic.c1 : ZMod 405287) ≠ 0 := by decide
theorem hpExp405287 : ¬ 405287 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 405287 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp405323 : Nat.Prime 405323 := by norm_num
theorem hc1405323 : (K28Cubic.c1 : ZMod 405323) ≠ 0 := by decide
theorem hpExp405323 : ¬ 405323 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 405323 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp405341 : Nat.Prime 405341 := by norm_num
theorem hc1405341 : (K28Cubic.c1 : ZMod 405341) ≠ 0 := by decide
theorem hpExp405341 : ¬ 405341 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 405341 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp405373 : Nat.Prime 405373 := by norm_num
theorem hc1405373 : (K28Cubic.c1 : ZMod 405373) ≠ 0 := by decide
theorem hpExp405373 : ¬ 405373 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 405373 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp405401 : Nat.Prime 405401 := by norm_num
theorem hc1405401 : (K28Cubic.c1 : ZMod 405401) ≠ 0 := by decide
theorem hpExp405401 : ¬ 405401 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 405401 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp405407 : Nat.Prime 405407 := by norm_num
theorem hc1405407 : (K28Cubic.c1 : ZMod 405407) ≠ 0 := by decide
theorem hpExp405407 : ¬ 405407 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 405407 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp405413 : Nat.Prime 405413 := by norm_num
theorem hc1405413 : (K28Cubic.c1 : ZMod 405413) ≠ 0 := by decide
theorem hpExp405413 : ¬ 405413 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 405413 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp405473 : Nat.Prime 405473 := by norm_num
theorem hc1405473 : (K28Cubic.c1 : ZMod 405473) ≠ 0 := by decide
theorem hpExp405473 : ¬ 405473 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 405473 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp405487 : Nat.Prime 405487 := by norm_num
theorem hc1405487 : (K28Cubic.c1 : ZMod 405487) ≠ 0 := by decide
theorem hpExp405487 : ¬ 405487 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 405487 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp405499 : Nat.Prime 405499 := by norm_num
theorem hc1405499 : (K28Cubic.c1 : ZMod 405499) ≠ 0 := by decide
theorem hpExp405499 : ¬ 405499 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 405499 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp405521 : Nat.Prime 405521 := by norm_num
theorem hc1405521 : (K28Cubic.c1 : ZMod 405521) ≠ 0 := by decide
theorem hpExp405521 : ¬ 405521 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 405521 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp405527 : Nat.Prime 405527 := by norm_num
theorem hc1405527 : (K28Cubic.c1 : ZMod 405527) ≠ 0 := by decide
theorem hpExp405527 : ¬ 405527 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 405527 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp405541 : Nat.Prime 405541 := by norm_num
theorem hc1405541 : (K28Cubic.c1 : ZMod 405541) ≠ 0 := by decide
theorem hpExp405541 : ¬ 405541 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 405541 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp405599 : Nat.Prime 405599 := by norm_num
theorem hc1405599 : (K28Cubic.c1 : ZMod 405599) ≠ 0 := by decide
theorem hpExp405599 : ¬ 405599 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 405599 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp405611 : Nat.Prime 405611 := by norm_num
theorem hc1405611 : (K28Cubic.c1 : ZMod 405611) ≠ 0 := by decide
theorem hpExp405611 : ¬ 405611 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 405611 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp405641 : Nat.Prime 405641 := by norm_num
theorem hc1405641 : (K28Cubic.c1 : ZMod 405641) ≠ 0 := by decide
theorem hpExp405641 : ¬ 405641 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 405641 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp405659 : Nat.Prime 405659 := by norm_num
theorem hc1405659 : (K28Cubic.c1 : ZMod 405659) ≠ 0 := by decide
theorem hpExp405659 : ¬ 405659 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 405659 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp405667 : Nat.Prime 405667 := by norm_num
theorem hc1405667 : (K28Cubic.c1 : ZMod 405667) ≠ 0 := by decide
theorem hpExp405667 : ¬ 405667 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 405667 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp405677 : Nat.Prime 405677 := by norm_num
theorem hc1405677 : (K28Cubic.c1 : ZMod 405677) ≠ 0 := by decide
theorem hpExp405677 : ¬ 405677 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 405677 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp405679 : Nat.Prime 405679 := by norm_num
theorem hc1405679 : (K28Cubic.c1 : ZMod 405679) ≠ 0 := by decide
theorem hpExp405679 : ¬ 405679 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 405679 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp405683 : Nat.Prime 405683 := by norm_num
theorem hc1405683 : (K28Cubic.c1 : ZMod 405683) ≠ 0 := by decide
theorem hpExp405683 : ¬ 405683 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 405683 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp405689 : Nat.Prime 405689 := by norm_num
theorem hc1405689 : (K28Cubic.c1 : ZMod 405689) ≠ 0 := by decide
theorem hpExp405689 : ¬ 405689 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 405689 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp405701 : Nat.Prime 405701 := by norm_num
theorem hc1405701 : (K28Cubic.c1 : ZMod 405701) ≠ 0 := by decide
theorem hpExp405701 : ¬ 405701 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 405701 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp405703 : Nat.Prime 405703 := by norm_num
theorem hc1405703 : (K28Cubic.c1 : ZMod 405703) ≠ 0 := by decide
theorem hpExp405703 : ¬ 405703 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 405703 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp405709 : Nat.Prime 405709 := by norm_num
theorem hc1405709 : (K28Cubic.c1 : ZMod 405709) ≠ 0 := by decide
theorem hpExp405709 : ¬ 405709 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 405709 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp405731 : Nat.Prime 405731 := by norm_num
theorem hc1405731 : (K28Cubic.c1 : ZMod 405731) ≠ 0 := by decide
theorem hpExp405731 : ¬ 405731 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 405731 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp405767 : Nat.Prime 405767 := by norm_num
theorem hc1405767 : (K28Cubic.c1 : ZMod 405767) ≠ 0 := by decide
theorem hpExp405767 : ¬ 405767 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 405767 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp405799 : Nat.Prime 405799 := by norm_num
theorem hc1405799 : (K28Cubic.c1 : ZMod 405799) ≠ 0 := by decide
theorem hpExp405799 : ¬ 405799 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 405799 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp405829 : Nat.Prime 405829 := by norm_num
theorem hc1405829 : (K28Cubic.c1 : ZMod 405829) ≠ 0 := by decide
theorem hpExp405829 : ¬ 405829 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 405829 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp405871 : Nat.Prime 405871 := by norm_num
theorem hc1405871 : (K28Cubic.c1 : ZMod 405871) ≠ 0 := by decide
theorem hpExp405871 : ¬ 405871 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 405871 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp405893 : Nat.Prime 405893 := by norm_num
theorem hc1405893 : (K28Cubic.c1 : ZMod 405893) ≠ 0 := by decide
theorem hpExp405893 : ¬ 405893 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 405893 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp405901 : Nat.Prime 405901 := by norm_num
theorem hc1405901 : (K28Cubic.c1 : ZMod 405901) ≠ 0 := by decide
theorem hpExp405901 : ¬ 405901 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 405901 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp405959 : Nat.Prime 405959 := by norm_num
theorem hc1405959 : (K28Cubic.c1 : ZMod 405959) ≠ 0 := by decide
theorem hpExp405959 : ¬ 405959 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 405959 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp405967 : Nat.Prime 405967 := by norm_num
theorem hc1405967 : (K28Cubic.c1 : ZMod 405967) ≠ 0 := by decide
theorem hpExp405967 : ¬ 405967 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 405967 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp405989 : Nat.Prime 405989 := by norm_num
theorem hc1405989 : (K28Cubic.c1 : ZMod 405989) ≠ 0 := by decide
theorem hpExp405989 : ¬ 405989 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 405989 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp405991 : Nat.Prime 405991 := by norm_num
theorem hc1405991 : (K28Cubic.c1 : ZMod 405991) ≠ 0 := by decide
theorem hpExp405991 : ¬ 405991 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 405991 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp405997 : Nat.Prime 405997 := by norm_num
theorem hc1405997 : (K28Cubic.c1 : ZMod 405997) ≠ 0 := by decide
theorem hpExp405997 : ¬ 405997 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 405997 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp406013 : Nat.Prime 406013 := by norm_num
theorem hc1406013 : (K28Cubic.c1 : ZMod 406013) ≠ 0 := by decide
theorem hpExp406013 : ¬ 406013 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 406013 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp406037 : Nat.Prime 406037 := by norm_num
theorem hc1406037 : (K28Cubic.c1 : ZMod 406037) ≠ 0 := by decide
theorem hpExp406037 : ¬ 406037 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 406037 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp406067 : Nat.Prime 406067 := by norm_num
theorem hc1406067 : (K28Cubic.c1 : ZMod 406067) ≠ 0 := by decide
theorem hpExp406067 : ¬ 406067 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 406067 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp406073 : Nat.Prime 406073 := by norm_num
theorem hc1406073 : (K28Cubic.c1 : ZMod 406073) ≠ 0 := by decide
theorem hpExp406073 : ¬ 406073 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 406073 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp406093 : Nat.Prime 406093 := by norm_num
theorem hc1406093 : (K28Cubic.c1 : ZMod 406093) ≠ 0 := by decide
theorem hpExp406093 : ¬ 406093 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 406093 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp406117 : Nat.Prime 406117 := by norm_num
theorem hc1406117 : (K28Cubic.c1 : ZMod 406117) ≠ 0 := by decide
theorem hpExp406117 : ¬ 406117 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 406117 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp406123 : Nat.Prime 406123 := by norm_num
theorem hc1406123 : (K28Cubic.c1 : ZMod 406123) ≠ 0 := by decide
theorem hpExp406123 : ¬ 406123 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 406123 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp406169 : Nat.Prime 406169 := by norm_num
theorem hc1406169 : (K28Cubic.c1 : ZMod 406169) ≠ 0 := by decide
theorem hpExp406169 : ¬ 406169 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 406169 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp406171 : Nat.Prime 406171 := by norm_num
theorem hc1406171 : (K28Cubic.c1 : ZMod 406171) ≠ 0 := by decide
theorem hpExp406171 : ¬ 406171 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 406171 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp406183 : Nat.Prime 406183 := by norm_num
theorem hc1406183 : (K28Cubic.c1 : ZMod 406183) ≠ 0 := by decide
theorem hpExp406183 : ¬ 406183 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 406183 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp406207 : Nat.Prime 406207 := by norm_num
theorem hc1406207 : (K28Cubic.c1 : ZMod 406207) ≠ 0 := by decide
theorem hpExp406207 : ¬ 406207 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 406207 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp406247 : Nat.Prime 406247 := by norm_num
theorem hc1406247 : (K28Cubic.c1 : ZMod 406247) ≠ 0 := by decide
theorem hpExp406247 : ¬ 406247 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 406247 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp406253 : Nat.Prime 406253 := by norm_num
theorem hc1406253 : (K28Cubic.c1 : ZMod 406253) ≠ 0 := by decide
theorem hpExp406253 : ¬ 406253 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 406253 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp406271 : Nat.Prime 406271 := by norm_num
theorem hc1406271 : (K28Cubic.c1 : ZMod 406271) ≠ 0 := by decide
theorem hpExp406271 : ¬ 406271 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 406271 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp406309 : Nat.Prime 406309 := by norm_num
theorem hc1406309 : (K28Cubic.c1 : ZMod 406309) ≠ 0 := by decide
theorem hpExp406309 : ¬ 406309 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 406309 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp406313 : Nat.Prime 406313 := by norm_num
theorem hc1406313 : (K28Cubic.c1 : ZMod 406313) ≠ 0 := by decide
theorem hpExp406313 : ¬ 406313 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 406313 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp406327 : Nat.Prime 406327 := by norm_num
theorem hc1406327 : (K28Cubic.c1 : ZMod 406327) ≠ 0 := by decide
theorem hpExp406327 : ¬ 406327 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 406327 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp406339 : Nat.Prime 406339 := by norm_num
theorem hc1406339 : (K28Cubic.c1 : ZMod 406339) ≠ 0 := by decide
theorem hpExp406339 : ¬ 406339 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 406339 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp406361 : Nat.Prime 406361 := by norm_num
theorem hc1406361 : (K28Cubic.c1 : ZMod 406361) ≠ 0 := by decide
theorem hpExp406361 : ¬ 406361 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 406361 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp406381 : Nat.Prime 406381 := by norm_num
theorem hc1406381 : (K28Cubic.c1 : ZMod 406381) ≠ 0 := by decide
theorem hpExp406381 : ¬ 406381 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 406381 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp406403 : Nat.Prime 406403 := by norm_num
theorem hc1406403 : (K28Cubic.c1 : ZMod 406403) ≠ 0 := by decide
theorem hpExp406403 : ¬ 406403 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 406403 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp406447 : Nat.Prime 406447 := by norm_num
theorem hc1406447 : (K28Cubic.c1 : ZMod 406447) ≠ 0 := by decide
theorem hpExp406447 : ¬ 406447 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 406447 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp406481 : Nat.Prime 406481 := by norm_num
theorem hc1406481 : (K28Cubic.c1 : ZMod 406481) ≠ 0 := by decide
theorem hpExp406481 : ¬ 406481 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 406481 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp406501 : Nat.Prime 406501 := by norm_num
theorem hc1406501 : (K28Cubic.c1 : ZMod 406501) ≠ 0 := by decide
theorem hpExp406501 : ¬ 406501 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 406501 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp406507 : Nat.Prime 406507 := by norm_num
theorem hc1406507 : (K28Cubic.c1 : ZMod 406507) ≠ 0 := by decide
theorem hpExp406507 : ¬ 406507 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 406507 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp406513 : Nat.Prime 406513 := by norm_num
theorem hc1406513 : (K28Cubic.c1 : ZMod 406513) ≠ 0 := by decide
theorem hpExp406513 : ¬ 406513 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 406513 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp406517 : Nat.Prime 406517 := by norm_num
theorem hc1406517 : (K28Cubic.c1 : ZMod 406517) ≠ 0 := by decide
theorem hpExp406517 : ¬ 406517 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 406517 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp406547 : Nat.Prime 406547 := by norm_num
theorem hc1406547 : (K28Cubic.c1 : ZMod 406547) ≠ 0 := by decide
theorem hpExp406547 : ¬ 406547 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 406547 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp406559 : Nat.Prime 406559 := by norm_num
theorem hc1406559 : (K28Cubic.c1 : ZMod 406559) ≠ 0 := by decide
theorem hpExp406559 : ¬ 406559 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 406559 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp406561 : Nat.Prime 406561 := by norm_num
theorem hc1406561 : (K28Cubic.c1 : ZMod 406561) ≠ 0 := by decide
theorem hpExp406561 : ¬ 406561 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 406561 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp406577 : Nat.Prime 406577 := by norm_num
theorem hc1406577 : (K28Cubic.c1 : ZMod 406577) ≠ 0 := by decide
theorem hpExp406577 : ¬ 406577 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 406577 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp406579 : Nat.Prime 406579 := by norm_num
theorem hc1406579 : (K28Cubic.c1 : ZMod 406579) ≠ 0 := by decide
theorem hpExp406579 : ¬ 406579 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 406579 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp406591 : Nat.Prime 406591 := by norm_num
theorem hc1406591 : (K28Cubic.c1 : ZMod 406591) ≠ 0 := by decide
theorem hpExp406591 : ¬ 406591 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 406591 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp406631 : Nat.Prime 406631 := by norm_num
theorem hc1406631 : (K28Cubic.c1 : ZMod 406631) ≠ 0 := by decide
theorem hpExp406631 : ¬ 406631 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 406631 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp406649 : Nat.Prime 406649 := by norm_num
theorem hc1406649 : (K28Cubic.c1 : ZMod 406649) ≠ 0 := by decide
theorem hpExp406649 : ¬ 406649 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 406649 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp406661 : Nat.Prime 406661 := by norm_num
theorem hc1406661 : (K28Cubic.c1 : ZMod 406661) ≠ 0 := by decide
theorem hpExp406661 : ¬ 406661 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 406661 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp406699 : Nat.Prime 406699 := by norm_num
theorem hc1406699 : (K28Cubic.c1 : ZMod 406699) ≠ 0 := by decide
theorem hpExp406699 : ¬ 406699 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 406699 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp406717 : Nat.Prime 406717 := by norm_num
theorem hc1406717 : (K28Cubic.c1 : ZMod 406717) ≠ 0 := by decide
theorem hpExp406717 : ¬ 406717 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 406717 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp406729 : Nat.Prime 406729 := by norm_num
theorem hc1406729 : (K28Cubic.c1 : ZMod 406729) ≠ 0 := by decide
theorem hpExp406729 : ¬ 406729 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 406729 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp406739 : Nat.Prime 406739 := by norm_num
theorem hc1406739 : (K28Cubic.c1 : ZMod 406739) ≠ 0 := by decide
theorem hpExp406739 : ¬ 406739 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 406739 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp406811 : Nat.Prime 406811 := by norm_num
theorem hc1406811 : (K28Cubic.c1 : ZMod 406811) ≠ 0 := by decide
theorem hpExp406811 : ¬ 406811 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 406811 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp406817 : Nat.Prime 406817 := by norm_num
theorem hc1406817 : (K28Cubic.c1 : ZMod 406817) ≠ 0 := by decide
theorem hpExp406817 : ¬ 406817 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 406817 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp406837 : Nat.Prime 406837 := by norm_num
theorem hc1406837 : (K28Cubic.c1 : ZMod 406837) ≠ 0 := by decide
theorem hpExp406837 : ¬ 406837 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 406837 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp406873 : Nat.Prime 406873 := by norm_num
theorem hc1406873 : (K28Cubic.c1 : ZMod 406873) ≠ 0 := by decide
theorem hpExp406873 : ¬ 406873 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 406873 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp406883 : Nat.Prime 406883 := by norm_num
theorem hc1406883 : (K28Cubic.c1 : ZMod 406883) ≠ 0 := by decide
theorem hpExp406883 : ¬ 406883 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 406883 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp406907 : Nat.Prime 406907 := by norm_num
theorem hc1406907 : (K28Cubic.c1 : ZMod 406907) ≠ 0 := by decide
theorem hpExp406907 : ¬ 406907 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 406907 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp406951 : Nat.Prime 406951 := by norm_num
theorem hc1406951 : (K28Cubic.c1 : ZMod 406951) ≠ 0 := by decide
theorem hpExp406951 : ¬ 406951 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 406951 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp406993 : Nat.Prime 406993 := by norm_num
theorem hc1406993 : (K28Cubic.c1 : ZMod 406993) ≠ 0 := by decide
theorem hpExp406993 : ¬ 406993 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 406993 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp407023 : Nat.Prime 407023 := by norm_num
theorem hc1407023 : (K28Cubic.c1 : ZMod 407023) ≠ 0 := by decide
theorem hpExp407023 : ¬ 407023 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 407023 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp407047 : Nat.Prime 407047 := by norm_num
theorem hc1407047 : (K28Cubic.c1 : ZMod 407047) ≠ 0 := by decide
theorem hpExp407047 : ¬ 407047 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 407047 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp407059 : Nat.Prime 407059 := by norm_num
theorem hc1407059 : (K28Cubic.c1 : ZMod 407059) ≠ 0 := by decide
theorem hpExp407059 : ¬ 407059 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 407059 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp407083 : Nat.Prime 407083 := by norm_num
theorem hc1407083 : (K28Cubic.c1 : ZMod 407083) ≠ 0 := by decide
theorem hpExp407083 : ¬ 407083 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 407083 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp407119 : Nat.Prime 407119 := by norm_num
theorem hc1407119 : (K28Cubic.c1 : ZMod 407119) ≠ 0 := by decide
theorem hpExp407119 : ¬ 407119 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 407119 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp407149 : Nat.Prime 407149 := by norm_num
theorem hc1407149 : (K28Cubic.c1 : ZMod 407149) ≠ 0 := by decide
theorem hpExp407149 : ¬ 407149 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 407149 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp407153 : Nat.Prime 407153 := by norm_num
theorem hc1407153 : (K28Cubic.c1 : ZMod 407153) ≠ 0 := by decide
theorem hpExp407153 : ¬ 407153 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 407153 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp407177 : Nat.Prime 407177 := by norm_num
theorem hc1407177 : (K28Cubic.c1 : ZMod 407177) ≠ 0 := by decide
theorem hpExp407177 : ¬ 407177 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 407177 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp407179 : Nat.Prime 407179 := by norm_num
theorem hc1407179 : (K28Cubic.c1 : ZMod 407179) ≠ 0 := by decide
theorem hpExp407179 : ¬ 407179 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 407179 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp407191 : Nat.Prime 407191 := by norm_num
theorem hc1407191 : (K28Cubic.c1 : ZMod 407191) ≠ 0 := by decide
theorem hpExp407191 : ¬ 407191 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 407191 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp407203 : Nat.Prime 407203 := by norm_num
theorem hc1407203 : (K28Cubic.c1 : ZMod 407203) ≠ 0 := by decide
theorem hpExp407203 : ¬ 407203 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 407203 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp407207 : Nat.Prime 407207 := by norm_num
theorem hc1407207 : (K28Cubic.c1 : ZMod 407207) ≠ 0 := by decide
theorem hpExp407207 : ¬ 407207 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 407207 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp407219 : Nat.Prime 407219 := by norm_num
theorem hc1407219 : (K28Cubic.c1 : ZMod 407219) ≠ 0 := by decide
theorem hpExp407219 : ¬ 407219 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 407219 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp407221 : Nat.Prime 407221 := by norm_num
theorem hc1407221 : (K28Cubic.c1 : ZMod 407221) ≠ 0 := by decide
theorem hpExp407221 : ¬ 407221 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 407221 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp407233 : Nat.Prime 407233 := by norm_num
theorem hc1407233 : (K28Cubic.c1 : ZMod 407233) ≠ 0 := by decide
theorem hpExp407233 : ¬ 407233 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 407233 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp407249 : Nat.Prime 407249 := by norm_num
theorem hc1407249 : (K28Cubic.c1 : ZMod 407249) ≠ 0 := by decide
theorem hpExp407249 : ¬ 407249 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 407249 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp407257 : Nat.Prime 407257 := by norm_num
theorem hc1407257 : (K28Cubic.c1 : ZMod 407257) ≠ 0 := by decide
theorem hpExp407257 : ¬ 407257 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 407257 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp407263 : Nat.Prime 407263 := by norm_num
theorem hc1407263 : (K28Cubic.c1 : ZMod 407263) ≠ 0 := by decide
theorem hpExp407263 : ¬ 407263 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 407263 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp407273 : Nat.Prime 407273 := by norm_num
theorem hc1407273 : (K28Cubic.c1 : ZMod 407273) ≠ 0 := by decide
theorem hpExp407273 : ¬ 407273 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 407273 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp407287 : Nat.Prime 407287 := by norm_num
theorem hc1407287 : (K28Cubic.c1 : ZMod 407287) ≠ 0 := by decide
theorem hpExp407287 : ¬ 407287 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 407287 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp407291 : Nat.Prime 407291 := by norm_num
theorem hc1407291 : (K28Cubic.c1 : ZMod 407291) ≠ 0 := by decide
theorem hpExp407291 : ¬ 407291 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 407291 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp407299 : Nat.Prime 407299 := by norm_num
theorem hc1407299 : (K28Cubic.c1 : ZMod 407299) ≠ 0 := by decide
theorem hpExp407299 : ¬ 407299 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 407299 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp407317 : Nat.Prime 407317 := by norm_num
theorem hc1407317 : (K28Cubic.c1 : ZMod 407317) ≠ 0 := by decide
theorem hpExp407317 : ¬ 407317 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 407317 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp407347 : Nat.Prime 407347 := by norm_num
theorem hc1407347 : (K28Cubic.c1 : ZMod 407347) ≠ 0 := by decide
theorem hpExp407347 : ¬ 407347 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 407347 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp407359 : Nat.Prime 407359 := by norm_num
theorem hc1407359 : (K28Cubic.c1 : ZMod 407359) ≠ 0 := by decide
theorem hpExp407359 : ¬ 407359 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 407359 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp407369 : Nat.Prime 407369 := by norm_num
theorem hc1407369 : (K28Cubic.c1 : ZMod 407369) ≠ 0 := by decide
theorem hpExp407369 : ¬ 407369 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 407369 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp407377 : Nat.Prime 407377 := by norm_num
theorem hc1407377 : (K28Cubic.c1 : ZMod 407377) ≠ 0 := by decide
theorem hpExp407377 : ¬ 407377 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 407377 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp407383 : Nat.Prime 407383 := by norm_num
theorem hc1407383 : (K28Cubic.c1 : ZMod 407383) ≠ 0 := by decide
theorem hpExp407383 : ¬ 407383 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 407383 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp407437 : Nat.Prime 407437 := by norm_num
theorem hc1407437 : (K28Cubic.c1 : ZMod 407437) ≠ 0 := by decide
theorem hpExp407437 : ¬ 407437 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 407437 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp407471 : Nat.Prime 407471 := by norm_num
theorem hc1407471 : (K28Cubic.c1 : ZMod 407471) ≠ 0 := by decide
theorem hpExp407471 : ¬ 407471 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 407471 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp407483 : Nat.Prime 407483 := by norm_num
theorem hc1407483 : (K28Cubic.c1 : ZMod 407483) ≠ 0 := by decide
theorem hpExp407483 : ¬ 407483 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 407483 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp407489 : Nat.Prime 407489 := by norm_num
theorem hc1407489 : (K28Cubic.c1 : ZMod 407489) ≠ 0 := by decide
theorem hpExp407489 : ¬ 407489 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 407489 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp407501 : Nat.Prime 407501 := by norm_num
theorem hc1407501 : (K28Cubic.c1 : ZMod 407501) ≠ 0 := by decide
theorem hpExp407501 : ¬ 407501 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 407501 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp407521 : Nat.Prime 407521 := by norm_num
theorem hc1407521 : (K28Cubic.c1 : ZMod 407521) ≠ 0 := by decide
theorem hpExp407521 : ¬ 407521 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 407521 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp407567 : Nat.Prime 407567 := by norm_num
theorem hc1407567 : (K28Cubic.c1 : ZMod 407567) ≠ 0 := by decide
theorem hpExp407567 : ¬ 407567 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 407567 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp407573 : Nat.Prime 407573 := by norm_num
theorem hc1407573 : (K28Cubic.c1 : ZMod 407573) ≠ 0 := by decide
theorem hpExp407573 : ¬ 407573 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 407573 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp407579 : Nat.Prime 407579 := by norm_num
theorem hc1407579 : (K28Cubic.c1 : ZMod 407579) ≠ 0 := by decide
theorem hpExp407579 : ¬ 407579 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 407579 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp407587 : Nat.Prime 407587 := by norm_num
theorem hc1407587 : (K28Cubic.c1 : ZMod 407587) ≠ 0 := by decide
theorem hpExp407587 : ¬ 407587 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 407587 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp407599 : Nat.Prime 407599 := by norm_num
theorem hc1407599 : (K28Cubic.c1 : ZMod 407599) ≠ 0 := by decide
theorem hpExp407599 : ¬ 407599 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 407599 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp407621 : Nat.Prime 407621 := by norm_num
theorem hc1407621 : (K28Cubic.c1 : ZMod 407621) ≠ 0 := by decide
theorem hpExp407621 : ¬ 407621 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 407621 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp407639 : Nat.Prime 407639 := by norm_num
theorem hc1407639 : (K28Cubic.c1 : ZMod 407639) ≠ 0 := by decide
theorem hpExp407639 : ¬ 407639 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 407639 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block34048

/-- Raw-root certificates 34048 through 34303; original columns are stored explicitly. -/
def cert34048 : Fin 256 → RootCert := ![
  { original := ⟨34065, by norm_num⟩, p := 404497, hp := Block34048.hp404497, r := 131387, t := 368599, hrt := by decide, hc1 := Block34048.hc1404497, hpExp := Block34048.hpExp404497, ht := by decide },
  { original := ⟨34066, by norm_num⟩, p := 404513, hp := Block34048.hp404513, r := 30398, t := 95296, hrt := by decide, hc1 := Block34048.hc1404513, hpExp := Block34048.hpExp404513, ht := by decide },
  { original := ⟨34067, by norm_num⟩, p := 404513, hp := Block34048.hp404513, r := 59883, t := 163882, hrt := by decide, hc1 := Block34048.hc1404513, hpExp := Block34048.hpExp404513, ht := by decide },
  { original := ⟨34068, by norm_num⟩, p := 404513, hp := Block34048.hp404513, r := 287159, t := 145335, hrt := by decide, hc1 := Block34048.hc1404513, hpExp := Block34048.hpExp404513, ht := by decide },
  { original := ⟨34069, by norm_num⟩, p := 404531, hp := Block34048.hp404531, r := 350920, t := 78833, hrt := by decide, hc1 := Block34048.hc1404531, hpExp := Block34048.hpExp404531, ht := by decide },
  { original := ⟨34070, by norm_num⟩, p := 404533, hp := Block34048.hp404533, r := 9767, t := 170791, hrt := by decide, hc1 := Block34048.hc1404533, hpExp := Block34048.hpExp404533, ht := by decide },
  { original := ⟨34071, by norm_num⟩, p := 404533, hp := Block34048.hp404533, r := 245446, t := 87754, hrt := by decide, hc1 := Block34048.hc1404533, hpExp := Block34048.hpExp404533, ht := by decide },
  { original := ⟨34072, by norm_num⟩, p := 404533, hp := Block34048.hp404533, r := 330809, t := 145988, hrt := by decide, hc1 := Block34048.hc1404533, hpExp := Block34048.hpExp404533, ht := by decide },
  { original := ⟨34073, by norm_num⟩, p := 404539, hp := Block34048.hp404539, r := 118597, t := 373077, hrt := by decide, hc1 := Block34048.hc1404539, hpExp := Block34048.hpExp404539, ht := by decide },
  { original := ⟨34074, by norm_num⟩, p := 404539, hp := Block34048.hp404539, r := 187923, t := 175215, hrt := by decide, hc1 := Block34048.hc1404539, hpExp := Block34048.hpExp404539, ht := by decide },
  { original := ⟨34075, by norm_num⟩, p := 404539, hp := Block34048.hp404539, r := 352018, t := 260786, hrt := by decide, hc1 := Block34048.hc1404539, hpExp := Block34048.hpExp404539, ht := by decide },
  { original := ⟨34076, by norm_num⟩, p := 404557, hp := Block34048.hp404557, r := 161162, t := 54717, hrt := by decide, hc1 := Block34048.hc1404557, hpExp := Block34048.hpExp404557, ht := by decide },
  { original := ⟨34077, by norm_num⟩, p := 404671, hp := Block34048.hp404671, r := 110013, t := 7543, hrt := by decide, hc1 := Block34048.hc1404671, hpExp := Block34048.hpExp404671, ht := by decide },
  { original := ⟨34078, by norm_num⟩, p := 404671, hp := Block34048.hp404671, r := 178568, t := 321262, hrt := by decide, hc1 := Block34048.hc1404671, hpExp := Block34048.hpExp404671, ht := by decide },
  { original := ⟨34079, by norm_num⟩, p := 404671, hp := Block34048.hp404671, r := 292044, t := 75866, hrt := by decide, hc1 := Block34048.hc1404671, hpExp := Block34048.hpExp404671, ht := by decide },
  { original := ⟨34080, by norm_num⟩, p := 404693, hp := Block34048.hp404693, r := 279635, t := 404249, hrt := by decide, hc1 := Block34048.hc1404693, hpExp := Block34048.hpExp404693, ht := by decide },
  { original := ⟨34081, by norm_num⟩, p := 404779, hp := Block34048.hp404779, r := 174834, t := 13146, hrt := by decide, hc1 := Block34048.hc1404779, hpExp := Block34048.hpExp404779, ht := by decide },
  { original := ⟨34082, by norm_num⟩, p := 404779, hp := Block34048.hp404779, r := 306167, t := 189272, hrt := by decide, hc1 := Block34048.hc1404779, hpExp := Block34048.hpExp404779, ht := by decide },
  { original := ⟨34083, by norm_num⟩, p := 404779, hp := Block34048.hp404779, r := 359242, t := 202361, hrt := by decide, hc1 := Block34048.hc1404779, hpExp := Block34048.hpExp404779, ht := by decide },
  { original := ⟨34084, by norm_num⟩, p := 404783, hp := Block34048.hp404783, r := 72031, t := 92700, hrt := by decide, hc1 := Block34048.hc1404783, hpExp := Block34048.hpExp404783, ht := by decide },
  { original := ⟨34085, by norm_num⟩, p := 404819, hp := Block34048.hp404819, r := 207318, t := 130999, hrt := by decide, hc1 := Block34048.hc1404819, hpExp := Block34048.hpExp404819, ht := by decide },
  { original := ⟨34086, by norm_num⟩, p := 404827, hp := Block34048.hp404827, r := 190561, t := 213172, hrt := by decide, hc1 := Block34048.hc1404827, hpExp := Block34048.hpExp404827, ht := by decide },
  { original := ⟨34087, by norm_num⟩, p := 404843, hp := Block34048.hp404843, r := 216711, t := 354950, hrt := by decide, hc1 := Block34048.hc1404843, hpExp := Block34048.hpExp404843, ht := by decide },
  { original := ⟨34088, by norm_num⟩, p := 404851, hp := Block34048.hp404851, r := 146987, t := 183806, hrt := by decide, hc1 := Block34048.hc1404851, hpExp := Block34048.hpExp404851, ht := by decide },
  { original := ⟨34089, by norm_num⟩, p := 404941, hp := Block34048.hp404941, r := 322084, t := 198217, hrt := by decide, hc1 := Block34048.hc1404941, hpExp := Block34048.hpExp404941, ht := by decide },
  { original := ⟨34090, by norm_num⟩, p := 404959, hp := Block34048.hp404959, r := 168143, t := 14832, hrt := by decide, hc1 := Block34048.hc1404959, hpExp := Block34048.hpExp404959, ht := by decide },
  { original := ⟨34091, by norm_num⟩, p := 404959, hp := Block34048.hp404959, r := 204958, t := 65108, hrt := by decide, hc1 := Block34048.hc1404959, hpExp := Block34048.hpExp404959, ht := by decide },
  { original := ⟨34092, by norm_num⟩, p := 404959, hp := Block34048.hp404959, r := 301821, t := 325019, hrt := by decide, hc1 := Block34048.hc1404959, hpExp := Block34048.hpExp404959, ht := by decide },
  { original := ⟨34093, by norm_num⟩, p := 404977, hp := Block34048.hp404977, r := 364345, t := 344813, hrt := by decide, hc1 := Block34048.hc1404977, hpExp := Block34048.hpExp404977, ht := by decide },
  { original := ⟨34094, by norm_num⟩, p := 404981, hp := Block34048.hp404981, r := 155925, t := 315058, hrt := by decide, hc1 := Block34048.hc1404981, hpExp := Block34048.hpExp404981, ht := by decide },
  { original := ⟨34095, by norm_num⟩, p := 404981, hp := Block34048.hp404981, r := 295553, t := 321638, hrt := by decide, hc1 := Block34048.hc1404981, hpExp := Block34048.hpExp404981, ht := by decide },
  { original := ⟨34096, by norm_num⟩, p := 404981, hp := Block34048.hp404981, r := 295602, t := 173266, hrt := by decide, hc1 := Block34048.hc1404981, hpExp := Block34048.hpExp404981, ht := by decide },
  { original := ⟨34097, by norm_num⟩, p := 404983, hp := Block34048.hp404983, r := 97474, t := 375735, hrt := by decide, hc1 := Block34048.hc1404983, hpExp := Block34048.hpExp404983, ht := by decide },
  { original := ⟨34098, by norm_num⟩, p := 405011, hp := Block34048.hp405011, r := 61461, t := 279151, hrt := by decide, hc1 := Block34048.hc1405011, hpExp := Block34048.hpExp405011, ht := by decide },
  { original := ⟨34099, by norm_num⟩, p := 405047, hp := Block34048.hp405047, r := 148652, t := 401726, hrt := by decide, hc1 := Block34048.hc1405047, hpExp := Block34048.hpExp405047, ht := by decide },
  { original := ⟨34100, by norm_num⟩, p := 405049, hp := Block34048.hp405049, r := 103660, t := 245463, hrt := by decide, hc1 := Block34048.hc1405049, hpExp := Block34048.hpExp405049, ht := by decide },
  { original := ⟨34101, by norm_num⟩, p := 405071, hp := Block34048.hp405071, r := 59151, t := 113545, hrt := by decide, hc1 := Block34048.hc1405071, hpExp := Block34048.hpExp405071, ht := by decide },
  { original := ⟨34102, by norm_num⟩, p := 405073, hp := Block34048.hp405073, r := 41038, t := 335568, hrt := by decide, hc1 := Block34048.hc1405073, hpExp := Block34048.hpExp405073, ht := by decide },
  { original := ⟨34103, by norm_num⟩, p := 405073, hp := Block34048.hp405073, r := 129291, t := 322553, hrt := by decide, hc1 := Block34048.hc1405073, hpExp := Block34048.hpExp405073, ht := by decide },
  { original := ⟨34104, by norm_num⟩, p := 405073, hp := Block34048.hp405073, r := 344505, t := 152025, hrt := by decide, hc1 := Block34048.hc1405073, hpExp := Block34048.hpExp405073, ht := by decide },
  { original := ⟨34105, by norm_num⟩, p := 405091, hp := Block34048.hp405091, r := 61497, t := 353700, hrt := by decide, hc1 := Block34048.hc1405091, hpExp := Block34048.hpExp405091, ht := by decide },
  { original := ⟨34106, by norm_num⟩, p := 405157, hp := Block34048.hp405157, r := 126246, t := 171889, hrt := by decide, hc1 := Block34048.hc1405157, hpExp := Block34048.hpExp405157, ht := by decide },
  { original := ⟨34107, by norm_num⟩, p := 405179, hp := Block34048.hp405179, r := 312347, t := 368163, hrt := by decide, hc1 := Block34048.hc1405179, hpExp := Block34048.hpExp405179, ht := by decide },
  { original := ⟨34108, by norm_num⟩, p := 405199, hp := Block34048.hp405199, r := 58822, t := 361608, hrt := by decide, hc1 := Block34048.hc1405199, hpExp := Block34048.hpExp405199, ht := by decide },
  { original := ⟨34109, by norm_num⟩, p := 405211, hp := Block34048.hp405211, r := 30564, t := 85088, hrt := by decide, hc1 := Block34048.hc1405211, hpExp := Block34048.hpExp405211, ht := by decide },
  { original := ⟨34110, by norm_num⟩, p := 405211, hp := Block34048.hp405211, r := 174268, t := 235193, hrt := by decide, hc1 := Block34048.hc1405211, hpExp := Block34048.hpExp405211, ht := by decide },
  { original := ⟨34111, by norm_num⟩, p := 405211, hp := Block34048.hp405211, r := 260336, t := 84930, hrt := by decide, hc1 := Block34048.hc1405211, hpExp := Block34048.hpExp405211, ht := by decide },
  { original := ⟨34112, by norm_num⟩, p := 405221, hp := Block34048.hp405221, r := 84515, t := 247877, hrt := by decide, hc1 := Block34048.hc1405221, hpExp := Block34048.hpExp405221, ht := by decide },
  { original := ⟨34113, by norm_num⟩, p := 405227, hp := Block34048.hp405227, r := 309647, t := 383710, hrt := by decide, hc1 := Block34048.hc1405227, hpExp := Block34048.hpExp405227, ht := by decide },
  { original := ⟨34114, by norm_num⟩, p := 405239, hp := Block34048.hp405239, r := 327235, t := 195802, hrt := by decide, hc1 := Block34048.hc1405239, hpExp := Block34048.hpExp405239, ht := by decide },
  { original := ⟨34115, by norm_num⟩, p := 405241, hp := Block34048.hp405241, r := 356522, t := 397628, hrt := by decide, hc1 := Block34048.hc1405241, hpExp := Block34048.hpExp405241, ht := by decide },
  { original := ⟨34116, by norm_num⟩, p := 405253, hp := Block34048.hp405253, r := 324030, t := 252527, hrt := by decide, hc1 := Block34048.hc1405253, hpExp := Block34048.hpExp405253, ht := by decide },
  { original := ⟨34117, by norm_num⟩, p := 405287, hp := Block34048.hp405287, r := 273488, t := 22152, hrt := by decide, hc1 := Block34048.hc1405287, hpExp := Block34048.hpExp405287, ht := by decide },
  { original := ⟨34118, by norm_num⟩, p := 405323, hp := Block34048.hp405323, r := 195501, t := 350520, hrt := by decide, hc1 := Block34048.hc1405323, hpExp := Block34048.hpExp405323, ht := by decide },
  { original := ⟨34119, by norm_num⟩, p := 405341, hp := Block34048.hp405341, r := 84299, t := 218957, hrt := by decide, hc1 := Block34048.hc1405341, hpExp := Block34048.hpExp405341, ht := by decide },
  { original := ⟨34120, by norm_num⟩, p := 405373, hp := Block34048.hp405373, r := 41174, t := 203152, hrt := by decide, hc1 := Block34048.hc1405373, hpExp := Block34048.hpExp405373, ht := by decide },
  { original := ⟨34121, by norm_num⟩, p := 405401, hp := Block34048.hp405401, r := 362519, t := 49879, hrt := by decide, hc1 := Block34048.hc1405401, hpExp := Block34048.hpExp405401, ht := by decide },
  { original := ⟨34122, by norm_num⟩, p := 405407, hp := Block34048.hp405407, r := 86050, t := 37339, hrt := by decide, hc1 := Block34048.hc1405407, hpExp := Block34048.hpExp405407, ht := by decide },
  { original := ⟨34123, by norm_num⟩, p := 405413, hp := Block34048.hp405413, r := 82092, t := 366595, hrt := by decide, hc1 := Block34048.hc1405413, hpExp := Block34048.hpExp405413, ht := by decide },
  { original := ⟨34124, by norm_num⟩, p := 405473, hp := Block34048.hp405473, r := 384103, t := 240829, hrt := by decide, hc1 := Block34048.hc1405473, hpExp := Block34048.hpExp405473, ht := by decide },
  { original := ⟨34125, by norm_num⟩, p := 405487, hp := Block34048.hp405487, r := 165553, t := 304354, hrt := by decide, hc1 := Block34048.hc1405487, hpExp := Block34048.hpExp405487, ht := by decide },
  { original := ⟨34126, by norm_num⟩, p := 405487, hp := Block34048.hp405487, r := 172244, t := 326366, hrt := by decide, hc1 := Block34048.hc1405487, hpExp := Block34048.hpExp405487, ht := by decide },
  { original := ⟨34127, by norm_num⟩, p := 405487, hp := Block34048.hp405487, r := 328179, t := 180254, hrt := by decide, hc1 := Block34048.hc1405487, hpExp := Block34048.hpExp405487, ht := by decide },
  { original := ⟨34128, by norm_num⟩, p := 405499, hp := Block34048.hp405499, r := 136845, t := 163716, hrt := by decide, hc1 := Block34048.hc1405499, hpExp := Block34048.hpExp405499, ht := by decide },
  { original := ⟨34129, by norm_num⟩, p := 405521, hp := Block34048.hp405521, r := 175385, t := 300476, hrt := by decide, hc1 := Block34048.hc1405521, hpExp := Block34048.hpExp405521, ht := by decide },
  { original := ⟨34130, by norm_num⟩, p := 405527, hp := Block34048.hp405527, r := 80888, t := 65707, hrt := by decide, hc1 := Block34048.hc1405527, hpExp := Block34048.hpExp405527, ht := by decide },
  { original := ⟨34131, by norm_num⟩, p := 405541, hp := Block34048.hp405541, r := 200616, t := 278205, hrt := by decide, hc1 := Block34048.hc1405541, hpExp := Block34048.hpExp405541, ht := by decide },
  { original := ⟨34132, by norm_num⟩, p := 405599, hp := Block34048.hp405599, r := 12311, t := 151813, hrt := by decide, hc1 := Block34048.hc1405599, hpExp := Block34048.hpExp405599, ht := by decide },
  { original := ⟨34133, by norm_num⟩, p := 405599, hp := Block34048.hp405599, r := 20598, t := 331114, hrt := by decide, hc1 := Block34048.hc1405599, hpExp := Block34048.hpExp405599, ht := by decide },
  { original := ⟨34134, by norm_num⟩, p := 405599, hp := Block34048.hp405599, r := 92024, t := 328271, hrt := by decide, hc1 := Block34048.hc1405599, hpExp := Block34048.hpExp405599, ht := by decide },
  { original := ⟨34135, by norm_num⟩, p := 405611, hp := Block34048.hp405611, r := 224059, t := 108609, hrt := by decide, hc1 := Block34048.hc1405611, hpExp := Block34048.hpExp405611, ht := by decide },
  { original := ⟨34136, by norm_num⟩, p := 405611, hp := Block34048.hp405611, r := 224419, t := 194362, hrt := by decide, hc1 := Block34048.hc1405611, hpExp := Block34048.hpExp405611, ht := by decide },
  { original := ⟨34137, by norm_num⟩, p := 405611, hp := Block34048.hp405611, r := 360130, t := 102640, hrt := by decide, hc1 := Block34048.hc1405611, hpExp := Block34048.hpExp405611, ht := by decide },
  { original := ⟨34138, by norm_num⟩, p := 405641, hp := Block34048.hp405641, r := 53512, t := 290851, hrt := by decide, hc1 := Block34048.hc1405641, hpExp := Block34048.hpExp405641, ht := by decide },
  { original := ⟨34139, by norm_num⟩, p := 405659, hp := Block34048.hp405659, r := 54119, t := 103377, hrt := by decide, hc1 := Block34048.hc1405659, hpExp := Block34048.hpExp405659, ht := by decide },
  { original := ⟨34140, by norm_num⟩, p := 405667, hp := Block34048.hp405667, r := 312420, t := 294520, hrt := by decide, hc1 := Block34048.hc1405667, hpExp := Block34048.hpExp405667, ht := by decide },
  { original := ⟨34141, by norm_num⟩, p := 405677, hp := Block34048.hp405677, r := 34210, t := 7290, hrt := by decide, hc1 := Block34048.hc1405677, hpExp := Block34048.hpExp405677, ht := by decide },
  { original := ⟨34142, by norm_num⟩, p := 405677, hp := Block34048.hp405677, r := 229447, t := 398080, hrt := by decide, hc1 := Block34048.hc1405677, hpExp := Block34048.hpExp405677, ht := by decide },
  { original := ⟨34143, by norm_num⟩, p := 405677, hp := Block34048.hp405677, r := 370607, t := 307, hrt := by decide, hc1 := Block34048.hc1405677, hpExp := Block34048.hpExp405677, ht := by decide },
  { original := ⟨34144, by norm_num⟩, p := 405679, hp := Block34048.hp405679, r := 102055, t := 363403, hrt := by decide, hc1 := Block34048.hc1405679, hpExp := Block34048.hpExp405679, ht := by decide },
  { original := ⟨34145, by norm_num⟩, p := 405679, hp := Block34048.hp405679, r := 118912, t := 90649, hrt := by decide, hc1 := Block34048.hc1405679, hpExp := Block34048.hpExp405679, ht := by decide },
  { original := ⟨34146, by norm_num⟩, p := 405679, hp := Block34048.hp405679, r := 334453, t := 357306, hrt := by decide, hc1 := Block34048.hc1405679, hpExp := Block34048.hpExp405679, ht := by decide },
  { original := ⟨34147, by norm_num⟩, p := 405683, hp := Block34048.hp405683, r := 279111, t := 159152, hrt := by decide, hc1 := Block34048.hc1405683, hpExp := Block34048.hpExp405683, ht := by decide },
  { original := ⟨34148, by norm_num⟩, p := 405689, hp := Block34048.hp405689, r := 229836, t := 88288, hrt := by decide, hc1 := Block34048.hc1405689, hpExp := Block34048.hpExp405689, ht := by decide },
  { original := ⟨34149, by norm_num⟩, p := 405701, hp := Block34048.hp405701, r := 33378, t := 156186, hrt := by decide, hc1 := Block34048.hc1405701, hpExp := Block34048.hpExp405701, ht := by decide },
  { original := ⟨34150, by norm_num⟩, p := 405701, hp := Block34048.hp405701, r := 38126, t := 128222, hrt := by decide, hc1 := Block34048.hc1405701, hpExp := Block34048.hpExp405701, ht := by decide },
  { original := ⟨34151, by norm_num⟩, p := 405701, hp := Block34048.hp405701, r := 203997, t := 121293, hrt := by decide, hc1 := Block34048.hc1405701, hpExp := Block34048.hpExp405701, ht := by decide },
  { original := ⟨34152, by norm_num⟩, p := 405703, hp := Block34048.hp405703, r := 112264, t := 47768, hrt := by decide, hc1 := Block34048.hc1405703, hpExp := Block34048.hpExp405703, ht := by decide },
  { original := ⟨34153, by norm_num⟩, p := 405703, hp := Block34048.hp405703, r := 386426, t := 379251, hrt := by decide, hc1 := Block34048.hc1405703, hpExp := Block34048.hpExp405703, ht := by decide },
  { original := ⟨34154, by norm_num⟩, p := 405703, hp := Block34048.hp405703, r := 395463, t := 384387, hrt := by decide, hc1 := Block34048.hc1405703, hpExp := Block34048.hpExp405703, ht := by decide },
  { original := ⟨34155, by norm_num⟩, p := 405709, hp := Block34048.hp405709, r := 57638, t := 192011, hrt := by decide, hc1 := Block34048.hc1405709, hpExp := Block34048.hpExp405709, ht := by decide },
  { original := ⟨34156, by norm_num⟩, p := 405709, hp := Block34048.hp405709, r := 89729, t := 183725, hrt := by decide, hc1 := Block34048.hc1405709, hpExp := Block34048.hpExp405709, ht := by decide },
  { original := ⟨34157, by norm_num⟩, p := 405709, hp := Block34048.hp405709, r := 202225, t := 29973, hrt := by decide, hc1 := Block34048.hc1405709, hpExp := Block34048.hpExp405709, ht := by decide },
  { original := ⟨34158, by norm_num⟩, p := 405731, hp := Block34048.hp405731, r := 374301, t := 397089, hrt := by decide, hc1 := Block34048.hc1405731, hpExp := Block34048.hpExp405731, ht := by decide },
  { original := ⟨34159, by norm_num⟩, p := 405767, hp := Block34048.hp405767, r := 85857, t := 84275, hrt := by decide, hc1 := Block34048.hc1405767, hpExp := Block34048.hpExp405767, ht := by decide },
  { original := ⟨34160, by norm_num⟩, p := 405799, hp := Block34048.hp405799, r := 120723, t := 37796, hrt := by decide, hc1 := Block34048.hc1405799, hpExp := Block34048.hpExp405799, ht := by decide },
  { original := ⟨34161, by norm_num⟩, p := 405799, hp := Block34048.hp405799, r := 233573, t := 12596, hrt := by decide, hc1 := Block34048.hc1405799, hpExp := Block34048.hpExp405799, ht := by decide },
  { original := ⟨34162, by norm_num⟩, p := 405799, hp := Block34048.hp405799, r := 293421, t := 355407, hrt := by decide, hc1 := Block34048.hc1405799, hpExp := Block34048.hpExp405799, ht := by decide },
  { original := ⟨34163, by norm_num⟩, p := 405829, hp := Block34048.hp405829, r := 148531, t := 177042, hrt := by decide, hc1 := Block34048.hc1405829, hpExp := Block34048.hpExp405829, ht := by decide },
  { original := ⟨34164, by norm_num⟩, p := 405871, hp := Block34048.hp405871, r := 49674, t := 192331, hrt := by decide, hc1 := Block34048.hc1405871, hpExp := Block34048.hpExp405871, ht := by decide },
  { original := ⟨34165, by norm_num⟩, p := 405871, hp := Block34048.hp405871, r := 105875, t := 218509, hrt := by decide, hc1 := Block34048.hc1405871, hpExp := Block34048.hpExp405871, ht := by decide },
  { original := ⟨34166, by norm_num⟩, p := 405871, hp := Block34048.hp405871, r := 326361, t := 400902, hrt := by decide, hc1 := Block34048.hc1405871, hpExp := Block34048.hpExp405871, ht := by decide },
  { original := ⟨34167, by norm_num⟩, p := 405893, hp := Block34048.hp405893, r := 309978, t := 282364, hrt := by decide, hc1 := Block34048.hc1405893, hpExp := Block34048.hpExp405893, ht := by decide },
  { original := ⟨34168, by norm_num⟩, p := 405901, hp := Block34048.hp405901, r := 103029, t := 65653, hrt := by decide, hc1 := Block34048.hc1405901, hpExp := Block34048.hpExp405901, ht := by decide },
  { original := ⟨34169, by norm_num⟩, p := 405901, hp := Block34048.hp405901, r := 116543, t := 5603, hrt := by decide, hc1 := Block34048.hc1405901, hpExp := Block34048.hpExp405901, ht := by decide },
  { original := ⟨34170, by norm_num⟩, p := 405901, hp := Block34048.hp405901, r := 309746, t := 334645, hrt := by decide, hc1 := Block34048.hc1405901, hpExp := Block34048.hpExp405901, ht := by decide },
  { original := ⟨34171, by norm_num⟩, p := 405959, hp := Block34048.hp405959, r := 319016, t := 35415, hrt := by decide, hc1 := Block34048.hc1405959, hpExp := Block34048.hpExp405959, ht := by decide },
  { original := ⟨34172, by norm_num⟩, p := 405967, hp := Block34048.hp405967, r := 367191, t := 405773, hrt := by decide, hc1 := Block34048.hc1405967, hpExp := Block34048.hpExp405967, ht := by decide },
  { original := ⟨34173, by norm_num⟩, p := 405989, hp := Block34048.hp405989, r := 217709, t := 170297, hrt := by decide, hc1 := Block34048.hc1405989, hpExp := Block34048.hpExp405989, ht := by decide },
  { original := ⟨34174, by norm_num⟩, p := 405991, hp := Block34048.hp405991, r := 55547, t := 11644, hrt := by decide, hc1 := Block34048.hc1405991, hpExp := Block34048.hpExp405991, ht := by decide },
  { original := ⟨34175, by norm_num⟩, p := 405997, hp := Block34048.hp405997, r := 281154, t := 154783, hrt := by decide, hc1 := Block34048.hc1405997, hpExp := Block34048.hpExp405997, ht := by decide },
  { original := ⟨34176, by norm_num⟩, p := 406013, hp := Block34048.hp406013, r := 202859, t := 384205, hrt := by decide, hc1 := Block34048.hc1406013, hpExp := Block34048.hpExp406013, ht := by decide },
  { original := ⟨34177, by norm_num⟩, p := 406013, hp := Block34048.hp406013, r := 320539, t := 32716, hrt := by decide, hc1 := Block34048.hc1406013, hpExp := Block34048.hpExp406013, ht := by decide },
  { original := ⟨34178, by norm_num⟩, p := 406013, hp := Block34048.hp406013, r := 344784, t := 395105, hrt := by decide, hc1 := Block34048.hc1406013, hpExp := Block34048.hpExp406013, ht := by decide },
  { original := ⟨34179, by norm_num⟩, p := 406037, hp := Block34048.hp406037, r := 245417, t := 95816, hrt := by decide, hc1 := Block34048.hc1406037, hpExp := Block34048.hpExp406037, ht := by decide },
  { original := ⟨34180, by norm_num⟩, p := 406067, hp := Block34048.hp406067, r := 23763, t := 108217, hrt := by decide, hc1 := Block34048.hc1406067, hpExp := Block34048.hpExp406067, ht := by decide },
  { original := ⟨34181, by norm_num⟩, p := 406073, hp := Block34048.hp406073, r := 41796, t := 119714, hrt := by decide, hc1 := Block34048.hc1406073, hpExp := Block34048.hpExp406073, ht := by decide },
  { original := ⟨34182, by norm_num⟩, p := 406073, hp := Block34048.hp406073, r := 325886, t := 161450, hrt := by decide, hc1 := Block34048.hc1406073, hpExp := Block34048.hpExp406073, ht := by decide },
  { original := ⟨34183, by norm_num⟩, p := 406073, hp := Block34048.hp406073, r := 389924, t := 124909, hrt := by decide, hc1 := Block34048.hc1406073, hpExp := Block34048.hpExp406073, ht := by decide },
  { original := ⟨34184, by norm_num⟩, p := 406093, hp := Block34048.hp406093, r := 200385, t := 27498, hrt := by decide, hc1 := Block34048.hc1406093, hpExp := Block34048.hpExp406093, ht := by decide },
  { original := ⟨34185, by norm_num⟩, p := 406117, hp := Block34048.hp406117, r := 57742, t := 257930, hrt := by decide, hc1 := Block34048.hc1406117, hpExp := Block34048.hpExp406117, ht := by decide },
  { original := ⟨34186, by norm_num⟩, p := 406123, hp := Block34048.hp406123, r := 9155, t := 171649, hrt := by decide, hc1 := Block34048.hc1406123, hpExp := Block34048.hpExp406123, ht := by decide },
  { original := ⟨34187, by norm_num⟩, p := 406169, hp := Block34048.hp406169, r := 154400, t := 368237, hrt := by decide, hc1 := Block34048.hc1406169, hpExp := Block34048.hpExp406169, ht := by decide },
  { original := ⟨34188, by norm_num⟩, p := 406171, hp := Block34048.hp406171, r := 172345, t := 199501, hrt := by decide, hc1 := Block34048.hc1406171, hpExp := Block34048.hpExp406171, ht := by decide },
  { original := ⟨34189, by norm_num⟩, p := 406171, hp := Block34048.hp406171, r := 252326, t := 288313, hrt := by decide, hc1 := Block34048.hc1406171, hpExp := Block34048.hpExp406171, ht := by decide },
  { original := ⟨34190, by norm_num⟩, p := 406171, hp := Block34048.hp406171, r := 262910, t := 324528, hrt := by decide, hc1 := Block34048.hc1406171, hpExp := Block34048.hpExp406171, ht := by decide },
  { original := ⟨34191, by norm_num⟩, p := 406183, hp := Block34048.hp406183, r := 233806, t := 259912, hrt := by decide, hc1 := Block34048.hc1406183, hpExp := Block34048.hpExp406183, ht := by decide },
  { original := ⟨34192, by norm_num⟩, p := 406183, hp := Block34048.hp406183, r := 272816, t := 191868, hrt := by decide, hc1 := Block34048.hc1406183, hpExp := Block34048.hpExp406183, ht := by decide },
  { original := ⟨34193, by norm_num⟩, p := 406183, hp := Block34048.hp406183, r := 309995, t := 360586, hrt := by decide, hc1 := Block34048.hc1406183, hpExp := Block34048.hpExp406183, ht := by decide },
  { original := ⟨34194, by norm_num⟩, p := 406207, hp := Block34048.hp406207, r := 347261, t := 275963, hrt := by decide, hc1 := Block34048.hc1406207, hpExp := Block34048.hpExp406207, ht := by decide },
  { original := ⟨34195, by norm_num⟩, p := 406247, hp := Block34048.hp406247, r := 35435, t := 277979, hrt := by decide, hc1 := Block34048.hc1406247, hpExp := Block34048.hpExp406247, ht := by decide },
  { original := ⟨34196, by norm_num⟩, p := 406247, hp := Block34048.hp406247, r := 115147, t := 217598, hrt := by decide, hc1 := Block34048.hc1406247, hpExp := Block34048.hpExp406247, ht := by decide },
  { original := ⟨34197, by norm_num⟩, p := 406247, hp := Block34048.hp406247, r := 232727, t := 316917, hrt := by decide, hc1 := Block34048.hc1406247, hpExp := Block34048.hpExp406247, ht := by decide },
  { original := ⟨34198, by norm_num⟩, p := 406253, hp := Block34048.hp406253, r := 216557, t := 130864, hrt := by decide, hc1 := Block34048.hc1406253, hpExp := Block34048.hpExp406253, ht := by decide },
  { original := ⟨34199, by norm_num⟩, p := 406253, hp := Block34048.hp406253, r := 269605, t := 129185, hrt := by decide, hc1 := Block34048.hc1406253, hpExp := Block34048.hpExp406253, ht := by decide },
  { original := ⟨34200, by norm_num⟩, p := 406253, hp := Block34048.hp406253, r := 374055, t := 146204, hrt := by decide, hc1 := Block34048.hc1406253, hpExp := Block34048.hpExp406253, ht := by decide },
  { original := ⟨34201, by norm_num⟩, p := 406271, hp := Block34048.hp406271, r := 5307, t := 46962, hrt := by decide, hc1 := Block34048.hc1406271, hpExp := Block34048.hpExp406271, ht := by decide },
  { original := ⟨34202, by norm_num⟩, p := 406271, hp := Block34048.hp406271, r := 287095, t := 150818, hrt := by decide, hc1 := Block34048.hc1406271, hpExp := Block34048.hpExp406271, ht := by decide },
  { original := ⟨34203, by norm_num⟩, p := 406271, hp := Block34048.hp406271, r := 309869, t := 208491, hrt := by decide, hc1 := Block34048.hc1406271, hpExp := Block34048.hpExp406271, ht := by decide },
  { original := ⟨34204, by norm_num⟩, p := 406309, hp := Block34048.hp406309, r := 58263, t := 314475, hrt := by decide, hc1 := Block34048.hc1406309, hpExp := Block34048.hpExp406309, ht := by decide },
  { original := ⟨34205, by norm_num⟩, p := 406313, hp := Block34048.hp406313, r := 118515, t := 297951, hrt := by decide, hc1 := Block34048.hc1406313, hpExp := Block34048.hpExp406313, ht := by decide },
  { original := ⟨34206, by norm_num⟩, p := 406327, hp := Block34048.hp406327, r := 335225, t := 316403, hrt := by decide, hc1 := Block34048.hc1406327, hpExp := Block34048.hpExp406327, ht := by decide },
  { original := ⟨34207, by norm_num⟩, p := 406339, hp := Block34048.hp406339, r := 100724, t := 269078, hrt := by decide, hc1 := Block34048.hc1406339, hpExp := Block34048.hpExp406339, ht := by decide },
  { original := ⟨34208, by norm_num⟩, p := 406361, hp := Block34048.hp406361, r := 307289, t := 159910, hrt := by decide, hc1 := Block34048.hc1406361, hpExp := Block34048.hpExp406361, ht := by decide },
  { original := ⟨34209, by norm_num⟩, p := 406381, hp := Block34048.hp406381, r := 186734, t := 262405, hrt := by decide, hc1 := Block34048.hc1406381, hpExp := Block34048.hpExp406381, ht := by decide },
  { original := ⟨34210, by norm_num⟩, p := 406403, hp := Block34048.hp406403, r := 232683, t := 388521, hrt := by decide, hc1 := Block34048.hc1406403, hpExp := Block34048.hpExp406403, ht := by decide },
  { original := ⟨34211, by norm_num⟩, p := 406403, hp := Block34048.hp406403, r := 241913, t := 165845, hrt := by decide, hc1 := Block34048.hc1406403, hpExp := Block34048.hpExp406403, ht := by decide },
  { original := ⟨34212, by norm_num⟩, p := 406403, hp := Block34048.hp406403, r := 291685, t := 258440, hrt := by decide, hc1 := Block34048.hc1406403, hpExp := Block34048.hpExp406403, ht := by decide },
  { original := ⟨34213, by norm_num⟩, p := 406447, hp := Block34048.hp406447, r := 386678, t := 369433, hrt := by decide, hc1 := Block34048.hc1406447, hpExp := Block34048.hpExp406447, ht := by decide },
  { original := ⟨34214, by norm_num⟩, p := 406481, hp := Block34048.hp406481, r := 281903, t := 324259, hrt := by decide, hc1 := Block34048.hc1406481, hpExp := Block34048.hpExp406481, ht := by decide },
  { original := ⟨34215, by norm_num⟩, p := 406501, hp := Block34048.hp406501, r := 160925, t := 71176, hrt := by decide, hc1 := Block34048.hc1406501, hpExp := Block34048.hpExp406501, ht := by decide },
  { original := ⟨34216, by norm_num⟩, p := 406507, hp := Block34048.hp406507, r := 40985, t := 51906, hrt := by decide, hc1 := Block34048.hc1406507, hpExp := Block34048.hpExp406507, ht := by decide },
  { original := ⟨34217, by norm_num⟩, p := 406513, hp := Block34048.hp406513, r := 133225, t := 191520, hrt := by decide, hc1 := Block34048.hc1406513, hpExp := Block34048.hpExp406513, ht := by decide },
  { original := ⟨34218, by norm_num⟩, p := 406517, hp := Block34048.hp406517, r := 102037, t := 363730, hrt := by decide, hc1 := Block34048.hc1406517, hpExp := Block34048.hpExp406517, ht := by decide },
  { original := ⟨34219, by norm_num⟩, p := 406547, hp := Block34048.hp406547, r := 2635, t := 64291, hrt := by decide, hc1 := Block34048.hc1406547, hpExp := Block34048.hpExp406547, ht := by decide },
  { original := ⟨34220, by norm_num⟩, p := 406559, hp := Block34048.hp406559, r := 347426, t := 214295, hrt := by decide, hc1 := Block34048.hc1406559, hpExp := Block34048.hpExp406559, ht := by decide },
  { original := ⟨34221, by norm_num⟩, p := 406561, hp := Block34048.hp406561, r := 358779, t := 57066, hrt := by decide, hc1 := Block34048.hc1406561, hpExp := Block34048.hpExp406561, ht := by decide },
  { original := ⟨34222, by norm_num⟩, p := 406577, hp := Block34048.hp406577, r := 12946, t := 2834, hrt := by decide, hc1 := Block34048.hc1406577, hpExp := Block34048.hpExp406577, ht := by decide },
  { original := ⟨34223, by norm_num⟩, p := 406579, hp := Block34048.hp406579, r := 221386, t := 270699, hrt := by decide, hc1 := Block34048.hc1406579, hpExp := Block34048.hpExp406579, ht := by decide },
  { original := ⟨34224, by norm_num⟩, p := 406579, hp := Block34048.hp406579, r := 265409, t := 229331, hrt := by decide, hc1 := Block34048.hc1406579, hpExp := Block34048.hpExp406579, ht := by decide },
  { original := ⟨34225, by norm_num⟩, p := 406579, hp := Block34048.hp406579, r := 293948, t := 313128, hrt := by decide, hc1 := Block34048.hc1406579, hpExp := Block34048.hpExp406579, ht := by decide },
  { original := ⟨34226, by norm_num⟩, p := 406591, hp := Block34048.hp406591, r := 369108, t := 295961, hrt := by decide, hc1 := Block34048.hc1406591, hpExp := Block34048.hpExp406591, ht := by decide },
  { original := ⟨34227, by norm_num⟩, p := 406631, hp := Block34048.hp406631, r := 68170, t := 108909, hrt := by decide, hc1 := Block34048.hc1406631, hpExp := Block34048.hpExp406631, ht := by decide },
  { original := ⟨34228, by norm_num⟩, p := 406649, hp := Block34048.hp406649, r := 229259, t := 120358, hrt := by decide, hc1 := Block34048.hc1406649, hpExp := Block34048.hpExp406649, ht := by decide },
  { original := ⟨34229, by norm_num⟩, p := 406649, hp := Block34048.hp406649, r := 260083, t := 201017, hrt := by decide, hc1 := Block34048.hc1406649, hpExp := Block34048.hpExp406649, ht := by decide },
  { original := ⟨34230, by norm_num⟩, p := 406649, hp := Block34048.hp406649, r := 275433, t := 85274, hrt := by decide, hc1 := Block34048.hc1406649, hpExp := Block34048.hpExp406649, ht := by decide },
  { original := ⟨34231, by norm_num⟩, p := 406661, hp := Block34048.hp406661, r := 385539, t := 287668, hrt := by decide, hc1 := Block34048.hc1406661, hpExp := Block34048.hpExp406661, ht := by decide },
  { original := ⟨34232, by norm_num⟩, p := 406699, hp := Block34048.hp406699, r := 172936, t := 298886, hrt := by decide, hc1 := Block34048.hc1406699, hpExp := Block34048.hpExp406699, ht := by decide },
  { original := ⟨34233, by norm_num⟩, p := 406699, hp := Block34048.hp406699, r := 248172, t := 241057, hrt := by decide, hc1 := Block34048.hc1406699, hpExp := Block34048.hpExp406699, ht := by decide },
  { original := ⟨34234, by norm_num⟩, p := 406699, hp := Block34048.hp406699, r := 251939, t := 273455, hrt := by decide, hc1 := Block34048.hc1406699, hpExp := Block34048.hpExp406699, ht := by decide },
  { original := ⟨34235, by norm_num⟩, p := 406717, hp := Block34048.hp406717, r := 63607, t := 57263, hrt := by decide, hc1 := Block34048.hc1406717, hpExp := Block34048.hpExp406717, ht := by decide },
  { original := ⟨34236, by norm_num⟩, p := 406729, hp := Block34048.hp406729, r := 8826, t := 324562, hrt := by decide, hc1 := Block34048.hc1406729, hpExp := Block34048.hpExp406729, ht := by decide },
  { original := ⟨34237, by norm_num⟩, p := 406729, hp := Block34048.hp406729, r := 126229, t := 213128, hrt := by decide, hc1 := Block34048.hc1406729, hpExp := Block34048.hpExp406729, ht := by decide },
  { original := ⟨34238, by norm_num⟩, p := 406729, hp := Block34048.hp406729, r := 217116, t := 275768, hrt := by decide, hc1 := Block34048.hc1406729, hpExp := Block34048.hpExp406729, ht := by decide },
  { original := ⟨34239, by norm_num⟩, p := 406739, hp := Block34048.hp406739, r := 243159, t := 154934, hrt := by decide, hc1 := Block34048.hc1406739, hpExp := Block34048.hpExp406739, ht := by decide },
  { original := ⟨34240, by norm_num⟩, p := 406811, hp := Block34048.hp406811, r := 269326, t := 277256, hrt := by decide, hc1 := Block34048.hc1406811, hpExp := Block34048.hpExp406811, ht := by decide },
  { original := ⟨34241, by norm_num⟩, p := 406811, hp := Block34048.hp406811, r := 282013, t := 50791, hrt := by decide, hc1 := Block34048.hc1406811, hpExp := Block34048.hpExp406811, ht := by decide },
  { original := ⟨34242, by norm_num⟩, p := 406811, hp := Block34048.hp406811, r := 394067, t := 78764, hrt := by decide, hc1 := Block34048.hc1406811, hpExp := Block34048.hpExp406811, ht := by decide },
  { original := ⟨34243, by norm_num⟩, p := 406817, hp := Block34048.hp406817, r := 56147, t := 50957, hrt := by decide, hc1 := Block34048.hc1406817, hpExp := Block34048.hpExp406817, ht := by decide },
  { original := ⟨34244, by norm_num⟩, p := 406837, hp := Block34048.hp406837, r := 346084, t := 319138, hrt := by decide, hc1 := Block34048.hc1406837, hpExp := Block34048.hpExp406837, ht := by decide },
  { original := ⟨34245, by norm_num⟩, p := 406873, hp := Block34048.hp406873, r := 116524, t := 177571, hrt := by decide, hc1 := Block34048.hc1406873, hpExp := Block34048.hpExp406873, ht := by decide },
  { original := ⟨34246, by norm_num⟩, p := 406883, hp := Block34048.hp406883, r := 311236, t := 205527, hrt := by decide, hc1 := Block34048.hc1406883, hpExp := Block34048.hpExp406883, ht := by decide },
  { original := ⟨34247, by norm_num⟩, p := 406907, hp := Block34048.hp406907, r := 6303, t := 312245, hrt := by decide, hc1 := Block34048.hc1406907, hpExp := Block34048.hpExp406907, ht := by decide },
  { original := ⟨34248, by norm_num⟩, p := 406907, hp := Block34048.hp406907, r := 185931, t := 133975, hrt := by decide, hc1 := Block34048.hc1406907, hpExp := Block34048.hpExp406907, ht := by decide },
  { original := ⟨34249, by norm_num⟩, p := 406907, hp := Block34048.hp406907, r := 310159, t := 367594, hrt := by decide, hc1 := Block34048.hc1406907, hpExp := Block34048.hpExp406907, ht := by decide },
  { original := ⟨34250, by norm_num⟩, p := 406951, hp := Block34048.hp406951, r := 75693, t := 169675, hrt := by decide, hc1 := Block34048.hc1406951, hpExp := Block34048.hpExp406951, ht := by decide },
  { original := ⟨34251, by norm_num⟩, p := 406993, hp := Block34048.hp406993, r := 248848, t := 128491, hrt := by decide, hc1 := Block34048.hc1406993, hpExp := Block34048.hpExp406993, ht := by decide },
  { original := ⟨34252, by norm_num⟩, p := 407023, hp := Block34048.hp407023, r := 351550, t := 100428, hrt := by decide, hc1 := Block34048.hc1407023, hpExp := Block34048.hpExp407023, ht := by decide },
  { original := ⟨34253, by norm_num⟩, p := 407047, hp := Block34048.hp407047, r := 10843, t := 119401, hrt := by decide, hc1 := Block34048.hc1407047, hpExp := Block34048.hpExp407047, ht := by decide },
  { original := ⟨34254, by norm_num⟩, p := 407047, hp := Block34048.hp407047, r := 130247, t := 216123, hrt := by decide, hc1 := Block34048.hc1407047, hpExp := Block34048.hpExp407047, ht := by decide },
  { original := ⟨34255, by norm_num⟩, p := 407047, hp := Block34048.hp407047, r := 195952, t := 71523, hrt := by decide, hc1 := Block34048.hc1407047, hpExp := Block34048.hpExp407047, ht := by decide },
  { original := ⟨34256, by norm_num⟩, p := 407059, hp := Block34048.hp407059, r := 127447, t := 144883, hrt := by decide, hc1 := Block34048.hc1407059, hpExp := Block34048.hpExp407059, ht := by decide },
  { original := ⟨34257, by norm_num⟩, p := 407083, hp := Block34048.hp407083, r := 390718, t := 156522, hrt := by decide, hc1 := Block34048.hc1407083, hpExp := Block34048.hpExp407083, ht := by decide },
  { original := ⟨34258, by norm_num⟩, p := 407119, hp := Block34048.hp407119, r := 8643, t := 343698, hrt := by decide, hc1 := Block34048.hc1407119, hpExp := Block34048.hpExp407119, ht := by decide },
  { original := ⟨34259, by norm_num⟩, p := 407149, hp := Block34048.hp407149, r := 253528, t := 255180, hrt := by decide, hc1 := Block34048.hc1407149, hpExp := Block34048.hpExp407149, ht := by decide },
  { original := ⟨34260, by norm_num⟩, p := 407153, hp := Block34048.hp407153, r := 93426, t := 262760, hrt := by decide, hc1 := Block34048.hc1407153, hpExp := Block34048.hpExp407153, ht := by decide },
  { original := ⟨34261, by norm_num⟩, p := 407153, hp := Block34048.hp407153, r := 142390, t := 399991, hrt := by decide, hc1 := Block34048.hc1407153, hpExp := Block34048.hpExp407153, ht := by decide },
  { original := ⟨34262, by norm_num⟩, p := 407153, hp := Block34048.hp407153, r := 154377, t := 151555, hrt := by decide, hc1 := Block34048.hc1407153, hpExp := Block34048.hpExp407153, ht := by decide },
  { original := ⟨34263, by norm_num⟩, p := 407177, hp := Block34048.hp407177, r := 190135, t := 215451, hrt := by decide, hc1 := Block34048.hc1407177, hpExp := Block34048.hpExp407177, ht := by decide },
  { original := ⟨34264, by norm_num⟩, p := 407179, hp := Block34048.hp407179, r := 81787, t := 213416, hrt := by decide, hc1 := Block34048.hc1407179, hpExp := Block34048.hpExp407179, ht := by decide },
  { original := ⟨34265, by norm_num⟩, p := 407191, hp := Block34048.hp407191, r := 113496, t := 356102, hrt := by decide, hc1 := Block34048.hc1407191, hpExp := Block34048.hpExp407191, ht := by decide },
  { original := ⟨34266, by norm_num⟩, p := 407203, hp := Block34048.hp407203, r := 35939, t := 241436, hrt := by decide, hc1 := Block34048.hc1407203, hpExp := Block34048.hpExp407203, ht := by decide },
  { original := ⟨34267, by norm_num⟩, p := 407207, hp := Block34048.hp407207, r := 66641, t := 254674, hrt := by decide, hc1 := Block34048.hc1407207, hpExp := Block34048.hpExp407207, ht := by decide },
  { original := ⟨34268, by norm_num⟩, p := 407207, hp := Block34048.hp407207, r := 147696, t := 302882, hrt := by decide, hc1 := Block34048.hc1407207, hpExp := Block34048.hpExp407207, ht := by decide },
  { original := ⟨34269, by norm_num⟩, p := 407207, hp := Block34048.hp407207, r := 354466, t := 256858, hrt := by decide, hc1 := Block34048.hc1407207, hpExp := Block34048.hpExp407207, ht := by decide },
  { original := ⟨34270, by norm_num⟩, p := 407219, hp := Block34048.hp407219, r := 307725, t := 357203, hrt := by decide, hc1 := Block34048.hc1407219, hpExp := Block34048.hpExp407219, ht := by decide },
  { original := ⟨34271, by norm_num⟩, p := 407221, hp := Block34048.hp407221, r := 107669, t := 294251, hrt := by decide, hc1 := Block34048.hc1407221, hpExp := Block34048.hpExp407221, ht := by decide },
  { original := ⟨34272, by norm_num⟩, p := 407233, hp := Block34048.hp407233, r := 181008, t := 365181, hrt := by decide, hc1 := Block34048.hc1407233, hpExp := Block34048.hpExp407233, ht := by decide },
  { original := ⟨34273, by norm_num⟩, p := 407249, hp := Block34048.hp407249, r := 383776, t := 322979, hrt := by decide, hc1 := Block34048.hc1407249, hpExp := Block34048.hpExp407249, ht := by decide },
  { original := ⟨34274, by norm_num⟩, p := 407257, hp := Block34048.hp407257, r := 19032, t := 200886, hrt := by decide, hc1 := Block34048.hc1407257, hpExp := Block34048.hpExp407257, ht := by decide },
  { original := ⟨34275, by norm_num⟩, p := 407263, hp := Block34048.hp407263, r := 109797, t := 190608, hrt := by decide, hc1 := Block34048.hc1407263, hpExp := Block34048.hpExp407263, ht := by decide },
  { original := ⟨34276, by norm_num⟩, p := 407273, hp := Block34048.hp407273, r := 175587, t := 372533, hrt := by decide, hc1 := Block34048.hc1407273, hpExp := Block34048.hpExp407273, ht := by decide },
  { original := ⟨34277, by norm_num⟩, p := 407273, hp := Block34048.hp407273, r := 274901, t := 288888, hrt := by decide, hc1 := Block34048.hc1407273, hpExp := Block34048.hpExp407273, ht := by decide },
  { original := ⟨34278, by norm_num⟩, p := 407273, hp := Block34048.hp407273, r := 333948, t := 153125, hrt := by decide, hc1 := Block34048.hc1407273, hpExp := Block34048.hpExp407273, ht := by decide },
  { original := ⟨34279, by norm_num⟩, p := 407287, hp := Block34048.hp407287, r := 60058, t := 5821, hrt := by decide, hc1 := Block34048.hc1407287, hpExp := Block34048.hpExp407287, ht := by decide },
  { original := ⟨34280, by norm_num⟩, p := 407287, hp := Block34048.hp407287, r := 160798, t := 359533, hrt := by decide, hc1 := Block34048.hc1407287, hpExp := Block34048.hpExp407287, ht := by decide },
  { original := ⟨34281, by norm_num⟩, p := 407287, hp := Block34048.hp407287, r := 289324, t := 41933, hrt := by decide, hc1 := Block34048.hc1407287, hpExp := Block34048.hpExp407287, ht := by decide },
  { original := ⟨34282, by norm_num⟩, p := 407291, hp := Block34048.hp407291, r := 52253, t := 218974, hrt := by decide, hc1 := Block34048.hc1407291, hpExp := Block34048.hpExp407291, ht := by decide },
  { original := ⟨34283, by norm_num⟩, p := 407291, hp := Block34048.hp407291, r := 223770, t := 281468, hrt := by decide, hc1 := Block34048.hc1407291, hpExp := Block34048.hpExp407291, ht := by decide },
  { original := ⟨34284, by norm_num⟩, p := 407291, hp := Block34048.hp407291, r := 232938, t := 314140, hrt := by decide, hc1 := Block34048.hc1407291, hpExp := Block34048.hpExp407291, ht := by decide },
  { original := ⟨34285, by norm_num⟩, p := 407299, hp := Block34048.hp407299, r := 263962, t := 403033, hrt := by decide, hc1 := Block34048.hc1407299, hpExp := Block34048.hpExp407299, ht := by decide },
  { original := ⟨34286, by norm_num⟩, p := 407317, hp := Block34048.hp407317, r := 263020, t := 204129, hrt := by decide, hc1 := Block34048.hc1407317, hpExp := Block34048.hpExp407317, ht := by decide },
  { original := ⟨34287, by norm_num⟩, p := 407347, hp := Block34048.hp407347, r := 127032, t := 240943, hrt := by decide, hc1 := Block34048.hc1407347, hpExp := Block34048.hpExp407347, ht := by decide },
  { original := ⟨34288, by norm_num⟩, p := 407359, hp := Block34048.hp407359, r := 240053, t := 71289, hrt := by decide, hc1 := Block34048.hc1407359, hpExp := Block34048.hpExp407359, ht := by decide },
  { original := ⟨34289, by norm_num⟩, p := 407359, hp := Block34048.hp407359, r := 272369, t := 28660, hrt := by decide, hc1 := Block34048.hc1407359, hpExp := Block34048.hpExp407359, ht := by decide },
  { original := ⟨34290, by norm_num⟩, p := 407359, hp := Block34048.hp407359, r := 334259, t := 307410, hrt := by decide, hc1 := Block34048.hc1407359, hpExp := Block34048.hpExp407359, ht := by decide },
  { original := ⟨34291, by norm_num⟩, p := 407369, hp := Block34048.hp407369, r := 185770, t := 283161, hrt := by decide, hc1 := Block34048.hc1407369, hpExp := Block34048.hpExp407369, ht := by decide },
  { original := ⟨34292, by norm_num⟩, p := 407377, hp := Block34048.hp407377, r := 76423, t := 177816, hrt := by decide, hc1 := Block34048.hc1407377, hpExp := Block34048.hpExp407377, ht := by decide },
  { original := ⟨34293, by norm_num⟩, p := 407377, hp := Block34048.hp407377, r := 238928, t := 54823, hrt := by decide, hc1 := Block34048.hc1407377, hpExp := Block34048.hpExp407377, ht := by decide },
  { original := ⟨34294, by norm_num⟩, p := 407377, hp := Block34048.hp407377, r := 315308, t := 174738, hrt := by decide, hc1 := Block34048.hc1407377, hpExp := Block34048.hpExp407377, ht := by decide },
  { original := ⟨34295, by norm_num⟩, p := 407383, hp := Block34048.hp407383, r := 86073, t := 256998, hrt := by decide, hc1 := Block34048.hc1407383, hpExp := Block34048.hpExp407383, ht := by decide },
  { original := ⟨34296, by norm_num⟩, p := 407383, hp := Block34048.hp407383, r := 138735, t := 17886, hrt := by decide, hc1 := Block34048.hc1407383, hpExp := Block34048.hpExp407383, ht := by decide },
  { original := ⟨34297, by norm_num⟩, p := 407383, hp := Block34048.hp407383, r := 341033, t := 132499, hrt := by decide, hc1 := Block34048.hc1407383, hpExp := Block34048.hpExp407383, ht := by decide },
  { original := ⟨34298, by norm_num⟩, p := 407437, hp := Block34048.hp407437, r := 231114, t := 174016, hrt := by decide, hc1 := Block34048.hc1407437, hpExp := Block34048.hpExp407437, ht := by decide },
  { original := ⟨34299, by norm_num⟩, p := 407471, hp := Block34048.hp407471, r := 316520, t := 304788, hrt := by decide, hc1 := Block34048.hc1407471, hpExp := Block34048.hpExp407471, ht := by decide },
  { original := ⟨34300, by norm_num⟩, p := 407483, hp := Block34048.hp407483, r := 76604, t := 281882, hrt := by decide, hc1 := Block34048.hc1407483, hpExp := Block34048.hpExp407483, ht := by decide },
  { original := ⟨34301, by norm_num⟩, p := 407483, hp := Block34048.hp407483, r := 153819, t := 18786, hrt := by decide, hc1 := Block34048.hc1407483, hpExp := Block34048.hpExp407483, ht := by decide },
  { original := ⟨34302, by norm_num⟩, p := 407483, hp := Block34048.hp407483, r := 297362, t := 106815, hrt := by decide, hc1 := Block34048.hc1407483, hpExp := Block34048.hpExp407483, ht := by decide },
  { original := ⟨34303, by norm_num⟩, p := 407489, hp := Block34048.hp407489, r := 190194, t := 278461, hrt := by decide, hc1 := Block34048.hc1407489, hpExp := Block34048.hpExp407489, ht := by decide },
  { original := ⟨34304, by norm_num⟩, p := 407501, hp := Block34048.hp407501, r := 124250, t := 361206, hrt := by decide, hc1 := Block34048.hc1407501, hpExp := Block34048.hpExp407501, ht := by decide },
  { original := ⟨34305, by norm_num⟩, p := 407521, hp := Block34048.hp407521, r := 365265, t := 174507, hrt := by decide, hc1 := Block34048.hc1407521, hpExp := Block34048.hpExp407521, ht := by decide },
  { original := ⟨34306, by norm_num⟩, p := 407567, hp := Block34048.hp407567, r := 93520, t := 155469, hrt := by decide, hc1 := Block34048.hc1407567, hpExp := Block34048.hpExp407567, ht := by decide },
  { original := ⟨34307, by norm_num⟩, p := 407567, hp := Block34048.hp407567, r := 178709, t := 173439, hrt := by decide, hc1 := Block34048.hc1407567, hpExp := Block34048.hpExp407567, ht := by decide },
  { original := ⟨34308, by norm_num⟩, p := 407567, hp := Block34048.hp407567, r := 361269, t := 78659, hrt := by decide, hc1 := Block34048.hc1407567, hpExp := Block34048.hpExp407567, ht := by decide },
  { original := ⟨34309, by norm_num⟩, p := 407573, hp := Block34048.hp407573, r := 48416, t := 250956, hrt := by decide, hc1 := Block34048.hc1407573, hpExp := Block34048.hpExp407573, ht := by decide },
  { original := ⟨34310, by norm_num⟩, p := 407573, hp := Block34048.hp407573, r := 89907, t := 241125, hrt := by decide, hc1 := Block34048.hc1407573, hpExp := Block34048.hpExp407573, ht := by decide },
  { original := ⟨34311, by norm_num⟩, p := 407573, hp := Block34048.hp407573, r := 115051, t := 323065, hrt := by decide, hc1 := Block34048.hc1407573, hpExp := Block34048.hpExp407573, ht := by decide },
  { original := ⟨34312, by norm_num⟩, p := 407579, hp := Block34048.hp407579, r := 111585, t := 156753, hrt := by decide, hc1 := Block34048.hc1407579, hpExp := Block34048.hpExp407579, ht := by decide },
  { original := ⟨34313, by norm_num⟩, p := 407587, hp := Block34048.hp407587, r := 151239, t := 286973, hrt := by decide, hc1 := Block34048.hc1407587, hpExp := Block34048.hpExp407587, ht := by decide },
  { original := ⟨34314, by norm_num⟩, p := 407587, hp := Block34048.hp407587, r := 251440, t := 87676, hrt := by decide, hc1 := Block34048.hc1407587, hpExp := Block34048.hpExp407587, ht := by decide },
  { original := ⟨34315, by norm_num⟩, p := 407587, hp := Block34048.hp407587, r := 362230, t := 32938, hrt := by decide, hc1 := Block34048.hc1407587, hpExp := Block34048.hpExp407587, ht := by decide },
  { original := ⟨34316, by norm_num⟩, p := 407599, hp := Block34048.hp407599, r := 90220, t := 201428, hrt := by decide, hc1 := Block34048.hc1407599, hpExp := Block34048.hpExp407599, ht := by decide },
  { original := ⟨34317, by norm_num⟩, p := 407599, hp := Block34048.hp407599, r := 141001, t := 139996, hrt := by decide, hc1 := Block34048.hc1407599, hpExp := Block34048.hpExp407599, ht := by decide },
  { original := ⟨34318, by norm_num⟩, p := 407599, hp := Block34048.hp407599, r := 364772, t := 66175, hrt := by decide, hc1 := Block34048.hc1407599, hpExp := Block34048.hpExp407599, ht := by decide },
  { original := ⟨34319, by norm_num⟩, p := 407621, hp := Block34048.hp407621, r := 188131, t := 172386, hrt := by decide, hc1 := Block34048.hc1407621, hpExp := Block34048.hpExp407621, ht := by decide },
  { original := ⟨34320, by norm_num⟩, p := 407639, hp := Block34048.hp407639, r := 406642, t := 142121, hrt := by decide, hc1 := Block34048.hc1407639, hpExp := Block34048.hpExp407639, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime34048 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert34048 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert34048_original : CertSeq 34048 cert34048 := by intro i; fin_cases i <;> rfl

theorem cert34048_rawRoot (i : Fin 256) : rawEval (cert34048 i).p (cert34048 i).r = 0 := by
  exact cert_rawRoot (cert34048 i)

@[simp] theorem prime34048_absNorm (i : Fin 256) :
    (prime34048 i).asIdeal.absNorm = (cert34048 i).p := by
  simp [prime34048]

@[simp] theorem prime34048_inertiaDeg (i : Fin 256) :
    (prime34048 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime34048]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert34048_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert34048_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime34048_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime34048_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
