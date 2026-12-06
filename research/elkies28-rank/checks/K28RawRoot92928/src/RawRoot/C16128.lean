import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block16128
theorem hp176419 : Nat.Prime 176419 := by norm_num
theorem hc1176419 : (K28Cubic.c1 : ZMod 176419) ≠ 0 := by decide
theorem hpExp176419 : ¬ 176419 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 176419 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp176431 : Nat.Prime 176431 := by norm_num
theorem hc1176431 : (K28Cubic.c1 : ZMod 176431) ≠ 0 := by decide
theorem hpExp176431 : ¬ 176431 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 176431 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp176461 : Nat.Prime 176461 := by norm_num
theorem hc1176461 : (K28Cubic.c1 : ZMod 176461) ≠ 0 := by decide
theorem hpExp176461 : ¬ 176461 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 176461 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp176489 : Nat.Prime 176489 := by norm_num
theorem hc1176489 : (K28Cubic.c1 : ZMod 176489) ≠ 0 := by decide
theorem hpExp176489 : ¬ 176489 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 176489 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp176509 : Nat.Prime 176509 := by norm_num
theorem hc1176509 : (K28Cubic.c1 : ZMod 176509) ≠ 0 := by decide
theorem hpExp176509 : ¬ 176509 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 176509 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp176537 : Nat.Prime 176537 := by norm_num
theorem hc1176537 : (K28Cubic.c1 : ZMod 176537) ≠ 0 := by decide
theorem hpExp176537 : ¬ 176537 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 176537 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp176549 : Nat.Prime 176549 := by norm_num
theorem hc1176549 : (K28Cubic.c1 : ZMod 176549) ≠ 0 := by decide
theorem hpExp176549 : ¬ 176549 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 176549 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp176551 : Nat.Prime 176551 := by norm_num
theorem hc1176551 : (K28Cubic.c1 : ZMod 176551) ≠ 0 := by decide
theorem hpExp176551 : ¬ 176551 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 176551 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp176557 : Nat.Prime 176557 := by norm_num
theorem hc1176557 : (K28Cubic.c1 : ZMod 176557) ≠ 0 := by decide
theorem hpExp176557 : ¬ 176557 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 176557 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp176573 : Nat.Prime 176573 := by norm_num
theorem hc1176573 : (K28Cubic.c1 : ZMod 176573) ≠ 0 := by decide
theorem hpExp176573 : ¬ 176573 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 176573 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp176597 : Nat.Prime 176597 := by norm_num
theorem hc1176597 : (K28Cubic.c1 : ZMod 176597) ≠ 0 := by decide
theorem hpExp176597 : ¬ 176597 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 176597 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp176609 : Nat.Prime 176609 := by norm_num
theorem hc1176609 : (K28Cubic.c1 : ZMod 176609) ≠ 0 := by decide
theorem hpExp176609 : ¬ 176609 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 176609 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp176629 : Nat.Prime 176629 := by norm_num
theorem hc1176629 : (K28Cubic.c1 : ZMod 176629) ≠ 0 := by decide
theorem hpExp176629 : ¬ 176629 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 176629 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp176641 : Nat.Prime 176641 := by norm_num
theorem hc1176641 : (K28Cubic.c1 : ZMod 176641) ≠ 0 := by decide
theorem hpExp176641 : ¬ 176641 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 176641 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp176677 : Nat.Prime 176677 := by norm_num
theorem hc1176677 : (K28Cubic.c1 : ZMod 176677) ≠ 0 := by decide
theorem hpExp176677 : ¬ 176677 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 176677 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp176699 : Nat.Prime 176699 := by norm_num
theorem hc1176699 : (K28Cubic.c1 : ZMod 176699) ≠ 0 := by decide
theorem hpExp176699 : ¬ 176699 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 176699 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp176713 : Nat.Prime 176713 := by norm_num
theorem hc1176713 : (K28Cubic.c1 : ZMod 176713) ≠ 0 := by decide
theorem hpExp176713 : ¬ 176713 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 176713 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp176741 : Nat.Prime 176741 := by norm_num
theorem hc1176741 : (K28Cubic.c1 : ZMod 176741) ≠ 0 := by decide
theorem hpExp176741 : ¬ 176741 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 176741 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp176747 : Nat.Prime 176747 := by norm_num
theorem hc1176747 : (K28Cubic.c1 : ZMod 176747) ≠ 0 := by decide
theorem hpExp176747 : ¬ 176747 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 176747 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp176779 : Nat.Prime 176779 := by norm_num
theorem hc1176779 : (K28Cubic.c1 : ZMod 176779) ≠ 0 := by decide
theorem hpExp176779 : ¬ 176779 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 176779 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp176797 : Nat.Prime 176797 := by norm_num
theorem hc1176797 : (K28Cubic.c1 : ZMod 176797) ≠ 0 := by decide
theorem hpExp176797 : ¬ 176797 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 176797 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp176807 : Nat.Prime 176807 := by norm_num
theorem hc1176807 : (K28Cubic.c1 : ZMod 176807) ≠ 0 := by decide
theorem hpExp176807 : ¬ 176807 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 176807 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp176809 : Nat.Prime 176809 := by norm_num
theorem hc1176809 : (K28Cubic.c1 : ZMod 176809) ≠ 0 := by decide
theorem hpExp176809 : ¬ 176809 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 176809 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp176849 : Nat.Prime 176849 := by norm_num
theorem hc1176849 : (K28Cubic.c1 : ZMod 176849) ≠ 0 := by decide
theorem hpExp176849 : ¬ 176849 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 176849 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp176887 : Nat.Prime 176887 := by norm_num
theorem hc1176887 : (K28Cubic.c1 : ZMod 176887) ≠ 0 := by decide
theorem hpExp176887 : ¬ 176887 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 176887 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp176899 : Nat.Prime 176899 := by norm_num
theorem hc1176899 : (K28Cubic.c1 : ZMod 176899) ≠ 0 := by decide
theorem hpExp176899 : ¬ 176899 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 176899 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp176903 : Nat.Prime 176903 := by norm_num
theorem hc1176903 : (K28Cubic.c1 : ZMod 176903) ≠ 0 := by decide
theorem hpExp176903 : ¬ 176903 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 176903 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp176923 : Nat.Prime 176923 := by norm_num
theorem hc1176923 : (K28Cubic.c1 : ZMod 176923) ≠ 0 := by decide
theorem hpExp176923 : ¬ 176923 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 176923 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp176927 : Nat.Prime 176927 := by norm_num
theorem hc1176927 : (K28Cubic.c1 : ZMod 176927) ≠ 0 := by decide
theorem hpExp176927 : ¬ 176927 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 176927 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp176933 : Nat.Prime 176933 := by norm_num
theorem hc1176933 : (K28Cubic.c1 : ZMod 176933) ≠ 0 := by decide
theorem hpExp176933 : ¬ 176933 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 176933 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp177007 : Nat.Prime 177007 := by norm_num
theorem hc1177007 : (K28Cubic.c1 : ZMod 177007) ≠ 0 := by decide
theorem hpExp177007 : ¬ 177007 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 177007 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp177109 : Nat.Prime 177109 := by norm_num
theorem hc1177109 : (K28Cubic.c1 : ZMod 177109) ≠ 0 := by decide
theorem hpExp177109 : ¬ 177109 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 177109 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp177113 : Nat.Prime 177113 := by norm_num
theorem hc1177113 : (K28Cubic.c1 : ZMod 177113) ≠ 0 := by decide
theorem hpExp177113 : ¬ 177113 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 177113 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp177167 : Nat.Prime 177167 := by norm_num
theorem hc1177167 : (K28Cubic.c1 : ZMod 177167) ≠ 0 := by decide
theorem hpExp177167 : ¬ 177167 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 177167 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp177173 : Nat.Prime 177173 := by norm_num
theorem hc1177173 : (K28Cubic.c1 : ZMod 177173) ≠ 0 := by decide
theorem hpExp177173 : ¬ 177173 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 177173 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp177209 : Nat.Prime 177209 := by norm_num
theorem hc1177209 : (K28Cubic.c1 : ZMod 177209) ≠ 0 := by decide
theorem hpExp177209 : ¬ 177209 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 177209 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp177211 : Nat.Prime 177211 := by norm_num
theorem hc1177211 : (K28Cubic.c1 : ZMod 177211) ≠ 0 := by decide
theorem hpExp177211 : ¬ 177211 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 177211 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp177223 : Nat.Prime 177223 := by norm_num
theorem hc1177223 : (K28Cubic.c1 : ZMod 177223) ≠ 0 := by decide
theorem hpExp177223 : ¬ 177223 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 177223 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp177239 : Nat.Prime 177239 := by norm_num
theorem hc1177239 : (K28Cubic.c1 : ZMod 177239) ≠ 0 := by decide
theorem hpExp177239 : ¬ 177239 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 177239 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp177257 : Nat.Prime 177257 := by norm_num
theorem hc1177257 : (K28Cubic.c1 : ZMod 177257) ≠ 0 := by decide
theorem hpExp177257 : ¬ 177257 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 177257 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp177269 : Nat.Prime 177269 := by norm_num
theorem hc1177269 : (K28Cubic.c1 : ZMod 177269) ≠ 0 := by decide
theorem hpExp177269 : ¬ 177269 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 177269 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp177283 : Nat.Prime 177283 := by norm_num
theorem hc1177283 : (K28Cubic.c1 : ZMod 177283) ≠ 0 := by decide
theorem hpExp177283 : ¬ 177283 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 177283 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp177301 : Nat.Prime 177301 := by norm_num
theorem hc1177301 : (K28Cubic.c1 : ZMod 177301) ≠ 0 := by decide
theorem hpExp177301 : ¬ 177301 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 177301 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp177323 : Nat.Prime 177323 := by norm_num
theorem hc1177323 : (K28Cubic.c1 : ZMod 177323) ≠ 0 := by decide
theorem hpExp177323 : ¬ 177323 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 177323 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp177383 : Nat.Prime 177383 := by norm_num
theorem hc1177383 : (K28Cubic.c1 : ZMod 177383) ≠ 0 := by decide
theorem hpExp177383 : ¬ 177383 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 177383 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp177409 : Nat.Prime 177409 := by norm_num
theorem hc1177409 : (K28Cubic.c1 : ZMod 177409) ≠ 0 := by decide
theorem hpExp177409 : ¬ 177409 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 177409 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp177421 : Nat.Prime 177421 := by norm_num
theorem hc1177421 : (K28Cubic.c1 : ZMod 177421) ≠ 0 := by decide
theorem hpExp177421 : ¬ 177421 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 177421 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp177467 : Nat.Prime 177467 := by norm_num
theorem hc1177467 : (K28Cubic.c1 : ZMod 177467) ≠ 0 := by decide
theorem hpExp177467 : ¬ 177467 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 177467 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp177473 : Nat.Prime 177473 := by norm_num
theorem hc1177473 : (K28Cubic.c1 : ZMod 177473) ≠ 0 := by decide
theorem hpExp177473 : ¬ 177473 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 177473 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp177481 : Nat.Prime 177481 := by norm_num
theorem hc1177481 : (K28Cubic.c1 : ZMod 177481) ≠ 0 := by decide
theorem hpExp177481 : ¬ 177481 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 177481 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp177493 : Nat.Prime 177493 := by norm_num
theorem hc1177493 : (K28Cubic.c1 : ZMod 177493) ≠ 0 := by decide
theorem hpExp177493 : ¬ 177493 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 177493 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp177539 : Nat.Prime 177539 := by norm_num
theorem hc1177539 : (K28Cubic.c1 : ZMod 177539) ≠ 0 := by decide
theorem hpExp177539 : ¬ 177539 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 177539 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp177589 : Nat.Prime 177589 := by norm_num
theorem hc1177589 : (K28Cubic.c1 : ZMod 177589) ≠ 0 := by decide
theorem hpExp177589 : ¬ 177589 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 177589 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp177623 : Nat.Prime 177623 := by norm_num
theorem hc1177623 : (K28Cubic.c1 : ZMod 177623) ≠ 0 := by decide
theorem hpExp177623 : ¬ 177623 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 177623 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp177647 : Nat.Prime 177647 := by norm_num
theorem hc1177647 : (K28Cubic.c1 : ZMod 177647) ≠ 0 := by decide
theorem hpExp177647 : ¬ 177647 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 177647 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp177677 : Nat.Prime 177677 := by norm_num
theorem hc1177677 : (K28Cubic.c1 : ZMod 177677) ≠ 0 := by decide
theorem hpExp177677 : ¬ 177677 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 177677 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp177679 : Nat.Prime 177679 := by norm_num
theorem hc1177679 : (K28Cubic.c1 : ZMod 177679) ≠ 0 := by decide
theorem hpExp177679 : ¬ 177679 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 177679 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp177691 : Nat.Prime 177691 := by norm_num
theorem hc1177691 : (K28Cubic.c1 : ZMod 177691) ≠ 0 := by decide
theorem hpExp177691 : ¬ 177691 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 177691 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp177739 : Nat.Prime 177739 := by norm_num
theorem hc1177739 : (K28Cubic.c1 : ZMod 177739) ≠ 0 := by decide
theorem hpExp177739 : ¬ 177739 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 177739 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp177743 : Nat.Prime 177743 := by norm_num
theorem hc1177743 : (K28Cubic.c1 : ZMod 177743) ≠ 0 := by decide
theorem hpExp177743 : ¬ 177743 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 177743 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp177761 : Nat.Prime 177761 := by norm_num
theorem hc1177761 : (K28Cubic.c1 : ZMod 177761) ≠ 0 := by decide
theorem hpExp177761 : ¬ 177761 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 177761 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp177763 : Nat.Prime 177763 := by norm_num
theorem hc1177763 : (K28Cubic.c1 : ZMod 177763) ≠ 0 := by decide
theorem hpExp177763 : ¬ 177763 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 177763 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp177791 : Nat.Prime 177791 := by norm_num
theorem hc1177791 : (K28Cubic.c1 : ZMod 177791) ≠ 0 := by decide
theorem hpExp177791 : ¬ 177791 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 177791 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp177839 : Nat.Prime 177839 := by norm_num
theorem hc1177839 : (K28Cubic.c1 : ZMod 177839) ≠ 0 := by decide
theorem hpExp177839 : ¬ 177839 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 177839 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp177883 : Nat.Prime 177883 := by norm_num
theorem hc1177883 : (K28Cubic.c1 : ZMod 177883) ≠ 0 := by decide
theorem hpExp177883 : ¬ 177883 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 177883 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp177887 : Nat.Prime 177887 := by norm_num
theorem hc1177887 : (K28Cubic.c1 : ZMod 177887) ≠ 0 := by decide
theorem hpExp177887 : ¬ 177887 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 177887 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp177893 : Nat.Prime 177893 := by norm_num
theorem hc1177893 : (K28Cubic.c1 : ZMod 177893) ≠ 0 := by decide
theorem hpExp177893 : ¬ 177893 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 177893 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp177907 : Nat.Prime 177907 := by norm_num
theorem hc1177907 : (K28Cubic.c1 : ZMod 177907) ≠ 0 := by decide
theorem hpExp177907 : ¬ 177907 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 177907 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp177913 : Nat.Prime 177913 := by norm_num
theorem hc1177913 : (K28Cubic.c1 : ZMod 177913) ≠ 0 := by decide
theorem hpExp177913 : ¬ 177913 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 177913 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp177917 : Nat.Prime 177917 := by norm_num
theorem hc1177917 : (K28Cubic.c1 : ZMod 177917) ≠ 0 := by decide
theorem hpExp177917 : ¬ 177917 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 177917 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp177929 : Nat.Prime 177929 := by norm_num
theorem hc1177929 : (K28Cubic.c1 : ZMod 177929) ≠ 0 := by decide
theorem hpExp177929 : ¬ 177929 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 177929 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp177949 : Nat.Prime 177949 := by norm_num
theorem hc1177949 : (K28Cubic.c1 : ZMod 177949) ≠ 0 := by decide
theorem hpExp177949 : ¬ 177949 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 177949 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp178001 : Nat.Prime 178001 := by norm_num
theorem hc1178001 : (K28Cubic.c1 : ZMod 178001) ≠ 0 := by decide
theorem hpExp178001 : ¬ 178001 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 178001 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp178021 : Nat.Prime 178021 := by norm_num
theorem hc1178021 : (K28Cubic.c1 : ZMod 178021) ≠ 0 := by decide
theorem hpExp178021 : ¬ 178021 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 178021 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp178067 : Nat.Prime 178067 := by norm_num
theorem hc1178067 : (K28Cubic.c1 : ZMod 178067) ≠ 0 := by decide
theorem hpExp178067 : ¬ 178067 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 178067 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp178091 : Nat.Prime 178091 := by norm_num
theorem hc1178091 : (K28Cubic.c1 : ZMod 178091) ≠ 0 := by decide
theorem hpExp178091 : ¬ 178091 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 178091 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp178093 : Nat.Prime 178093 := by norm_num
theorem hc1178093 : (K28Cubic.c1 : ZMod 178093) ≠ 0 := by decide
theorem hpExp178093 : ¬ 178093 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 178093 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp178117 : Nat.Prime 178117 := by norm_num
theorem hc1178117 : (K28Cubic.c1 : ZMod 178117) ≠ 0 := by decide
theorem hpExp178117 : ¬ 178117 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 178117 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp178127 : Nat.Prime 178127 := by norm_num
theorem hc1178127 : (K28Cubic.c1 : ZMod 178127) ≠ 0 := by decide
theorem hpExp178127 : ¬ 178127 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 178127 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp178141 : Nat.Prime 178141 := by norm_num
theorem hc1178141 : (K28Cubic.c1 : ZMod 178141) ≠ 0 := by decide
theorem hpExp178141 : ¬ 178141 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 178141 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp178151 : Nat.Prime 178151 := by norm_num
theorem hc1178151 : (K28Cubic.c1 : ZMod 178151) ≠ 0 := by decide
theorem hpExp178151 : ¬ 178151 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 178151 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp178169 : Nat.Prime 178169 := by norm_num
theorem hc1178169 : (K28Cubic.c1 : ZMod 178169) ≠ 0 := by decide
theorem hpExp178169 : ¬ 178169 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 178169 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp178183 : Nat.Prime 178183 := by norm_num
theorem hc1178183 : (K28Cubic.c1 : ZMod 178183) ≠ 0 := by decide
theorem hpExp178183 : ¬ 178183 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 178183 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp178247 : Nat.Prime 178247 := by norm_num
theorem hc1178247 : (K28Cubic.c1 : ZMod 178247) ≠ 0 := by decide
theorem hpExp178247 : ¬ 178247 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 178247 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp178259 : Nat.Prime 178259 := by norm_num
theorem hc1178259 : (K28Cubic.c1 : ZMod 178259) ≠ 0 := by decide
theorem hpExp178259 : ¬ 178259 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 178259 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp178307 : Nat.Prime 178307 := by norm_num
theorem hc1178307 : (K28Cubic.c1 : ZMod 178307) ≠ 0 := by decide
theorem hpExp178307 : ¬ 178307 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 178307 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp178327 : Nat.Prime 178327 := by norm_num
theorem hc1178327 : (K28Cubic.c1 : ZMod 178327) ≠ 0 := by decide
theorem hpExp178327 : ¬ 178327 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 178327 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp178333 : Nat.Prime 178333 := by norm_num
theorem hc1178333 : (K28Cubic.c1 : ZMod 178333) ≠ 0 := by decide
theorem hpExp178333 : ¬ 178333 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 178333 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp178349 : Nat.Prime 178349 := by norm_num
theorem hc1178349 : (K28Cubic.c1 : ZMod 178349) ≠ 0 := by decide
theorem hpExp178349 : ¬ 178349 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 178349 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp178351 : Nat.Prime 178351 := by norm_num
theorem hc1178351 : (K28Cubic.c1 : ZMod 178351) ≠ 0 := by decide
theorem hpExp178351 : ¬ 178351 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 178351 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp178397 : Nat.Prime 178397 := by norm_num
theorem hc1178397 : (K28Cubic.c1 : ZMod 178397) ≠ 0 := by decide
theorem hpExp178397 : ¬ 178397 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 178397 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp178417 : Nat.Prime 178417 := by norm_num
theorem hc1178417 : (K28Cubic.c1 : ZMod 178417) ≠ 0 := by decide
theorem hpExp178417 : ¬ 178417 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 178417 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp178439 : Nat.Prime 178439 := by norm_num
theorem hc1178439 : (K28Cubic.c1 : ZMod 178439) ≠ 0 := by decide
theorem hpExp178439 : ¬ 178439 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 178439 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp178447 : Nat.Prime 178447 := by norm_num
theorem hc1178447 : (K28Cubic.c1 : ZMod 178447) ≠ 0 := by decide
theorem hpExp178447 : ¬ 178447 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 178447 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp178469 : Nat.Prime 178469 := by norm_num
theorem hc1178469 : (K28Cubic.c1 : ZMod 178469) ≠ 0 := by decide
theorem hpExp178469 : ¬ 178469 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 178469 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp178481 : Nat.Prime 178481 := by norm_num
theorem hc1178481 : (K28Cubic.c1 : ZMod 178481) ≠ 0 := by decide
theorem hpExp178481 : ¬ 178481 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 178481 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp178487 : Nat.Prime 178487 := by norm_num
theorem hc1178487 : (K28Cubic.c1 : ZMod 178487) ≠ 0 := by decide
theorem hpExp178487 : ¬ 178487 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 178487 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp178489 : Nat.Prime 178489 := by norm_num
theorem hc1178489 : (K28Cubic.c1 : ZMod 178489) ≠ 0 := by decide
theorem hpExp178489 : ¬ 178489 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 178489 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp178501 : Nat.Prime 178501 := by norm_num
theorem hc1178501 : (K28Cubic.c1 : ZMod 178501) ≠ 0 := by decide
theorem hpExp178501 : ¬ 178501 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 178501 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp178513 : Nat.Prime 178513 := by norm_num
theorem hc1178513 : (K28Cubic.c1 : ZMod 178513) ≠ 0 := by decide
theorem hpExp178513 : ¬ 178513 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 178513 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp178561 : Nat.Prime 178561 := by norm_num
theorem hc1178561 : (K28Cubic.c1 : ZMod 178561) ≠ 0 := by decide
theorem hpExp178561 : ¬ 178561 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 178561 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp178597 : Nat.Prime 178597 := by norm_num
theorem hc1178597 : (K28Cubic.c1 : ZMod 178597) ≠ 0 := by decide
theorem hpExp178597 : ¬ 178597 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 178597 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp178603 : Nat.Prime 178603 := by norm_num
theorem hc1178603 : (K28Cubic.c1 : ZMod 178603) ≠ 0 := by decide
theorem hpExp178603 : ¬ 178603 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 178603 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp178621 : Nat.Prime 178621 := by norm_num
theorem hc1178621 : (K28Cubic.c1 : ZMod 178621) ≠ 0 := by decide
theorem hpExp178621 : ¬ 178621 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 178621 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp178643 : Nat.Prime 178643 := by norm_num
theorem hc1178643 : (K28Cubic.c1 : ZMod 178643) ≠ 0 := by decide
theorem hpExp178643 : ¬ 178643 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 178643 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp178691 : Nat.Prime 178691 := by norm_num
theorem hc1178691 : (K28Cubic.c1 : ZMod 178691) ≠ 0 := by decide
theorem hpExp178691 : ¬ 178691 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 178691 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp178693 : Nat.Prime 178693 := by norm_num
theorem hc1178693 : (K28Cubic.c1 : ZMod 178693) ≠ 0 := by decide
theorem hpExp178693 : ¬ 178693 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 178693 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp178697 : Nat.Prime 178697 := by norm_num
theorem hc1178697 : (K28Cubic.c1 : ZMod 178697) ≠ 0 := by decide
theorem hpExp178697 : ¬ 178697 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 178697 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp178753 : Nat.Prime 178753 := by norm_num
theorem hc1178753 : (K28Cubic.c1 : ZMod 178753) ≠ 0 := by decide
theorem hpExp178753 : ¬ 178753 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 178753 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp178757 : Nat.Prime 178757 := by norm_num
theorem hc1178757 : (K28Cubic.c1 : ZMod 178757) ≠ 0 := by decide
theorem hpExp178757 : ¬ 178757 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 178757 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp178781 : Nat.Prime 178781 := by norm_num
theorem hc1178781 : (K28Cubic.c1 : ZMod 178781) ≠ 0 := by decide
theorem hpExp178781 : ¬ 178781 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 178781 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp178793 : Nat.Prime 178793 := by norm_num
theorem hc1178793 : (K28Cubic.c1 : ZMod 178793) ≠ 0 := by decide
theorem hpExp178793 : ¬ 178793 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 178793 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp178799 : Nat.Prime 178799 := by norm_num
theorem hc1178799 : (K28Cubic.c1 : ZMod 178799) ≠ 0 := by decide
theorem hpExp178799 : ¬ 178799 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 178799 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp178807 : Nat.Prime 178807 := by norm_num
theorem hc1178807 : (K28Cubic.c1 : ZMod 178807) ≠ 0 := by decide
theorem hpExp178807 : ¬ 178807 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 178807 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp178813 : Nat.Prime 178813 := by norm_num
theorem hc1178813 : (K28Cubic.c1 : ZMod 178813) ≠ 0 := by decide
theorem hpExp178813 : ¬ 178813 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 178813 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp178831 : Nat.Prime 178831 := by norm_num
theorem hc1178831 : (K28Cubic.c1 : ZMod 178831) ≠ 0 := by decide
theorem hpExp178831 : ¬ 178831 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 178831 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp178853 : Nat.Prime 178853 := by norm_num
theorem hc1178853 : (K28Cubic.c1 : ZMod 178853) ≠ 0 := by decide
theorem hpExp178853 : ¬ 178853 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 178853 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp178873 : Nat.Prime 178873 := by norm_num
theorem hc1178873 : (K28Cubic.c1 : ZMod 178873) ≠ 0 := by decide
theorem hpExp178873 : ¬ 178873 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 178873 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp178877 : Nat.Prime 178877 := by norm_num
theorem hc1178877 : (K28Cubic.c1 : ZMod 178877) ≠ 0 := by decide
theorem hpExp178877 : ¬ 178877 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 178877 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp178897 : Nat.Prime 178897 := by norm_num
theorem hc1178897 : (K28Cubic.c1 : ZMod 178897) ≠ 0 := by decide
theorem hpExp178897 : ¬ 178897 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 178897 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp178903 : Nat.Prime 178903 := by norm_num
theorem hc1178903 : (K28Cubic.c1 : ZMod 178903) ≠ 0 := by decide
theorem hpExp178903 : ¬ 178903 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 178903 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp178907 : Nat.Prime 178907 := by norm_num
theorem hc1178907 : (K28Cubic.c1 : ZMod 178907) ≠ 0 := by decide
theorem hpExp178907 : ¬ 178907 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 178907 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp178909 : Nat.Prime 178909 := by norm_num
theorem hc1178909 : (K28Cubic.c1 : ZMod 178909) ≠ 0 := by decide
theorem hpExp178909 : ¬ 178909 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 178909 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp178931 : Nat.Prime 178931 := by norm_num
theorem hc1178931 : (K28Cubic.c1 : ZMod 178931) ≠ 0 := by decide
theorem hpExp178931 : ¬ 178931 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 178931 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp178933 : Nat.Prime 178933 := by norm_num
theorem hc1178933 : (K28Cubic.c1 : ZMod 178933) ≠ 0 := by decide
theorem hpExp178933 : ¬ 178933 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 178933 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp178939 : Nat.Prime 178939 := by norm_num
theorem hc1178939 : (K28Cubic.c1 : ZMod 178939) ≠ 0 := by decide
theorem hpExp178939 : ¬ 178939 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 178939 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp178951 : Nat.Prime 178951 := by norm_num
theorem hc1178951 : (K28Cubic.c1 : ZMod 178951) ≠ 0 := by decide
theorem hpExp178951 : ¬ 178951 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 178951 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp179029 : Nat.Prime 179029 := by norm_num
theorem hc1179029 : (K28Cubic.c1 : ZMod 179029) ≠ 0 := by decide
theorem hpExp179029 : ¬ 179029 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 179029 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp179051 : Nat.Prime 179051 := by norm_num
theorem hc1179051 : (K28Cubic.c1 : ZMod 179051) ≠ 0 := by decide
theorem hpExp179051 : ¬ 179051 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 179051 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp179057 : Nat.Prime 179057 := by norm_num
theorem hc1179057 : (K28Cubic.c1 : ZMod 179057) ≠ 0 := by decide
theorem hpExp179057 : ¬ 179057 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 179057 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp179111 : Nat.Prime 179111 := by norm_num
theorem hc1179111 : (K28Cubic.c1 : ZMod 179111) ≠ 0 := by decide
theorem hpExp179111 : ¬ 179111 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 179111 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp179143 : Nat.Prime 179143 := by norm_num
theorem hc1179143 : (K28Cubic.c1 : ZMod 179143) ≠ 0 := by decide
theorem hpExp179143 : ¬ 179143 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 179143 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp179161 : Nat.Prime 179161 := by norm_num
theorem hc1179161 : (K28Cubic.c1 : ZMod 179161) ≠ 0 := by decide
theorem hpExp179161 : ¬ 179161 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 179161 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp179173 : Nat.Prime 179173 := by norm_num
theorem hc1179173 : (K28Cubic.c1 : ZMod 179173) ≠ 0 := by decide
theorem hpExp179173 : ¬ 179173 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 179173 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp179209 : Nat.Prime 179209 := by norm_num
theorem hc1179209 : (K28Cubic.c1 : ZMod 179209) ≠ 0 := by decide
theorem hpExp179209 : ¬ 179209 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 179209 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp179233 : Nat.Prime 179233 := by norm_num
theorem hc1179233 : (K28Cubic.c1 : ZMod 179233) ≠ 0 := by decide
theorem hpExp179233 : ¬ 179233 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 179233 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp179261 : Nat.Prime 179261 := by norm_num
theorem hc1179261 : (K28Cubic.c1 : ZMod 179261) ≠ 0 := by decide
theorem hpExp179261 : ¬ 179261 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 179261 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp179317 : Nat.Prime 179317 := by norm_num
theorem hc1179317 : (K28Cubic.c1 : ZMod 179317) ≠ 0 := by decide
theorem hpExp179317 : ¬ 179317 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 179317 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp179321 : Nat.Prime 179321 := by norm_num
theorem hc1179321 : (K28Cubic.c1 : ZMod 179321) ≠ 0 := by decide
theorem hpExp179321 : ¬ 179321 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 179321 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp179351 : Nat.Prime 179351 := by norm_num
theorem hc1179351 : (K28Cubic.c1 : ZMod 179351) ≠ 0 := by decide
theorem hpExp179351 : ¬ 179351 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 179351 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp179357 : Nat.Prime 179357 := by norm_num
theorem hc1179357 : (K28Cubic.c1 : ZMod 179357) ≠ 0 := by decide
theorem hpExp179357 : ¬ 179357 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 179357 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp179369 : Nat.Prime 179369 := by norm_num
theorem hc1179369 : (K28Cubic.c1 : ZMod 179369) ≠ 0 := by decide
theorem hpExp179369 : ¬ 179369 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 179369 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp179383 : Nat.Prime 179383 := by norm_num
theorem hc1179383 : (K28Cubic.c1 : ZMod 179383) ≠ 0 := by decide
theorem hpExp179383 : ¬ 179383 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 179383 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp179411 : Nat.Prime 179411 := by norm_num
theorem hc1179411 : (K28Cubic.c1 : ZMod 179411) ≠ 0 := by decide
theorem hpExp179411 : ¬ 179411 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 179411 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp179453 : Nat.Prime 179453 := by norm_num
theorem hc1179453 : (K28Cubic.c1 : ZMod 179453) ≠ 0 := by decide
theorem hpExp179453 : ¬ 179453 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 179453 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp179471 : Nat.Prime 179471 := by norm_num
theorem hc1179471 : (K28Cubic.c1 : ZMod 179471) ≠ 0 := by decide
theorem hpExp179471 : ¬ 179471 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 179471 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp179479 : Nat.Prime 179479 := by norm_num
theorem hc1179479 : (K28Cubic.c1 : ZMod 179479) ≠ 0 := by decide
theorem hpExp179479 : ¬ 179479 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 179479 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp179483 : Nat.Prime 179483 := by norm_num
theorem hc1179483 : (K28Cubic.c1 : ZMod 179483) ≠ 0 := by decide
theorem hpExp179483 : ¬ 179483 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 179483 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp179497 : Nat.Prime 179497 := by norm_num
theorem hc1179497 : (K28Cubic.c1 : ZMod 179497) ≠ 0 := by decide
theorem hpExp179497 : ¬ 179497 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 179497 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp179519 : Nat.Prime 179519 := by norm_num
theorem hc1179519 : (K28Cubic.c1 : ZMod 179519) ≠ 0 := by decide
theorem hpExp179519 : ¬ 179519 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 179519 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp179549 : Nat.Prime 179549 := by norm_num
theorem hc1179549 : (K28Cubic.c1 : ZMod 179549) ≠ 0 := by decide
theorem hpExp179549 : ¬ 179549 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 179549 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp179563 : Nat.Prime 179563 := by norm_num
theorem hc1179563 : (K28Cubic.c1 : ZMod 179563) ≠ 0 := by decide
theorem hpExp179563 : ¬ 179563 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 179563 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp179573 : Nat.Prime 179573 := by norm_num
theorem hc1179573 : (K28Cubic.c1 : ZMod 179573) ≠ 0 := by decide
theorem hpExp179573 : ¬ 179573 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 179573 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp179591 : Nat.Prime 179591 := by norm_num
theorem hc1179591 : (K28Cubic.c1 : ZMod 179591) ≠ 0 := by decide
theorem hpExp179591 : ¬ 179591 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 179591 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp179633 : Nat.Prime 179633 := by norm_num
theorem hc1179633 : (K28Cubic.c1 : ZMod 179633) ≠ 0 := by decide
theorem hpExp179633 : ¬ 179633 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 179633 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp179651 : Nat.Prime 179651 := by norm_num
theorem hc1179651 : (K28Cubic.c1 : ZMod 179651) ≠ 0 := by decide
theorem hpExp179651 : ¬ 179651 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 179651 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp179657 : Nat.Prime 179657 := by norm_num
theorem hc1179657 : (K28Cubic.c1 : ZMod 179657) ≠ 0 := by decide
theorem hpExp179657 : ¬ 179657 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 179657 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp179671 : Nat.Prime 179671 := by norm_num
theorem hc1179671 : (K28Cubic.c1 : ZMod 179671) ≠ 0 := by decide
theorem hpExp179671 : ¬ 179671 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 179671 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp179689 : Nat.Prime 179689 := by norm_num
theorem hc1179689 : (K28Cubic.c1 : ZMod 179689) ≠ 0 := by decide
theorem hpExp179689 : ¬ 179689 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 179689 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp179717 : Nat.Prime 179717 := by norm_num
theorem hc1179717 : (K28Cubic.c1 : ZMod 179717) ≠ 0 := by decide
theorem hpExp179717 : ¬ 179717 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 179717 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp179737 : Nat.Prime 179737 := by norm_num
theorem hc1179737 : (K28Cubic.c1 : ZMod 179737) ≠ 0 := by decide
theorem hpExp179737 : ¬ 179737 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 179737 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp179743 : Nat.Prime 179743 := by norm_num
theorem hc1179743 : (K28Cubic.c1 : ZMod 179743) ≠ 0 := by decide
theorem hpExp179743 : ¬ 179743 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 179743 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp179749 : Nat.Prime 179749 := by norm_num
theorem hc1179749 : (K28Cubic.c1 : ZMod 179749) ≠ 0 := by decide
theorem hpExp179749 : ¬ 179749 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 179749 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp179779 : Nat.Prime 179779 := by norm_num
theorem hc1179779 : (K28Cubic.c1 : ZMod 179779) ≠ 0 := by decide
theorem hpExp179779 : ¬ 179779 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 179779 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block16128

/-- Raw-root certificates 16128 through 16383; original columns are stored explicitly. -/
def cert16128 : Fin 256 → RootCert := ![
  { original := ⟨16145, by norm_num⟩, p := 176419, hp := Block16128.hp176419, r := 147520, t := 151692, hrt := by decide, hc1 := Block16128.hc1176419, hpExp := Block16128.hpExp176419, ht := by decide },
  { original := ⟨16146, by norm_num⟩, p := 176431, hp := Block16128.hp176431, r := 86262, t := 155959, hrt := by decide, hc1 := Block16128.hc1176431, hpExp := Block16128.hpExp176431, ht := by decide },
  { original := ⟨16147, by norm_num⟩, p := 176461, hp := Block16128.hp176461, r := 9324, t := 95534, hrt := by decide, hc1 := Block16128.hc1176461, hpExp := Block16128.hpExp176461, ht := by decide },
  { original := ⟨16148, by norm_num⟩, p := 176489, hp := Block16128.hp176489, r := 173997, t := 49494, hrt := by decide, hc1 := Block16128.hc1176489, hpExp := Block16128.hpExp176489, ht := by decide },
  { original := ⟨16149, by norm_num⟩, p := 176509, hp := Block16128.hp176509, r := 127531, t := 76087, hrt := by decide, hc1 := Block16128.hc1176509, hpExp := Block16128.hpExp176509, ht := by decide },
  { original := ⟨16150, by norm_num⟩, p := 176537, hp := Block16128.hp176537, r := 32779, t := 153964, hrt := by decide, hc1 := Block16128.hc1176537, hpExp := Block16128.hpExp176537, ht := by decide },
  { original := ⟨16151, by norm_num⟩, p := 176549, hp := Block16128.hp176549, r := 21188, t := 28180, hrt := by decide, hc1 := Block16128.hc1176549, hpExp := Block16128.hpExp176549, ht := by decide },
  { original := ⟨16152, by norm_num⟩, p := 176551, hp := Block16128.hp176551, r := 90260, t := 106228, hrt := by decide, hc1 := Block16128.hc1176551, hpExp := Block16128.hpExp176551, ht := by decide },
  { original := ⟨16153, by norm_num⟩, p := 176551, hp := Block16128.hp176551, r := 100066, t := 34095, hrt := by decide, hc1 := Block16128.hc1176551, hpExp := Block16128.hpExp176551, ht := by decide },
  { original := ⟨16154, by norm_num⟩, p := 176551, hp := Block16128.hp176551, r := 134140, t := 36228, hrt := by decide, hc1 := Block16128.hc1176551, hpExp := Block16128.hpExp176551, ht := by decide },
  { original := ⟨16155, by norm_num⟩, p := 176557, hp := Block16128.hp176557, r := 113833, t := 120678, hrt := by decide, hc1 := Block16128.hc1176557, hpExp := Block16128.hpExp176557, ht := by decide },
  { original := ⟨16156, by norm_num⟩, p := 176573, hp := Block16128.hp176573, r := 62218, t := 78761, hrt := by decide, hc1 := Block16128.hc1176573, hpExp := Block16128.hpExp176573, ht := by decide },
  { original := ⟨16157, by norm_num⟩, p := 176597, hp := Block16128.hp176597, r := 132154, t := 27788, hrt := by decide, hc1 := Block16128.hc1176597, hpExp := Block16128.hpExp176597, ht := by decide },
  { original := ⟨16158, by norm_num⟩, p := 176609, hp := Block16128.hp176609, r := 65540, t := 93276, hrt := by decide, hc1 := Block16128.hc1176609, hpExp := Block16128.hpExp176609, ht := by decide },
  { original := ⟨16159, by norm_num⟩, p := 176629, hp := Block16128.hp176629, r := 26738, t := 108173, hrt := by decide, hc1 := Block16128.hc1176629, hpExp := Block16128.hpExp176629, ht := by decide },
  { original := ⟨16160, by norm_num⟩, p := 176629, hp := Block16128.hp176629, r := 36854, t := 174741, hrt := by decide, hc1 := Block16128.hc1176629, hpExp := Block16128.hpExp176629, ht := by decide },
  { original := ⟨16161, by norm_num⟩, p := 176629, hp := Block16128.hp176629, r := 55621, t := 70344, hrt := by decide, hc1 := Block16128.hc1176629, hpExp := Block16128.hpExp176629, ht := by decide },
  { original := ⟨16162, by norm_num⟩, p := 176641, hp := Block16128.hp176641, r := 132716, t := 17334, hrt := by decide, hc1 := Block16128.hc1176641, hpExp := Block16128.hpExp176641, ht := by decide },
  { original := ⟨16163, by norm_num⟩, p := 176677, hp := Block16128.hp176677, r := 55801, t := 83277, hrt := by decide, hc1 := Block16128.hc1176677, hpExp := Block16128.hpExp176677, ht := by decide },
  { original := ⟨16164, by norm_num⟩, p := 176699, hp := Block16128.hp176699, r := 64107, t := 135376, hrt := by decide, hc1 := Block16128.hc1176699, hpExp := Block16128.hpExp176699, ht := by decide },
  { original := ⟨16165, by norm_num⟩, p := 176713, hp := Block16128.hp176713, r := 86278, t := 148078, hrt := by decide, hc1 := Block16128.hc1176713, hpExp := Block16128.hpExp176713, ht := by decide },
  { original := ⟨16166, by norm_num⟩, p := 176741, hp := Block16128.hp176741, r := 143630, t := 26128, hrt := by decide, hc1 := Block16128.hc1176741, hpExp := Block16128.hpExp176741, ht := by decide },
  { original := ⟨16167, by norm_num⟩, p := 176747, hp := Block16128.hp176747, r := 163145, t := 3249, hrt := by decide, hc1 := Block16128.hc1176747, hpExp := Block16128.hpExp176747, ht := by decide },
  { original := ⟨16168, by norm_num⟩, p := 176779, hp := Block16128.hp176779, r := 99255, t := 23090, hrt := by decide, hc1 := Block16128.hc1176779, hpExp := Block16128.hpExp176779, ht := by decide },
  { original := ⟨16169, by norm_num⟩, p := 176779, hp := Block16128.hp176779, r := 168516, t := 57155, hrt := by decide, hc1 := Block16128.hc1176779, hpExp := Block16128.hpExp176779, ht := by decide },
  { original := ⟨16170, by norm_num⟩, p := 176779, hp := Block16128.hp176779, r := 173355, t := 96534, hrt := by decide, hc1 := Block16128.hc1176779, hpExp := Block16128.hpExp176779, ht := by decide },
  { original := ⟨16171, by norm_num⟩, p := 176797, hp := Block16128.hp176797, r := 176091, t := 115501, hrt := by decide, hc1 := Block16128.hc1176797, hpExp := Block16128.hpExp176797, ht := by decide },
  { original := ⟨16172, by norm_num⟩, p := 176807, hp := Block16128.hp176807, r := 55497, t := 160595, hrt := by decide, hc1 := Block16128.hc1176807, hpExp := Block16128.hpExp176807, ht := by decide },
  { original := ⟨16173, by norm_num⟩, p := 176809, hp := Block16128.hp176809, r := 104444, t := 1625, hrt := by decide, hc1 := Block16128.hc1176809, hpExp := Block16128.hpExp176809, ht := by decide },
  { original := ⟨16174, by norm_num⟩, p := 176849, hp := Block16128.hp176849, r := 97693, t := 156704, hrt := by decide, hc1 := Block16128.hc1176849, hpExp := Block16128.hpExp176849, ht := by decide },
  { original := ⟨16175, by norm_num⟩, p := 176887, hp := Block16128.hp176887, r := 130634, t := 55166, hrt := by decide, hc1 := Block16128.hc1176887, hpExp := Block16128.hpExp176887, ht := by decide },
  { original := ⟨16176, by norm_num⟩, p := 176899, hp := Block16128.hp176899, r := 65242, t := 153212, hrt := by decide, hc1 := Block16128.hc1176899, hpExp := Block16128.hpExp176899, ht := by decide },
  { original := ⟨16177, by norm_num⟩, p := 176899, hp := Block16128.hp176899, r := 112237, t := 46085, hrt := by decide, hc1 := Block16128.hc1176899, hpExp := Block16128.hpExp176899, ht := by decide },
  { original := ⟨16178, by norm_num⟩, p := 176899, hp := Block16128.hp176899, r := 147595, t := 154501, hrt := by decide, hc1 := Block16128.hc1176899, hpExp := Block16128.hpExp176899, ht := by decide },
  { original := ⟨16179, by norm_num⟩, p := 176903, hp := Block16128.hp176903, r := 53730, t := 135168, hrt := by decide, hc1 := Block16128.hc1176903, hpExp := Block16128.hpExp176903, ht := by decide },
  { original := ⟨16180, by norm_num⟩, p := 176923, hp := Block16128.hp176923, r := 61642, t := 99100, hrt := by decide, hc1 := Block16128.hc1176923, hpExp := Block16128.hpExp176923, ht := by decide },
  { original := ⟨16181, by norm_num⟩, p := 176927, hp := Block16128.hp176927, r := 21633, t := 174821, hrt := by decide, hc1 := Block16128.hc1176927, hpExp := Block16128.hpExp176927, ht := by decide },
  { original := ⟨16182, by norm_num⟩, p := 176933, hp := Block16128.hp176933, r := 14665, t := 68840, hrt := by decide, hc1 := Block16128.hc1176933, hpExp := Block16128.hpExp176933, ht := by decide },
  { original := ⟨16183, by norm_num⟩, p := 176933, hp := Block16128.hp176933, r := 111689, t := 125436, hrt := by decide, hc1 := Block16128.hc1176933, hpExp := Block16128.hpExp176933, ht := by decide },
  { original := ⟨16184, by norm_num⟩, p := 176933, hp := Block16128.hp176933, r := 122321, t := 159590, hrt := by decide, hc1 := Block16128.hc1176933, hpExp := Block16128.hpExp176933, ht := by decide },
  { original := ⟨16185, by norm_num⟩, p := 177007, hp := Block16128.hp177007, r := 147552, t := 139758, hrt := by decide, hc1 := Block16128.hc1177007, hpExp := Block16128.hpExp177007, ht := by decide },
  { original := ⟨16186, by norm_num⟩, p := 177007, hp := Block16128.hp177007, r := 159586, t := 27160, hrt := by decide, hc1 := Block16128.hc1177007, hpExp := Block16128.hpExp177007, ht := by decide },
  { original := ⟨16187, by norm_num⟩, p := 177007, hp := Block16128.hp177007, r := 175565, t := 10089, hrt := by decide, hc1 := Block16128.hc1177007, hpExp := Block16128.hpExp177007, ht := by decide },
  { original := ⟨16188, by norm_num⟩, p := 177109, hp := Block16128.hp177109, r := 640, t := 97511, hrt := by decide, hc1 := Block16128.hc1177109, hpExp := Block16128.hpExp177109, ht := by decide },
  { original := ⟨16189, by norm_num⟩, p := 177109, hp := Block16128.hp177109, r := 58192, t := 33802, hrt := by decide, hc1 := Block16128.hc1177109, hpExp := Block16128.hpExp177109, ht := by decide },
  { original := ⟨16190, by norm_num⟩, p := 177109, hp := Block16128.hp177109, r := 125452, t := 45796, hrt := by decide, hc1 := Block16128.hc1177109, hpExp := Block16128.hpExp177109, ht := by decide },
  { original := ⟨16191, by norm_num⟩, p := 177113, hp := Block16128.hp177113, r := 140163, t := 58947, hrt := by decide, hc1 := Block16128.hc1177113, hpExp := Block16128.hpExp177113, ht := by decide },
  { original := ⟨16192, by norm_num⟩, p := 177167, hp := Block16128.hp177167, r := 92448, t := 161903, hrt := by decide, hc1 := Block16128.hc1177167, hpExp := Block16128.hpExp177167, ht := by decide },
  { original := ⟨16193, by norm_num⟩, p := 177173, hp := Block16128.hp177173, r := 99031, t := 3554, hrt := by decide, hc1 := Block16128.hc1177173, hpExp := Block16128.hpExp177173, ht := by decide },
  { original := ⟨16194, by norm_num⟩, p := 177209, hp := Block16128.hp177209, r := 6928, t := 91063, hrt := by decide, hc1 := Block16128.hc1177209, hpExp := Block16128.hpExp177209, ht := by decide },
  { original := ⟨16195, by norm_num⟩, p := 177211, hp := Block16128.hp177211, r := 111368, t := 85209, hrt := by decide, hc1 := Block16128.hc1177211, hpExp := Block16128.hpExp177211, ht := by decide },
  { original := ⟨16196, by norm_num⟩, p := 177223, hp := Block16128.hp177223, r := 157816, t := 160719, hrt := by decide, hc1 := Block16128.hc1177223, hpExp := Block16128.hpExp177223, ht := by decide },
  { original := ⟨16197, by norm_num⟩, p := 177239, hp := Block16128.hp177239, r := 91122, t := 9000, hrt := by decide, hc1 := Block16128.hc1177239, hpExp := Block16128.hpExp177239, ht := by decide },
  { original := ⟨16198, by norm_num⟩, p := 177257, hp := Block16128.hp177257, r := 126755, t := 43297, hrt := by decide, hc1 := Block16128.hc1177257, hpExp := Block16128.hpExp177257, ht := by decide },
  { original := ⟨16199, by norm_num⟩, p := 177269, hp := Block16128.hp177269, r := 100438, t := 104204, hrt := by decide, hc1 := Block16128.hc1177269, hpExp := Block16128.hpExp177269, ht := by decide },
  { original := ⟨16200, by norm_num⟩, p := 177269, hp := Block16128.hp177269, r := 106382, t := 158572, hrt := by decide, hc1 := Block16128.hc1177269, hpExp := Block16128.hpExp177269, ht := by decide },
  { original := ⟨16201, by norm_num⟩, p := 177269, hp := Block16128.hp177269, r := 146186, t := 91762, hrt := by decide, hc1 := Block16128.hc1177269, hpExp := Block16128.hpExp177269, ht := by decide },
  { original := ⟨16202, by norm_num⟩, p := 177283, hp := Block16128.hp177283, r := 62422, t := 10269, hrt := by decide, hc1 := Block16128.hc1177283, hpExp := Block16128.hpExp177283, ht := by decide },
  { original := ⟨16203, by norm_num⟩, p := 177301, hp := Block16128.hp177301, r := 15642, t := 122570, hrt := by decide, hc1 := Block16128.hc1177301, hpExp := Block16128.hpExp177301, ht := by decide },
  { original := ⟨16204, by norm_num⟩, p := 177301, hp := Block16128.hp177301, r := 69052, t := 45522, hrt := by decide, hc1 := Block16128.hc1177301, hpExp := Block16128.hpExp177301, ht := by decide },
  { original := ⟨16205, by norm_num⟩, p := 177301, hp := Block16128.hp177301, r := 97110, t := 9209, hrt := by decide, hc1 := Block16128.hc1177301, hpExp := Block16128.hpExp177301, ht := by decide },
  { original := ⟨16206, by norm_num⟩, p := 177323, hp := Block16128.hp177323, r := 72710, t := 34690, hrt := by decide, hc1 := Block16128.hc1177323, hpExp := Block16128.hpExp177323, ht := by decide },
  { original := ⟨16207, by norm_num⟩, p := 177323, hp := Block16128.hp177323, r := 129060, t := 144039, hrt := by decide, hc1 := Block16128.hc1177323, hpExp := Block16128.hpExp177323, ht := by decide },
  { original := ⟨16208, by norm_num⟩, p := 177323, hp := Block16128.hp177323, r := 150748, t := 175917, hrt := by decide, hc1 := Block16128.hc1177323, hpExp := Block16128.hpExp177323, ht := by decide },
  { original := ⟨16209, by norm_num⟩, p := 177383, hp := Block16128.hp177383, r := 30302, t := 63812, hrt := by decide, hc1 := Block16128.hc1177383, hpExp := Block16128.hpExp177383, ht := by decide },
  { original := ⟨16210, by norm_num⟩, p := 177409, hp := Block16128.hp177409, r := 39406, t := 155258, hrt := by decide, hc1 := Block16128.hc1177409, hpExp := Block16128.hpExp177409, ht := by decide },
  { original := ⟨16211, by norm_num⟩, p := 177409, hp := Block16128.hp177409, r := 104827, t := 107456, hrt := by decide, hc1 := Block16128.hc1177409, hpExp := Block16128.hpExp177409, ht := by decide },
  { original := ⟨16212, by norm_num⟩, p := 177409, hp := Block16128.hp177409, r := 122141, t := 92104, hrt := by decide, hc1 := Block16128.hc1177409, hpExp := Block16128.hpExp177409, ht := by decide },
  { original := ⟨16213, by norm_num⟩, p := 177421, hp := Block16128.hp177421, r := 138846, t := 145095, hrt := by decide, hc1 := Block16128.hc1177421, hpExp := Block16128.hpExp177421, ht := by decide },
  { original := ⟨16214, by norm_num⟩, p := 177467, hp := Block16128.hp177467, r := 20397, t := 65633, hrt := by decide, hc1 := Block16128.hc1177467, hpExp := Block16128.hpExp177467, ht := by decide },
  { original := ⟨16215, by norm_num⟩, p := 177467, hp := Block16128.hp177467, r := 41946, t := 28388, hrt := by decide, hc1 := Block16128.hc1177467, hpExp := Block16128.hpExp177467, ht := by decide },
  { original := ⟨16216, by norm_num⟩, p := 177467, hp := Block16128.hp177467, r := 77018, t := 83446, hrt := by decide, hc1 := Block16128.hc1177467, hpExp := Block16128.hpExp177467, ht := by decide },
  { original := ⟨16217, by norm_num⟩, p := 177473, hp := Block16128.hp177473, r := 52123, t := 30125, hrt := by decide, hc1 := Block16128.hc1177473, hpExp := Block16128.hpExp177473, ht := by decide },
  { original := ⟨16218, by norm_num⟩, p := 177473, hp := Block16128.hp177473, r := 113003, t := 176951, hrt := by decide, hc1 := Block16128.hc1177473, hpExp := Block16128.hpExp177473, ht := by decide },
  { original := ⟨16219, by norm_num⟩, p := 177473, hp := Block16128.hp177473, r := 154494, t := 147870, hrt := by decide, hc1 := Block16128.hc1177473, hpExp := Block16128.hpExp177473, ht := by decide },
  { original := ⟨16220, by norm_num⟩, p := 177481, hp := Block16128.hp177481, r := 123364, t := 63501, hrt := by decide, hc1 := Block16128.hc1177481, hpExp := Block16128.hpExp177481, ht := by decide },
  { original := ⟨16221, by norm_num⟩, p := 177481, hp := Block16128.hp177481, r := 126757, t := 162989, hrt := by decide, hc1 := Block16128.hc1177481, hpExp := Block16128.hpExp177481, ht := by decide },
  { original := ⟨16222, by norm_num⟩, p := 177481, hp := Block16128.hp177481, r := 148780, t := 128472, hrt := by decide, hc1 := Block16128.hc1177481, hpExp := Block16128.hpExp177481, ht := by decide },
  { original := ⟨16223, by norm_num⟩, p := 177493, hp := Block16128.hp177493, r := 6575, t := 32253, hrt := by decide, hc1 := Block16128.hc1177493, hpExp := Block16128.hpExp177493, ht := by decide },
  { original := ⟨16224, by norm_num⟩, p := 177539, hp := Block16128.hp177539, r := 40463, t := 22439, hrt := by decide, hc1 := Block16128.hc1177539, hpExp := Block16128.hpExp177539, ht := by decide },
  { original := ⟨16225, by norm_num⟩, p := 177589, hp := Block16128.hp177589, r := 38550, t := 100341, hrt := by decide, hc1 := Block16128.hc1177589, hpExp := Block16128.hpExp177589, ht := by decide },
  { original := ⟨16226, by norm_num⟩, p := 177589, hp := Block16128.hp177589, r := 82359, t := 39709, hrt := by decide, hc1 := Block16128.hc1177589, hpExp := Block16128.hpExp177589, ht := by decide },
  { original := ⟨16227, by norm_num⟩, p := 177589, hp := Block16128.hp177589, r := 96293, t := 37539, hrt := by decide, hc1 := Block16128.hc1177589, hpExp := Block16128.hpExp177589, ht := by decide },
  { original := ⟨16228, by norm_num⟩, p := 177623, hp := Block16128.hp177623, r := 6644, t := 143365, hrt := by decide, hc1 := Block16128.hc1177623, hpExp := Block16128.hpExp177623, ht := by decide },
  { original := ⟨16229, by norm_num⟩, p := 177647, hp := Block16128.hp177647, r := 65079, t := 25743, hrt := by decide, hc1 := Block16128.hc1177647, hpExp := Block16128.hpExp177647, ht := by decide },
  { original := ⟨16230, by norm_num⟩, p := 177647, hp := Block16128.hp177647, r := 104049, t := 11654, hrt := by decide, hc1 := Block16128.hc1177647, hpExp := Block16128.hpExp177647, ht := by decide },
  { original := ⟨16231, by norm_num⟩, p := 177647, hp := Block16128.hp177647, r := 175708, t := 140250, hrt := by decide, hc1 := Block16128.hc1177647, hpExp := Block16128.hpExp177647, ht := by decide },
  { original := ⟨16232, by norm_num⟩, p := 177677, hp := Block16128.hp177677, r := 12872, t := 3517, hrt := by decide, hc1 := Block16128.hc1177677, hpExp := Block16128.hpExp177677, ht := by decide },
  { original := ⟨16233, by norm_num⟩, p := 177679, hp := Block16128.hp177679, r := 25108, t := 1090, hrt := by decide, hc1 := Block16128.hc1177679, hpExp := Block16128.hpExp177679, ht := by decide },
  { original := ⟨16234, by norm_num⟩, p := 177691, hp := Block16128.hp177691, r := 10534, t := 65251, hrt := by decide, hc1 := Block16128.hc1177691, hpExp := Block16128.hpExp177691, ht := by decide },
  { original := ⟨16235, by norm_num⟩, p := 177691, hp := Block16128.hp177691, r := 94516, t := 12163, hrt := by decide, hc1 := Block16128.hc1177691, hpExp := Block16128.hpExp177691, ht := by decide },
  { original := ⟨16236, by norm_num⟩, p := 177691, hp := Block16128.hp177691, r := 155911, t := 100277, hrt := by decide, hc1 := Block16128.hc1177691, hpExp := Block16128.hpExp177691, ht := by decide },
  { original := ⟨16237, by norm_num⟩, p := 177739, hp := Block16128.hp177739, r := 163625, t := 50938, hrt := by decide, hc1 := Block16128.hc1177739, hpExp := Block16128.hpExp177739, ht := by decide },
  { original := ⟨16238, by norm_num⟩, p := 177743, hp := Block16128.hp177743, r := 3169, t := 123818, hrt := by decide, hc1 := Block16128.hc1177743, hpExp := Block16128.hpExp177743, ht := by decide },
  { original := ⟨16239, by norm_num⟩, p := 177743, hp := Block16128.hp177743, r := 28699, t := 42068, hrt := by decide, hc1 := Block16128.hc1177743, hpExp := Block16128.hpExp177743, ht := by decide },
  { original := ⟨16240, by norm_num⟩, p := 177743, hp := Block16128.hp177743, r := 83662, t := 11857, hrt := by decide, hc1 := Block16128.hc1177743, hpExp := Block16128.hpExp177743, ht := by decide },
  { original := ⟨16241, by norm_num⟩, p := 177761, hp := Block16128.hp177761, r := 156414, t := 158753, hrt := by decide, hc1 := Block16128.hc1177761, hpExp := Block16128.hpExp177761, ht := by decide },
  { original := ⟨16242, by norm_num⟩, p := 177763, hp := Block16128.hp177763, r := 88340, t := 98914, hrt := by decide, hc1 := Block16128.hc1177763, hpExp := Block16128.hpExp177763, ht := by decide },
  { original := ⟨16243, by norm_num⟩, p := 177791, hp := Block16128.hp177791, r := 153620, t := 44413, hrt := by decide, hc1 := Block16128.hc1177791, hpExp := Block16128.hpExp177791, ht := by decide },
  { original := ⟨16244, by norm_num⟩, p := 177839, hp := Block16128.hp177839, r := 82098, t := 139666, hrt := by decide, hc1 := Block16128.hc1177839, hpExp := Block16128.hpExp177839, ht := by decide },
  { original := ⟨16245, by norm_num⟩, p := 177883, hp := Block16128.hp177883, r := 18789, t := 146639, hrt := by decide, hc1 := Block16128.hc1177883, hpExp := Block16128.hpExp177883, ht := by decide },
  { original := ⟨16246, by norm_num⟩, p := 177887, hp := Block16128.hp177887, r := 61164, t := 8744, hrt := by decide, hc1 := Block16128.hc1177887, hpExp := Block16128.hpExp177887, ht := by decide },
  { original := ⟨16247, by norm_num⟩, p := 177893, hp := Block16128.hp177893, r := 143781, t := 114891, hrt := by decide, hc1 := Block16128.hc1177893, hpExp := Block16128.hpExp177893, ht := by decide },
  { original := ⟨16248, by norm_num⟩, p := 177907, hp := Block16128.hp177907, r := 79900, t := 143152, hrt := by decide, hc1 := Block16128.hc1177907, hpExp := Block16128.hpExp177907, ht := by decide },
  { original := ⟨16249, by norm_num⟩, p := 177913, hp := Block16128.hp177913, r := 2345, t := 39808, hrt := by decide, hc1 := Block16128.hc1177913, hpExp := Block16128.hpExp177913, ht := by decide },
  { original := ⟨16250, by norm_num⟩, p := 177917, hp := Block16128.hp177917, r := 159951, t := 172672, hrt := by decide, hc1 := Block16128.hc1177917, hpExp := Block16128.hpExp177917, ht := by decide },
  { original := ⟨16251, by norm_num⟩, p := 177929, hp := Block16128.hp177929, r := 38089, t := 145820, hrt := by decide, hc1 := Block16128.hc1177929, hpExp := Block16128.hpExp177929, ht := by decide },
  { original := ⟨16252, by norm_num⟩, p := 177949, hp := Block16128.hp177949, r := 78293, t := 96732, hrt := by decide, hc1 := Block16128.hc1177949, hpExp := Block16128.hpExp177949, ht := by decide },
  { original := ⟨16253, by norm_num⟩, p := 177949, hp := Block16128.hp177949, r := 153755, t := 16589, hrt := by decide, hc1 := Block16128.hc1177949, hpExp := Block16128.hpExp177949, ht := by decide },
  { original := ⟨16254, by norm_num⟩, p := 177949, hp := Block16128.hp177949, r := 160166, t := 64628, hrt := by decide, hc1 := Block16128.hc1177949, hpExp := Block16128.hpExp177949, ht := by decide },
  { original := ⟨16255, by norm_num⟩, p := 178001, hp := Block16128.hp178001, r := 114472, t := 149117, hrt := by decide, hc1 := Block16128.hc1178001, hpExp := Block16128.hpExp178001, ht := by decide },
  { original := ⟨16256, by norm_num⟩, p := 178021, hp := Block16128.hp178021, r := 114415, t := 11559, hrt := by decide, hc1 := Block16128.hc1178021, hpExp := Block16128.hpExp178021, ht := by decide },
  { original := ⟨16257, by norm_num⟩, p := 178067, hp := Block16128.hp178067, r := 28832, t := 170310, hrt := by decide, hc1 := Block16128.hc1178067, hpExp := Block16128.hpExp178067, ht := by decide },
  { original := ⟨16258, by norm_num⟩, p := 178091, hp := Block16128.hp178091, r := 31344, t := 174339, hrt := by decide, hc1 := Block16128.hc1178091, hpExp := Block16128.hpExp178091, ht := by decide },
  { original := ⟨16259, by norm_num⟩, p := 178091, hp := Block16128.hp178091, r := 45013, t := 158027, hrt := by decide, hc1 := Block16128.hc1178091, hpExp := Block16128.hpExp178091, ht := by decide },
  { original := ⟨16260, by norm_num⟩, p := 178091, hp := Block16128.hp178091, r := 156026, t := 23816, hrt := by decide, hc1 := Block16128.hc1178091, hpExp := Block16128.hpExp178091, ht := by decide },
  { original := ⟨16261, by norm_num⟩, p := 178093, hp := Block16128.hp178093, r := 7613, t := 49526, hrt := by decide, hc1 := Block16128.hc1178093, hpExp := Block16128.hpExp178093, ht := by decide },
  { original := ⟨16262, by norm_num⟩, p := 178093, hp := Block16128.hp178093, r := 13952, t := 113323, hrt := by decide, hc1 := Block16128.hc1178093, hpExp := Block16128.hpExp178093, ht := by decide },
  { original := ⟨16263, by norm_num⟩, p := 178093, hp := Block16128.hp178093, r := 130145, t := 15244, hrt := by decide, hc1 := Block16128.hc1178093, hpExp := Block16128.hpExp178093, ht := by decide },
  { original := ⟨16264, by norm_num⟩, p := 178117, hp := Block16128.hp178117, r := 52268, t := 113980, hrt := by decide, hc1 := Block16128.hc1178117, hpExp := Block16128.hpExp178117, ht := by decide },
  { original := ⟨16265, by norm_num⟩, p := 178127, hp := Block16128.hp178127, r := 36651, t := 96831, hrt := by decide, hc1 := Block16128.hc1178127, hpExp := Block16128.hpExp178127, ht := by decide },
  { original := ⟨16266, by norm_num⟩, p := 178141, hp := Block16128.hp178141, r := 155725, t := 21316, hrt := by decide, hc1 := Block16128.hc1178141, hpExp := Block16128.hpExp178141, ht := by decide },
  { original := ⟨16267, by norm_num⟩, p := 178151, hp := Block16128.hp178151, r := 116025, t := 113488, hrt := by decide, hc1 := Block16128.hc1178151, hpExp := Block16128.hpExp178151, ht := by decide },
  { original := ⟨16268, by norm_num⟩, p := 178169, hp := Block16128.hp178169, r := 5234, t := 96272, hrt := by decide, hc1 := Block16128.hc1178169, hpExp := Block16128.hpExp178169, ht := by decide },
  { original := ⟨16269, by norm_num⟩, p := 178183, hp := Block16128.hp178183, r := 153291, t := 173653, hrt := by decide, hc1 := Block16128.hc1178183, hpExp := Block16128.hpExp178183, ht := by decide },
  { original := ⟨16270, by norm_num⟩, p := 178247, hp := Block16128.hp178247, r := 32913, t := 169031, hrt := by decide, hc1 := Block16128.hc1178247, hpExp := Block16128.hpExp178247, ht := by decide },
  { original := ⟨16271, by norm_num⟩, p := 178247, hp := Block16128.hp178247, r := 50838, t := 71276, hrt := by decide, hc1 := Block16128.hc1178247, hpExp := Block16128.hpExp178247, ht := by decide },
  { original := ⟨16272, by norm_num⟩, p := 178247, hp := Block16128.hp178247, r := 52121, t := 116187, hrt := by decide, hc1 := Block16128.hc1178247, hpExp := Block16128.hpExp178247, ht := by decide },
  { original := ⟨16273, by norm_num⟩, p := 178259, hp := Block16128.hp178259, r := 62407, t := 6757, hrt := by decide, hc1 := Block16128.hc1178259, hpExp := Block16128.hpExp178259, ht := by decide },
  { original := ⟨16274, by norm_num⟩, p := 178259, hp := Block16128.hp178259, r := 125119, t := 24385, hrt := by decide, hc1 := Block16128.hc1178259, hpExp := Block16128.hpExp178259, ht := by decide },
  { original := ⟨16275, by norm_num⟩, p := 178259, hp := Block16128.hp178259, r := 168940, t := 147117, hrt := by decide, hc1 := Block16128.hc1178259, hpExp := Block16128.hpExp178259, ht := by decide },
  { original := ⟨16276, by norm_num⟩, p := 178307, hp := Block16128.hp178307, r := 163961, t := 115961, hrt := by decide, hc1 := Block16128.hc1178307, hpExp := Block16128.hpExp178307, ht := by decide },
  { original := ⟨16277, by norm_num⟩, p := 178327, hp := Block16128.hp178327, r := 127497, t := 86870, hrt := by decide, hc1 := Block16128.hc1178327, hpExp := Block16128.hpExp178327, ht := by decide },
  { original := ⟨16278, by norm_num⟩, p := 178333, hp := Block16128.hp178333, r := 64879, t := 59912, hrt := by decide, hc1 := Block16128.hc1178333, hpExp := Block16128.hpExp178333, ht := by decide },
  { original := ⟨16279, by norm_num⟩, p := 178349, hp := Block16128.hp178349, r := 3835, t := 168319, hrt := by decide, hc1 := Block16128.hc1178349, hpExp := Block16128.hpExp178349, ht := by decide },
  { original := ⟨16280, by norm_num⟩, p := 178351, hp := Block16128.hp178351, r := 298, t := 49410, hrt := by decide, hc1 := Block16128.hc1178351, hpExp := Block16128.hpExp178351, ht := by decide },
  { original := ⟨16281, by norm_num⟩, p := 178351, hp := Block16128.hp178351, r := 122142, t := 5584, hrt := by decide, hc1 := Block16128.hc1178351, hpExp := Block16128.hpExp178351, ht := by decide },
  { original := ⟨16282, by norm_num⟩, p := 178351, hp := Block16128.hp178351, r := 131319, t := 123357, hrt := by decide, hc1 := Block16128.hc1178351, hpExp := Block16128.hpExp178351, ht := by decide },
  { original := ⟨16283, by norm_num⟩, p := 178397, hp := Block16128.hp178397, r := 70848, t := 51410, hrt := by decide, hc1 := Block16128.hc1178397, hpExp := Block16128.hpExp178397, ht := by decide },
  { original := ⟨16284, by norm_num⟩, p := 178397, hp := Block16128.hp178397, r := 88707, t := 148376, hrt := by decide, hc1 := Block16128.hc1178397, hpExp := Block16128.hpExp178397, ht := by decide },
  { original := ⟨16285, by norm_num⟩, p := 178397, hp := Block16128.hp178397, r := 171851, t := 157008, hrt := by decide, hc1 := Block16128.hc1178397, hpExp := Block16128.hpExp178397, ht := by decide },
  { original := ⟨16286, by norm_num⟩, p := 178417, hp := Block16128.hp178417, r := 42816, t := 81639, hrt := by decide, hc1 := Block16128.hc1178417, hpExp := Block16128.hpExp178417, ht := by decide },
  { original := ⟨16287, by norm_num⟩, p := 178439, hp := Block16128.hp178439, r := 178435, t := 142339, hrt := by decide, hc1 := Block16128.hc1178439, hpExp := Block16128.hpExp178439, ht := by decide },
  { original := ⟨16288, by norm_num⟩, p := 178447, hp := Block16128.hp178447, r := 140008, t := 114002, hrt := by decide, hc1 := Block16128.hc1178447, hpExp := Block16128.hpExp178447, ht := by decide },
  { original := ⟨16289, by norm_num⟩, p := 178469, hp := Block16128.hp178469, r := 1134, t := 65399, hrt := by decide, hc1 := Block16128.hc1178469, hpExp := Block16128.hpExp178469, ht := by decide },
  { original := ⟨16290, by norm_num⟩, p := 178481, hp := Block16128.hp178481, r := 37303, t := 144116, hrt := by decide, hc1 := Block16128.hc1178481, hpExp := Block16128.hpExp178481, ht := by decide },
  { original := ⟨16291, by norm_num⟩, p := 178487, hp := Block16128.hp178487, r := 42176, t := 172478, hrt := by decide, hc1 := Block16128.hc1178487, hpExp := Block16128.hpExp178487, ht := by decide },
  { original := ⟨16292, by norm_num⟩, p := 178489, hp := Block16128.hp178489, r := 4209, t := 43756, hrt := by decide, hc1 := Block16128.hc1178489, hpExp := Block16128.hpExp178489, ht := by decide },
  { original := ⟨16293, by norm_num⟩, p := 178501, hp := Block16128.hp178501, r := 153672, t := 60537, hrt := by decide, hc1 := Block16128.hc1178501, hpExp := Block16128.hpExp178501, ht := by decide },
  { original := ⟨16294, by norm_num⟩, p := 178513, hp := Block16128.hp178513, r := 7041, t := 78707, hrt := by decide, hc1 := Block16128.hc1178513, hpExp := Block16128.hpExp178513, ht := by decide },
  { original := ⟨16295, by norm_num⟩, p := 178513, hp := Block16128.hp178513, r := 27087, t := 64720, hrt := by decide, hc1 := Block16128.hc1178513, hpExp := Block16128.hpExp178513, ht := by decide },
  { original := ⟨16296, by norm_num⟩, p := 178513, hp := Block16128.hp178513, r := 176574, t := 35086, hrt := by decide, hc1 := Block16128.hc1178513, hpExp := Block16128.hpExp178513, ht := by decide },
  { original := ⟨16297, by norm_num⟩, p := 178561, hp := Block16128.hp178561, r := 98981, t := 56793, hrt := by decide, hc1 := Block16128.hc1178561, hpExp := Block16128.hpExp178561, ht := by decide },
  { original := ⟨16298, by norm_num⟩, p := 178597, hp := Block16128.hp178597, r := 151675, t := 23765, hrt := by decide, hc1 := Block16128.hc1178597, hpExp := Block16128.hpExp178597, ht := by decide },
  { original := ⟨16299, by norm_num⟩, p := 178603, hp := Block16128.hp178603, r := 31881, t := 55556, hrt := by decide, hc1 := Block16128.hc1178603, hpExp := Block16128.hpExp178603, ht := by decide },
  { original := ⟨16300, by norm_num⟩, p := 178603, hp := Block16128.hp178603, r := 112366, t := 49196, hrt := by decide, hc1 := Block16128.hc1178603, hpExp := Block16128.hpExp178603, ht := by decide },
  { original := ⟨16301, by norm_num⟩, p := 178603, hp := Block16128.hp178603, r := 161638, t := 73851, hrt := by decide, hc1 := Block16128.hc1178603, hpExp := Block16128.hpExp178603, ht := by decide },
  { original := ⟨16302, by norm_num⟩, p := 178621, hp := Block16128.hp178621, r := 52334, t := 120617, hrt := by decide, hc1 := Block16128.hc1178621, hpExp := Block16128.hpExp178621, ht := by decide },
  { original := ⟨16303, by norm_num⟩, p := 178643, hp := Block16128.hp178643, r := 64704, t := 11684, hrt := by decide, hc1 := Block16128.hc1178643, hpExp := Block16128.hpExp178643, ht := by decide },
  { original := ⟨16304, by norm_num⟩, p := 178691, hp := Block16128.hp178691, r := 93289, t := 98086, hrt := by decide, hc1 := Block16128.hc1178691, hpExp := Block16128.hpExp178691, ht := by decide },
  { original := ⟨16305, by norm_num⟩, p := 178693, hp := Block16128.hp178693, r := 161384, t := 83482, hrt := by decide, hc1 := Block16128.hc1178693, hpExp := Block16128.hpExp178693, ht := by decide },
  { original := ⟨16306, by norm_num⟩, p := 178697, hp := Block16128.hp178697, r := 98361, t := 75233, hrt := by decide, hc1 := Block16128.hc1178697, hpExp := Block16128.hpExp178697, ht := by decide },
  { original := ⟨16307, by norm_num⟩, p := 178753, hp := Block16128.hp178753, r := 110134, t := 54658, hrt := by decide, hc1 := Block16128.hc1178753, hpExp := Block16128.hpExp178753, ht := by decide },
  { original := ⟨16308, by norm_num⟩, p := 178757, hp := Block16128.hp178757, r := 36976, t := 124464, hrt := by decide, hc1 := Block16128.hc1178757, hpExp := Block16128.hpExp178757, ht := by decide },
  { original := ⟨16309, by norm_num⟩, p := 178757, hp := Block16128.hp178757, r := 41922, t := 165938, hrt := by decide, hc1 := Block16128.hc1178757, hpExp := Block16128.hpExp178757, ht := by decide },
  { original := ⟨16310, by norm_num⟩, p := 178757, hp := Block16128.hp178757, r := 88159, t := 67112, hrt := by decide, hc1 := Block16128.hc1178757, hpExp := Block16128.hpExp178757, ht := by decide },
  { original := ⟨16311, by norm_num⟩, p := 178781, hp := Block16128.hp178781, r := 67967, t := 143611, hrt := by decide, hc1 := Block16128.hc1178781, hpExp := Block16128.hpExp178781, ht := by decide },
  { original := ⟨16312, by norm_num⟩, p := 178793, hp := Block16128.hp178793, r := 937, t := 62118, hrt := by decide, hc1 := Block16128.hc1178793, hpExp := Block16128.hpExp178793, ht := by decide },
  { original := ⟨16313, by norm_num⟩, p := 178793, hp := Block16128.hp178793, r := 66204, t := 28876, hrt := by decide, hc1 := Block16128.hc1178793, hpExp := Block16128.hpExp178793, ht := by decide },
  { original := ⟨16314, by norm_num⟩, p := 178793, hp := Block16128.hp178793, r := 172288, t := 87799, hrt := by decide, hc1 := Block16128.hc1178793, hpExp := Block16128.hpExp178793, ht := by decide },
  { original := ⟨16315, by norm_num⟩, p := 178799, hp := Block16128.hp178799, r := 29921, t := 137275, hrt := by decide, hc1 := Block16128.hc1178799, hpExp := Block16128.hpExp178799, ht := by decide },
  { original := ⟨16316, by norm_num⟩, p := 178799, hp := Block16128.hp178799, r := 89450, t := 90255, hrt := by decide, hc1 := Block16128.hc1178799, hpExp := Block16128.hpExp178799, ht := by decide },
  { original := ⟨16317, by norm_num⟩, p := 178799, hp := Block16128.hp178799, r := 164467, t := 130068, hrt := by decide, hc1 := Block16128.hc1178799, hpExp := Block16128.hpExp178799, ht := by decide },
  { original := ⟨16318, by norm_num⟩, p := 178807, hp := Block16128.hp178807, r := 1814, t := 120304, hrt := by decide, hc1 := Block16128.hc1178807, hpExp := Block16128.hpExp178807, ht := by decide },
  { original := ⟨16319, by norm_num⟩, p := 178807, hp := Block16128.hp178807, r := 41997, t := 137811, hrt := by decide, hc1 := Block16128.hc1178807, hpExp := Block16128.hpExp178807, ht := by decide },
  { original := ⟨16320, by norm_num⟩, p := 178807, hp := Block16128.hp178807, r := 91085, t := 99499, hrt := by decide, hc1 := Block16128.hc1178807, hpExp := Block16128.hpExp178807, ht := by decide },
  { original := ⟨16321, by norm_num⟩, p := 178813, hp := Block16128.hp178813, r := 52545, t := 141863, hrt := by decide, hc1 := Block16128.hc1178813, hpExp := Block16128.hpExp178813, ht := by decide },
  { original := ⟨16322, by norm_num⟩, p := 178831, hp := Block16128.hp178831, r := 22817, t := 53401, hrt := by decide, hc1 := Block16128.hc1178831, hpExp := Block16128.hpExp178831, ht := by decide },
  { original := ⟨16323, by norm_num⟩, p := 178831, hp := Block16128.hp178831, r := 120134, t := 17703, hrt := by decide, hc1 := Block16128.hc1178831, hpExp := Block16128.hpExp178831, ht := by decide },
  { original := ⟨16324, by norm_num⟩, p := 178831, hp := Block16128.hp178831, r := 177916, t := 107727, hrt := by decide, hc1 := Block16128.hc1178831, hpExp := Block16128.hpExp178831, ht := by decide },
  { original := ⟨16325, by norm_num⟩, p := 178853, hp := Block16128.hp178853, r := 116082, t := 78000, hrt := by decide, hc1 := Block16128.hc1178853, hpExp := Block16128.hpExp178853, ht := by decide },
  { original := ⟨16326, by norm_num⟩, p := 178873, hp := Block16128.hp178873, r := 101439, t := 167596, hrt := by decide, hc1 := Block16128.hc1178873, hpExp := Block16128.hpExp178873, ht := by decide },
  { original := ⟨16327, by norm_num⟩, p := 178877, hp := Block16128.hp178877, r := 57043, t := 113719, hrt := by decide, hc1 := Block16128.hc1178877, hpExp := Block16128.hpExp178877, ht := by decide },
  { original := ⟨16328, by norm_num⟩, p := 178877, hp := Block16128.hp178877, r := 73331, t := 18913, hrt := by decide, hc1 := Block16128.hc1178877, hpExp := Block16128.hpExp178877, ht := by decide },
  { original := ⟨16329, by norm_num⟩, p := 178877, hp := Block16128.hp178877, r := 171117, t := 46245, hrt := by decide, hc1 := Block16128.hc1178877, hpExp := Block16128.hpExp178877, ht := by decide },
  { original := ⟨16330, by norm_num⟩, p := 178897, hp := Block16128.hp178897, r := 100908, t := 22387, hrt := by decide, hc1 := Block16128.hc1178897, hpExp := Block16128.hpExp178897, ht := by decide },
  { original := ⟨16331, by norm_num⟩, p := 178903, hp := Block16128.hp178903, r := 19405, t := 11873, hrt := by decide, hc1 := Block16128.hc1178903, hpExp := Block16128.hpExp178903, ht := by decide },
  { original := ⟨16332, by norm_num⟩, p := 178907, hp := Block16128.hp178907, r := 86005, t := 170719, hrt := by decide, hc1 := Block16128.hc1178907, hpExp := Block16128.hpExp178907, ht := by decide },
  { original := ⟨16333, by norm_num⟩, p := 178909, hp := Block16128.hp178909, r := 26655, t := 177831, hrt := by decide, hc1 := Block16128.hc1178909, hpExp := Block16128.hpExp178909, ht := by decide },
  { original := ⟨16334, by norm_num⟩, p := 178931, hp := Block16128.hp178931, r := 59622, t := 131590, hrt := by decide, hc1 := Block16128.hc1178931, hpExp := Block16128.hpExp178931, ht := by decide },
  { original := ⟨16335, by norm_num⟩, p := 178931, hp := Block16128.hp178931, r := 148167, t := 63044, hrt := by decide, hc1 := Block16128.hc1178931, hpExp := Block16128.hpExp178931, ht := by decide },
  { original := ⟨16336, by norm_num⟩, p := 178931, hp := Block16128.hp178931, r := 171001, t := 163228, hrt := by decide, hc1 := Block16128.hc1178931, hpExp := Block16128.hpExp178931, ht := by decide },
  { original := ⟨16337, by norm_num⟩, p := 178933, hp := Block16128.hp178933, r := 176654, t := 77040, hrt := by decide, hc1 := Block16128.hc1178933, hpExp := Block16128.hpExp178933, ht := by decide },
  { original := ⟨16338, by norm_num⟩, p := 178939, hp := Block16128.hp178939, r := 2537, t := 111078, hrt := by decide, hc1 := Block16128.hc1178939, hpExp := Block16128.hpExp178939, ht := by decide },
  { original := ⟨16339, by norm_num⟩, p := 178939, hp := Block16128.hp178939, r := 127471, t := 158049, hrt := by decide, hc1 := Block16128.hc1178939, hpExp := Block16128.hpExp178939, ht := by decide },
  { original := ⟨16340, by norm_num⟩, p := 178939, hp := Block16128.hp178939, r := 134841, t := 88751, hrt := by decide, hc1 := Block16128.hc1178939, hpExp := Block16128.hpExp178939, ht := by decide },
  { original := ⟨16341, by norm_num⟩, p := 178951, hp := Block16128.hp178951, r := 44729, t := 18255, hrt := by decide, hc1 := Block16128.hc1178951, hpExp := Block16128.hpExp178951, ht := by decide },
  { original := ⟨16342, by norm_num⟩, p := 179029, hp := Block16128.hp179029, r := 55386, t := 62329, hrt := by decide, hc1 := Block16128.hc1179029, hpExp := Block16128.hpExp179029, ht := by decide },
  { original := ⟨16343, by norm_num⟩, p := 179051, hp := Block16128.hp179051, r := 91326, t := 40625, hrt := by decide, hc1 := Block16128.hc1179051, hpExp := Block16128.hpExp179051, ht := by decide },
  { original := ⟨16344, by norm_num⟩, p := 179051, hp := Block16128.hp179051, r := 168136, t := 141701, hrt := by decide, hc1 := Block16128.hc1179051, hpExp := Block16128.hpExp179051, ht := by decide },
  { original := ⟨16345, by norm_num⟩, p := 179051, hp := Block16128.hp179051, r := 175788, t := 175776, hrt := by decide, hc1 := Block16128.hc1179051, hpExp := Block16128.hpExp179051, ht := by decide },
  { original := ⟨16346, by norm_num⟩, p := 179057, hp := Block16128.hp179057, r := 63911, t := 29924, hrt := by decide, hc1 := Block16128.hc1179057, hpExp := Block16128.hpExp179057, ht := by decide },
  { original := ⟨16347, by norm_num⟩, p := 179111, hp := Block16128.hp179111, r := 151888, t := 124142, hrt := by decide, hc1 := Block16128.hc1179111, hpExp := Block16128.hpExp179111, ht := by decide },
  { original := ⟨16348, by norm_num⟩, p := 179143, hp := Block16128.hp179143, r := 39883, t := 89629, hrt := by decide, hc1 := Block16128.hc1179143, hpExp := Block16128.hpExp179143, ht := by decide },
  { original := ⟨16349, by norm_num⟩, p := 179143, hp := Block16128.hp179143, r := 130223, t := 113302, hrt := by decide, hc1 := Block16128.hc1179143, hpExp := Block16128.hpExp179143, ht := by decide },
  { original := ⟨16350, by norm_num⟩, p := 179143, hp := Block16128.hp179143, r := 169323, t := 155355, hrt := by decide, hc1 := Block16128.hc1179143, hpExp := Block16128.hpExp179143, ht := by decide },
  { original := ⟨16351, by norm_num⟩, p := 179161, hp := Block16128.hp179161, r := 120795, t := 147216, hrt := by decide, hc1 := Block16128.hc1179161, hpExp := Block16128.hpExp179161, ht := by decide },
  { original := ⟨16352, by norm_num⟩, p := 179173, hp := Block16128.hp179173, r := 6818, t := 3487, hrt := by decide, hc1 := Block16128.hc1179173, hpExp := Block16128.hpExp179173, ht := by decide },
  { original := ⟨16353, by norm_num⟩, p := 179173, hp := Block16128.hp179173, r := 13443, t := 108308, hrt := by decide, hc1 := Block16128.hc1179173, hpExp := Block16128.hpExp179173, ht := by decide },
  { original := ⟨16354, by norm_num⟩, p := 179173, hp := Block16128.hp179173, r := 42976, t := 67378, hrt := by decide, hc1 := Block16128.hc1179173, hpExp := Block16128.hpExp179173, ht := by decide },
  { original := ⟨16355, by norm_num⟩, p := 179209, hp := Block16128.hp179209, r := 69815, t := 108282, hrt := by decide, hc1 := Block16128.hc1179209, hpExp := Block16128.hpExp179209, ht := by decide },
  { original := ⟨16356, by norm_num⟩, p := 179233, hp := Block16128.hp179233, r := 74897, t := 4542, hrt := by decide, hc1 := Block16128.hc1179233, hpExp := Block16128.hpExp179233, ht := by decide },
  { original := ⟨16357, by norm_num⟩, p := 179261, hp := Block16128.hp179261, r := 123940, t := 3009, hrt := by decide, hc1 := Block16128.hc1179261, hpExp := Block16128.hpExp179261, ht := by decide },
  { original := ⟨16358, by norm_num⟩, p := 179317, hp := Block16128.hp179317, r := 160104, t := 87883, hrt := by decide, hc1 := Block16128.hc1179317, hpExp := Block16128.hpExp179317, ht := by decide },
  { original := ⟨16359, by norm_num⟩, p := 179321, hp := Block16128.hp179321, r := 165973, t := 11206, hrt := by decide, hc1 := Block16128.hc1179321, hpExp := Block16128.hpExp179321, ht := by decide },
  { original := ⟨16360, by norm_num⟩, p := 179351, hp := Block16128.hp179351, r := 38427, t := 100127, hrt := by decide, hc1 := Block16128.hc1179351, hpExp := Block16128.hpExp179351, ht := by decide },
  { original := ⟨16361, by norm_num⟩, p := 179357, hp := Block16128.hp179357, r := 21911, t := 176186, hrt := by decide, hc1 := Block16128.hc1179357, hpExp := Block16128.hpExp179357, ht := by decide },
  { original := ⟨16362, by norm_num⟩, p := 179369, hp := Block16128.hp179369, r := 161348, t := 87721, hrt := by decide, hc1 := Block16128.hc1179369, hpExp := Block16128.hpExp179369, ht := by decide },
  { original := ⟨16363, by norm_num⟩, p := 179383, hp := Block16128.hp179383, r := 47360, t := 126980, hrt := by decide, hc1 := Block16128.hc1179383, hpExp := Block16128.hpExp179383, ht := by decide },
  { original := ⟨16364, by norm_num⟩, p := 179411, hp := Block16128.hp179411, r := 10457, t := 37649, hrt := by decide, hc1 := Block16128.hc1179411, hpExp := Block16128.hpExp179411, ht := by decide },
  { original := ⟨16365, by norm_num⟩, p := 179411, hp := Block16128.hp179411, r := 16191, t := 81255, hrt := by decide, hc1 := Block16128.hc1179411, hpExp := Block16128.hpExp179411, ht := by decide },
  { original := ⟨16366, by norm_num⟩, p := 179411, hp := Block16128.hp179411, r := 67616, t := 60507, hrt := by decide, hc1 := Block16128.hc1179411, hpExp := Block16128.hpExp179411, ht := by decide },
  { original := ⟨16367, by norm_num⟩, p := 179453, hp := Block16128.hp179453, r := 29773, t := 22169, hrt := by decide, hc1 := Block16128.hc1179453, hpExp := Block16128.hpExp179453, ht := by decide },
  { original := ⟨16368, by norm_num⟩, p := 179471, hp := Block16128.hp179471, r := 4849, t := 3145, hrt := by decide, hc1 := Block16128.hc1179471, hpExp := Block16128.hpExp179471, ht := by decide },
  { original := ⟨16369, by norm_num⟩, p := 179471, hp := Block16128.hp179471, r := 20713, t := 125302, hrt := by decide, hc1 := Block16128.hc1179471, hpExp := Block16128.hpExp179471, ht := by decide },
  { original := ⟨16370, by norm_num⟩, p := 179471, hp := Block16128.hp179471, r := 41404, t := 51024, hrt := by decide, hc1 := Block16128.hc1179471, hpExp := Block16128.hpExp179471, ht := by decide },
  { original := ⟨16371, by norm_num⟩, p := 179479, hp := Block16128.hp179479, r := 61897, t := 73493, hrt := by decide, hc1 := Block16128.hc1179479, hpExp := Block16128.hpExp179479, ht := by decide },
  { original := ⟨16372, by norm_num⟩, p := 179483, hp := Block16128.hp179483, r := 66296, t := 172850, hrt := by decide, hc1 := Block16128.hc1179483, hpExp := Block16128.hpExp179483, ht := by decide },
  { original := ⟨16373, by norm_num⟩, p := 179497, hp := Block16128.hp179497, r := 131159, t := 107762, hrt := by decide, hc1 := Block16128.hc1179497, hpExp := Block16128.hpExp179497, ht := by decide },
  { original := ⟨16374, by norm_num⟩, p := 179519, hp := Block16128.hp179519, r := 85307, t := 76705, hrt := by decide, hc1 := Block16128.hc1179519, hpExp := Block16128.hpExp179519, ht := by decide },
  { original := ⟨16375, by norm_num⟩, p := 179549, hp := Block16128.hp179549, r := 77345, t := 104105, hrt := by decide, hc1 := Block16128.hc1179549, hpExp := Block16128.hpExp179549, ht := by decide },
  { original := ⟨16376, by norm_num⟩, p := 179563, hp := Block16128.hp179563, r := 7694, t := 25672, hrt := by decide, hc1 := Block16128.hc1179563, hpExp := Block16128.hpExp179563, ht := by decide },
  { original := ⟨16377, by norm_num⟩, p := 179573, hp := Block16128.hp179573, r := 100058, t := 168154, hrt := by decide, hc1 := Block16128.hc1179573, hpExp := Block16128.hpExp179573, ht := by decide },
  { original := ⟨16378, by norm_num⟩, p := 179573, hp := Block16128.hp179573, r := 100618, t := 18120, hrt := by decide, hc1 := Block16128.hc1179573, hpExp := Block16128.hpExp179573, ht := by decide },
  { original := ⟨16379, by norm_num⟩, p := 179573, hp := Block16128.hp179573, r := 114470, t := 172872, hrt := by decide, hc1 := Block16128.hc1179573, hpExp := Block16128.hpExp179573, ht := by decide },
  { original := ⟨16380, by norm_num⟩, p := 179591, hp := Block16128.hp179591, r := 3659, t := 167932, hrt := by decide, hc1 := Block16128.hc1179591, hpExp := Block16128.hpExp179591, ht := by decide },
  { original := ⟨16381, by norm_num⟩, p := 179633, hp := Block16128.hp179633, r := 25373, t := 60651, hrt := by decide, hc1 := Block16128.hc1179633, hpExp := Block16128.hpExp179633, ht := by decide },
  { original := ⟨16382, by norm_num⟩, p := 179651, hp := Block16128.hp179651, r := 60723, t := 76743, hrt := by decide, hc1 := Block16128.hc1179651, hpExp := Block16128.hpExp179651, ht := by decide },
  { original := ⟨16383, by norm_num⟩, p := 179651, hp := Block16128.hp179651, r := 74122, t := 61217, hrt := by decide, hc1 := Block16128.hc1179651, hpExp := Block16128.hpExp179651, ht := by decide },
  { original := ⟨16384, by norm_num⟩, p := 179651, hp := Block16128.hp179651, r := 102382, t := 41691, hrt := by decide, hc1 := Block16128.hc1179651, hpExp := Block16128.hpExp179651, ht := by decide },
  { original := ⟨16385, by norm_num⟩, p := 179657, hp := Block16128.hp179657, r := 85000, t := 103064, hrt := by decide, hc1 := Block16128.hc1179657, hpExp := Block16128.hpExp179657, ht := by decide },
  { original := ⟨16386, by norm_num⟩, p := 179657, hp := Block16128.hp179657, r := 94646, t := 147738, hrt := by decide, hc1 := Block16128.hc1179657, hpExp := Block16128.hpExp179657, ht := by decide },
  { original := ⟨16387, by norm_num⟩, p := 179657, hp := Block16128.hp179657, r := 138086, t := 108512, hrt := by decide, hc1 := Block16128.hc1179657, hpExp := Block16128.hpExp179657, ht := by decide },
  { original := ⟨16388, by norm_num⟩, p := 179671, hp := Block16128.hp179671, r := 65393, t := 147814, hrt := by decide, hc1 := Block16128.hc1179671, hpExp := Block16128.hpExp179671, ht := by decide },
  { original := ⟨16389, by norm_num⟩, p := 179671, hp := Block16128.hp179671, r := 95640, t := 26492, hrt := by decide, hc1 := Block16128.hc1179671, hpExp := Block16128.hpExp179671, ht := by decide },
  { original := ⟨16390, by norm_num⟩, p := 179671, hp := Block16128.hp179671, r := 120235, t := 5365, hrt := by decide, hc1 := Block16128.hc1179671, hpExp := Block16128.hpExp179671, ht := by decide },
  { original := ⟨16391, by norm_num⟩, p := 179689, hp := Block16128.hp179689, r := 24012, t := 28167, hrt := by decide, hc1 := Block16128.hc1179689, hpExp := Block16128.hpExp179689, ht := by decide },
  { original := ⟨16392, by norm_num⟩, p := 179689, hp := Block16128.hp179689, r := 56338, t := 159835, hrt := by decide, hc1 := Block16128.hc1179689, hpExp := Block16128.hpExp179689, ht := by decide },
  { original := ⟨16393, by norm_num⟩, p := 179689, hp := Block16128.hp179689, r := 171097, t := 171376, hrt := by decide, hc1 := Block16128.hc1179689, hpExp := Block16128.hpExp179689, ht := by decide },
  { original := ⟨16394, by norm_num⟩, p := 179717, hp := Block16128.hp179717, r := 132562, t := 78196, hrt := by decide, hc1 := Block16128.hc1179717, hpExp := Block16128.hpExp179717, ht := by decide },
  { original := ⟨16395, by norm_num⟩, p := 179737, hp := Block16128.hp179737, r := 72287, t := 44680, hrt := by decide, hc1 := Block16128.hc1179737, hpExp := Block16128.hpExp179737, ht := by decide },
  { original := ⟨16396, by norm_num⟩, p := 179743, hp := Block16128.hp179743, r := 150670, t := 127459, hrt := by decide, hc1 := Block16128.hc1179743, hpExp := Block16128.hpExp179743, ht := by decide },
  { original := ⟨16397, by norm_num⟩, p := 179749, hp := Block16128.hp179749, r := 65127, t := 175050, hrt := by decide, hc1 := Block16128.hc1179749, hpExp := Block16128.hpExp179749, ht := by decide },
  { original := ⟨16398, by norm_num⟩, p := 179749, hp := Block16128.hp179749, r := 73107, t := 127010, hrt := by decide, hc1 := Block16128.hc1179749, hpExp := Block16128.hpExp179749, ht := by decide },
  { original := ⟨16399, by norm_num⟩, p := 179749, hp := Block16128.hp179749, r := 97535, t := 57438, hrt := by decide, hc1 := Block16128.hc1179749, hpExp := Block16128.hpExp179749, ht := by decide },
  { original := ⟨16400, by norm_num⟩, p := 179779, hp := Block16128.hp179779, r := 70577, t := 36446, hrt := by decide, hc1 := Block16128.hc1179779, hpExp := Block16128.hpExp179779, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime16128 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert16128 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert16128_original : CertSeq 16128 cert16128 := by intro i; fin_cases i <;> rfl

theorem cert16128_rawRoot (i : Fin 256) : rawEval (cert16128 i).p (cert16128 i).r = 0 := by
  exact cert_rawRoot (cert16128 i)

@[simp] theorem prime16128_absNorm (i : Fin 256) :
    (prime16128 i).asIdeal.absNorm = (cert16128 i).p := by
  simp [prime16128]

@[simp] theorem prime16128_inertiaDeg (i : Fin 256) :
    (prime16128 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime16128]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert16128_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert16128_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime16128_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime16128_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
