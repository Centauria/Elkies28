import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block33536
theorem hp397517 : Nat.Prime 397517 := by norm_num
theorem hc1397517 : (K28Cubic.c1 : ZMod 397517) ≠ 0 := by decide
theorem hpExp397517 : ¬ 397517 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 397517 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp397519 : Nat.Prime 397519 := by norm_num
theorem hc1397519 : (K28Cubic.c1 : ZMod 397519) ≠ 0 := by decide
theorem hpExp397519 : ¬ 397519 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 397519 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp397541 : Nat.Prime 397541 := by norm_num
theorem hc1397541 : (K28Cubic.c1 : ZMod 397541) ≠ 0 := by decide
theorem hpExp397541 : ¬ 397541 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 397541 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp397547 : Nat.Prime 397547 := by norm_num
theorem hc1397547 : (K28Cubic.c1 : ZMod 397547) ≠ 0 := by decide
theorem hpExp397547 : ¬ 397547 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 397547 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp397549 : Nat.Prime 397549 := by norm_num
theorem hc1397549 : (K28Cubic.c1 : ZMod 397549) ≠ 0 := by decide
theorem hpExp397549 : ¬ 397549 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 397549 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp397589 : Nat.Prime 397589 := by norm_num
theorem hc1397589 : (K28Cubic.c1 : ZMod 397589) ≠ 0 := by decide
theorem hpExp397589 : ¬ 397589 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 397589 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp397597 : Nat.Prime 397597 := by norm_num
theorem hc1397597 : (K28Cubic.c1 : ZMod 397597) ≠ 0 := by decide
theorem hpExp397597 : ¬ 397597 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 397597 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp397643 : Nat.Prime 397643 := by norm_num
theorem hc1397643 : (K28Cubic.c1 : ZMod 397643) ≠ 0 := by decide
theorem hpExp397643 : ¬ 397643 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 397643 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp397673 : Nat.Prime 397673 := by norm_num
theorem hc1397673 : (K28Cubic.c1 : ZMod 397673) ≠ 0 := by decide
theorem hpExp397673 : ¬ 397673 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 397673 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp397687 : Nat.Prime 397687 := by norm_num
theorem hc1397687 : (K28Cubic.c1 : ZMod 397687) ≠ 0 := by decide
theorem hpExp397687 : ¬ 397687 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 397687 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp397729 : Nat.Prime 397729 := by norm_num
theorem hc1397729 : (K28Cubic.c1 : ZMod 397729) ≠ 0 := by decide
theorem hpExp397729 : ¬ 397729 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 397729 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp397751 : Nat.Prime 397751 := by norm_num
theorem hc1397751 : (K28Cubic.c1 : ZMod 397751) ≠ 0 := by decide
theorem hpExp397751 : ¬ 397751 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 397751 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp397753 : Nat.Prime 397753 := by norm_num
theorem hc1397753 : (K28Cubic.c1 : ZMod 397753) ≠ 0 := by decide
theorem hpExp397753 : ¬ 397753 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 397753 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp397759 : Nat.Prime 397759 := by norm_num
theorem hc1397759 : (K28Cubic.c1 : ZMod 397759) ≠ 0 := by decide
theorem hpExp397759 : ¬ 397759 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 397759 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp397763 : Nat.Prime 397763 := by norm_num
theorem hc1397763 : (K28Cubic.c1 : ZMod 397763) ≠ 0 := by decide
theorem hpExp397763 : ¬ 397763 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 397763 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp397799 : Nat.Prime 397799 := by norm_num
theorem hc1397799 : (K28Cubic.c1 : ZMod 397799) ≠ 0 := by decide
theorem hpExp397799 : ¬ 397799 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 397799 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp397811 : Nat.Prime 397811 := by norm_num
theorem hc1397811 : (K28Cubic.c1 : ZMod 397811) ≠ 0 := by decide
theorem hpExp397811 : ¬ 397811 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 397811 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp397867 : Nat.Prime 397867 := by norm_num
theorem hc1397867 : (K28Cubic.c1 : ZMod 397867) ≠ 0 := by decide
theorem hpExp397867 : ¬ 397867 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 397867 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp397897 : Nat.Prime 397897 := by norm_num
theorem hc1397897 : (K28Cubic.c1 : ZMod 397897) ≠ 0 := by decide
theorem hpExp397897 : ¬ 397897 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 397897 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp397907 : Nat.Prime 397907 := by norm_num
theorem hc1397907 : (K28Cubic.c1 : ZMod 397907) ≠ 0 := by decide
theorem hpExp397907 : ¬ 397907 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 397907 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp397921 : Nat.Prime 397921 := by norm_num
theorem hc1397921 : (K28Cubic.c1 : ZMod 397921) ≠ 0 := by decide
theorem hpExp397921 : ¬ 397921 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 397921 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp397939 : Nat.Prime 397939 := by norm_num
theorem hc1397939 : (K28Cubic.c1 : ZMod 397939) ≠ 0 := by decide
theorem hpExp397939 : ¬ 397939 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 397939 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp397951 : Nat.Prime 397951 := by norm_num
theorem hc1397951 : (K28Cubic.c1 : ZMod 397951) ≠ 0 := by decide
theorem hpExp397951 : ¬ 397951 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 397951 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp397981 : Nat.Prime 397981 := by norm_num
theorem hc1397981 : (K28Cubic.c1 : ZMod 397981) ≠ 0 := by decide
theorem hpExp397981 : ¬ 397981 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 397981 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp398011 : Nat.Prime 398011 := by norm_num
theorem hc1398011 : (K28Cubic.c1 : ZMod 398011) ≠ 0 := by decide
theorem hpExp398011 : ¬ 398011 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 398011 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp398033 : Nat.Prime 398033 := by norm_num
theorem hc1398033 : (K28Cubic.c1 : ZMod 398033) ≠ 0 := by decide
theorem hpExp398033 : ¬ 398033 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 398033 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp398039 : Nat.Prime 398039 := by norm_num
theorem hc1398039 : (K28Cubic.c1 : ZMod 398039) ≠ 0 := by decide
theorem hpExp398039 : ¬ 398039 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 398039 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp398087 : Nat.Prime 398087 := by norm_num
theorem hc1398087 : (K28Cubic.c1 : ZMod 398087) ≠ 0 := by decide
theorem hpExp398087 : ¬ 398087 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 398087 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp398117 : Nat.Prime 398117 := by norm_num
theorem hc1398117 : (K28Cubic.c1 : ZMod 398117) ≠ 0 := by decide
theorem hpExp398117 : ¬ 398117 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 398117 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp398119 : Nat.Prime 398119 := by norm_num
theorem hc1398119 : (K28Cubic.c1 : ZMod 398119) ≠ 0 := by decide
theorem hpExp398119 : ¬ 398119 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 398119 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp398129 : Nat.Prime 398129 := by norm_num
theorem hc1398129 : (K28Cubic.c1 : ZMod 398129) ≠ 0 := by decide
theorem hpExp398129 : ¬ 398129 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 398129 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp398149 : Nat.Prime 398149 := by norm_num
theorem hc1398149 : (K28Cubic.c1 : ZMod 398149) ≠ 0 := by decide
theorem hpExp398149 : ¬ 398149 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 398149 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp398171 : Nat.Prime 398171 := by norm_num
theorem hc1398171 : (K28Cubic.c1 : ZMod 398171) ≠ 0 := by decide
theorem hpExp398171 : ¬ 398171 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 398171 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp398213 : Nat.Prime 398213 := by norm_num
theorem hc1398213 : (K28Cubic.c1 : ZMod 398213) ≠ 0 := by decide
theorem hpExp398213 : ¬ 398213 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 398213 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp398219 : Nat.Prime 398219 := by norm_num
theorem hc1398219 : (K28Cubic.c1 : ZMod 398219) ≠ 0 := by decide
theorem hpExp398219 : ¬ 398219 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 398219 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp398227 : Nat.Prime 398227 := by norm_num
theorem hc1398227 : (K28Cubic.c1 : ZMod 398227) ≠ 0 := by decide
theorem hpExp398227 : ¬ 398227 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 398227 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp398249 : Nat.Prime 398249 := by norm_num
theorem hc1398249 : (K28Cubic.c1 : ZMod 398249) ≠ 0 := by decide
theorem hpExp398249 : ¬ 398249 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 398249 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp398261 : Nat.Prime 398261 := by norm_num
theorem hc1398261 : (K28Cubic.c1 : ZMod 398261) ≠ 0 := by decide
theorem hpExp398261 : ¬ 398261 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 398261 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp398267 : Nat.Prime 398267 := by norm_num
theorem hc1398267 : (K28Cubic.c1 : ZMod 398267) ≠ 0 := by decide
theorem hpExp398267 : ¬ 398267 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 398267 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp398287 : Nat.Prime 398287 := by norm_num
theorem hc1398287 : (K28Cubic.c1 : ZMod 398287) ≠ 0 := by decide
theorem hpExp398287 : ¬ 398287 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 398287 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp398303 : Nat.Prime 398303 := by norm_num
theorem hc1398303 : (K28Cubic.c1 : ZMod 398303) ≠ 0 := by decide
theorem hpExp398303 : ¬ 398303 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 398303 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp398339 : Nat.Prime 398339 := by norm_num
theorem hc1398339 : (K28Cubic.c1 : ZMod 398339) ≠ 0 := by decide
theorem hpExp398339 : ¬ 398339 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 398339 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp398341 : Nat.Prime 398341 := by norm_num
theorem hc1398341 : (K28Cubic.c1 : ZMod 398341) ≠ 0 := by decide
theorem hpExp398341 : ¬ 398341 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 398341 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp398347 : Nat.Prime 398347 := by norm_num
theorem hc1398347 : (K28Cubic.c1 : ZMod 398347) ≠ 0 := by decide
theorem hpExp398347 : ¬ 398347 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 398347 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp398357 : Nat.Prime 398357 := by norm_num
theorem hc1398357 : (K28Cubic.c1 : ZMod 398357) ≠ 0 := by decide
theorem hpExp398357 : ¬ 398357 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 398357 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp398369 : Nat.Prime 398369 := by norm_num
theorem hc1398369 : (K28Cubic.c1 : ZMod 398369) ≠ 0 := by decide
theorem hpExp398369 : ¬ 398369 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 398369 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp398393 : Nat.Prime 398393 := by norm_num
theorem hc1398393 : (K28Cubic.c1 : ZMod 398393) ≠ 0 := by decide
theorem hpExp398393 : ¬ 398393 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 398393 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp398407 : Nat.Prime 398407 := by norm_num
theorem hc1398407 : (K28Cubic.c1 : ZMod 398407) ≠ 0 := by decide
theorem hpExp398407 : ¬ 398407 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 398407 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp398417 : Nat.Prime 398417 := by norm_num
theorem hc1398417 : (K28Cubic.c1 : ZMod 398417) ≠ 0 := by decide
theorem hpExp398417 : ¬ 398417 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 398417 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp398441 : Nat.Prime 398441 := by norm_num
theorem hc1398441 : (K28Cubic.c1 : ZMod 398441) ≠ 0 := by decide
theorem hpExp398441 : ¬ 398441 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 398441 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp398467 : Nat.Prime 398467 := by norm_num
theorem hc1398467 : (K28Cubic.c1 : ZMod 398467) ≠ 0 := by decide
theorem hpExp398467 : ¬ 398467 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 398467 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp398477 : Nat.Prime 398477 := by norm_num
theorem hc1398477 : (K28Cubic.c1 : ZMod 398477) ≠ 0 := by decide
theorem hpExp398477 : ¬ 398477 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 398477 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp398539 : Nat.Prime 398539 := by norm_num
theorem hc1398539 : (K28Cubic.c1 : ZMod 398539) ≠ 0 := by decide
theorem hpExp398539 : ¬ 398539 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 398539 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp398543 : Nat.Prime 398543 := by norm_num
theorem hc1398543 : (K28Cubic.c1 : ZMod 398543) ≠ 0 := by decide
theorem hpExp398543 : ¬ 398543 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 398543 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp398549 : Nat.Prime 398549 := by norm_num
theorem hc1398549 : (K28Cubic.c1 : ZMod 398549) ≠ 0 := by decide
theorem hpExp398549 : ¬ 398549 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 398549 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp398569 : Nat.Prime 398569 := by norm_num
theorem hc1398569 : (K28Cubic.c1 : ZMod 398569) ≠ 0 := by decide
theorem hpExp398569 : ¬ 398569 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 398569 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp398581 : Nat.Prime 398581 := by norm_num
theorem hc1398581 : (K28Cubic.c1 : ZMod 398581) ≠ 0 := by decide
theorem hpExp398581 : ¬ 398581 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 398581 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp398591 : Nat.Prime 398591 := by norm_num
theorem hc1398591 : (K28Cubic.c1 : ZMod 398591) ≠ 0 := by decide
theorem hpExp398591 : ¬ 398591 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 398591 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp398609 : Nat.Prime 398609 := by norm_num
theorem hc1398609 : (K28Cubic.c1 : ZMod 398609) ≠ 0 := by decide
theorem hpExp398609 : ¬ 398609 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 398609 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp398611 : Nat.Prime 398611 := by norm_num
theorem hc1398611 : (K28Cubic.c1 : ZMod 398611) ≠ 0 := by decide
theorem hpExp398611 : ¬ 398611 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 398611 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp398627 : Nat.Prime 398627 := by norm_num
theorem hc1398627 : (K28Cubic.c1 : ZMod 398627) ≠ 0 := by decide
theorem hpExp398627 : ¬ 398627 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 398627 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp398669 : Nat.Prime 398669 := by norm_num
theorem hc1398669 : (K28Cubic.c1 : ZMod 398669) ≠ 0 := by decide
theorem hpExp398669 : ¬ 398669 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 398669 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp398683 : Nat.Prime 398683 := by norm_num
theorem hc1398683 : (K28Cubic.c1 : ZMod 398683) ≠ 0 := by decide
theorem hpExp398683 : ¬ 398683 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 398683 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp398693 : Nat.Prime 398693 := by norm_num
theorem hc1398693 : (K28Cubic.c1 : ZMod 398693) ≠ 0 := by decide
theorem hpExp398693 : ¬ 398693 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 398693 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp398731 : Nat.Prime 398731 := by norm_num
theorem hc1398731 : (K28Cubic.c1 : ZMod 398731) ≠ 0 := by decide
theorem hpExp398731 : ¬ 398731 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 398731 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp398771 : Nat.Prime 398771 := by norm_num
theorem hc1398771 : (K28Cubic.c1 : ZMod 398771) ≠ 0 := by decide
theorem hpExp398771 : ¬ 398771 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 398771 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp398813 : Nat.Prime 398813 := by norm_num
theorem hc1398813 : (K28Cubic.c1 : ZMod 398813) ≠ 0 := by decide
theorem hpExp398813 : ¬ 398813 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 398813 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp398819 : Nat.Prime 398819 := by norm_num
theorem hc1398819 : (K28Cubic.c1 : ZMod 398819) ≠ 0 := by decide
theorem hpExp398819 : ¬ 398819 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 398819 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp398833 : Nat.Prime 398833 := by norm_num
theorem hc1398833 : (K28Cubic.c1 : ZMod 398833) ≠ 0 := by decide
theorem hpExp398833 : ¬ 398833 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 398833 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp398887 : Nat.Prime 398887 := by norm_num
theorem hc1398887 : (K28Cubic.c1 : ZMod 398887) ≠ 0 := by decide
theorem hpExp398887 : ¬ 398887 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 398887 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp398903 : Nat.Prime 398903 := by norm_num
theorem hc1398903 : (K28Cubic.c1 : ZMod 398903) ≠ 0 := by decide
theorem hpExp398903 : ¬ 398903 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 398903 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp398917 : Nat.Prime 398917 := by norm_num
theorem hc1398917 : (K28Cubic.c1 : ZMod 398917) ≠ 0 := by decide
theorem hpExp398917 : ¬ 398917 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 398917 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp398921 : Nat.Prime 398921 := by norm_num
theorem hc1398921 : (K28Cubic.c1 : ZMod 398921) ≠ 0 := by decide
theorem hpExp398921 : ¬ 398921 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 398921 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp398977 : Nat.Prime 398977 := by norm_num
theorem hc1398977 : (K28Cubic.c1 : ZMod 398977) ≠ 0 := by decide
theorem hpExp398977 : ¬ 398977 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 398977 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp399031 : Nat.Prime 399031 := by norm_num
theorem hc1399031 : (K28Cubic.c1 : ZMod 399031) ≠ 0 := by decide
theorem hpExp399031 : ¬ 399031 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 399031 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp399043 : Nat.Prime 399043 := by norm_num
theorem hc1399043 : (K28Cubic.c1 : ZMod 399043) ≠ 0 := by decide
theorem hpExp399043 : ¬ 399043 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 399043 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp399067 : Nat.Prime 399067 := by norm_num
theorem hc1399067 : (K28Cubic.c1 : ZMod 399067) ≠ 0 := by decide
theorem hpExp399067 : ¬ 399067 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 399067 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp399071 : Nat.Prime 399071 := by norm_num
theorem hc1399071 : (K28Cubic.c1 : ZMod 399071) ≠ 0 := by decide
theorem hpExp399071 : ¬ 399071 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 399071 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp399079 : Nat.Prime 399079 := by norm_num
theorem hc1399079 : (K28Cubic.c1 : ZMod 399079) ≠ 0 := by decide
theorem hpExp399079 : ¬ 399079 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 399079 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp399097 : Nat.Prime 399097 := by norm_num
theorem hc1399097 : (K28Cubic.c1 : ZMod 399097) ≠ 0 := by decide
theorem hpExp399097 : ¬ 399097 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 399097 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp399101 : Nat.Prime 399101 := by norm_num
theorem hc1399101 : (K28Cubic.c1 : ZMod 399101) ≠ 0 := by decide
theorem hpExp399101 : ¬ 399101 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 399101 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp399107 : Nat.Prime 399107 := by norm_num
theorem hc1399107 : (K28Cubic.c1 : ZMod 399107) ≠ 0 := by decide
theorem hpExp399107 : ¬ 399107 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 399107 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp399131 : Nat.Prime 399131 := by norm_num
theorem hc1399131 : (K28Cubic.c1 : ZMod 399131) ≠ 0 := by decide
theorem hpExp399131 : ¬ 399131 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 399131 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp399149 : Nat.Prime 399149 := by norm_num
theorem hc1399149 : (K28Cubic.c1 : ZMod 399149) ≠ 0 := by decide
theorem hpExp399149 : ¬ 399149 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 399149 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp399173 : Nat.Prime 399173 := by norm_num
theorem hc1399173 : (K28Cubic.c1 : ZMod 399173) ≠ 0 := by decide
theorem hpExp399173 : ¬ 399173 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 399173 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp399181 : Nat.Prime 399181 := by norm_num
theorem hc1399181 : (K28Cubic.c1 : ZMod 399181) ≠ 0 := by decide
theorem hpExp399181 : ¬ 399181 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 399181 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp399221 : Nat.Prime 399221 := by norm_num
theorem hc1399221 : (K28Cubic.c1 : ZMod 399221) ≠ 0 := by decide
theorem hpExp399221 : ¬ 399221 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 399221 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp399227 : Nat.Prime 399227 := by norm_num
theorem hc1399227 : (K28Cubic.c1 : ZMod 399227) ≠ 0 := by decide
theorem hpExp399227 : ¬ 399227 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 399227 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp399239 : Nat.Prime 399239 := by norm_num
theorem hc1399239 : (K28Cubic.c1 : ZMod 399239) ≠ 0 := by decide
theorem hpExp399239 : ¬ 399239 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 399239 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp399271 : Nat.Prime 399271 := by norm_num
theorem hc1399271 : (K28Cubic.c1 : ZMod 399271) ≠ 0 := by decide
theorem hpExp399271 : ¬ 399271 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 399271 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp399379 : Nat.Prime 399379 := by norm_num
theorem hc1399379 : (K28Cubic.c1 : ZMod 399379) ≠ 0 := by decide
theorem hpExp399379 : ¬ 399379 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 399379 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp399403 : Nat.Prime 399403 := by norm_num
theorem hc1399403 : (K28Cubic.c1 : ZMod 399403) ≠ 0 := by decide
theorem hpExp399403 : ¬ 399403 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 399403 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp399439 : Nat.Prime 399439 := by norm_num
theorem hc1399439 : (K28Cubic.c1 : ZMod 399439) ≠ 0 := by decide
theorem hpExp399439 : ¬ 399439 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 399439 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp399493 : Nat.Prime 399493 := by norm_num
theorem hc1399493 : (K28Cubic.c1 : ZMod 399493) ≠ 0 := by decide
theorem hpExp399493 : ¬ 399493 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 399493 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp399499 : Nat.Prime 399499 := by norm_num
theorem hc1399499 : (K28Cubic.c1 : ZMod 399499) ≠ 0 := by decide
theorem hpExp399499 : ¬ 399499 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 399499 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp399523 : Nat.Prime 399523 := by norm_num
theorem hc1399523 : (K28Cubic.c1 : ZMod 399523) ≠ 0 := by decide
theorem hpExp399523 : ¬ 399523 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 399523 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp399527 : Nat.Prime 399527 := by norm_num
theorem hc1399527 : (K28Cubic.c1 : ZMod 399527) ≠ 0 := by decide
theorem hpExp399527 : ¬ 399527 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 399527 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp399541 : Nat.Prime 399541 := by norm_num
theorem hc1399541 : (K28Cubic.c1 : ZMod 399541) ≠ 0 := by decide
theorem hpExp399541 : ¬ 399541 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 399541 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp399557 : Nat.Prime 399557 := by norm_num
theorem hc1399557 : (K28Cubic.c1 : ZMod 399557) ≠ 0 := by decide
theorem hpExp399557 : ¬ 399557 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 399557 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp399583 : Nat.Prime 399583 := by norm_num
theorem hc1399583 : (K28Cubic.c1 : ZMod 399583) ≠ 0 := by decide
theorem hpExp399583 : ¬ 399583 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 399583 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp399587 : Nat.Prime 399587 := by norm_num
theorem hc1399587 : (K28Cubic.c1 : ZMod 399587) ≠ 0 := by decide
theorem hpExp399587 : ¬ 399587 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 399587 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp399601 : Nat.Prime 399601 := by norm_num
theorem hc1399601 : (K28Cubic.c1 : ZMod 399601) ≠ 0 := by decide
theorem hpExp399601 : ¬ 399601 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 399601 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp399613 : Nat.Prime 399613 := by norm_num
theorem hc1399613 : (K28Cubic.c1 : ZMod 399613) ≠ 0 := by decide
theorem hpExp399613 : ¬ 399613 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 399613 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp399617 : Nat.Prime 399617 := by norm_num
theorem hc1399617 : (K28Cubic.c1 : ZMod 399617) ≠ 0 := by decide
theorem hpExp399617 : ¬ 399617 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 399617 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp399643 : Nat.Prime 399643 := by norm_num
theorem hc1399643 : (K28Cubic.c1 : ZMod 399643) ≠ 0 := by decide
theorem hpExp399643 : ¬ 399643 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 399643 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp399647 : Nat.Prime 399647 := by norm_num
theorem hc1399647 : (K28Cubic.c1 : ZMod 399647) ≠ 0 := by decide
theorem hpExp399647 : ¬ 399647 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 399647 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp399667 : Nat.Prime 399667 := by norm_num
theorem hc1399667 : (K28Cubic.c1 : ZMod 399667) ≠ 0 := by decide
theorem hpExp399667 : ¬ 399667 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 399667 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp399677 : Nat.Prime 399677 := by norm_num
theorem hc1399677 : (K28Cubic.c1 : ZMod 399677) ≠ 0 := by decide
theorem hpExp399677 : ¬ 399677 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 399677 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp399691 : Nat.Prime 399691 := by norm_num
theorem hc1399691 : (K28Cubic.c1 : ZMod 399691) ≠ 0 := by decide
theorem hpExp399691 : ¬ 399691 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 399691 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp399719 : Nat.Prime 399719 := by norm_num
theorem hc1399719 : (K28Cubic.c1 : ZMod 399719) ≠ 0 := by decide
theorem hpExp399719 : ¬ 399719 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 399719 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp399727 : Nat.Prime 399727 := by norm_num
theorem hc1399727 : (K28Cubic.c1 : ZMod 399727) ≠ 0 := by decide
theorem hpExp399727 : ¬ 399727 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 399727 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp399731 : Nat.Prime 399731 := by norm_num
theorem hc1399731 : (K28Cubic.c1 : ZMod 399731) ≠ 0 := by decide
theorem hpExp399731 : ¬ 399731 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 399731 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp399757 : Nat.Prime 399757 := by norm_num
theorem hc1399757 : (K28Cubic.c1 : ZMod 399757) ≠ 0 := by decide
theorem hpExp399757 : ¬ 399757 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 399757 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp399761 : Nat.Prime 399761 := by norm_num
theorem hc1399761 : (K28Cubic.c1 : ZMod 399761) ≠ 0 := by decide
theorem hpExp399761 : ¬ 399761 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 399761 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp399787 : Nat.Prime 399787 := by norm_num
theorem hc1399787 : (K28Cubic.c1 : ZMod 399787) ≠ 0 := by decide
theorem hpExp399787 : ¬ 399787 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 399787 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp399793 : Nat.Prime 399793 := by norm_num
theorem hc1399793 : (K28Cubic.c1 : ZMod 399793) ≠ 0 := by decide
theorem hpExp399793 : ¬ 399793 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 399793 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp399851 : Nat.Prime 399851 := by norm_num
theorem hc1399851 : (K28Cubic.c1 : ZMod 399851) ≠ 0 := by decide
theorem hpExp399851 : ¬ 399851 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 399851 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp399853 : Nat.Prime 399853 := by norm_num
theorem hc1399853 : (K28Cubic.c1 : ZMod 399853) ≠ 0 := by decide
theorem hpExp399853 : ¬ 399853 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 399853 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp399871 : Nat.Prime 399871 := by norm_num
theorem hc1399871 : (K28Cubic.c1 : ZMod 399871) ≠ 0 := by decide
theorem hpExp399871 : ¬ 399871 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 399871 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp399887 : Nat.Prime 399887 := by norm_num
theorem hc1399887 : (K28Cubic.c1 : ZMod 399887) ≠ 0 := by decide
theorem hpExp399887 : ¬ 399887 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 399887 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp399899 : Nat.Prime 399899 := by norm_num
theorem hc1399899 : (K28Cubic.c1 : ZMod 399899) ≠ 0 := by decide
theorem hpExp399899 : ¬ 399899 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 399899 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp399913 : Nat.Prime 399913 := by norm_num
theorem hc1399913 : (K28Cubic.c1 : ZMod 399913) ≠ 0 := by decide
theorem hpExp399913 : ¬ 399913 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 399913 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp399941 : Nat.Prime 399941 := by norm_num
theorem hc1399941 : (K28Cubic.c1 : ZMod 399941) ≠ 0 := by decide
theorem hpExp399941 : ¬ 399941 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 399941 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp399979 : Nat.Prime 399979 := by norm_num
theorem hc1399979 : (K28Cubic.c1 : ZMod 399979) ≠ 0 := by decide
theorem hpExp399979 : ¬ 399979 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 399979 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp399983 : Nat.Prime 399983 := by norm_num
theorem hc1399983 : (K28Cubic.c1 : ZMod 399983) ≠ 0 := by decide
theorem hpExp399983 : ¬ 399983 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 399983 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp400031 : Nat.Prime 400031 := by norm_num
theorem hc1400031 : (K28Cubic.c1 : ZMod 400031) ≠ 0 := by decide
theorem hpExp400031 : ¬ 400031 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 400031 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp400033 : Nat.Prime 400033 := by norm_num
theorem hc1400033 : (K28Cubic.c1 : ZMod 400033) ≠ 0 := by decide
theorem hpExp400033 : ¬ 400033 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 400033 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp400051 : Nat.Prime 400051 := by norm_num
theorem hc1400051 : (K28Cubic.c1 : ZMod 400051) ≠ 0 := by decide
theorem hpExp400051 : ¬ 400051 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 400051 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp400067 : Nat.Prime 400067 := by norm_num
theorem hc1400067 : (K28Cubic.c1 : ZMod 400067) ≠ 0 := by decide
theorem hpExp400067 : ¬ 400067 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 400067 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp400069 : Nat.Prime 400069 := by norm_num
theorem hc1400069 : (K28Cubic.c1 : ZMod 400069) ≠ 0 := by decide
theorem hpExp400069 : ¬ 400069 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 400069 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp400087 : Nat.Prime 400087 := by norm_num
theorem hc1400087 : (K28Cubic.c1 : ZMod 400087) ≠ 0 := by decide
theorem hpExp400087 : ¬ 400087 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 400087 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp400093 : Nat.Prime 400093 := by norm_num
theorem hc1400093 : (K28Cubic.c1 : ZMod 400093) ≠ 0 := by decide
theorem hpExp400093 : ¬ 400093 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 400093 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp400109 : Nat.Prime 400109 := by norm_num
theorem hc1400109 : (K28Cubic.c1 : ZMod 400109) ≠ 0 := by decide
theorem hpExp400109 : ¬ 400109 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 400109 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp400123 : Nat.Prime 400123 := by norm_num
theorem hc1400123 : (K28Cubic.c1 : ZMod 400123) ≠ 0 := by decide
theorem hpExp400123 : ¬ 400123 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 400123 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp400151 : Nat.Prime 400151 := by norm_num
theorem hc1400151 : (K28Cubic.c1 : ZMod 400151) ≠ 0 := by decide
theorem hpExp400151 : ¬ 400151 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 400151 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp400199 : Nat.Prime 400199 := by norm_num
theorem hc1400199 : (K28Cubic.c1 : ZMod 400199) ≠ 0 := by decide
theorem hpExp400199 : ¬ 400199 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 400199 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp400207 : Nat.Prime 400207 := by norm_num
theorem hc1400207 : (K28Cubic.c1 : ZMod 400207) ≠ 0 := by decide
theorem hpExp400207 : ¬ 400207 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 400207 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp400217 : Nat.Prime 400217 := by norm_num
theorem hc1400217 : (K28Cubic.c1 : ZMod 400217) ≠ 0 := by decide
theorem hpExp400217 : ¬ 400217 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 400217 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp400237 : Nat.Prime 400237 := by norm_num
theorem hc1400237 : (K28Cubic.c1 : ZMod 400237) ≠ 0 := by decide
theorem hpExp400237 : ¬ 400237 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 400237 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp400243 : Nat.Prime 400243 := by norm_num
theorem hc1400243 : (K28Cubic.c1 : ZMod 400243) ≠ 0 := by decide
theorem hpExp400243 : ¬ 400243 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 400243 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp400247 : Nat.Prime 400247 := by norm_num
theorem hc1400247 : (K28Cubic.c1 : ZMod 400247) ≠ 0 := by decide
theorem hpExp400247 : ¬ 400247 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 400247 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp400249 : Nat.Prime 400249 := by norm_num
theorem hc1400249 : (K28Cubic.c1 : ZMod 400249) ≠ 0 := by decide
theorem hpExp400249 : ¬ 400249 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 400249 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp400261 : Nat.Prime 400261 := by norm_num
theorem hc1400261 : (K28Cubic.c1 : ZMod 400261) ≠ 0 := by decide
theorem hpExp400261 : ¬ 400261 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 400261 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp400277 : Nat.Prime 400277 := by norm_num
theorem hc1400277 : (K28Cubic.c1 : ZMod 400277) ≠ 0 := by decide
theorem hpExp400277 : ¬ 400277 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 400277 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp400297 : Nat.Prime 400297 := by norm_num
theorem hc1400297 : (K28Cubic.c1 : ZMod 400297) ≠ 0 := by decide
theorem hpExp400297 : ¬ 400297 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 400297 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp400307 : Nat.Prime 400307 := by norm_num
theorem hc1400307 : (K28Cubic.c1 : ZMod 400307) ≠ 0 := by decide
theorem hpExp400307 : ¬ 400307 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 400307 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp400313 : Nat.Prime 400313 := by norm_num
theorem hc1400313 : (K28Cubic.c1 : ZMod 400313) ≠ 0 := by decide
theorem hpExp400313 : ¬ 400313 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 400313 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp400321 : Nat.Prime 400321 := by norm_num
theorem hc1400321 : (K28Cubic.c1 : ZMod 400321) ≠ 0 := by decide
theorem hpExp400321 : ¬ 400321 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 400321 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp400339 : Nat.Prime 400339 := by norm_num
theorem hc1400339 : (K28Cubic.c1 : ZMod 400339) ≠ 0 := by decide
theorem hpExp400339 : ¬ 400339 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 400339 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp400381 : Nat.Prime 400381 := by norm_num
theorem hc1400381 : (K28Cubic.c1 : ZMod 400381) ≠ 0 := by decide
theorem hpExp400381 : ¬ 400381 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 400381 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp400391 : Nat.Prime 400391 := by norm_num
theorem hc1400391 : (K28Cubic.c1 : ZMod 400391) ≠ 0 := by decide
theorem hpExp400391 : ¬ 400391 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 400391 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp400429 : Nat.Prime 400429 := by norm_num
theorem hc1400429 : (K28Cubic.c1 : ZMod 400429) ≠ 0 := by decide
theorem hpExp400429 : ¬ 400429 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 400429 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp400441 : Nat.Prime 400441 := by norm_num
theorem hc1400441 : (K28Cubic.c1 : ZMod 400441) ≠ 0 := by decide
theorem hpExp400441 : ¬ 400441 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 400441 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp400457 : Nat.Prime 400457 := by norm_num
theorem hc1400457 : (K28Cubic.c1 : ZMod 400457) ≠ 0 := by decide
theorem hpExp400457 : ¬ 400457 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 400457 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp400481 : Nat.Prime 400481 := by norm_num
theorem hc1400481 : (K28Cubic.c1 : ZMod 400481) ≠ 0 := by decide
theorem hpExp400481 : ¬ 400481 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 400481 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp400559 : Nat.Prime 400559 := by norm_num
theorem hc1400559 : (K28Cubic.c1 : ZMod 400559) ≠ 0 := by decide
theorem hpExp400559 : ¬ 400559 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 400559 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block33536

/-- Raw-root certificates 33536 through 33791; original columns are stored explicitly. -/
def cert33536 : Fin 256 → RootCert := ![
  { original := ⟨33553, by norm_num⟩, p := 397517, hp := Block33536.hp397517, r := 44928, t := 360993, hrt := by decide, hc1 := Block33536.hc1397517, hpExp := Block33536.hpExp397517, ht := by decide },
  { original := ⟨33554, by norm_num⟩, p := 397517, hp := Block33536.hp397517, r := 133758, t := 97211, hrt := by decide, hc1 := Block33536.hc1397517, hpExp := Block33536.hpExp397517, ht := by decide },
  { original := ⟨33555, by norm_num⟩, p := 397517, hp := Block33536.hp397517, r := 180249, t := 336830, hrt := by decide, hc1 := Block33536.hc1397517, hpExp := Block33536.hpExp397517, ht := by decide },
  { original := ⟨33556, by norm_num⟩, p := 397519, hp := Block33536.hp397519, r := 117301, t := 304583, hrt := by decide, hc1 := Block33536.hc1397519, hpExp := Block33536.hpExp397519, ht := by decide },
  { original := ⟨33557, by norm_num⟩, p := 397541, hp := Block33536.hp397541, r := 173286, t := 286716, hrt := by decide, hc1 := Block33536.hc1397541, hpExp := Block33536.hpExp397541, ht := by decide },
  { original := ⟨33558, by norm_num⟩, p := 397547, hp := Block33536.hp397547, r := 194195, t := 394129, hrt := by decide, hc1 := Block33536.hc1397547, hpExp := Block33536.hpExp397547, ht := by decide },
  { original := ⟨33559, by norm_num⟩, p := 397547, hp := Block33536.hp397547, r := 199890, t := 213486, hrt := by decide, hc1 := Block33536.hc1397547, hpExp := Block33536.hpExp397547, ht := by decide },
  { original := ⟨33560, by norm_num⟩, p := 397547, hp := Block33536.hp397547, r := 212409, t := 187479, hrt := by decide, hc1 := Block33536.hc1397547, hpExp := Block33536.hpExp397547, ht := by decide },
  { original := ⟨33561, by norm_num⟩, p := 397549, hp := Block33536.hp397549, r := 91489, t := 333123, hrt := by decide, hc1 := Block33536.hc1397549, hpExp := Block33536.hpExp397549, ht := by decide },
  { original := ⟨33562, by norm_num⟩, p := 397549, hp := Block33536.hp397549, r := 186712, t := 257102, hrt := by decide, hc1 := Block33536.hc1397549, hpExp := Block33536.hpExp397549, ht := by decide },
  { original := ⟨33563, by norm_num⟩, p := 397549, hp := Block33536.hp397549, r := 346520, t := 204873, hrt := by decide, hc1 := Block33536.hc1397549, hpExp := Block33536.hpExp397549, ht := by decide },
  { original := ⟨33564, by norm_num⟩, p := 397589, hp := Block33536.hp397589, r := 203974, t := 41547, hrt := by decide, hc1 := Block33536.hc1397589, hpExp := Block33536.hpExp397589, ht := by decide },
  { original := ⟨33565, by norm_num⟩, p := 397597, hp := Block33536.hp397597, r := 91272, t := 18149, hrt := by decide, hc1 := Block33536.hc1397597, hpExp := Block33536.hpExp397597, ht := by decide },
  { original := ⟨33566, by norm_num⟩, p := 397643, hp := Block33536.hp397643, r := 269137, t := 170997, hrt := by decide, hc1 := Block33536.hc1397643, hpExp := Block33536.hpExp397643, ht := by decide },
  { original := ⟨33567, by norm_num⟩, p := 397673, hp := Block33536.hp397673, r := 144646, t := 261313, hrt := by decide, hc1 := Block33536.hc1397673, hpExp := Block33536.hpExp397673, ht := by decide },
  { original := ⟨33568, by norm_num⟩, p := 397673, hp := Block33536.hp397673, r := 157875, t := 333954, hrt := by decide, hc1 := Block33536.hc1397673, hpExp := Block33536.hpExp397673, ht := by decide },
  { original := ⟨33569, by norm_num⟩, p := 397673, hp := Block33536.hp397673, r := 309390, t := 200079, hrt := by decide, hc1 := Block33536.hc1397673, hpExp := Block33536.hpExp397673, ht := by decide },
  { original := ⟨33570, by norm_num⟩, p := 397687, hp := Block33536.hp397687, r := 325273, t := 61272, hrt := by decide, hc1 := Block33536.hc1397687, hpExp := Block33536.hpExp397687, ht := by decide },
  { original := ⟨33571, by norm_num⟩, p := 397729, hp := Block33536.hp397729, r := 315424, t := 275917, hrt := by decide, hc1 := Block33536.hc1397729, hpExp := Block33536.hpExp397729, ht := by decide },
  { original := ⟨33572, by norm_num⟩, p := 397729, hp := Block33536.hp397729, r := 327064, t := 53686, hrt := by decide, hc1 := Block33536.hc1397729, hpExp := Block33536.hpExp397729, ht := by decide },
  { original := ⟨33573, by norm_num⟩, p := 397729, hp := Block33536.hp397729, r := 331258, t := 68126, hrt := by decide, hc1 := Block33536.hc1397729, hpExp := Block33536.hpExp397729, ht := by decide },
  { original := ⟨33574, by norm_num⟩, p := 397751, hp := Block33536.hp397751, r := 251893, t := 121131, hrt := by decide, hc1 := Block33536.hc1397751, hpExp := Block33536.hpExp397751, ht := by decide },
  { original := ⟨33575, by norm_num⟩, p := 397753, hp := Block33536.hp397753, r := 222034, t := 336435, hrt := by decide, hc1 := Block33536.hc1397753, hpExp := Block33536.hpExp397753, ht := by decide },
  { original := ⟨33576, by norm_num⟩, p := 397759, hp := Block33536.hp397759, r := 379141, t := 317578, hrt := by decide, hc1 := Block33536.hc1397759, hpExp := Block33536.hpExp397759, ht := by decide },
  { original := ⟨33577, by norm_num⟩, p := 397763, hp := Block33536.hp397763, r := 213907, t := 54210, hrt := by decide, hc1 := Block33536.hc1397763, hpExp := Block33536.hpExp397763, ht := by decide },
  { original := ⟨33578, by norm_num⟩, p := 397799, hp := Block33536.hp397799, r := 21698, t := 321047, hrt := by decide, hc1 := Block33536.hc1397799, hpExp := Block33536.hpExp397799, ht := by decide },
  { original := ⟨33579, by norm_num⟩, p := 397799, hp := Block33536.hp397799, r := 87123, t := 115779, hrt := by decide, hc1 := Block33536.hc1397799, hpExp := Block33536.hpExp397799, ht := by decide },
  { original := ⟨33580, by norm_num⟩, p := 397799, hp := Block33536.hp397799, r := 101368, t := 358772, hrt := by decide, hc1 := Block33536.hc1397799, hpExp := Block33536.hpExp397799, ht := by decide },
  { original := ⟨33581, by norm_num⟩, p := 397811, hp := Block33536.hp397811, r := 221305, t := 255096, hrt := by decide, hc1 := Block33536.hc1397811, hpExp := Block33536.hpExp397811, ht := by decide },
  { original := ⟨33582, by norm_num⟩, p := 397867, hp := Block33536.hp397867, r := 97033, t := 277858, hrt := by decide, hc1 := Block33536.hc1397867, hpExp := Block33536.hpExp397867, ht := by decide },
  { original := ⟨33583, by norm_num⟩, p := 397897, hp := Block33536.hp397897, r := 215165, t := 289790, hrt := by decide, hc1 := Block33536.hc1397897, hpExp := Block33536.hpExp397897, ht := by decide },
  { original := ⟨33584, by norm_num⟩, p := 397907, hp := Block33536.hp397907, r := 73928, t := 24495, hrt := by decide, hc1 := Block33536.hc1397907, hpExp := Block33536.hpExp397907, ht := by decide },
  { original := ⟨33585, by norm_num⟩, p := 397921, hp := Block33536.hp397921, r := 25012, t := 302733, hrt := by decide, hc1 := Block33536.hc1397921, hpExp := Block33536.hpExp397921, ht := by decide },
  { original := ⟨33586, by norm_num⟩, p := 397939, hp := Block33536.hp397939, r := 232185, t := 89602, hrt := by decide, hc1 := Block33536.hc1397939, hpExp := Block33536.hpExp397939, ht := by decide },
  { original := ⟨33587, by norm_num⟩, p := 397951, hp := Block33536.hp397951, r := 251004, t := 379415, hrt := by decide, hc1 := Block33536.hc1397951, hpExp := Block33536.hpExp397951, ht := by decide },
  { original := ⟨33588, by norm_num⟩, p := 397981, hp := Block33536.hp397981, r := 242869, t := 187854, hrt := by decide, hc1 := Block33536.hc1397981, hpExp := Block33536.hpExp397981, ht := by decide },
  { original := ⟨33589, by norm_num⟩, p := 398011, hp := Block33536.hp398011, r := 343233, t := 109480, hrt := by decide, hc1 := Block33536.hc1398011, hpExp := Block33536.hpExp398011, ht := by decide },
  { original := ⟨33590, by norm_num⟩, p := 398033, hp := Block33536.hp398033, r := 145811, t := 214100, hrt := by decide, hc1 := Block33536.hc1398033, hpExp := Block33536.hpExp398033, ht := by decide },
  { original := ⟨33591, by norm_num⟩, p := 398039, hp := Block33536.hp398039, r := 18579, t := 381790, hrt := by decide, hc1 := Block33536.hc1398039, hpExp := Block33536.hpExp398039, ht := by decide },
  { original := ⟨33592, by norm_num⟩, p := 398039, hp := Block33536.hp398039, r := 182518, t := 161551, hrt := by decide, hc1 := Block33536.hc1398039, hpExp := Block33536.hpExp398039, ht := by decide },
  { original := ⟨33593, by norm_num⟩, p := 398039, hp := Block33536.hp398039, r := 289909, t := 252737, hrt := by decide, hc1 := Block33536.hc1398039, hpExp := Block33536.hpExp398039, ht := by decide },
  { original := ⟨33594, by norm_num⟩, p := 398087, hp := Block33536.hp398087, r := 10650, t := 170741, hrt := by decide, hc1 := Block33536.hc1398087, hpExp := Block33536.hpExp398087, ht := by decide },
  { original := ⟨33595, by norm_num⟩, p := 398117, hp := Block33536.hp398117, r := 312363, t := 177289, hrt := by decide, hc1 := Block33536.hc1398117, hpExp := Block33536.hpExp398117, ht := by decide },
  { original := ⟨33596, by norm_num⟩, p := 398119, hp := Block33536.hp398119, r := 337366, t := 328678, hrt := by decide, hc1 := Block33536.hc1398119, hpExp := Block33536.hpExp398119, ht := by decide },
  { original := ⟨33597, by norm_num⟩, p := 398129, hp := Block33536.hp398129, r := 7447, t := 89587, hrt := by decide, hc1 := Block33536.hc1398129, hpExp := Block33536.hpExp398129, ht := by decide },
  { original := ⟨33598, by norm_num⟩, p := 398129, hp := Block33536.hp398129, r := 43459, t := 333773, hrt := by decide, hc1 := Block33536.hc1398129, hpExp := Block33536.hpExp398129, ht := by decide },
  { original := ⟨33599, by norm_num⟩, p := 398129, hp := Block33536.hp398129, r := 324606, t := 372898, hrt := by decide, hc1 := Block33536.hc1398129, hpExp := Block33536.hpExp398129, ht := by decide },
  { original := ⟨33600, by norm_num⟩, p := 398149, hp := Block33536.hp398149, r := 38888, t := 118009, hrt := by decide, hc1 := Block33536.hc1398149, hpExp := Block33536.hpExp398149, ht := by decide },
  { original := ⟨33601, by norm_num⟩, p := 398171, hp := Block33536.hp398171, r := 265298, t := 94878, hrt := by decide, hc1 := Block33536.hc1398171, hpExp := Block33536.hpExp398171, ht := by decide },
  { original := ⟨33602, by norm_num⟩, p := 398213, hp := Block33536.hp398213, r := 99198, t := 255377, hrt := by decide, hc1 := Block33536.hc1398213, hpExp := Block33536.hpExp398213, ht := by decide },
  { original := ⟨33603, by norm_num⟩, p := 398219, hp := Block33536.hp398219, r := 264709, t := 361089, hrt := by decide, hc1 := Block33536.hc1398219, hpExp := Block33536.hpExp398219, ht := by decide },
  { original := ⟨33604, by norm_num⟩, p := 398227, hp := Block33536.hp398227, r := 542, t := 148484, hrt := by decide, hc1 := Block33536.hc1398227, hpExp := Block33536.hpExp398227, ht := by decide },
  { original := ⟨33605, by norm_num⟩, p := 398227, hp := Block33536.hp398227, r := 112051, t := 236749, hrt := by decide, hc1 := Block33536.hc1398227, hpExp := Block33536.hpExp398227, ht := by decide },
  { original := ⟨33606, by norm_num⟩, p := 398227, hp := Block33536.hp398227, r := 223899, t := 12994, hrt := by decide, hc1 := Block33536.hc1398227, hpExp := Block33536.hpExp398227, ht := by decide },
  { original := ⟨33607, by norm_num⟩, p := 398249, hp := Block33536.hp398249, r := 75095, t := 213437, hrt := by decide, hc1 := Block33536.hc1398249, hpExp := Block33536.hpExp398249, ht := by decide },
  { original := ⟨33608, by norm_num⟩, p := 398261, hp := Block33536.hp398261, r := 131392, t := 176249, hrt := by decide, hc1 := Block33536.hc1398261, hpExp := Block33536.hpExp398261, ht := by decide },
  { original := ⟨33609, by norm_num⟩, p := 398261, hp := Block33536.hp398261, r := 213611, t := 296111, hrt := by decide, hc1 := Block33536.hc1398261, hpExp := Block33536.hpExp398261, ht := by decide },
  { original := ⟨33610, by norm_num⟩, p := 398261, hp := Block33536.hp398261, r := 376973, t := 324162, hrt := by decide, hc1 := Block33536.hc1398261, hpExp := Block33536.hpExp398261, ht := by decide },
  { original := ⟨33611, by norm_num⟩, p := 398267, hp := Block33536.hp398267, r := 216255, t := 49865, hrt := by decide, hc1 := Block33536.hc1398267, hpExp := Block33536.hpExp398267, ht := by decide },
  { original := ⟨33612, by norm_num⟩, p := 398287, hp := Block33536.hp398287, r := 173624, t := 55399, hrt := by decide, hc1 := Block33536.hc1398287, hpExp := Block33536.hpExp398287, ht := by decide },
  { original := ⟨33613, by norm_num⟩, p := 398303, hp := Block33536.hp398303, r := 84704, t := 270629, hrt := by decide, hc1 := Block33536.hc1398303, hpExp := Block33536.hpExp398303, ht := by decide },
  { original := ⟨33614, by norm_num⟩, p := 398303, hp := Block33536.hp398303, r := 99302, t := 2417, hrt := by decide, hc1 := Block33536.hc1398303, hpExp := Block33536.hpExp398303, ht := by decide },
  { original := ⟨33615, by norm_num⟩, p := 398303, hp := Block33536.hp398303, r := 294414, t := 125257, hrt := by decide, hc1 := Block33536.hc1398303, hpExp := Block33536.hpExp398303, ht := by decide },
  { original := ⟨33616, by norm_num⟩, p := 398339, hp := Block33536.hp398339, r := 233611, t := 76100, hrt := by decide, hc1 := Block33536.hc1398339, hpExp := Block33536.hpExp398339, ht := by decide },
  { original := ⟨33617, by norm_num⟩, p := 398341, hp := Block33536.hp398341, r := 129702, t := 81590, hrt := by decide, hc1 := Block33536.hc1398341, hpExp := Block33536.hpExp398341, ht := by decide },
  { original := ⟨33618, by norm_num⟩, p := 398347, hp := Block33536.hp398347, r := 257081, t := 282583, hrt := by decide, hc1 := Block33536.hc1398347, hpExp := Block33536.hpExp398347, ht := by decide },
  { original := ⟨33619, by norm_num⟩, p := 398357, hp := Block33536.hp398357, r := 63620, t := 365276, hrt := by decide, hc1 := Block33536.hc1398357, hpExp := Block33536.hpExp398357, ht := by decide },
  { original := ⟨33620, by norm_num⟩, p := 398357, hp := Block33536.hp398357, r := 303971, t := 127984, hrt := by decide, hc1 := Block33536.hc1398357, hpExp := Block33536.hpExp398357, ht := by decide },
  { original := ⟨33621, by norm_num⟩, p := 398357, hp := Block33536.hp398357, r := 350149, t := 303454, hrt := by decide, hc1 := Block33536.hc1398357, hpExp := Block33536.hpExp398357, ht := by decide },
  { original := ⟨33622, by norm_num⟩, p := 398369, hp := Block33536.hp398369, r := 2214, t := 71331, hrt := by decide, hc1 := Block33536.hc1398369, hpExp := Block33536.hpExp398369, ht := by decide },
  { original := ⟨33623, by norm_num⟩, p := 398393, hp := Block33536.hp398393, r := 21769, t := 206975, hrt := by decide, hc1 := Block33536.hc1398393, hpExp := Block33536.hpExp398393, ht := by decide },
  { original := ⟨33624, by norm_num⟩, p := 398393, hp := Block33536.hp398393, r := 217281, t := 284662, hrt := by decide, hc1 := Block33536.hc1398393, hpExp := Block33536.hpExp398393, ht := by decide },
  { original := ⟨33625, by norm_num⟩, p := 398393, hp := Block33536.hp398393, r := 356901, t := 305149, hrt := by decide, hc1 := Block33536.hc1398393, hpExp := Block33536.hpExp398393, ht := by decide },
  { original := ⟨33626, by norm_num⟩, p := 398407, hp := Block33536.hp398407, r := 154274, t := 272006, hrt := by decide, hc1 := Block33536.hc1398407, hpExp := Block33536.hpExp398407, ht := by decide },
  { original := ⟨33627, by norm_num⟩, p := 398417, hp := Block33536.hp398417, r := 353981, t := 267072, hrt := by decide, hc1 := Block33536.hc1398417, hpExp := Block33536.hpExp398417, ht := by decide },
  { original := ⟨33628, by norm_num⟩, p := 398441, hp := Block33536.hp398441, r := 303728, t := 246093, hrt := by decide, hc1 := Block33536.hc1398441, hpExp := Block33536.hpExp398441, ht := by decide },
  { original := ⟨33629, by norm_num⟩, p := 398467, hp := Block33536.hp398467, r := 26679, t := 284651, hrt := by decide, hc1 := Block33536.hc1398467, hpExp := Block33536.hpExp398467, ht := by decide },
  { original := ⟨33630, by norm_num⟩, p := 398467, hp := Block33536.hp398467, r := 111034, t := 365712, hrt := by decide, hc1 := Block33536.hc1398467, hpExp := Block33536.hpExp398467, ht := by decide },
  { original := ⟨33631, by norm_num⟩, p := 398467, hp := Block33536.hp398467, r := 374631, t := 146571, hrt := by decide, hc1 := Block33536.hc1398467, hpExp := Block33536.hpExp398467, ht := by decide },
  { original := ⟨33632, by norm_num⟩, p := 398477, hp := Block33536.hp398477, r := 172353, t := 314891, hrt := by decide, hc1 := Block33536.hc1398477, hpExp := Block33536.hpExp398477, ht := by decide },
  { original := ⟨33633, by norm_num⟩, p := 398539, hp := Block33536.hp398539, r := 154315, t := 301384, hrt := by decide, hc1 := Block33536.hc1398539, hpExp := Block33536.hpExp398539, ht := by decide },
  { original := ⟨33634, by norm_num⟩, p := 398539, hp := Block33536.hp398539, r := 295728, t := 53573, hrt := by decide, hc1 := Block33536.hc1398539, hpExp := Block33536.hpExp398539, ht := by decide },
  { original := ⟨33635, by norm_num⟩, p := 398539, hp := Block33536.hp398539, r := 347552, t := 43582, hrt := by decide, hc1 := Block33536.hc1398539, hpExp := Block33536.hpExp398539, ht := by decide },
  { original := ⟨33636, by norm_num⟩, p := 398543, hp := Block33536.hp398543, r := 89497, t := 96489, hrt := by decide, hc1 := Block33536.hc1398543, hpExp := Block33536.hpExp398543, ht := by decide },
  { original := ⟨33637, by norm_num⟩, p := 398543, hp := Block33536.hp398543, r := 335616, t := 193258, hrt := by decide, hc1 := Block33536.hc1398543, hpExp := Block33536.hpExp398543, ht := by decide },
  { original := ⟨33638, by norm_num⟩, p := 398543, hp := Block33536.hp398543, r := 340829, t := 108796, hrt := by decide, hc1 := Block33536.hc1398543, hpExp := Block33536.hpExp398543, ht := by decide },
  { original := ⟨33639, by norm_num⟩, p := 398549, hp := Block33536.hp398549, r := 144964, t := 280623, hrt := by decide, hc1 := Block33536.hc1398549, hpExp := Block33536.hpExp398549, ht := by decide },
  { original := ⟨33640, by norm_num⟩, p := 398569, hp := Block33536.hp398569, r := 146442, t := 210873, hrt := by decide, hc1 := Block33536.hc1398569, hpExp := Block33536.hpExp398569, ht := by decide },
  { original := ⟨33641, by norm_num⟩, p := 398581, hp := Block33536.hp398581, r := 82808, t := 289253, hrt := by decide, hc1 := Block33536.hc1398581, hpExp := Block33536.hpExp398581, ht := by decide },
  { original := ⟨33642, by norm_num⟩, p := 398591, hp := Block33536.hp398591, r := 233784, t := 120525, hrt := by decide, hc1 := Block33536.hc1398591, hpExp := Block33536.hpExp398591, ht := by decide },
  { original := ⟨33643, by norm_num⟩, p := 398591, hp := Block33536.hp398591, r := 291746, t := 336442, hrt := by decide, hc1 := Block33536.hc1398591, hpExp := Block33536.hpExp398591, ht := by decide },
  { original := ⟨33644, by norm_num⟩, p := 398591, hp := Block33536.hp398591, r := 388415, t := 340215, hrt := by decide, hc1 := Block33536.hc1398591, hpExp := Block33536.hpExp398591, ht := by decide },
  { original := ⟨33645, by norm_num⟩, p := 398609, hp := Block33536.hp398609, r := 72274, t := 345146, hrt := by decide, hc1 := Block33536.hc1398609, hpExp := Block33536.hpExp398609, ht := by decide },
  { original := ⟨33646, by norm_num⟩, p := 398609, hp := Block33536.hp398609, r := 206308, t := 18574, hrt := by decide, hc1 := Block33536.hc1398609, hpExp := Block33536.hpExp398609, ht := by decide },
  { original := ⟨33647, by norm_num⟩, p := 398609, hp := Block33536.hp398609, r := 261664, t := 34889, hrt := by decide, hc1 := Block33536.hc1398609, hpExp := Block33536.hpExp398609, ht := by decide },
  { original := ⟨33648, by norm_num⟩, p := 398611, hp := Block33536.hp398611, r := 126973, t := 20782, hrt := by decide, hc1 := Block33536.hc1398611, hpExp := Block33536.hpExp398611, ht := by decide },
  { original := ⟨33649, by norm_num⟩, p := 398627, hp := Block33536.hp398627, r := 348259, t := 259439, hrt := by decide, hc1 := Block33536.hc1398627, hpExp := Block33536.hpExp398627, ht := by decide },
  { original := ⟨33650, by norm_num⟩, p := 398669, hp := Block33536.hp398669, r := 52217, t := 167015, hrt := by decide, hc1 := Block33536.hc1398669, hpExp := Block33536.hpExp398669, ht := by decide },
  { original := ⟨33651, by norm_num⟩, p := 398669, hp := Block33536.hp398669, r := 342784, t := 390569, hrt := by decide, hc1 := Block33536.hc1398669, hpExp := Block33536.hpExp398669, ht := by decide },
  { original := ⟨33652, by norm_num⟩, p := 398669, hp := Block33536.hp398669, r := 355921, t := 239754, hrt := by decide, hc1 := Block33536.hc1398669, hpExp := Block33536.hpExp398669, ht := by decide },
  { original := ⟨33653, by norm_num⟩, p := 398683, hp := Block33536.hp398683, r := 51436, t := 260333, hrt := by decide, hc1 := Block33536.hc1398683, hpExp := Block33536.hpExp398683, ht := by decide },
  { original := ⟨33654, by norm_num⟩, p := 398683, hp := Block33536.hp398683, r := 248269, t := 332833, hrt := by decide, hc1 := Block33536.hc1398683, hpExp := Block33536.hpExp398683, ht := by decide },
  { original := ⟨33655, by norm_num⟩, p := 398683, hp := Block33536.hp398683, r := 362517, t := 204200, hrt := by decide, hc1 := Block33536.hc1398683, hpExp := Block33536.hpExp398683, ht := by decide },
  { original := ⟨33656, by norm_num⟩, p := 398693, hp := Block33536.hp398693, r := 391874, t := 255449, hrt := by decide, hc1 := Block33536.hc1398693, hpExp := Block33536.hpExp398693, ht := by decide },
  { original := ⟨33657, by norm_num⟩, p := 398731, hp := Block33536.hp398731, r := 266999, t := 156856, hrt := by decide, hc1 := Block33536.hc1398731, hpExp := Block33536.hpExp398731, ht := by decide },
  { original := ⟨33658, by norm_num⟩, p := 398771, hp := Block33536.hp398771, r := 230980, t := 308750, hrt := by decide, hc1 := Block33536.hc1398771, hpExp := Block33536.hpExp398771, ht := by decide },
  { original := ⟨33659, by norm_num⟩, p := 398813, hp := Block33536.hp398813, r := 329906, t := 31855, hrt := by decide, hc1 := Block33536.hc1398813, hpExp := Block33536.hpExp398813, ht := by decide },
  { original := ⟨33660, by norm_num⟩, p := 398819, hp := Block33536.hp398819, r := 348811, t := 370954, hrt := by decide, hc1 := Block33536.hc1398819, hpExp := Block33536.hpExp398819, ht := by decide },
  { original := ⟨33661, by norm_num⟩, p := 398833, hp := Block33536.hp398833, r := 240083, t := 198030, hrt := by decide, hc1 := Block33536.hc1398833, hpExp := Block33536.hpExp398833, ht := by decide },
  { original := ⟨33662, by norm_num⟩, p := 398887, hp := Block33536.hp398887, r := 54689, t := 380109, hrt := by decide, hc1 := Block33536.hc1398887, hpExp := Block33536.hpExp398887, ht := by decide },
  { original := ⟨33663, by norm_num⟩, p := 398903, hp := Block33536.hp398903, r := 266499, t := 354155, hrt := by decide, hc1 := Block33536.hc1398903, hpExp := Block33536.hpExp398903, ht := by decide },
  { original := ⟨33664, by norm_num⟩, p := 398917, hp := Block33536.hp398917, r := 136526, t := 128008, hrt := by decide, hc1 := Block33536.hc1398917, hpExp := Block33536.hpExp398917, ht := by decide },
  { original := ⟨33665, by norm_num⟩, p := 398921, hp := Block33536.hp398921, r := 261068, t := 371814, hrt := by decide, hc1 := Block33536.hc1398921, hpExp := Block33536.hpExp398921, ht := by decide },
  { original := ⟨33666, by norm_num⟩, p := 398977, hp := Block33536.hp398977, r := 188914, t := 96940, hrt := by decide, hc1 := Block33536.hc1398977, hpExp := Block33536.hpExp398977, ht := by decide },
  { original := ⟨33667, by norm_num⟩, p := 399031, hp := Block33536.hp399031, r := 88637, t := 34118, hrt := by decide, hc1 := Block33536.hc1399031, hpExp := Block33536.hpExp399031, ht := by decide },
  { original := ⟨33668, by norm_num⟩, p := 399031, hp := Block33536.hp399031, r := 305574, t := 4543, hrt := by decide, hc1 := Block33536.hc1399031, hpExp := Block33536.hpExp399031, ht := by decide },
  { original := ⟨33669, by norm_num⟩, p := 399031, hp := Block33536.hp399031, r := 325546, t := 360370, hrt := by decide, hc1 := Block33536.hc1399031, hpExp := Block33536.hpExp399031, ht := by decide },
  { original := ⟨33670, by norm_num⟩, p := 399043, hp := Block33536.hp399043, r := 262165, t := 42876, hrt := by decide, hc1 := Block33536.hc1399043, hpExp := Block33536.hpExp399043, ht := by decide },
  { original := ⟨33671, by norm_num⟩, p := 399067, hp := Block33536.hp399067, r := 74658, t := 389866, hrt := by decide, hc1 := Block33536.hc1399067, hpExp := Block33536.hpExp399067, ht := by decide },
  { original := ⟨33672, by norm_num⟩, p := 399067, hp := Block33536.hp399067, r := 88176, t := 34775, hrt := by decide, hc1 := Block33536.hc1399067, hpExp := Block33536.hpExp399067, ht := by decide },
  { original := ⟨33673, by norm_num⟩, p := 399067, hp := Block33536.hp399067, r := 278941, t := 373493, hrt := by decide, hc1 := Block33536.hc1399067, hpExp := Block33536.hpExp399067, ht := by decide },
  { original := ⟨33674, by norm_num⟩, p := 399071, hp := Block33536.hp399071, r := 270699, t := 229397, hrt := by decide, hc1 := Block33536.hc1399071, hpExp := Block33536.hpExp399071, ht := by decide },
  { original := ⟨33675, by norm_num⟩, p := 399079, hp := Block33536.hp399079, r := 37275, t := 333255, hrt := by decide, hc1 := Block33536.hc1399079, hpExp := Block33536.hpExp399079, ht := by decide },
  { original := ⟨33676, by norm_num⟩, p := 399079, hp := Block33536.hp399079, r := 76999, t := 67541, hrt := by decide, hc1 := Block33536.hc1399079, hpExp := Block33536.hpExp399079, ht := by decide },
  { original := ⟨33677, by norm_num⟩, p := 399079, hp := Block33536.hp399079, r := 114057, t := 397362, hrt := by decide, hc1 := Block33536.hc1399079, hpExp := Block33536.hpExp399079, ht := by decide },
  { original := ⟨33678, by norm_num⟩, p := 399097, hp := Block33536.hp399097, r := 31063, t := 203817, hrt := by decide, hc1 := Block33536.hc1399097, hpExp := Block33536.hpExp399097, ht := by decide },
  { original := ⟨33679, by norm_num⟩, p := 399101, hp := Block33536.hp399101, r := 168590, t := 34878, hrt := by decide, hc1 := Block33536.hc1399101, hpExp := Block33536.hpExp399101, ht := by decide },
  { original := ⟨33680, by norm_num⟩, p := 399107, hp := Block33536.hp399107, r := 390755, t := 398843, hrt := by decide, hc1 := Block33536.hc1399107, hpExp := Block33536.hpExp399107, ht := by decide },
  { original := ⟨33681, by norm_num⟩, p := 399131, hp := Block33536.hp399131, r := 16016, t := 115043, hrt := by decide, hc1 := Block33536.hc1399131, hpExp := Block33536.hpExp399131, ht := by decide },
  { original := ⟨33682, by norm_num⟩, p := 399149, hp := Block33536.hp399149, r := 134998, t := 165020, hrt := by decide, hc1 := Block33536.hc1399149, hpExp := Block33536.hpExp399149, ht := by decide },
  { original := ⟨33683, by norm_num⟩, p := 399173, hp := Block33536.hp399173, r := 36322, t := 57067, hrt := by decide, hc1 := Block33536.hc1399173, hpExp := Block33536.hpExp399173, ht := by decide },
  { original := ⟨33684, by norm_num⟩, p := 399181, hp := Block33536.hp399181, r := 370338, t := 374727, hrt := by decide, hc1 := Block33536.hc1399181, hpExp := Block33536.hpExp399181, ht := by decide },
  { original := ⟨33685, by norm_num⟩, p := 399221, hp := Block33536.hp399221, r := 42641, t := 363145, hrt := by decide, hc1 := Block33536.hc1399221, hpExp := Block33536.hpExp399221, ht := by decide },
  { original := ⟨33686, by norm_num⟩, p := 399227, hp := Block33536.hp399227, r := 157310, t := 69756, hrt := by decide, hc1 := Block33536.hc1399227, hpExp := Block33536.hpExp399227, ht := by decide },
  { original := ⟨33687, by norm_num⟩, p := 399227, hp := Block33536.hp399227, r := 163066, t := 40011, hrt := by decide, hc1 := Block33536.hc1399227, hpExp := Block33536.hpExp399227, ht := by decide },
  { original := ⟨33688, by norm_num⟩, p := 399227, hp := Block33536.hp399227, r := 379161, t := 289460, hrt := by decide, hc1 := Block33536.hc1399227, hpExp := Block33536.hpExp399227, ht := by decide },
  { original := ⟨33689, by norm_num⟩, p := 399239, hp := Block33536.hp399239, r := 317345, t := 20136, hrt := by decide, hc1 := Block33536.hc1399239, hpExp := Block33536.hpExp399239, ht := by decide },
  { original := ⟨33690, by norm_num⟩, p := 399271, hp := Block33536.hp399271, r := 268323, t := 306507, hrt := by decide, hc1 := Block33536.hc1399271, hpExp := Block33536.hpExp399271, ht := by decide },
  { original := ⟨33691, by norm_num⟩, p := 399271, hp := Block33536.hp399271, r := 323196, t := 282566, hrt := by decide, hc1 := Block33536.hc1399271, hpExp := Block33536.hpExp399271, ht := by decide },
  { original := ⟨33692, by norm_num⟩, p := 399271, hp := Block33536.hp399271, r := 335286, t := 209469, hrt := by decide, hc1 := Block33536.hc1399271, hpExp := Block33536.hpExp399271, ht := by decide },
  { original := ⟨33693, by norm_num⟩, p := 399379, hp := Block33536.hp399379, r := 269527, t := 79217, hrt := by decide, hc1 := Block33536.hc1399379, hpExp := Block33536.hpExp399379, ht := by decide },
  { original := ⟨33694, by norm_num⟩, p := 399403, hp := Block33536.hp399403, r := 253163, t := 29516, hrt := by decide, hc1 := Block33536.hc1399403, hpExp := Block33536.hpExp399403, ht := by decide },
  { original := ⟨33695, by norm_num⟩, p := 399403, hp := Block33536.hp399403, r := 276323, t := 165327, hrt := by decide, hc1 := Block33536.hc1399403, hpExp := Block33536.hpExp399403, ht := by decide },
  { original := ⟨33696, by norm_num⟩, p := 399403, hp := Block33536.hp399403, r := 373063, t := 204560, hrt := by decide, hc1 := Block33536.hc1399403, hpExp := Block33536.hpExp399403, ht := by decide },
  { original := ⟨33697, by norm_num⟩, p := 399439, hp := Block33536.hp399439, r := 60980, t := 205077, hrt := by decide, hc1 := Block33536.hc1399439, hpExp := Block33536.hpExp399439, ht := by decide },
  { original := ⟨33698, by norm_num⟩, p := 399493, hp := Block33536.hp399493, r := 104568, t := 286600, hrt := by decide, hc1 := Block33536.hc1399493, hpExp := Block33536.hpExp399493, ht := by decide },
  { original := ⟨33699, by norm_num⟩, p := 399499, hp := Block33536.hp399499, r := 374251, t := 198918, hrt := by decide, hc1 := Block33536.hc1399499, hpExp := Block33536.hpExp399499, ht := by decide },
  { original := ⟨33700, by norm_num⟩, p := 399523, hp := Block33536.hp399523, r := 277626, t := 279677, hrt := by decide, hc1 := Block33536.hc1399523, hpExp := Block33536.hpExp399523, ht := by decide },
  { original := ⟨33701, by norm_num⟩, p := 399527, hp := Block33536.hp399527, r := 346397, t := 98875, hrt := by decide, hc1 := Block33536.hc1399527, hpExp := Block33536.hpExp399527, ht := by decide },
  { original := ⟨33702, by norm_num⟩, p := 399541, hp := Block33536.hp399541, r := 270913, t := 42968, hrt := by decide, hc1 := Block33536.hc1399541, hpExp := Block33536.hpExp399541, ht := by decide },
  { original := ⟨33703, by norm_num⟩, p := 399557, hp := Block33536.hp399557, r := 271136, t := 269148, hrt := by decide, hc1 := Block33536.hc1399557, hpExp := Block33536.hpExp399557, ht := by decide },
  { original := ⟨33704, by norm_num⟩, p := 399583, hp := Block33536.hp399583, r := 25501, t := 48287, hrt := by decide, hc1 := Block33536.hc1399583, hpExp := Block33536.hpExp399583, ht := by decide },
  { original := ⟨33705, by norm_num⟩, p := 399587, hp := Block33536.hp399587, r := 63959, t := 4231, hrt := by decide, hc1 := Block33536.hc1399587, hpExp := Block33536.hpExp399587, ht := by decide },
  { original := ⟨33706, by norm_num⟩, p := 399601, hp := Block33536.hp399601, r := 127428, t := 353885, hrt := by decide, hc1 := Block33536.hc1399601, hpExp := Block33536.hpExp399601, ht := by decide },
  { original := ⟨33707, by norm_num⟩, p := 399613, hp := Block33536.hp399613, r := 109294, t := 160358, hrt := by decide, hc1 := Block33536.hc1399613, hpExp := Block33536.hpExp399613, ht := by decide },
  { original := ⟨33708, by norm_num⟩, p := 399613, hp := Block33536.hp399613, r := 143117, t := 399097, hrt := by decide, hc1 := Block33536.hc1399613, hpExp := Block33536.hpExp399613, ht := by decide },
  { original := ⟨33709, by norm_num⟩, p := 399613, hp := Block33536.hp399613, r := 280486, t := 239771, hrt := by decide, hc1 := Block33536.hc1399613, hpExp := Block33536.hpExp399613, ht := by decide },
  { original := ⟨33710, by norm_num⟩, p := 399617, hp := Block33536.hp399617, r := 72769, t := 14675, hrt := by decide, hc1 := Block33536.hc1399617, hpExp := Block33536.hpExp399617, ht := by decide },
  { original := ⟨33711, by norm_num⟩, p := 399617, hp := Block33536.hp399617, r := 213124, t := 68632, hrt := by decide, hc1 := Block33536.hc1399617, hpExp := Block33536.hpExp399617, ht := by decide },
  { original := ⟨33712, by norm_num⟩, p := 399617, hp := Block33536.hp399617, r := 222881, t := 316310, hrt := by decide, hc1 := Block33536.hc1399617, hpExp := Block33536.hpExp399617, ht := by decide },
  { original := ⟨33713, by norm_num⟩, p := 399643, hp := Block33536.hp399643, r := 271889, t := 135975, hrt := by decide, hc1 := Block33536.hc1399643, hpExp := Block33536.hpExp399643, ht := by decide },
  { original := ⟨33714, by norm_num⟩, p := 399647, hp := Block33536.hp399647, r := 38696, t := 326823, hrt := by decide, hc1 := Block33536.hc1399647, hpExp := Block33536.hpExp399647, ht := by decide },
  { original := ⟨33715, by norm_num⟩, p := 399667, hp := Block33536.hp399667, r := 110145, t := 58164, hrt := by decide, hc1 := Block33536.hc1399667, hpExp := Block33536.hpExp399667, ht := by decide },
  { original := ⟨33716, by norm_num⟩, p := 399677, hp := Block33536.hp399677, r := 129619, t := 297723, hrt := by decide, hc1 := Block33536.hc1399677, hpExp := Block33536.hpExp399677, ht := by decide },
  { original := ⟨33717, by norm_num⟩, p := 399677, hp := Block33536.hp399677, r := 337224, t := 361192, hrt := by decide, hc1 := Block33536.hc1399677, hpExp := Block33536.hpExp399677, ht := by decide },
  { original := ⟨33718, by norm_num⟩, p := 399677, hp := Block33536.hp399677, r := 354534, t := 140439, hrt := by decide, hc1 := Block33536.hc1399677, hpExp := Block33536.hpExp399677, ht := by decide },
  { original := ⟨33719, by norm_num⟩, p := 399691, hp := Block33536.hp399691, r := 69681, t := 125891, hrt := by decide, hc1 := Block33536.hc1399691, hpExp := Block33536.hpExp399691, ht := by decide },
  { original := ⟨33720, by norm_num⟩, p := 399719, hp := Block33536.hp399719, r := 360439, t := 11658, hrt := by decide, hc1 := Block33536.hc1399719, hpExp := Block33536.hpExp399719, ht := by decide },
  { original := ⟨33721, by norm_num⟩, p := 399727, hp := Block33536.hp399727, r := 116126, t := 237516, hrt := by decide, hc1 := Block33536.hc1399727, hpExp := Block33536.hpExp399727, ht := by decide },
  { original := ⟨33722, by norm_num⟩, p := 399727, hp := Block33536.hp399727, r := 193532, t := 343253, hrt := by decide, hc1 := Block33536.hc1399727, hpExp := Block33536.hpExp399727, ht := by decide },
  { original := ⟨33723, by norm_num⟩, p := 399727, hp := Block33536.hp399727, r := 235380, t := 218685, hrt := by decide, hc1 := Block33536.hc1399727, hpExp := Block33536.hpExp399727, ht := by decide },
  { original := ⟨33724, by norm_num⟩, p := 399731, hp := Block33536.hp399731, r := 210025, t := 353251, hrt := by decide, hc1 := Block33536.hc1399731, hpExp := Block33536.hpExp399731, ht := by decide },
  { original := ⟨33725, by norm_num⟩, p := 399757, hp := Block33536.hp399757, r := 217288, t := 366461, hrt := by decide, hc1 := Block33536.hc1399757, hpExp := Block33536.hpExp399757, ht := by decide },
  { original := ⟨33726, by norm_num⟩, p := 399761, hp := Block33536.hp399761, r := 100681, t := 206976, hrt := by decide, hc1 := Block33536.hc1399761, hpExp := Block33536.hpExp399761, ht := by decide },
  { original := ⟨33727, by norm_num⟩, p := 399761, hp := Block33536.hp399761, r := 220619, t := 395860, hrt := by decide, hc1 := Block33536.hc1399761, hpExp := Block33536.hpExp399761, ht := by decide },
  { original := ⟨33728, by norm_num⟩, p := 399761, hp := Block33536.hp399761, r := 259373, t := 196686, hrt := by decide, hc1 := Block33536.hc1399761, hpExp := Block33536.hpExp399761, ht := by decide },
  { original := ⟨33729, by norm_num⟩, p := 399787, hp := Block33536.hp399787, r := 901, t := 153178, hrt := by decide, hc1 := Block33536.hc1399787, hpExp := Block33536.hpExp399787, ht := by decide },
  { original := ⟨33730, by norm_num⟩, p := 399787, hp := Block33536.hp399787, r := 370401, t := 267198, hrt := by decide, hc1 := Block33536.hc1399787, hpExp := Block33536.hpExp399787, ht := by decide },
  { original := ⟨33731, by norm_num⟩, p := 399787, hp := Block33536.hp399787, r := 379921, t := 379198, hrt := by decide, hc1 := Block33536.hc1399787, hpExp := Block33536.hpExp399787, ht := by decide },
  { original := ⟨33732, by norm_num⟩, p := 399793, hp := Block33536.hp399793, r := 69376, t := 206926, hrt := by decide, hc1 := Block33536.hc1399793, hpExp := Block33536.hpExp399793, ht := by decide },
  { original := ⟨33733, by norm_num⟩, p := 399793, hp := Block33536.hp399793, r := 71203, t := 185413, hrt := by decide, hc1 := Block33536.hc1399793, hpExp := Block33536.hpExp399793, ht := by decide },
  { original := ⟨33734, by norm_num⟩, p := 399793, hp := Block33536.hp399793, r := 302074, t := 7454, hrt := by decide, hc1 := Block33536.hc1399793, hpExp := Block33536.hpExp399793, ht := by decide },
  { original := ⟨33735, by norm_num⟩, p := 399851, hp := Block33536.hp399851, r := 125039, t := 237968, hrt := by decide, hc1 := Block33536.hc1399851, hpExp := Block33536.hpExp399851, ht := by decide },
  { original := ⟨33736, by norm_num⟩, p := 399851, hp := Block33536.hp399851, r := 170843, t := 399806, hrt := by decide, hc1 := Block33536.hc1399851, hpExp := Block33536.hpExp399851, ht := by decide },
  { original := ⟨33737, by norm_num⟩, p := 399851, hp := Block33536.hp399851, r := 389994, t := 161928, hrt := by decide, hc1 := Block33536.hc1399851, hpExp := Block33536.hpExp399851, ht := by decide },
  { original := ⟨33738, by norm_num⟩, p := 399853, hp := Block33536.hp399853, r := 176631, t := 326503, hrt := by decide, hc1 := Block33536.hc1399853, hpExp := Block33536.hpExp399853, ht := by decide },
  { original := ⟨33739, by norm_num⟩, p := 399853, hp := Block33536.hp399853, r := 194638, t := 48791, hrt := by decide, hc1 := Block33536.hc1399853, hpExp := Block33536.hpExp399853, ht := by decide },
  { original := ⟨33740, by norm_num⟩, p := 399853, hp := Block33536.hp399853, r := 245589, t := 24559, hrt := by decide, hc1 := Block33536.hc1399853, hpExp := Block33536.hpExp399853, ht := by decide },
  { original := ⟨33741, by norm_num⟩, p := 399871, hp := Block33536.hp399871, r := 386037, t := 187614, hrt := by decide, hc1 := Block33536.hc1399871, hpExp := Block33536.hpExp399871, ht := by decide },
  { original := ⟨33742, by norm_num⟩, p := 399887, hp := Block33536.hp399887, r := 236347, t := 253000, hrt := by decide, hc1 := Block33536.hc1399887, hpExp := Block33536.hpExp399887, ht := by decide },
  { original := ⟨33743, by norm_num⟩, p := 399899, hp := Block33536.hp399899, r := 240036, t := 220128, hrt := by decide, hc1 := Block33536.hc1399899, hpExp := Block33536.hpExp399899, ht := by decide },
  { original := ⟨33744, by norm_num⟩, p := 399913, hp := Block33536.hp399913, r := 35766, t := 96288, hrt := by decide, hc1 := Block33536.hc1399913, hpExp := Block33536.hpExp399913, ht := by decide },
  { original := ⟨33745, by norm_num⟩, p := 399913, hp := Block33536.hp399913, r := 84624, t := 315733, hrt := by decide, hc1 := Block33536.hc1399913, hpExp := Block33536.hpExp399913, ht := by decide },
  { original := ⟨33746, by norm_num⟩, p := 399913, hp := Block33536.hp399913, r := 362115, t := 387805, hrt := by decide, hc1 := Block33536.hc1399913, hpExp := Block33536.hpExp399913, ht := by decide },
  { original := ⟨33747, by norm_num⟩, p := 399941, hp := Block33536.hp399941, r := 361664, t := 211855, hrt := by decide, hc1 := Block33536.hc1399941, hpExp := Block33536.hpExp399941, ht := by decide },
  { original := ⟨33748, by norm_num⟩, p := 399941, hp := Block33536.hp399941, r := 370531, t := 43232, hrt := by decide, hc1 := Block33536.hc1399941, hpExp := Block33536.hpExp399941, ht := by decide },
  { original := ⟨33749, by norm_num⟩, p := 399941, hp := Block33536.hp399941, r := 398587, t := 144854, hrt := by decide, hc1 := Block33536.hc1399941, hpExp := Block33536.hpExp399941, ht := by decide },
  { original := ⟨33750, by norm_num⟩, p := 399979, hp := Block33536.hp399979, r := 89272, t := 274295, hrt := by decide, hc1 := Block33536.hc1399979, hpExp := Block33536.hpExp399979, ht := by decide },
  { original := ⟨33751, by norm_num⟩, p := 399979, hp := Block33536.hp399979, r := 247284, t := 176512, hrt := by decide, hc1 := Block33536.hc1399979, hpExp := Block33536.hpExp399979, ht := by decide },
  { original := ⟨33752, by norm_num⟩, p := 399979, hp := Block33536.hp399979, r := 332762, t := 349151, hrt := by decide, hc1 := Block33536.hc1399979, hpExp := Block33536.hpExp399979, ht := by decide },
  { original := ⟨33753, by norm_num⟩, p := 399983, hp := Block33536.hp399983, r := 92599, t := 296993, hrt := by decide, hc1 := Block33536.hc1399983, hpExp := Block33536.hpExp399983, ht := by decide },
  { original := ⟨33754, by norm_num⟩, p := 400031, hp := Block33536.hp400031, r := 334063, t := 382568, hrt := by decide, hc1 := Block33536.hc1400031, hpExp := Block33536.hpExp400031, ht := by decide },
  { original := ⟨33755, by norm_num⟩, p := 400031, hp := Block33536.hp400031, r := 342304, t := 156831, hrt := by decide, hc1 := Block33536.hc1400031, hpExp := Block33536.hpExp400031, ht := by decide },
  { original := ⟨33756, by norm_num⟩, p := 400031, hp := Block33536.hp400031, r := 345795, t := 260663, hrt := by decide, hc1 := Block33536.hc1400031, hpExp := Block33536.hpExp400031, ht := by decide },
  { original := ⟨33757, by norm_num⟩, p := 400033, hp := Block33536.hp400033, r := 218634, t := 177311, hrt := by decide, hc1 := Block33536.hc1400033, hpExp := Block33536.hpExp400033, ht := by decide },
  { original := ⟨33758, by norm_num⟩, p := 400051, hp := Block33536.hp400051, r := 160390, t := 116903, hrt := by decide, hc1 := Block33536.hc1400051, hpExp := Block33536.hpExp400051, ht := by decide },
  { original := ⟨33759, by norm_num⟩, p := 400067, hp := Block33536.hp400067, r := 1772, t := 260395, hrt := by decide, hc1 := Block33536.hc1400067, hpExp := Block33536.hpExp400067, ht := by decide },
  { original := ⟨33760, by norm_num⟩, p := 400067, hp := Block33536.hp400067, r := 10545, t := 397275, hrt := by decide, hc1 := Block33536.hc1400067, hpExp := Block33536.hpExp400067, ht := by decide },
  { original := ⟨33761, by norm_num⟩, p := 400067, hp := Block33536.hp400067, r := 14173, t := 142464, hrt := by decide, hc1 := Block33536.hc1400067, hpExp := Block33536.hpExp400067, ht := by decide },
  { original := ⟨33762, by norm_num⟩, p := 400069, hp := Block33536.hp400069, r := 333748, t := 342944, hrt := by decide, hc1 := Block33536.hc1400069, hpExp := Block33536.hpExp400069, ht := by decide },
  { original := ⟨33763, by norm_num⟩, p := 400087, hp := Block33536.hp400087, r := 39670, t := 329948, hrt := by decide, hc1 := Block33536.hc1400087, hpExp := Block33536.hpExp400087, ht := by decide },
  { original := ⟨33764, by norm_num⟩, p := 400093, hp := Block33536.hp400093, r := 235804, t := 85371, hrt := by decide, hc1 := Block33536.hc1400093, hpExp := Block33536.hpExp400093, ht := by decide },
  { original := ⟨33765, by norm_num⟩, p := 400109, hp := Block33536.hp400109, r := 182347, t := 303404, hrt := by decide, hc1 := Block33536.hc1400109, hpExp := Block33536.hpExp400109, ht := by decide },
  { original := ⟨33766, by norm_num⟩, p := 400123, hp := Block33536.hp400123, r := 144691, t := 204571, hrt := by decide, hc1 := Block33536.hc1400123, hpExp := Block33536.hpExp400123, ht := by decide },
  { original := ⟨33767, by norm_num⟩, p := 400151, hp := Block33536.hp400151, r := 155839, t := 264781, hrt := by decide, hc1 := Block33536.hc1400151, hpExp := Block33536.hpExp400151, ht := by decide },
  { original := ⟨33768, by norm_num⟩, p := 400151, hp := Block33536.hp400151, r := 267093, t := 285555, hrt := by decide, hc1 := Block33536.hc1400151, hpExp := Block33536.hpExp400151, ht := by decide },
  { original := ⟨33769, by norm_num⟩, p := 400151, hp := Block33536.hp400151, r := 276824, t := 249966, hrt := by decide, hc1 := Block33536.hc1400151, hpExp := Block33536.hpExp400151, ht := by decide },
  { original := ⟨33770, by norm_num⟩, p := 400199, hp := Block33536.hp400199, r := 162435, t := 27834, hrt := by decide, hc1 := Block33536.hc1400199, hpExp := Block33536.hpExp400199, ht := by decide },
  { original := ⟨33771, by norm_num⟩, p := 400207, hp := Block33536.hp400207, r := 356997, t := 129138, hrt := by decide, hc1 := Block33536.hc1400207, hpExp := Block33536.hpExp400207, ht := by decide },
  { original := ⟨33772, by norm_num⟩, p := 400217, hp := Block33536.hp400217, r := 120791, t := 44559, hrt := by decide, hc1 := Block33536.hc1400217, hpExp := Block33536.hpExp400217, ht := by decide },
  { original := ⟨33773, by norm_num⟩, p := 400217, hp := Block33536.hp400217, r := 230486, t := 273229, hrt := by decide, hc1 := Block33536.hc1400217, hpExp := Block33536.hpExp400217, ht := by decide },
  { original := ⟨33774, by norm_num⟩, p := 400217, hp := Block33536.hp400217, r := 327191, t := 82429, hrt := by decide, hc1 := Block33536.hc1400217, hpExp := Block33536.hpExp400217, ht := by decide },
  { original := ⟨33775, by norm_num⟩, p := 400237, hp := Block33536.hp400237, r := 150419, t := 170837, hrt := by decide, hc1 := Block33536.hc1400237, hpExp := Block33536.hpExp400237, ht := by decide },
  { original := ⟨33776, by norm_num⟩, p := 400243, hp := Block33536.hp400243, r := 352809, t := 167622, hrt := by decide, hc1 := Block33536.hc1400243, hpExp := Block33536.hpExp400243, ht := by decide },
  { original := ⟨33777, by norm_num⟩, p := 400247, hp := Block33536.hp400247, r := 159167, t := 320105, hrt := by decide, hc1 := Block33536.hc1400247, hpExp := Block33536.hpExp400247, ht := by decide },
  { original := ⟨33778, by norm_num⟩, p := 400247, hp := Block33536.hp400247, r := 206287, t := 35076, hrt := by decide, hc1 := Block33536.hc1400247, hpExp := Block33536.hpExp400247, ht := by decide },
  { original := ⟨33779, by norm_num⟩, p := 400247, hp := Block33536.hp400247, r := 400085, t := 45066, hrt := by decide, hc1 := Block33536.hc1400247, hpExp := Block33536.hpExp400247, ht := by decide },
  { original := ⟨33780, by norm_num⟩, p := 400249, hp := Block33536.hp400249, r := 13728, t := 10612, hrt := by decide, hc1 := Block33536.hc1400249, hpExp := Block33536.hpExp400249, ht := by decide },
  { original := ⟨33781, by norm_num⟩, p := 400249, hp := Block33536.hp400249, r := 28133, t := 359542, hrt := by decide, hc1 := Block33536.hc1400249, hpExp := Block33536.hpExp400249, ht := by decide },
  { original := ⟨33782, by norm_num⟩, p := 400249, hp := Block33536.hp400249, r := 222824, t := 30095, hrt := by decide, hc1 := Block33536.hc1400249, hpExp := Block33536.hpExp400249, ht := by decide },
  { original := ⟨33783, by norm_num⟩, p := 400261, hp := Block33536.hp400261, r := 22269, t := 99474, hrt := by decide, hc1 := Block33536.hc1400261, hpExp := Block33536.hpExp400261, ht := by decide },
  { original := ⟨33784, by norm_num⟩, p := 400261, hp := Block33536.hp400261, r := 125503, t := 202859, hrt := by decide, hc1 := Block33536.hc1400261, hpExp := Block33536.hpExp400261, ht := by decide },
  { original := ⟨33785, by norm_num⟩, p := 400261, hp := Block33536.hp400261, r := 328065, t := 97928, hrt := by decide, hc1 := Block33536.hc1400261, hpExp := Block33536.hpExp400261, ht := by decide },
  { original := ⟨33786, by norm_num⟩, p := 400277, hp := Block33536.hp400277, r := 35924, t := 219577, hrt := by decide, hc1 := Block33536.hc1400277, hpExp := Block33536.hpExp400277, ht := by decide },
  { original := ⟨33787, by norm_num⟩, p := 400297, hp := Block33536.hp400297, r := 20283, t := 308754, hrt := by decide, hc1 := Block33536.hc1400297, hpExp := Block33536.hpExp400297, ht := by decide },
  { original := ⟨33788, by norm_num⟩, p := 400297, hp := Block33536.hp400297, r := 255021, t := 106456, hrt := by decide, hc1 := Block33536.hc1400297, hpExp := Block33536.hpExp400297, ht := by decide },
  { original := ⟨33789, by norm_num⟩, p := 400297, hp := Block33536.hp400297, r := 356412, t := 385384, hrt := by decide, hc1 := Block33536.hc1400297, hpExp := Block33536.hpExp400297, ht := by decide },
  { original := ⟨33790, by norm_num⟩, p := 400307, hp := Block33536.hp400307, r := 143851, t := 213305, hrt := by decide, hc1 := Block33536.hc1400307, hpExp := Block33536.hpExp400307, ht := by decide },
  { original := ⟨33791, by norm_num⟩, p := 400313, hp := Block33536.hp400313, r := 327818, t := 3716, hrt := by decide, hc1 := Block33536.hc1400313, hpExp := Block33536.hpExp400313, ht := by decide },
  { original := ⟨33792, by norm_num⟩, p := 400321, hp := Block33536.hp400321, r := 356563, t := 239762, hrt := by decide, hc1 := Block33536.hc1400321, hpExp := Block33536.hpExp400321, ht := by decide },
  { original := ⟨33793, by norm_num⟩, p := 400339, hp := Block33536.hp400339, r := 68607, t := 252488, hrt := by decide, hc1 := Block33536.hc1400339, hpExp := Block33536.hpExp400339, ht := by decide },
  { original := ⟨33794, by norm_num⟩, p := 400339, hp := Block33536.hp400339, r := 110421, t := 342423, hrt := by decide, hc1 := Block33536.hc1400339, hpExp := Block33536.hpExp400339, ht := by decide },
  { original := ⟨33795, by norm_num⟩, p := 400339, hp := Block33536.hp400339, r := 223455, t := 205767, hrt := by decide, hc1 := Block33536.hc1400339, hpExp := Block33536.hpExp400339, ht := by decide },
  { original := ⟨33796, by norm_num⟩, p := 400381, hp := Block33536.hp400381, r := 175267, t := 307117, hrt := by decide, hc1 := Block33536.hc1400381, hpExp := Block33536.hpExp400381, ht := by decide },
  { original := ⟨33797, by norm_num⟩, p := 400391, hp := Block33536.hp400391, r := 74550, t := 304332, hrt := by decide, hc1 := Block33536.hc1400391, hpExp := Block33536.hpExp400391, ht := by decide },
  { original := ⟨33798, by norm_num⟩, p := 400391, hp := Block33536.hp400391, r := 153681, t := 165701, hrt := by decide, hc1 := Block33536.hc1400391, hpExp := Block33536.hpExp400391, ht := by decide },
  { original := ⟨33799, by norm_num⟩, p := 400391, hp := Block33536.hp400391, r := 243578, t := 330749, hrt := by decide, hc1 := Block33536.hc1400391, hpExp := Block33536.hpExp400391, ht := by decide },
  { original := ⟨33800, by norm_num⟩, p := 400429, hp := Block33536.hp400429, r := 221388, t := 204725, hrt := by decide, hc1 := Block33536.hc1400429, hpExp := Block33536.hpExp400429, ht := by decide },
  { original := ⟨33801, by norm_num⟩, p := 400429, hp := Block33536.hp400429, r := 298303, t := 195138, hrt := by decide, hc1 := Block33536.hc1400429, hpExp := Block33536.hpExp400429, ht := by decide },
  { original := ⟨33802, by norm_num⟩, p := 400429, hp := Block33536.hp400429, r := 299125, t := 566, hrt := by decide, hc1 := Block33536.hc1400429, hpExp := Block33536.hpExp400429, ht := by decide },
  { original := ⟨33803, by norm_num⟩, p := 400441, hp := Block33536.hp400441, r := 48772, t := 350002, hrt := by decide, hc1 := Block33536.hc1400441, hpExp := Block33536.hpExp400441, ht := by decide },
  { original := ⟨33804, by norm_num⟩, p := 400457, hp := Block33536.hp400457, r := 146231, t := 359837, hrt := by decide, hc1 := Block33536.hc1400457, hpExp := Block33536.hpExp400457, ht := by decide },
  { original := ⟨33805, by norm_num⟩, p := 400481, hp := Block33536.hp400481, r := 27524, t := 386921, hrt := by decide, hc1 := Block33536.hc1400481, hpExp := Block33536.hpExp400481, ht := by decide },
  { original := ⟨33806, by norm_num⟩, p := 400481, hp := Block33536.hp400481, r := 279606, t := 96430, hrt := by decide, hc1 := Block33536.hc1400481, hpExp := Block33536.hpExp400481, ht := by decide },
  { original := ⟨33807, by norm_num⟩, p := 400481, hp := Block33536.hp400481, r := 317655, t := 317611, hrt := by decide, hc1 := Block33536.hc1400481, hpExp := Block33536.hpExp400481, ht := by decide },
  { original := ⟨33808, by norm_num⟩, p := 400559, hp := Block33536.hp400559, r := 43219, t := 378667, hrt := by decide, hc1 := Block33536.hc1400559, hpExp := Block33536.hpExp400559, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime33536 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert33536 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert33536_original : CertSeq 33536 cert33536 := by intro i; fin_cases i <;> rfl

theorem cert33536_rawRoot (i : Fin 256) : rawEval (cert33536 i).p (cert33536 i).r = 0 := by
  exact cert_rawRoot (cert33536 i)

@[simp] theorem prime33536_absNorm (i : Fin 256) :
    (prime33536 i).asIdeal.absNorm = (cert33536 i).p := by
  simp [prime33536]

@[simp] theorem prime33536_inertiaDeg (i : Fin 256) :
    (prime33536 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime33536]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert33536_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert33536_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime33536_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime33536_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
