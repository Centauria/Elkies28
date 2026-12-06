import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block87296
theorem hp1123391 : Nat.Prime 1123391 := by norm_num
theorem hc11123391 : (K28Cubic.c1 : ZMod 1123391) ≠ 0 := by decide
theorem hpExp1123391 : ¬ 1123391 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1123391 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1123399 : Nat.Prime 1123399 := by norm_num
theorem hc11123399 : (K28Cubic.c1 : ZMod 1123399) ≠ 0 := by decide
theorem hpExp1123399 : ¬ 1123399 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1123399 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1123403 : Nat.Prime 1123403 := by norm_num
theorem hc11123403 : (K28Cubic.c1 : ZMod 1123403) ≠ 0 := by decide
theorem hpExp1123403 : ¬ 1123403 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1123403 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1123427 : Nat.Prime 1123427 := by norm_num
theorem hc11123427 : (K28Cubic.c1 : ZMod 1123427) ≠ 0 := by decide
theorem hpExp1123427 : ¬ 1123427 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1123427 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1123429 : Nat.Prime 1123429 := by norm_num
theorem hc11123429 : (K28Cubic.c1 : ZMod 1123429) ≠ 0 := by decide
theorem hpExp1123429 : ¬ 1123429 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1123429 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1123439 : Nat.Prime 1123439 := by norm_num
theorem hc11123439 : (K28Cubic.c1 : ZMod 1123439) ≠ 0 := by decide
theorem hpExp1123439 : ¬ 1123439 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1123439 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1123477 : Nat.Prime 1123477 := by norm_num
theorem hc11123477 : (K28Cubic.c1 : ZMod 1123477) ≠ 0 := by decide
theorem hpExp1123477 : ¬ 1123477 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1123477 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1123487 : Nat.Prime 1123487 := by norm_num
theorem hc11123487 : (K28Cubic.c1 : ZMod 1123487) ≠ 0 := by decide
theorem hpExp1123487 : ¬ 1123487 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1123487 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1123501 : Nat.Prime 1123501 := by norm_num
theorem hc11123501 : (K28Cubic.c1 : ZMod 1123501) ≠ 0 := by decide
theorem hpExp1123501 : ¬ 1123501 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1123501 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1123531 : Nat.Prime 1123531 := by norm_num
theorem hc11123531 : (K28Cubic.c1 : ZMod 1123531) ≠ 0 := by decide
theorem hpExp1123531 : ¬ 1123531 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1123531 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1123553 : Nat.Prime 1123553 := by norm_num
theorem hc11123553 : (K28Cubic.c1 : ZMod 1123553) ≠ 0 := by decide
theorem hpExp1123553 : ¬ 1123553 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1123553 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1123561 : Nat.Prime 1123561 := by norm_num
theorem hc11123561 : (K28Cubic.c1 : ZMod 1123561) ≠ 0 := by decide
theorem hpExp1123561 : ¬ 1123561 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1123561 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1123567 : Nat.Prime 1123567 := by norm_num
theorem hc11123567 : (K28Cubic.c1 : ZMod 1123567) ≠ 0 := by decide
theorem hpExp1123567 : ¬ 1123567 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1123567 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1123589 : Nat.Prime 1123589 := by norm_num
theorem hc11123589 : (K28Cubic.c1 : ZMod 1123589) ≠ 0 := by decide
theorem hpExp1123589 : ¬ 1123589 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1123589 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1123597 : Nat.Prime 1123597 := by norm_num
theorem hc11123597 : (K28Cubic.c1 : ZMod 1123597) ≠ 0 := by decide
theorem hpExp1123597 : ¬ 1123597 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1123597 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1123621 : Nat.Prime 1123621 := by norm_num
theorem hc11123621 : (K28Cubic.c1 : ZMod 1123621) ≠ 0 := by decide
theorem hpExp1123621 : ¬ 1123621 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1123621 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1123631 : Nat.Prime 1123631 := by norm_num
theorem hc11123631 : (K28Cubic.c1 : ZMod 1123631) ≠ 0 := by decide
theorem hpExp1123631 : ¬ 1123631 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1123631 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1123637 : Nat.Prime 1123637 := by norm_num
theorem hc11123637 : (K28Cubic.c1 : ZMod 1123637) ≠ 0 := by decide
theorem hpExp1123637 : ¬ 1123637 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1123637 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1123651 : Nat.Prime 1123651 := by norm_num
theorem hc11123651 : (K28Cubic.c1 : ZMod 1123651) ≠ 0 := by decide
theorem hpExp1123651 : ¬ 1123651 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1123651 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1123667 : Nat.Prime 1123667 := by norm_num
theorem hc11123667 : (K28Cubic.c1 : ZMod 1123667) ≠ 0 := by decide
theorem hpExp1123667 : ¬ 1123667 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1123667 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1123669 : Nat.Prime 1123669 := by norm_num
theorem hc11123669 : (K28Cubic.c1 : ZMod 1123669) ≠ 0 := by decide
theorem hpExp1123669 : ¬ 1123669 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1123669 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1123693 : Nat.Prime 1123693 := by norm_num
theorem hc11123693 : (K28Cubic.c1 : ZMod 1123693) ≠ 0 := by decide
theorem hpExp1123693 : ¬ 1123693 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1123693 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1123699 : Nat.Prime 1123699 := by norm_num
theorem hc11123699 : (K28Cubic.c1 : ZMod 1123699) ≠ 0 := by decide
theorem hpExp1123699 : ¬ 1123699 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1123699 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1123709 : Nat.Prime 1123709 := by norm_num
theorem hc11123709 : (K28Cubic.c1 : ZMod 1123709) ≠ 0 := by decide
theorem hpExp1123709 : ¬ 1123709 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1123709 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1123729 : Nat.Prime 1123729 := by norm_num
theorem hc11123729 : (K28Cubic.c1 : ZMod 1123729) ≠ 0 := by decide
theorem hpExp1123729 : ¬ 1123729 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1123729 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1123741 : Nat.Prime 1123741 := by norm_num
theorem hc11123741 : (K28Cubic.c1 : ZMod 1123741) ≠ 0 := by decide
theorem hpExp1123741 : ¬ 1123741 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1123741 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1123747 : Nat.Prime 1123747 := by norm_num
theorem hc11123747 : (K28Cubic.c1 : ZMod 1123747) ≠ 0 := by decide
theorem hpExp1123747 : ¬ 1123747 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1123747 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1123777 : Nat.Prime 1123777 := by norm_num
theorem hc11123777 : (K28Cubic.c1 : ZMod 1123777) ≠ 0 := by decide
theorem hpExp1123777 : ¬ 1123777 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1123777 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1123841 : Nat.Prime 1123841 := by norm_num
theorem hc11123841 : (K28Cubic.c1 : ZMod 1123841) ≠ 0 := by decide
theorem hpExp1123841 : ¬ 1123841 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1123841 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1123897 : Nat.Prime 1123897 := by norm_num
theorem hc11123897 : (K28Cubic.c1 : ZMod 1123897) ≠ 0 := by decide
theorem hpExp1123897 : ¬ 1123897 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1123897 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1123909 : Nat.Prime 1123909 := by norm_num
theorem hc11123909 : (K28Cubic.c1 : ZMod 1123909) ≠ 0 := by decide
theorem hpExp1123909 : ¬ 1123909 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1123909 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1123931 : Nat.Prime 1123931 := by norm_num
theorem hc11123931 : (K28Cubic.c1 : ZMod 1123931) ≠ 0 := by decide
theorem hpExp1123931 : ¬ 1123931 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1123931 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1123943 : Nat.Prime 1123943 := by norm_num
theorem hc11123943 : (K28Cubic.c1 : ZMod 1123943) ≠ 0 := by decide
theorem hpExp1123943 : ¬ 1123943 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1123943 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1123979 : Nat.Prime 1123979 := by norm_num
theorem hc11123979 : (K28Cubic.c1 : ZMod 1123979) ≠ 0 := by decide
theorem hpExp1123979 : ¬ 1123979 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1123979 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1123999 : Nat.Prime 1123999 := by norm_num
theorem hc11123999 : (K28Cubic.c1 : ZMod 1123999) ≠ 0 := by decide
theorem hpExp1123999 : ¬ 1123999 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1123999 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1124041 : Nat.Prime 1124041 := by norm_num
theorem hc11124041 : (K28Cubic.c1 : ZMod 1124041) ≠ 0 := by decide
theorem hpExp1124041 : ¬ 1124041 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1124041 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1124051 : Nat.Prime 1124051 := by norm_num
theorem hc11124051 : (K28Cubic.c1 : ZMod 1124051) ≠ 0 := by decide
theorem hpExp1124051 : ¬ 1124051 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1124051 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1124083 : Nat.Prime 1124083 := by norm_num
theorem hc11124083 : (K28Cubic.c1 : ZMod 1124083) ≠ 0 := by decide
theorem hpExp1124083 : ¬ 1124083 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1124083 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1124087 : Nat.Prime 1124087 := by norm_num
theorem hc11124087 : (K28Cubic.c1 : ZMod 1124087) ≠ 0 := by decide
theorem hpExp1124087 : ¬ 1124087 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1124087 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1124113 : Nat.Prime 1124113 := by norm_num
theorem hc11124113 : (K28Cubic.c1 : ZMod 1124113) ≠ 0 := by decide
theorem hpExp1124113 : ¬ 1124113 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1124113 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1124119 : Nat.Prime 1124119 := by norm_num
theorem hc11124119 : (K28Cubic.c1 : ZMod 1124119) ≠ 0 := by decide
theorem hpExp1124119 : ¬ 1124119 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1124119 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1124131 : Nat.Prime 1124131 := by norm_num
theorem hc11124131 : (K28Cubic.c1 : ZMod 1124131) ≠ 0 := by decide
theorem hpExp1124131 : ¬ 1124131 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1124131 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1124147 : Nat.Prime 1124147 := by norm_num
theorem hc11124147 : (K28Cubic.c1 : ZMod 1124147) ≠ 0 := by decide
theorem hpExp1124147 : ¬ 1124147 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1124147 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1124219 : Nat.Prime 1124219 := by norm_num
theorem hc11124219 : (K28Cubic.c1 : ZMod 1124219) ≠ 0 := by decide
theorem hpExp1124219 : ¬ 1124219 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1124219 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1124251 : Nat.Prime 1124251 := by norm_num
theorem hc11124251 : (K28Cubic.c1 : ZMod 1124251) ≠ 0 := by decide
theorem hpExp1124251 : ¬ 1124251 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1124251 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1124267 : Nat.Prime 1124267 := by norm_num
theorem hc11124267 : (K28Cubic.c1 : ZMod 1124267) ≠ 0 := by decide
theorem hpExp1124267 : ¬ 1124267 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1124267 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1124269 : Nat.Prime 1124269 := by norm_num
theorem hc11124269 : (K28Cubic.c1 : ZMod 1124269) ≠ 0 := by decide
theorem hpExp1124269 : ¬ 1124269 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1124269 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1124293 : Nat.Prime 1124293 := by norm_num
theorem hc11124293 : (K28Cubic.c1 : ZMod 1124293) ≠ 0 := by decide
theorem hpExp1124293 : ¬ 1124293 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1124293 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1124303 : Nat.Prime 1124303 := by norm_num
theorem hc11124303 : (K28Cubic.c1 : ZMod 1124303) ≠ 0 := by decide
theorem hpExp1124303 : ¬ 1124303 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1124303 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1124317 : Nat.Prime 1124317 := by norm_num
theorem hc11124317 : (K28Cubic.c1 : ZMod 1124317) ≠ 0 := by decide
theorem hpExp1124317 : ¬ 1124317 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1124317 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1124351 : Nat.Prime 1124351 := by norm_num
theorem hc11124351 : (K28Cubic.c1 : ZMod 1124351) ≠ 0 := by decide
theorem hpExp1124351 : ¬ 1124351 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1124351 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1124353 : Nat.Prime 1124353 := by norm_num
theorem hc11124353 : (K28Cubic.c1 : ZMod 1124353) ≠ 0 := by decide
theorem hpExp1124353 : ¬ 1124353 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1124353 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1124369 : Nat.Prime 1124369 := by norm_num
theorem hc11124369 : (K28Cubic.c1 : ZMod 1124369) ≠ 0 := by decide
theorem hpExp1124369 : ¬ 1124369 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1124369 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1124377 : Nat.Prime 1124377 := by norm_num
theorem hc11124377 : (K28Cubic.c1 : ZMod 1124377) ≠ 0 := by decide
theorem hpExp1124377 : ¬ 1124377 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1124377 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1124423 : Nat.Prime 1124423 := by norm_num
theorem hc11124423 : (K28Cubic.c1 : ZMod 1124423) ≠ 0 := by decide
theorem hpExp1124423 : ¬ 1124423 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1124423 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1124429 : Nat.Prime 1124429 := by norm_num
theorem hc11124429 : (K28Cubic.c1 : ZMod 1124429) ≠ 0 := by decide
theorem hpExp1124429 : ¬ 1124429 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1124429 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1124437 : Nat.Prime 1124437 := by norm_num
theorem hc11124437 : (K28Cubic.c1 : ZMod 1124437) ≠ 0 := by decide
theorem hpExp1124437 : ¬ 1124437 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1124437 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1124443 : Nat.Prime 1124443 := by norm_num
theorem hc11124443 : (K28Cubic.c1 : ZMod 1124443) ≠ 0 := by decide
theorem hpExp1124443 : ¬ 1124443 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1124443 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1124449 : Nat.Prime 1124449 := by norm_num
theorem hc11124449 : (K28Cubic.c1 : ZMod 1124449) ≠ 0 := by decide
theorem hpExp1124449 : ¬ 1124449 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1124449 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1124509 : Nat.Prime 1124509 := by norm_num
theorem hc11124509 : (K28Cubic.c1 : ZMod 1124509) ≠ 0 := by decide
theorem hpExp1124509 : ¬ 1124509 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1124509 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1124551 : Nat.Prime 1124551 := by norm_num
theorem hc11124551 : (K28Cubic.c1 : ZMod 1124551) ≠ 0 := by decide
theorem hpExp1124551 : ¬ 1124551 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1124551 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1124581 : Nat.Prime 1124581 := by norm_num
theorem hc11124581 : (K28Cubic.c1 : ZMod 1124581) ≠ 0 := by decide
theorem hpExp1124581 : ¬ 1124581 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1124581 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1124593 : Nat.Prime 1124593 := by norm_num
theorem hc11124593 : (K28Cubic.c1 : ZMod 1124593) ≠ 0 := by decide
theorem hpExp1124593 : ¬ 1124593 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1124593 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1124597 : Nat.Prime 1124597 := by norm_num
theorem hc11124597 : (K28Cubic.c1 : ZMod 1124597) ≠ 0 := by decide
theorem hpExp1124597 : ¬ 1124597 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1124597 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1124603 : Nat.Prime 1124603 := by norm_num
theorem hc11124603 : (K28Cubic.c1 : ZMod 1124603) ≠ 0 := by decide
theorem hpExp1124603 : ¬ 1124603 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1124603 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1124639 : Nat.Prime 1124639 := by norm_num
theorem hc11124639 : (K28Cubic.c1 : ZMod 1124639) ≠ 0 := by decide
theorem hpExp1124639 : ¬ 1124639 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1124639 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1124653 : Nat.Prime 1124653 := by norm_num
theorem hc11124653 : (K28Cubic.c1 : ZMod 1124653) ≠ 0 := by decide
theorem hpExp1124653 : ¬ 1124653 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1124653 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1124659 : Nat.Prime 1124659 := by norm_num
theorem hc11124659 : (K28Cubic.c1 : ZMod 1124659) ≠ 0 := by decide
theorem hpExp1124659 : ¬ 1124659 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1124659 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1124681 : Nat.Prime 1124681 := by norm_num
theorem hc11124681 : (K28Cubic.c1 : ZMod 1124681) ≠ 0 := by decide
theorem hpExp1124681 : ¬ 1124681 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1124681 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1124687 : Nat.Prime 1124687 := by norm_num
theorem hc11124687 : (K28Cubic.c1 : ZMod 1124687) ≠ 0 := by decide
theorem hpExp1124687 : ¬ 1124687 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1124687 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1124699 : Nat.Prime 1124699 := by norm_num
theorem hc11124699 : (K28Cubic.c1 : ZMod 1124699) ≠ 0 := by decide
theorem hpExp1124699 : ¬ 1124699 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1124699 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1124719 : Nat.Prime 1124719 := by norm_num
theorem hc11124719 : (K28Cubic.c1 : ZMod 1124719) ≠ 0 := by decide
theorem hpExp1124719 : ¬ 1124719 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1124719 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1124741 : Nat.Prime 1124741 := by norm_num
theorem hc11124741 : (K28Cubic.c1 : ZMod 1124741) ≠ 0 := by decide
theorem hpExp1124741 : ¬ 1124741 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1124741 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1124749 : Nat.Prime 1124749 := by norm_num
theorem hc11124749 : (K28Cubic.c1 : ZMod 1124749) ≠ 0 := by decide
theorem hpExp1124749 : ¬ 1124749 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1124749 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1124759 : Nat.Prime 1124759 := by norm_num
theorem hc11124759 : (K28Cubic.c1 : ZMod 1124759) ≠ 0 := by decide
theorem hpExp1124759 : ¬ 1124759 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1124759 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1124789 : Nat.Prime 1124789 := by norm_num
theorem hc11124789 : (K28Cubic.c1 : ZMod 1124789) ≠ 0 := by decide
theorem hpExp1124789 : ¬ 1124789 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1124789 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1124797 : Nat.Prime 1124797 := by norm_num
theorem hc11124797 : (K28Cubic.c1 : ZMod 1124797) ≠ 0 := by decide
theorem hpExp1124797 : ¬ 1124797 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1124797 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1124803 : Nat.Prime 1124803 := by norm_num
theorem hc11124803 : (K28Cubic.c1 : ZMod 1124803) ≠ 0 := by decide
theorem hpExp1124803 : ¬ 1124803 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1124803 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1124807 : Nat.Prime 1124807 := by norm_num
theorem hc11124807 : (K28Cubic.c1 : ZMod 1124807) ≠ 0 := by decide
theorem hpExp1124807 : ¬ 1124807 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1124807 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1124813 : Nat.Prime 1124813 := by norm_num
theorem hc11124813 : (K28Cubic.c1 : ZMod 1124813) ≠ 0 := by decide
theorem hpExp1124813 : ¬ 1124813 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1124813 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1124831 : Nat.Prime 1124831 := by norm_num
theorem hc11124831 : (K28Cubic.c1 : ZMod 1124831) ≠ 0 := by decide
theorem hpExp1124831 : ¬ 1124831 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1124831 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1124833 : Nat.Prime 1124833 := by norm_num
theorem hc11124833 : (K28Cubic.c1 : ZMod 1124833) ≠ 0 := by decide
theorem hpExp1124833 : ¬ 1124833 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1124833 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1124867 : Nat.Prime 1124867 := by norm_num
theorem hc11124867 : (K28Cubic.c1 : ZMod 1124867) ≠ 0 := by decide
theorem hpExp1124867 : ¬ 1124867 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1124867 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1124951 : Nat.Prime 1124951 := by norm_num
theorem hc11124951 : (K28Cubic.c1 : ZMod 1124951) ≠ 0 := by decide
theorem hpExp1124951 : ¬ 1124951 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1124951 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1124957 : Nat.Prime 1124957 := by norm_num
theorem hc11124957 : (K28Cubic.c1 : ZMod 1124957) ≠ 0 := by decide
theorem hpExp1124957 : ¬ 1124957 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1124957 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1124969 : Nat.Prime 1124969 := by norm_num
theorem hc11124969 : (K28Cubic.c1 : ZMod 1124969) ≠ 0 := by decide
theorem hpExp1124969 : ¬ 1124969 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1124969 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1124983 : Nat.Prime 1124983 := by norm_num
theorem hc11124983 : (K28Cubic.c1 : ZMod 1124983) ≠ 0 := by decide
theorem hpExp1124983 : ¬ 1124983 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1124983 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1124987 : Nat.Prime 1124987 := by norm_num
theorem hc11124987 : (K28Cubic.c1 : ZMod 1124987) ≠ 0 := by decide
theorem hpExp1124987 : ¬ 1124987 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1124987 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1125001 : Nat.Prime 1125001 := by norm_num
theorem hc11125001 : (K28Cubic.c1 : ZMod 1125001) ≠ 0 := by decide
theorem hpExp1125001 : ¬ 1125001 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1125001 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1125013 : Nat.Prime 1125013 := by norm_num
theorem hc11125013 : (K28Cubic.c1 : ZMod 1125013) ≠ 0 := by decide
theorem hpExp1125013 : ¬ 1125013 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1125013 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1125053 : Nat.Prime 1125053 := by norm_num
theorem hc11125053 : (K28Cubic.c1 : ZMod 1125053) ≠ 0 := by decide
theorem hpExp1125053 : ¬ 1125053 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1125053 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1125121 : Nat.Prime 1125121 := by norm_num
theorem hc11125121 : (K28Cubic.c1 : ZMod 1125121) ≠ 0 := by decide
theorem hpExp1125121 : ¬ 1125121 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1125121 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1125127 : Nat.Prime 1125127 := by norm_num
theorem hc11125127 : (K28Cubic.c1 : ZMod 1125127) ≠ 0 := by decide
theorem hpExp1125127 : ¬ 1125127 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1125127 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1125193 : Nat.Prime 1125193 := by norm_num
theorem hc11125193 : (K28Cubic.c1 : ZMod 1125193) ≠ 0 := by decide
theorem hpExp1125193 : ¬ 1125193 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1125193 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1125203 : Nat.Prime 1125203 := by norm_num
theorem hc11125203 : (K28Cubic.c1 : ZMod 1125203) ≠ 0 := by decide
theorem hpExp1125203 : ¬ 1125203 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1125203 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1125209 : Nat.Prime 1125209 := by norm_num
theorem hc11125209 : (K28Cubic.c1 : ZMod 1125209) ≠ 0 := by decide
theorem hpExp1125209 : ¬ 1125209 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1125209 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1125217 : Nat.Prime 1125217 := by norm_num
theorem hc11125217 : (K28Cubic.c1 : ZMod 1125217) ≠ 0 := by decide
theorem hpExp1125217 : ¬ 1125217 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1125217 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1125221 : Nat.Prime 1125221 := by norm_num
theorem hc11125221 : (K28Cubic.c1 : ZMod 1125221) ≠ 0 := by decide
theorem hpExp1125221 : ¬ 1125221 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1125221 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1125253 : Nat.Prime 1125253 := by norm_num
theorem hc11125253 : (K28Cubic.c1 : ZMod 1125253) ≠ 0 := by decide
theorem hpExp1125253 : ¬ 1125253 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1125253 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1125283 : Nat.Prime 1125283 := by norm_num
theorem hc11125283 : (K28Cubic.c1 : ZMod 1125283) ≠ 0 := by decide
theorem hpExp1125283 : ¬ 1125283 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1125283 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1125323 : Nat.Prime 1125323 := by norm_num
theorem hc11125323 : (K28Cubic.c1 : ZMod 1125323) ≠ 0 := by decide
theorem hpExp1125323 : ¬ 1125323 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1125323 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1125379 : Nat.Prime 1125379 := by norm_num
theorem hc11125379 : (K28Cubic.c1 : ZMod 1125379) ≠ 0 := by decide
theorem hpExp1125379 : ¬ 1125379 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1125379 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1125391 : Nat.Prime 1125391 := by norm_num
theorem hc11125391 : (K28Cubic.c1 : ZMod 1125391) ≠ 0 := by decide
theorem hpExp1125391 : ¬ 1125391 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1125391 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1125419 : Nat.Prime 1125419 := by norm_num
theorem hc11125419 : (K28Cubic.c1 : ZMod 1125419) ≠ 0 := by decide
theorem hpExp1125419 : ¬ 1125419 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1125419 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1125433 : Nat.Prime 1125433 := by norm_num
theorem hc11125433 : (K28Cubic.c1 : ZMod 1125433) ≠ 0 := by decide
theorem hpExp1125433 : ¬ 1125433 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1125433 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1125469 : Nat.Prime 1125469 := by norm_num
theorem hc11125469 : (K28Cubic.c1 : ZMod 1125469) ≠ 0 := by decide
theorem hpExp1125469 : ¬ 1125469 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1125469 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1125473 : Nat.Prime 1125473 := by norm_num
theorem hc11125473 : (K28Cubic.c1 : ZMod 1125473) ≠ 0 := by decide
theorem hpExp1125473 : ¬ 1125473 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1125473 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1125479 : Nat.Prime 1125479 := by norm_num
theorem hc11125479 : (K28Cubic.c1 : ZMod 1125479) ≠ 0 := by decide
theorem hpExp1125479 : ¬ 1125479 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1125479 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1125499 : Nat.Prime 1125499 := by norm_num
theorem hc11125499 : (K28Cubic.c1 : ZMod 1125499) ≠ 0 := by decide
theorem hpExp1125499 : ¬ 1125499 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1125499 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1125529 : Nat.Prime 1125529 := by norm_num
theorem hc11125529 : (K28Cubic.c1 : ZMod 1125529) ≠ 0 := by decide
theorem hpExp1125529 : ¬ 1125529 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1125529 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1125539 : Nat.Prime 1125539 := by norm_num
theorem hc11125539 : (K28Cubic.c1 : ZMod 1125539) ≠ 0 := by decide
theorem hpExp1125539 : ¬ 1125539 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1125539 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1125569 : Nat.Prime 1125569 := by norm_num
theorem hc11125569 : (K28Cubic.c1 : ZMod 1125569) ≠ 0 := by decide
theorem hpExp1125569 : ¬ 1125569 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1125569 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1125571 : Nat.Prime 1125571 := by norm_num
theorem hc11125571 : (K28Cubic.c1 : ZMod 1125571) ≠ 0 := by decide
theorem hpExp1125571 : ¬ 1125571 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1125571 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1125581 : Nat.Prime 1125581 := by norm_num
theorem hc11125581 : (K28Cubic.c1 : ZMod 1125581) ≠ 0 := by decide
theorem hpExp1125581 : ¬ 1125581 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1125581 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1125629 : Nat.Prime 1125629 := by norm_num
theorem hc11125629 : (K28Cubic.c1 : ZMod 1125629) ≠ 0 := by decide
theorem hpExp1125629 : ¬ 1125629 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1125629 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1125647 : Nat.Prime 1125647 := by norm_num
theorem hc11125647 : (K28Cubic.c1 : ZMod 1125647) ≠ 0 := by decide
theorem hpExp1125647 : ¬ 1125647 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1125647 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1125653 : Nat.Prime 1125653 := by norm_num
theorem hc11125653 : (K28Cubic.c1 : ZMod 1125653) ≠ 0 := by decide
theorem hpExp1125653 : ¬ 1125653 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1125653 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1125679 : Nat.Prime 1125679 := by norm_num
theorem hc11125679 : (K28Cubic.c1 : ZMod 1125679) ≠ 0 := by decide
theorem hpExp1125679 : ¬ 1125679 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1125679 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1125713 : Nat.Prime 1125713 := by norm_num
theorem hc11125713 : (K28Cubic.c1 : ZMod 1125713) ≠ 0 := by decide
theorem hpExp1125713 : ¬ 1125713 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1125713 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1125763 : Nat.Prime 1125763 := by norm_num
theorem hc11125763 : (K28Cubic.c1 : ZMod 1125763) ≠ 0 := by decide
theorem hpExp1125763 : ¬ 1125763 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1125763 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1125767 : Nat.Prime 1125767 := by norm_num
theorem hc11125767 : (K28Cubic.c1 : ZMod 1125767) ≠ 0 := by decide
theorem hpExp1125767 : ¬ 1125767 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1125767 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1125793 : Nat.Prime 1125793 := by norm_num
theorem hc11125793 : (K28Cubic.c1 : ZMod 1125793) ≠ 0 := by decide
theorem hpExp1125793 : ¬ 1125793 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1125793 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1125797 : Nat.Prime 1125797 := by norm_num
theorem hc11125797 : (K28Cubic.c1 : ZMod 1125797) ≠ 0 := by decide
theorem hpExp1125797 : ¬ 1125797 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1125797 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1125811 : Nat.Prime 1125811 := by norm_num
theorem hc11125811 : (K28Cubic.c1 : ZMod 1125811) ≠ 0 := by decide
theorem hpExp1125811 : ¬ 1125811 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1125811 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1125823 : Nat.Prime 1125823 := by norm_num
theorem hc11125823 : (K28Cubic.c1 : ZMod 1125823) ≠ 0 := by decide
theorem hpExp1125823 : ¬ 1125823 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1125823 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1125833 : Nat.Prime 1125833 := by norm_num
theorem hc11125833 : (K28Cubic.c1 : ZMod 1125833) ≠ 0 := by decide
theorem hpExp1125833 : ¬ 1125833 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1125833 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1125857 : Nat.Prime 1125857 := by norm_num
theorem hc11125857 : (K28Cubic.c1 : ZMod 1125857) ≠ 0 := by decide
theorem hpExp1125857 : ¬ 1125857 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1125857 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1125899 : Nat.Prime 1125899 := by norm_num
theorem hc11125899 : (K28Cubic.c1 : ZMod 1125899) ≠ 0 := by decide
theorem hpExp1125899 : ¬ 1125899 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1125899 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1125923 : Nat.Prime 1125923 := by norm_num
theorem hc11125923 : (K28Cubic.c1 : ZMod 1125923) ≠ 0 := by decide
theorem hpExp1125923 : ¬ 1125923 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1125923 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1125953 : Nat.Prime 1125953 := by norm_num
theorem hc11125953 : (K28Cubic.c1 : ZMod 1125953) ≠ 0 := by decide
theorem hpExp1125953 : ¬ 1125953 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1125953 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1126033 : Nat.Prime 1126033 := by norm_num
theorem hc11126033 : (K28Cubic.c1 : ZMod 1126033) ≠ 0 := by decide
theorem hpExp1126033 : ¬ 1126033 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1126033 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1126043 : Nat.Prime 1126043 := by norm_num
theorem hc11126043 : (K28Cubic.c1 : ZMod 1126043) ≠ 0 := by decide
theorem hpExp1126043 : ¬ 1126043 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1126043 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1126093 : Nat.Prime 1126093 := by norm_num
theorem hc11126093 : (K28Cubic.c1 : ZMod 1126093) ≠ 0 := by decide
theorem hpExp1126093 : ¬ 1126093 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1126093 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1126189 : Nat.Prime 1126189 := by norm_num
theorem hc11126189 : (K28Cubic.c1 : ZMod 1126189) ≠ 0 := by decide
theorem hpExp1126189 : ¬ 1126189 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1126189 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1126201 : Nat.Prime 1126201 := by norm_num
theorem hc11126201 : (K28Cubic.c1 : ZMod 1126201) ≠ 0 := by decide
theorem hpExp1126201 : ¬ 1126201 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1126201 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1126211 : Nat.Prime 1126211 := by norm_num
theorem hc11126211 : (K28Cubic.c1 : ZMod 1126211) ≠ 0 := by decide
theorem hpExp1126211 : ¬ 1126211 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1126211 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1126219 : Nat.Prime 1126219 := by norm_num
theorem hc11126219 : (K28Cubic.c1 : ZMod 1126219) ≠ 0 := by decide
theorem hpExp1126219 : ¬ 1126219 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1126219 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1126247 : Nat.Prime 1126247 := by norm_num
theorem hc11126247 : (K28Cubic.c1 : ZMod 1126247) ≠ 0 := by decide
theorem hpExp1126247 : ¬ 1126247 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1126247 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1126259 : Nat.Prime 1126259 := by norm_num
theorem hc11126259 : (K28Cubic.c1 : ZMod 1126259) ≠ 0 := by decide
theorem hpExp1126259 : ¬ 1126259 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1126259 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1126283 : Nat.Prime 1126283 := by norm_num
theorem hc11126283 : (K28Cubic.c1 : ZMod 1126283) ≠ 0 := by decide
theorem hpExp1126283 : ¬ 1126283 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1126283 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1126319 : Nat.Prime 1126319 := by norm_num
theorem hc11126319 : (K28Cubic.c1 : ZMod 1126319) ≠ 0 := by decide
theorem hpExp1126319 : ¬ 1126319 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1126319 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1126343 : Nat.Prime 1126343 := by norm_num
theorem hc11126343 : (K28Cubic.c1 : ZMod 1126343) ≠ 0 := by decide
theorem hpExp1126343 : ¬ 1126343 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1126343 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1126351 : Nat.Prime 1126351 := by norm_num
theorem hc11126351 : (K28Cubic.c1 : ZMod 1126351) ≠ 0 := by decide
theorem hpExp1126351 : ¬ 1126351 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1126351 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1126357 : Nat.Prime 1126357 := by norm_num
theorem hc11126357 : (K28Cubic.c1 : ZMod 1126357) ≠ 0 := by decide
theorem hpExp1126357 : ¬ 1126357 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1126357 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1126387 : Nat.Prime 1126387 := by norm_num
theorem hc11126387 : (K28Cubic.c1 : ZMod 1126387) ≠ 0 := by decide
theorem hpExp1126387 : ¬ 1126387 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1126387 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1126397 : Nat.Prime 1126397 := by norm_num
theorem hc11126397 : (K28Cubic.c1 : ZMod 1126397) ≠ 0 := by decide
theorem hpExp1126397 : ¬ 1126397 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1126397 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1126399 : Nat.Prime 1126399 := by norm_num
theorem hc11126399 : (K28Cubic.c1 : ZMod 1126399) ≠ 0 := by decide
theorem hpExp1126399 : ¬ 1126399 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1126399 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1126421 : Nat.Prime 1126421 := by norm_num
theorem hc11126421 : (K28Cubic.c1 : ZMod 1126421) ≠ 0 := by decide
theorem hpExp1126421 : ¬ 1126421 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1126421 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1126441 : Nat.Prime 1126441 := by norm_num
theorem hc11126441 : (K28Cubic.c1 : ZMod 1126441) ≠ 0 := by decide
theorem hpExp1126441 : ¬ 1126441 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1126441 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1126483 : Nat.Prime 1126483 := by norm_num
theorem hc11126483 : (K28Cubic.c1 : ZMod 1126483) ≠ 0 := by decide
theorem hpExp1126483 : ¬ 1126483 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1126483 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1126501 : Nat.Prime 1126501 := by norm_num
theorem hc11126501 : (K28Cubic.c1 : ZMod 1126501) ≠ 0 := by decide
theorem hpExp1126501 : ¬ 1126501 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1126501 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1126513 : Nat.Prime 1126513 := by norm_num
theorem hc11126513 : (K28Cubic.c1 : ZMod 1126513) ≠ 0 := by decide
theorem hpExp1126513 : ¬ 1126513 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1126513 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1126519 : Nat.Prime 1126519 := by norm_num
theorem hc11126519 : (K28Cubic.c1 : ZMod 1126519) ≠ 0 := by decide
theorem hpExp1126519 : ¬ 1126519 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1126519 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1126537 : Nat.Prime 1126537 := by norm_num
theorem hc11126537 : (K28Cubic.c1 : ZMod 1126537) ≠ 0 := by decide
theorem hpExp1126537 : ¬ 1126537 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1126537 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1126553 : Nat.Prime 1126553 := by norm_num
theorem hc11126553 : (K28Cubic.c1 : ZMod 1126553) ≠ 0 := by decide
theorem hpExp1126553 : ¬ 1126553 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1126553 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1126561 : Nat.Prime 1126561 := by norm_num
theorem hc11126561 : (K28Cubic.c1 : ZMod 1126561) ≠ 0 := by decide
theorem hpExp1126561 : ¬ 1126561 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1126561 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1126579 : Nat.Prime 1126579 := by norm_num
theorem hc11126579 : (K28Cubic.c1 : ZMod 1126579) ≠ 0 := by decide
theorem hpExp1126579 : ¬ 1126579 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1126579 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1126627 : Nat.Prime 1126627 := by norm_num
theorem hc11126627 : (K28Cubic.c1 : ZMod 1126627) ≠ 0 := by decide
theorem hpExp1126627 : ¬ 1126627 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1126627 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1126649 : Nat.Prime 1126649 := by norm_num
theorem hc11126649 : (K28Cubic.c1 : ZMod 1126649) ≠ 0 := by decide
theorem hpExp1126649 : ¬ 1126649 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1126649 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1126661 : Nat.Prime 1126661 := by norm_num
theorem hc11126661 : (K28Cubic.c1 : ZMod 1126661) ≠ 0 := by decide
theorem hpExp1126661 : ¬ 1126661 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1126661 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1126667 : Nat.Prime 1126667 := by norm_num
theorem hc11126667 : (K28Cubic.c1 : ZMod 1126667) ≠ 0 := by decide
theorem hpExp1126667 : ¬ 1126667 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1126667 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1126693 : Nat.Prime 1126693 := by norm_num
theorem hc11126693 : (K28Cubic.c1 : ZMod 1126693) ≠ 0 := by decide
theorem hpExp1126693 : ¬ 1126693 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1126693 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1126703 : Nat.Prime 1126703 := by norm_num
theorem hc11126703 : (K28Cubic.c1 : ZMod 1126703) ≠ 0 := by decide
theorem hpExp1126703 : ¬ 1126703 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1126703 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1126711 : Nat.Prime 1126711 := by norm_num
theorem hc11126711 : (K28Cubic.c1 : ZMod 1126711) ≠ 0 := by decide
theorem hpExp1126711 : ¬ 1126711 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1126711 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1126751 : Nat.Prime 1126751 := by norm_num
theorem hc11126751 : (K28Cubic.c1 : ZMod 1126751) ≠ 0 := by decide
theorem hpExp1126751 : ¬ 1126751 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1126751 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1126759 : Nat.Prime 1126759 := by norm_num
theorem hc11126759 : (K28Cubic.c1 : ZMod 1126759) ≠ 0 := by decide
theorem hpExp1126759 : ¬ 1126759 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1126759 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1126823 : Nat.Prime 1126823 := by norm_num
theorem hc11126823 : (K28Cubic.c1 : ZMod 1126823) ≠ 0 := by decide
theorem hpExp1126823 : ¬ 1126823 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1126823 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1126831 : Nat.Prime 1126831 := by norm_num
theorem hc11126831 : (K28Cubic.c1 : ZMod 1126831) ≠ 0 := by decide
theorem hpExp1126831 : ¬ 1126831 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1126831 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1126847 : Nat.Prime 1126847 := by norm_num
theorem hc11126847 : (K28Cubic.c1 : ZMod 1126847) ≠ 0 := by decide
theorem hpExp1126847 : ¬ 1126847 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1126847 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1126889 : Nat.Prime 1126889 := by norm_num
theorem hc11126889 : (K28Cubic.c1 : ZMod 1126889) ≠ 0 := by decide
theorem hpExp1126889 : ¬ 1126889 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1126889 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1126897 : Nat.Prime 1126897 := by norm_num
theorem hc11126897 : (K28Cubic.c1 : ZMod 1126897) ≠ 0 := by decide
theorem hpExp1126897 : ¬ 1126897 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1126897 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1126963 : Nat.Prime 1126963 := by norm_num
theorem hc11126963 : (K28Cubic.c1 : ZMod 1126963) ≠ 0 := by decide
theorem hpExp1126963 : ¬ 1126963 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1126963 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1126999 : Nat.Prime 1126999 := by norm_num
theorem hc11126999 : (K28Cubic.c1 : ZMod 1126999) ≠ 0 := by decide
theorem hpExp1126999 : ¬ 1126999 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1126999 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1127033 : Nat.Prime 1127033 := by norm_num
theorem hc11127033 : (K28Cubic.c1 : ZMod 1127033) ≠ 0 := by decide
theorem hpExp1127033 : ¬ 1127033 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1127033 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1127051 : Nat.Prime 1127051 := by norm_num
theorem hc11127051 : (K28Cubic.c1 : ZMod 1127051) ≠ 0 := by decide
theorem hpExp1127051 : ¬ 1127051 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1127051 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1127101 : Nat.Prime 1127101 := by norm_num
theorem hc11127101 : (K28Cubic.c1 : ZMod 1127101) ≠ 0 := by decide
theorem hpExp1127101 : ¬ 1127101 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1127101 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block87296

/-- Raw-root certificates 87296 through 87551; original columns are stored explicitly. -/
def cert87296 : Fin 256 → RootCert := ![
  { original := ⟨87313, by norm_num⟩, p := 1123391, hp := Block87296.hp1123391, r := 694866, t := 511398, hrt := by decide, hc1 := Block87296.hc11123391, hpExp := Block87296.hpExp1123391, ht := by decide },
  { original := ⟨87314, by norm_num⟩, p := 1123399, hp := Block87296.hp1123399, r := 129766, t := 126889, hrt := by decide, hc1 := Block87296.hc11123399, hpExp := Block87296.hpExp1123399, ht := by decide },
  { original := ⟨87315, by norm_num⟩, p := 1123403, hp := Block87296.hp1123403, r := 531043, t := 784969, hrt := by decide, hc1 := Block87296.hc11123403, hpExp := Block87296.hpExp1123403, ht := by decide },
  { original := ⟨87316, by norm_num⟩, p := 1123403, hp := Block87296.hp1123403, r := 578777, t := 10338, hrt := by decide, hc1 := Block87296.hc11123403, hpExp := Block87296.hpExp1123403, ht := by decide },
  { original := ⟨87317, by norm_num⟩, p := 1123403, hp := Block87296.hp1123403, r := 1087627, t := 328096, hrt := by decide, hc1 := Block87296.hc11123403, hpExp := Block87296.hpExp1123403, ht := by decide },
  { original := ⟨87318, by norm_num⟩, p := 1123427, hp := Block87296.hp1123427, r := 585887, t := 659025, hrt := by decide, hc1 := Block87296.hc11123427, hpExp := Block87296.hpExp1123427, ht := by decide },
  { original := ⟨87319, by norm_num⟩, p := 1123429, hp := Block87296.hp1123429, r := 228022, t := 334946, hrt := by decide, hc1 := Block87296.hc11123429, hpExp := Block87296.hpExp1123429, ht := by decide },
  { original := ⟨87320, by norm_num⟩, p := 1123439, hp := Block87296.hp1123439, r := 270198, t := 758106, hrt := by decide, hc1 := Block87296.hc11123439, hpExp := Block87296.hpExp1123439, ht := by decide },
  { original := ⟨87321, by norm_num⟩, p := 1123477, hp := Block87296.hp1123477, r := 1006990, t := 499755, hrt := by decide, hc1 := Block87296.hc11123477, hpExp := Block87296.hpExp1123477, ht := by decide },
  { original := ⟨87322, by norm_num⟩, p := 1123487, hp := Block87296.hp1123487, r := 527633, t := 895548, hrt := by decide, hc1 := Block87296.hc11123487, hpExp := Block87296.hpExp1123487, ht := by decide },
  { original := ⟨87323, by norm_num⟩, p := 1123487, hp := Block87296.hp1123487, r := 619458, t := 211699, hrt := by decide, hc1 := Block87296.hc11123487, hpExp := Block87296.hpExp1123487, ht := by decide },
  { original := ⟨87324, by norm_num⟩, p := 1123487, hp := Block87296.hp1123487, r := 872312, t := 16240, hrt := by decide, hc1 := Block87296.hc11123487, hpExp := Block87296.hpExp1123487, ht := by decide },
  { original := ⟨87325, by norm_num⟩, p := 1123501, hp := Block87296.hp1123501, r := 588622, t := 560866, hrt := by decide, hc1 := Block87296.hc11123501, hpExp := Block87296.hpExp1123501, ht := by decide },
  { original := ⟨87326, by norm_num⟩, p := 1123531, hp := Block87296.hp1123531, r := 1064955, t := 354020, hrt := by decide, hc1 := Block87296.hc11123531, hpExp := Block87296.hpExp1123531, ht := by decide },
  { original := ⟨87327, by norm_num⟩, p := 1123553, hp := Block87296.hp1123553, r := 574825, t := 1071853, hrt := by decide, hc1 := Block87296.hc11123553, hpExp := Block87296.hpExp1123553, ht := by decide },
  { original := ⟨87328, by norm_num⟩, p := 1123561, hp := Block87296.hp1123561, r := 736930, t := 575662, hrt := by decide, hc1 := Block87296.hc11123561, hpExp := Block87296.hpExp1123561, ht := by decide },
  { original := ⟨87329, by norm_num⟩, p := 1123567, hp := Block87296.hp1123567, r := 108150, t := 1084328, hrt := by decide, hc1 := Block87296.hc11123567, hpExp := Block87296.hpExp1123567, ht := by decide },
  { original := ⟨87330, by norm_num⟩, p := 1123567, hp := Block87296.hp1123567, r := 232291, t := 1083844, hrt := by decide, hc1 := Block87296.hc11123567, hpExp := Block87296.hpExp1123567, ht := by decide },
  { original := ⟨87331, by norm_num⟩, p := 1123567, hp := Block87296.hp1123567, r := 1109084, t := 78962, hrt := by decide, hc1 := Block87296.hc11123567, hpExp := Block87296.hpExp1123567, ht := by decide },
  { original := ⟨87332, by norm_num⟩, p := 1123589, hp := Block87296.hp1123589, r := 235263, t := 893240, hrt := by decide, hc1 := Block87296.hc11123589, hpExp := Block87296.hpExp1123589, ht := by decide },
  { original := ⟨87333, by norm_num⟩, p := 1123597, hp := Block87296.hp1123597, r := 67621, t := 686447, hrt := by decide, hc1 := Block87296.hc11123597, hpExp := Block87296.hpExp1123597, ht := by decide },
  { original := ⟨87334, by norm_num⟩, p := 1123597, hp := Block87296.hp1123597, r := 567129, t := 660595, hrt := by decide, hc1 := Block87296.hc11123597, hpExp := Block87296.hpExp1123597, ht := by decide },
  { original := ⟨87335, by norm_num⟩, p := 1123597, hp := Block87296.hp1123597, r := 849557, t := 900152, hrt := by decide, hc1 := Block87296.hc11123597, hpExp := Block87296.hpExp1123597, ht := by decide },
  { original := ⟨87336, by norm_num⟩, p := 1123621, hp := Block87296.hp1123621, r := 159608, t := 4612, hrt := by decide, hc1 := Block87296.hc11123621, hpExp := Block87296.hpExp1123621, ht := by decide },
  { original := ⟨87337, by norm_num⟩, p := 1123631, hp := Block87296.hp1123631, r := 622706, t := 768542, hrt := by decide, hc1 := Block87296.hc11123631, hpExp := Block87296.hpExp1123631, ht := by decide },
  { original := ⟨87338, by norm_num⟩, p := 1123637, hp := Block87296.hp1123637, r := 632951, t := 146212, hrt := by decide, hc1 := Block87296.hc11123637, hpExp := Block87296.hpExp1123637, ht := by decide },
  { original := ⟨87339, by norm_num⟩, p := 1123651, hp := Block87296.hp1123651, r := 560117, t := 532012, hrt := by decide, hc1 := Block87296.hc11123651, hpExp := Block87296.hpExp1123651, ht := by decide },
  { original := ⟨87340, by norm_num⟩, p := 1123651, hp := Block87296.hp1123651, r := 772096, t := 46583, hrt := by decide, hc1 := Block87296.hc11123651, hpExp := Block87296.hpExp1123651, ht := by decide },
  { original := ⟨87341, by norm_num⟩, p := 1123651, hp := Block87296.hp1123651, r := 1058867, t := 545056, hrt := by decide, hc1 := Block87296.hc11123651, hpExp := Block87296.hpExp1123651, ht := by decide },
  { original := ⟨87342, by norm_num⟩, p := 1123667, hp := Block87296.hp1123667, r := 907107, t := 973155, hrt := by decide, hc1 := Block87296.hc11123667, hpExp := Block87296.hpExp1123667, ht := by decide },
  { original := ⟨87343, by norm_num⟩, p := 1123669, hp := Block87296.hp1123669, r := 30652, t := 523959, hrt := by decide, hc1 := Block87296.hc11123669, hpExp := Block87296.hpExp1123669, ht := by decide },
  { original := ⟨87344, by norm_num⟩, p := 1123693, hp := Block87296.hp1123693, r := 247528, t := 299997, hrt := by decide, hc1 := Block87296.hc11123693, hpExp := Block87296.hpExp1123693, ht := by decide },
  { original := ⟨87345, by norm_num⟩, p := 1123699, hp := Block87296.hp1123699, r := 126896, t := 117102, hrt := by decide, hc1 := Block87296.hc11123699, hpExp := Block87296.hpExp1123699, ht := by decide },
  { original := ⟨87346, by norm_num⟩, p := 1123699, hp := Block87296.hp1123699, r := 178382, t := 816952, hrt := by decide, hc1 := Block87296.hc11123699, hpExp := Block87296.hpExp1123699, ht := by decide },
  { original := ⟨87347, by norm_num⟩, p := 1123699, hp := Block87296.hp1123699, r := 591359, t := 189645, hrt := by decide, hc1 := Block87296.hc11123699, hpExp := Block87296.hpExp1123699, ht := by decide },
  { original := ⟨87348, by norm_num⟩, p := 1123709, hp := Block87296.hp1123709, r := 657590, t := 308568, hrt := by decide, hc1 := Block87296.hc11123709, hpExp := Block87296.hpExp1123709, ht := by decide },
  { original := ⟨87349, by norm_num⟩, p := 1123729, hp := Block87296.hp1123729, r := 124418, t := 195384, hrt := by decide, hc1 := Block87296.hc11123729, hpExp := Block87296.hpExp1123729, ht := by decide },
  { original := ⟨87350, by norm_num⟩, p := 1123729, hp := Block87296.hp1123729, r := 183489, t := 462522, hrt := by decide, hc1 := Block87296.hc11123729, hpExp := Block87296.hpExp1123729, ht := by decide },
  { original := ⟨87351, by norm_num⟩, p := 1123729, hp := Block87296.hp1123729, r := 284339, t := 465823, hrt := by decide, hc1 := Block87296.hc11123729, hpExp := Block87296.hpExp1123729, ht := by decide },
  { original := ⟨87352, by norm_num⟩, p := 1123741, hp := Block87296.hp1123741, r := 768802, t := 438293, hrt := by decide, hc1 := Block87296.hc11123741, hpExp := Block87296.hpExp1123741, ht := by decide },
  { original := ⟨87353, by norm_num⟩, p := 1123747, hp := Block87296.hp1123747, r := 719959, t := 653110, hrt := by decide, hc1 := Block87296.hc11123747, hpExp := Block87296.hpExp1123747, ht := by decide },
  { original := ⟨87354, by norm_num⟩, p := 1123777, hp := Block87296.hp1123777, r := 88563, t := 907908, hrt := by decide, hc1 := Block87296.hc11123777, hpExp := Block87296.hpExp1123777, ht := by decide },
  { original := ⟨87355, by norm_num⟩, p := 1123841, hp := Block87296.hp1123841, r := 643817, t := 167339, hrt := by decide, hc1 := Block87296.hc11123841, hpExp := Block87296.hpExp1123841, ht := by decide },
  { original := ⟨87356, by norm_num⟩, p := 1123897, hp := Block87296.hp1123897, r := 51835, t := 37338, hrt := by decide, hc1 := Block87296.hc11123897, hpExp := Block87296.hpExp1123897, ht := by decide },
  { original := ⟨87357, by norm_num⟩, p := 1123909, hp := Block87296.hp1123909, r := 666650, t := 1076756, hrt := by decide, hc1 := Block87296.hc11123909, hpExp := Block87296.hpExp1123909, ht := by decide },
  { original := ⟨87358, by norm_num⟩, p := 1123931, hp := Block87296.hp1123931, r := 197224, t := 6818, hrt := by decide, hc1 := Block87296.hc11123931, hpExp := Block87296.hpExp1123931, ht := by decide },
  { original := ⟨87359, by norm_num⟩, p := 1123943, hp := Block87296.hp1123943, r := 302321, t := 308865, hrt := by decide, hc1 := Block87296.hc11123943, hpExp := Block87296.hpExp1123943, ht := by decide },
  { original := ⟨87360, by norm_num⟩, p := 1123943, hp := Block87296.hp1123943, r := 399302, t := 828009, hrt := by decide, hc1 := Block87296.hc11123943, hpExp := Block87296.hpExp1123943, ht := by decide },
  { original := ⟨87361, by norm_num⟩, p := 1123943, hp := Block87296.hp1123943, r := 699375, t := 1111012, hrt := by decide, hc1 := Block87296.hc11123943, hpExp := Block87296.hpExp1123943, ht := by decide },
  { original := ⟨87362, by norm_num⟩, p := 1123979, hp := Block87296.hp1123979, r := 135432, t := 557731, hrt := by decide, hc1 := Block87296.hc11123979, hpExp := Block87296.hpExp1123979, ht := by decide },
  { original := ⟨87363, by norm_num⟩, p := 1123999, hp := Block87296.hp1123999, r := 576587, t := 114466, hrt := by decide, hc1 := Block87296.hc11123999, hpExp := Block87296.hpExp1123999, ht := by decide },
  { original := ⟨87364, by norm_num⟩, p := 1124041, hp := Block87296.hp1124041, r := 263490, t := 591180, hrt := by decide, hc1 := Block87296.hc11124041, hpExp := Block87296.hpExp1124041, ht := by decide },
  { original := ⟨87365, by norm_num⟩, p := 1124041, hp := Block87296.hp1124041, r := 384038, t := 559503, hrt := by decide, hc1 := Block87296.hc11124041, hpExp := Block87296.hpExp1124041, ht := by decide },
  { original := ⟨87366, by norm_num⟩, p := 1124041, hp := Block87296.hp1124041, r := 1123294, t := 1097399, hrt := by decide, hc1 := Block87296.hc11124041, hpExp := Block87296.hpExp1124041, ht := by decide },
  { original := ⟨87367, by norm_num⟩, p := 1124051, hp := Block87296.hp1124051, r := 1084817, t := 163082, hrt := by decide, hc1 := Block87296.hc11124051, hpExp := Block87296.hpExp1124051, ht := by decide },
  { original := ⟨87368, by norm_num⟩, p := 1124083, hp := Block87296.hp1124083, r := 933013, t := 676370, hrt := by decide, hc1 := Block87296.hc11124083, hpExp := Block87296.hpExp1124083, ht := by decide },
  { original := ⟨87369, by norm_num⟩, p := 1124087, hp := Block87296.hp1124087, r := 1086485, t := 872739, hrt := by decide, hc1 := Block87296.hc11124087, hpExp := Block87296.hpExp1124087, ht := by decide },
  { original := ⟨87370, by norm_num⟩, p := 1124113, hp := Block87296.hp1124113, r := 81092, t := 77395, hrt := by decide, hc1 := Block87296.hc11124113, hpExp := Block87296.hpExp1124113, ht := by decide },
  { original := ⟨87371, by norm_num⟩, p := 1124113, hp := Block87296.hp1124113, r := 347349, t := 917532, hrt := by decide, hc1 := Block87296.hc11124113, hpExp := Block87296.hpExp1124113, ht := by decide },
  { original := ⟨87372, by norm_num⟩, p := 1124113, hp := Block87296.hp1124113, r := 469513, t := 129186, hrt := by decide, hc1 := Block87296.hc11124113, hpExp := Block87296.hpExp1124113, ht := by decide },
  { original := ⟨87373, by norm_num⟩, p := 1124119, hp := Block87296.hp1124119, r := 100267, t := 1098117, hrt := by decide, hc1 := Block87296.hc11124119, hpExp := Block87296.hpExp1124119, ht := by decide },
  { original := ⟨87374, by norm_num⟩, p := 1124131, hp := Block87296.hp1124131, r := 475662, t := 470940, hrt := by decide, hc1 := Block87296.hc11124131, hpExp := Block87296.hpExp1124131, ht := by decide },
  { original := ⟨87375, by norm_num⟩, p := 1124147, hp := Block87296.hp1124147, r := 444599, t := 284979, hrt := by decide, hc1 := Block87296.hc11124147, hpExp := Block87296.hpExp1124147, ht := by decide },
  { original := ⟨87376, by norm_num⟩, p := 1124219, hp := Block87296.hp1124219, r := 644656, t := 1113734, hrt := by decide, hc1 := Block87296.hc11124219, hpExp := Block87296.hpExp1124219, ht := by decide },
  { original := ⟨87377, by norm_num⟩, p := 1124251, hp := Block87296.hp1124251, r := 144002, t := 1081390, hrt := by decide, hc1 := Block87296.hc11124251, hpExp := Block87296.hpExp1124251, ht := by decide },
  { original := ⟨87378, by norm_num⟩, p := 1124267, hp := Block87296.hp1124267, r := 55946, t := 483255, hrt := by decide, hc1 := Block87296.hc11124267, hpExp := Block87296.hpExp1124267, ht := by decide },
  { original := ⟨87379, by norm_num⟩, p := 1124269, hp := Block87296.hp1124269, r := 568411, t := 418196, hrt := by decide, hc1 := Block87296.hc11124269, hpExp := Block87296.hpExp1124269, ht := by decide },
  { original := ⟨87380, by norm_num⟩, p := 1124293, hp := Block87296.hp1124293, r := 116220, t := 109204, hrt := by decide, hc1 := Block87296.hc11124293, hpExp := Block87296.hpExp1124293, ht := by decide },
  { original := ⟨87381, by norm_num⟩, p := 1124293, hp := Block87296.hp1124293, r := 609630, t := 645549, hrt := by decide, hc1 := Block87296.hc11124293, hpExp := Block87296.hpExp1124293, ht := by decide },
  { original := ⟨87382, by norm_num⟩, p := 1124293, hp := Block87296.hp1124293, r := 876394, t := 369540, hrt := by decide, hc1 := Block87296.hc11124293, hpExp := Block87296.hpExp1124293, ht := by decide },
  { original := ⟨87383, by norm_num⟩, p := 1124303, hp := Block87296.hp1124303, r := 277622, t := 101786, hrt := by decide, hc1 := Block87296.hc11124303, hpExp := Block87296.hpExp1124303, ht := by decide },
  { original := ⟨87384, by norm_num⟩, p := 1124317, hp := Block87296.hp1124317, r := 18697, t := 721650, hrt := by decide, hc1 := Block87296.hc11124317, hpExp := Block87296.hpExp1124317, ht := by decide },
  { original := ⟨87385, by norm_num⟩, p := 1124351, hp := Block87296.hp1124351, r := 256011, t := 414581, hrt := by decide, hc1 := Block87296.hc11124351, hpExp := Block87296.hpExp1124351, ht := by decide },
  { original := ⟨87386, by norm_num⟩, p := 1124353, hp := Block87296.hp1124353, r := 463324, t := 40308, hrt := by decide, hc1 := Block87296.hc11124353, hpExp := Block87296.hpExp1124353, ht := by decide },
  { original := ⟨87387, by norm_num⟩, p := 1124369, hp := Block87296.hp1124369, r := 632582, t := 123190, hrt := by decide, hc1 := Block87296.hc11124369, hpExp := Block87296.hpExp1124369, ht := by decide },
  { original := ⟨87388, by norm_num⟩, p := 1124377, hp := Block87296.hp1124377, r := 806557, t := 593029, hrt := by decide, hc1 := Block87296.hc11124377, hpExp := Block87296.hpExp1124377, ht := by decide },
  { original := ⟨87389, by norm_num⟩, p := 1124423, hp := Block87296.hp1124423, r := 316232, t := 543365, hrt := by decide, hc1 := Block87296.hc11124423, hpExp := Block87296.hpExp1124423, ht := by decide },
  { original := ⟨87390, by norm_num⟩, p := 1124429, hp := Block87296.hp1124429, r := 852138, t := 395358, hrt := by decide, hc1 := Block87296.hc11124429, hpExp := Block87296.hpExp1124429, ht := by decide },
  { original := ⟨87391, by norm_num⟩, p := 1124429, hp := Block87296.hp1124429, r := 919713, t := 252102, hrt := by decide, hc1 := Block87296.hc11124429, hpExp := Block87296.hpExp1124429, ht := by decide },
  { original := ⟨87392, by norm_num⟩, p := 1124429, hp := Block87296.hp1124429, r := 1050315, t := 476969, hrt := by decide, hc1 := Block87296.hc11124429, hpExp := Block87296.hpExp1124429, ht := by decide },
  { original := ⟨87393, by norm_num⟩, p := 1124437, hp := Block87296.hp1124437, r := 114616, t := 279385, hrt := by decide, hc1 := Block87296.hc11124437, hpExp := Block87296.hpExp1124437, ht := by decide },
  { original := ⟨87394, by norm_num⟩, p := 1124443, hp := Block87296.hp1124443, r := 348400, t := 211578, hrt := by decide, hc1 := Block87296.hc11124443, hpExp := Block87296.hpExp1124443, ht := by decide },
  { original := ⟨87395, by norm_num⟩, p := 1124443, hp := Block87296.hp1124443, r := 641932, t := 42814, hrt := by decide, hc1 := Block87296.hc11124443, hpExp := Block87296.hpExp1124443, ht := by decide },
  { original := ⟨87396, by norm_num⟩, p := 1124443, hp := Block87296.hp1124443, r := 802270, t := 870051, hrt := by decide, hc1 := Block87296.hc11124443, hpExp := Block87296.hpExp1124443, ht := by decide },
  { original := ⟨87397, by norm_num⟩, p := 1124449, hp := Block87296.hp1124449, r := 147392, t := 235325, hrt := by decide, hc1 := Block87296.hc11124449, hpExp := Block87296.hpExp1124449, ht := by decide },
  { original := ⟨87398, by norm_num⟩, p := 1124449, hp := Block87296.hp1124449, r := 462528, t := 549408, hrt := by decide, hc1 := Block87296.hc11124449, hpExp := Block87296.hpExp1124449, ht := by decide },
  { original := ⟨87399, by norm_num⟩, p := 1124449, hp := Block87296.hp1124449, r := 745428, t := 339716, hrt := by decide, hc1 := Block87296.hc11124449, hpExp := Block87296.hpExp1124449, ht := by decide },
  { original := ⟨87400, by norm_num⟩, p := 1124509, hp := Block87296.hp1124509, r := 536629, t := 761415, hrt := by decide, hc1 := Block87296.hc11124509, hpExp := Block87296.hpExp1124509, ht := by decide },
  { original := ⟨87401, by norm_num⟩, p := 1124509, hp := Block87296.hp1124509, r := 681351, t := 327207, hrt := by decide, hc1 := Block87296.hc11124509, hpExp := Block87296.hpExp1124509, ht := by decide },
  { original := ⟨87402, by norm_num⟩, p := 1124509, hp := Block87296.hp1124509, r := 782882, t := 35887, hrt := by decide, hc1 := Block87296.hc11124509, hpExp := Block87296.hpExp1124509, ht := by decide },
  { original := ⟨87403, by norm_num⟩, p := 1124551, hp := Block87296.hp1124551, r := 419925, t := 496082, hrt := by decide, hc1 := Block87296.hc11124551, hpExp := Block87296.hpExp1124551, ht := by decide },
  { original := ⟨87404, by norm_num⟩, p := 1124551, hp := Block87296.hp1124551, r := 650034, t := 101819, hrt := by decide, hc1 := Block87296.hc11124551, hpExp := Block87296.hpExp1124551, ht := by decide },
  { original := ⟨87405, by norm_num⟩, p := 1124551, hp := Block87296.hp1124551, r := 767676, t := 526650, hrt := by decide, hc1 := Block87296.hc11124551, hpExp := Block87296.hpExp1124551, ht := by decide },
  { original := ⟨87406, by norm_num⟩, p := 1124581, hp := Block87296.hp1124581, r := 724145, t := 123944, hrt := by decide, hc1 := Block87296.hc11124581, hpExp := Block87296.hpExp1124581, ht := by decide },
  { original := ⟨87407, by norm_num⟩, p := 1124593, hp := Block87296.hp1124593, r := 676963, t := 129333, hrt := by decide, hc1 := Block87296.hc11124593, hpExp := Block87296.hpExp1124593, ht := by decide },
  { original := ⟨87408, by norm_num⟩, p := 1124597, hp := Block87296.hp1124597, r := 434654, t := 682031, hrt := by decide, hc1 := Block87296.hc11124597, hpExp := Block87296.hpExp1124597, ht := by decide },
  { original := ⟨87409, by norm_num⟩, p := 1124597, hp := Block87296.hp1124597, r := 526742, t := 851028, hrt := by decide, hc1 := Block87296.hc11124597, hpExp := Block87296.hpExp1124597, ht := by decide },
  { original := ⟨87410, by norm_num⟩, p := 1124597, hp := Block87296.hp1124597, r := 719479, t := 716135, hrt := by decide, hc1 := Block87296.hc11124597, hpExp := Block87296.hpExp1124597, ht := by decide },
  { original := ⟨87411, by norm_num⟩, p := 1124603, hp := Block87296.hp1124603, r := 83667, t := 807121, hrt := by decide, hc1 := Block87296.hc11124603, hpExp := Block87296.hpExp1124603, ht := by decide },
  { original := ⟨87412, by norm_num⟩, p := 1124603, hp := Block87296.hp1124603, r := 177656, t := 561021, hrt := by decide, hc1 := Block87296.hc11124603, hpExp := Block87296.hpExp1124603, ht := by decide },
  { original := ⟨87413, by norm_num⟩, p := 1124603, hp := Block87296.hp1124603, r := 591494, t := 881064, hrt := by decide, hc1 := Block87296.hc11124603, hpExp := Block87296.hpExp1124603, ht := by decide },
  { original := ⟨87414, by norm_num⟩, p := 1124639, hp := Block87296.hp1124639, r := 196586, t := 220305, hrt := by decide, hc1 := Block87296.hc11124639, hpExp := Block87296.hpExp1124639, ht := by decide },
  { original := ⟨87415, by norm_num⟩, p := 1124639, hp := Block87296.hp1124639, r := 294724, t := 1121479, hrt := by decide, hc1 := Block87296.hc11124639, hpExp := Block87296.hpExp1124639, ht := by decide },
  { original := ⟨87416, by norm_num⟩, p := 1124639, hp := Block87296.hp1124639, r := 886788, t := 907494, hrt := by decide, hc1 := Block87296.hc11124639, hpExp := Block87296.hpExp1124639, ht := by decide },
  { original := ⟨87417, by norm_num⟩, p := 1124653, hp := Block87296.hp1124653, r := 431554, t := 251044, hrt := by decide, hc1 := Block87296.hc11124653, hpExp := Block87296.hpExp1124653, ht := by decide },
  { original := ⟨87418, by norm_num⟩, p := 1124659, hp := Block87296.hp1124659, r := 612982, t := 328059, hrt := by decide, hc1 := Block87296.hc11124659, hpExp := Block87296.hpExp1124659, ht := by decide },
  { original := ⟨87419, by norm_num⟩, p := 1124659, hp := Block87296.hp1124659, r := 985397, t := 255728, hrt := by decide, hc1 := Block87296.hc11124659, hpExp := Block87296.hpExp1124659, ht := by decide },
  { original := ⟨87420, by norm_num⟩, p := 1124659, hp := Block87296.hp1124659, r := 1059838, t := 540872, hrt := by decide, hc1 := Block87296.hc11124659, hpExp := Block87296.hpExp1124659, ht := by decide },
  { original := ⟨87421, by norm_num⟩, p := 1124681, hp := Block87296.hp1124681, r := 1004840, t := 394521, hrt := by decide, hc1 := Block87296.hc11124681, hpExp := Block87296.hpExp1124681, ht := by decide },
  { original := ⟨87422, by norm_num⟩, p := 1124687, hp := Block87296.hp1124687, r := 157958, t := 290676, hrt := by decide, hc1 := Block87296.hc11124687, hpExp := Block87296.hpExp1124687, ht := by decide },
  { original := ⟨87423, by norm_num⟩, p := 1124699, hp := Block87296.hp1124699, r := 192205, t := 1034099, hrt := by decide, hc1 := Block87296.hc11124699, hpExp := Block87296.hpExp1124699, ht := by decide },
  { original := ⟨87424, by norm_num⟩, p := 1124719, hp := Block87296.hp1124719, r := 314220, t := 281912, hrt := by decide, hc1 := Block87296.hc11124719, hpExp := Block87296.hpExp1124719, ht := by decide },
  { original := ⟨87425, by norm_num⟩, p := 1124719, hp := Block87296.hp1124719, r := 321466, t := 244185, hrt := by decide, hc1 := Block87296.hc11124719, hpExp := Block87296.hpExp1124719, ht := by decide },
  { original := ⟨87426, by norm_num⟩, p := 1124719, hp := Block87296.hp1124719, r := 753876, t := 598622, hrt := by decide, hc1 := Block87296.hc11124719, hpExp := Block87296.hpExp1124719, ht := by decide },
  { original := ⟨87427, by norm_num⟩, p := 1124741, hp := Block87296.hp1124741, r := 1041563, t := 386315, hrt := by decide, hc1 := Block87296.hc11124741, hpExp := Block87296.hpExp1124741, ht := by decide },
  { original := ⟨87428, by norm_num⟩, p := 1124749, hp := Block87296.hp1124749, r := 874628, t := 1092640, hrt := by decide, hc1 := Block87296.hc11124749, hpExp := Block87296.hpExp1124749, ht := by decide },
  { original := ⟨87429, by norm_num⟩, p := 1124759, hp := Block87296.hp1124759, r := 346383, t := 754104, hrt := by decide, hc1 := Block87296.hc11124759, hpExp := Block87296.hpExp1124759, ht := by decide },
  { original := ⟨87430, by norm_num⟩, p := 1124789, hp := Block87296.hp1124789, r := 89886, t := 224460, hrt := by decide, hc1 := Block87296.hc11124789, hpExp := Block87296.hpExp1124789, ht := by decide },
  { original := ⟨87431, by norm_num⟩, p := 1124797, hp := Block87296.hp1124797, r := 235026, t := 502455, hrt := by decide, hc1 := Block87296.hc11124797, hpExp := Block87296.hpExp1124797, ht := by decide },
  { original := ⟨87432, by norm_num⟩, p := 1124803, hp := Block87296.hp1124803, r := 686476, t := 810430, hrt := by decide, hc1 := Block87296.hc11124803, hpExp := Block87296.hpExp1124803, ht := by decide },
  { original := ⟨87433, by norm_num⟩, p := 1124807, hp := Block87296.hp1124807, r := 518400, t := 552974, hrt := by decide, hc1 := Block87296.hc11124807, hpExp := Block87296.hpExp1124807, ht := by decide },
  { original := ⟨87434, by norm_num⟩, p := 1124813, hp := Block87296.hp1124813, r := 248795, t := 109292, hrt := by decide, hc1 := Block87296.hc11124813, hpExp := Block87296.hpExp1124813, ht := by decide },
  { original := ⟨87435, by norm_num⟩, p := 1124831, hp := Block87296.hp1124831, r := 34800, t := 922121, hrt := by decide, hc1 := Block87296.hc11124831, hpExp := Block87296.hpExp1124831, ht := by decide },
  { original := ⟨87436, by norm_num⟩, p := 1124833, hp := Block87296.hp1124833, r := 1070898, t := 359356, hrt := by decide, hc1 := Block87296.hc11124833, hpExp := Block87296.hpExp1124833, ht := by decide },
  { original := ⟨87437, by norm_num⟩, p := 1124867, hp := Block87296.hp1124867, r := 459711, t := 572972, hrt := by decide, hc1 := Block87296.hc11124867, hpExp := Block87296.hpExp1124867, ht := by decide },
  { original := ⟨87438, by norm_num⟩, p := 1124951, hp := Block87296.hp1124951, r := 93540, t := 1106473, hrt := by decide, hc1 := Block87296.hc11124951, hpExp := Block87296.hpExp1124951, ht := by decide },
  { original := ⟨87439, by norm_num⟩, p := 1124957, hp := Block87296.hp1124957, r := 74847, t := 994147, hrt := by decide, hc1 := Block87296.hc11124957, hpExp := Block87296.hpExp1124957, ht := by decide },
  { original := ⟨87440, by norm_num⟩, p := 1124969, hp := Block87296.hp1124969, r := 1014511, t := 545929, hrt := by decide, hc1 := Block87296.hc11124969, hpExp := Block87296.hpExp1124969, ht := by decide },
  { original := ⟨87441, by norm_num⟩, p := 1124983, hp := Block87296.hp1124983, r := 985373, t := 353077, hrt := by decide, hc1 := Block87296.hc11124983, hpExp := Block87296.hpExp1124983, ht := by decide },
  { original := ⟨87442, by norm_num⟩, p := 1124987, hp := Block87296.hp1124987, r := 362102, t := 849548, hrt := by decide, hc1 := Block87296.hc11124987, hpExp := Block87296.hpExp1124987, ht := by decide },
  { original := ⟨87443, by norm_num⟩, p := 1124987, hp := Block87296.hp1124987, r := 840818, t := 561104, hrt := by decide, hc1 := Block87296.hc11124987, hpExp := Block87296.hpExp1124987, ht := by decide },
  { original := ⟨87444, by norm_num⟩, p := 1124987, hp := Block87296.hp1124987, r := 1025273, t := 839322, hrt := by decide, hc1 := Block87296.hc11124987, hpExp := Block87296.hpExp1124987, ht := by decide },
  { original := ⟨87445, by norm_num⟩, p := 1125001, hp := Block87296.hp1125001, r := 395903, t := 357896, hrt := by decide, hc1 := Block87296.hc11125001, hpExp := Block87296.hpExp1125001, ht := by decide },
  { original := ⟨87446, by norm_num⟩, p := 1125013, hp := Block87296.hp1125013, r := 237640, t := 500542, hrt := by decide, hc1 := Block87296.hc11125013, hpExp := Block87296.hpExp1125013, ht := by decide },
  { original := ⟨87447, by norm_num⟩, p := 1125053, hp := Block87296.hp1125053, r := 338161, t := 375120, hrt := by decide, hc1 := Block87296.hc11125053, hpExp := Block87296.hpExp1125053, ht := by decide },
  { original := ⟨87448, by norm_num⟩, p := 1125053, hp := Block87296.hp1125053, r := 537284, t := 786587, hrt := by decide, hc1 := Block87296.hc11125053, hpExp := Block87296.hpExp1125053, ht := by decide },
  { original := ⟨87449, by norm_num⟩, p := 1125053, hp := Block87296.hp1125053, r := 773030, t := 1088399, hrt := by decide, hc1 := Block87296.hc11125053, hpExp := Block87296.hpExp1125053, ht := by decide },
  { original := ⟨87450, by norm_num⟩, p := 1125121, hp := Block87296.hp1125121, r := 749068, t := 328526, hrt := by decide, hc1 := Block87296.hc11125121, hpExp := Block87296.hpExp1125121, ht := by decide },
  { original := ⟨87451, by norm_num⟩, p := 1125127, hp := Block87296.hp1125127, r := 222030, t := 883344, hrt := by decide, hc1 := Block87296.hc11125127, hpExp := Block87296.hpExp1125127, ht := by decide },
  { original := ⟨87452, by norm_num⟩, p := 1125193, hp := Block87296.hp1125193, r := 747469, t := 1116539, hrt := by decide, hc1 := Block87296.hc11125193, hpExp := Block87296.hpExp1125193, ht := by decide },
  { original := ⟨87453, by norm_num⟩, p := 1125203, hp := Block87296.hp1125203, r := 155288, t := 33297, hrt := by decide, hc1 := Block87296.hc11125203, hpExp := Block87296.hpExp1125203, ht := by decide },
  { original := ⟨87454, by norm_num⟩, p := 1125209, hp := Block87296.hp1125209, r := 674572, t := 454562, hrt := by decide, hc1 := Block87296.hc11125209, hpExp := Block87296.hpExp1125209, ht := by decide },
  { original := ⟨87455, by norm_num⟩, p := 1125217, hp := Block87296.hp1125217, r := 579530, t := 434236, hrt := by decide, hc1 := Block87296.hc11125217, hpExp := Block87296.hpExp1125217, ht := by decide },
  { original := ⟨87456, by norm_num⟩, p := 1125221, hp := Block87296.hp1125221, r := 299647, t := 663428, hrt := by decide, hc1 := Block87296.hc11125221, hpExp := Block87296.hpExp1125221, ht := by decide },
  { original := ⟨87457, by norm_num⟩, p := 1125221, hp := Block87296.hp1125221, r := 470387, t := 567505, hrt := by decide, hc1 := Block87296.hc11125221, hpExp := Block87296.hpExp1125221, ht := by decide },
  { original := ⟨87458, by norm_num⟩, p := 1125221, hp := Block87296.hp1125221, r := 516081, t := 1019509, hrt := by decide, hc1 := Block87296.hc11125221, hpExp := Block87296.hpExp1125221, ht := by decide },
  { original := ⟨87459, by norm_num⟩, p := 1125253, hp := Block87296.hp1125253, r := 453173, t := 628732, hrt := by decide, hc1 := Block87296.hc11125253, hpExp := Block87296.hpExp1125253, ht := by decide },
  { original := ⟨87460, by norm_num⟩, p := 1125253, hp := Block87296.hp1125253, r := 894398, t := 912177, hrt := by decide, hc1 := Block87296.hc11125253, hpExp := Block87296.hpExp1125253, ht := by decide },
  { original := ⟨87461, by norm_num⟩, p := 1125253, hp := Block87296.hp1125253, r := 907324, t := 709597, hrt := by decide, hc1 := Block87296.hc11125253, hpExp := Block87296.hpExp1125253, ht := by decide },
  { original := ⟨87462, by norm_num⟩, p := 1125283, hp := Block87296.hp1125283, r := 200715, t := 131889, hrt := by decide, hc1 := Block87296.hc11125283, hpExp := Block87296.hpExp1125283, ht := by decide },
  { original := ⟨87463, by norm_num⟩, p := 1125283, hp := Block87296.hp1125283, r := 863117, t := 113477, hrt := by decide, hc1 := Block87296.hc11125283, hpExp := Block87296.hpExp1125283, ht := by decide },
  { original := ⟨87464, by norm_num⟩, p := 1125283, hp := Block87296.hp1125283, r := 1026437, t := 879917, hrt := by decide, hc1 := Block87296.hc11125283, hpExp := Block87296.hpExp1125283, ht := by decide },
  { original := ⟨87465, by norm_num⟩, p := 1125323, hp := Block87296.hp1125323, r := 824427, t := 369729, hrt := by decide, hc1 := Block87296.hc11125323, hpExp := Block87296.hpExp1125323, ht := by decide },
  { original := ⟨87466, by norm_num⟩, p := 1125379, hp := Block87296.hp1125379, r := 170627, t := 131768, hrt := by decide, hc1 := Block87296.hc11125379, hpExp := Block87296.hpExp1125379, ht := by decide },
  { original := ⟨87467, by norm_num⟩, p := 1125391, hp := Block87296.hp1125391, r := 120125, t := 229924, hrt := by decide, hc1 := Block87296.hc11125391, hpExp := Block87296.hpExp1125391, ht := by decide },
  { original := ⟨87468, by norm_num⟩, p := 1125391, hp := Block87296.hp1125391, r := 557364, t := 507600, hrt := by decide, hc1 := Block87296.hc11125391, hpExp := Block87296.hpExp1125391, ht := by decide },
  { original := ⟨87469, by norm_num⟩, p := 1125391, hp := Block87296.hp1125391, r := 878005, t := 387867, hrt := by decide, hc1 := Block87296.hc11125391, hpExp := Block87296.hpExp1125391, ht := by decide },
  { original := ⟨87470, by norm_num⟩, p := 1125419, hp := Block87296.hp1125419, r := 327096, t := 616095, hrt := by decide, hc1 := Block87296.hc11125419, hpExp := Block87296.hpExp1125419, ht := by decide },
  { original := ⟨87471, by norm_num⟩, p := 1125433, hp := Block87296.hp1125433, r := 623712, t := 1050370, hrt := by decide, hc1 := Block87296.hc11125433, hpExp := Block87296.hpExp1125433, ht := by decide },
  { original := ⟨87472, by norm_num⟩, p := 1125469, hp := Block87296.hp1125469, r := 201163, t := 649747, hrt := by decide, hc1 := Block87296.hc11125469, hpExp := Block87296.hpExp1125469, ht := by decide },
  { original := ⟨87473, by norm_num⟩, p := 1125473, hp := Block87296.hp1125473, r := 106936, t := 461516, hrt := by decide, hc1 := Block87296.hc11125473, hpExp := Block87296.hpExp1125473, ht := by decide },
  { original := ⟨87474, by norm_num⟩, p := 1125479, hp := Block87296.hp1125479, r := 86031, t := 782594, hrt := by decide, hc1 := Block87296.hc11125479, hpExp := Block87296.hpExp1125479, ht := by decide },
  { original := ⟨87475, by norm_num⟩, p := 1125499, hp := Block87296.hp1125499, r := 564483, t := 563635, hrt := by decide, hc1 := Block87296.hc11125499, hpExp := Block87296.hpExp1125499, ht := by decide },
  { original := ⟨87476, by norm_num⟩, p := 1125529, hp := Block87296.hp1125529, r := 973639, t := 426312, hrt := by decide, hc1 := Block87296.hc11125529, hpExp := Block87296.hpExp1125529, ht := by decide },
  { original := ⟨87477, by norm_num⟩, p := 1125539, hp := Block87296.hp1125539, r := 925961, t := 808852, hrt := by decide, hc1 := Block87296.hc11125539, hpExp := Block87296.hpExp1125539, ht := by decide },
  { original := ⟨87478, by norm_num⟩, p := 1125569, hp := Block87296.hp1125569, r := 408061, t := 11734, hrt := by decide, hc1 := Block87296.hc11125569, hpExp := Block87296.hpExp1125569, ht := by decide },
  { original := ⟨87479, by norm_num⟩, p := 1125569, hp := Block87296.hp1125569, r := 691516, t := 1079899, hrt := by decide, hc1 := Block87296.hc11125569, hpExp := Block87296.hpExp1125569, ht := by decide },
  { original := ⟨87480, by norm_num⟩, p := 1125569, hp := Block87296.hp1125569, r := 705528, t := 33936, hrt := by decide, hc1 := Block87296.hc11125569, hpExp := Block87296.hpExp1125569, ht := by decide },
  { original := ⟨87481, by norm_num⟩, p := 1125571, hp := Block87296.hp1125571, r := 172357, t := 599857, hrt := by decide, hc1 := Block87296.hc11125571, hpExp := Block87296.hpExp1125571, ht := by decide },
  { original := ⟨87482, by norm_num⟩, p := 1125571, hp := Block87296.hp1125571, r := 296582, t := 660900, hrt := by decide, hc1 := Block87296.hc11125571, hpExp := Block87296.hpExp1125571, ht := by decide },
  { original := ⟨87483, by norm_num⟩, p := 1125571, hp := Block87296.hp1125571, r := 655202, t := 990385, hrt := by decide, hc1 := Block87296.hc11125571, hpExp := Block87296.hpExp1125571, ht := by decide },
  { original := ⟨87484, by norm_num⟩, p := 1125581, hp := Block87296.hp1125581, r := 477996, t := 309199, hrt := by decide, hc1 := Block87296.hc11125581, hpExp := Block87296.hpExp1125581, ht := by decide },
  { original := ⟨87485, by norm_num⟩, p := 1125629, hp := Block87296.hp1125629, r := 275455, t := 945851, hrt := by decide, hc1 := Block87296.hc11125629, hpExp := Block87296.hpExp1125629, ht := by decide },
  { original := ⟨87486, by norm_num⟩, p := 1125629, hp := Block87296.hp1125629, r := 555575, t := 893064, hrt := by decide, hc1 := Block87296.hc11125629, hpExp := Block87296.hpExp1125629, ht := by decide },
  { original := ⟨87487, by norm_num⟩, p := 1125629, hp := Block87296.hp1125629, r := 1125128, t := 412343, hrt := by decide, hc1 := Block87296.hc11125629, hpExp := Block87296.hpExp1125629, ht := by decide },
  { original := ⟨87488, by norm_num⟩, p := 1125647, hp := Block87296.hp1125647, r := 59690, t := 493061, hrt := by decide, hc1 := Block87296.hc11125647, hpExp := Block87296.hpExp1125647, ht := by decide },
  { original := ⟨87489, by norm_num⟩, p := 1125653, hp := Block87296.hp1125653, r := 160570, t := 258948, hrt := by decide, hc1 := Block87296.hc11125653, hpExp := Block87296.hpExp1125653, ht := by decide },
  { original := ⟨87490, by norm_num⟩, p := 1125653, hp := Block87296.hp1125653, r := 373807, t := 6648, hrt := by decide, hc1 := Block87296.hc11125653, hpExp := Block87296.hpExp1125653, ht := by decide },
  { original := ⟨87491, by norm_num⟩, p := 1125653, hp := Block87296.hp1125653, r := 546453, t := 860057, hrt := by decide, hc1 := Block87296.hc11125653, hpExp := Block87296.hpExp1125653, ht := by decide },
  { original := ⟨87492, by norm_num⟩, p := 1125679, hp := Block87296.hp1125679, r := 514130, t := 610473, hrt := by decide, hc1 := Block87296.hc11125679, hpExp := Block87296.hpExp1125679, ht := by decide },
  { original := ⟨87493, by norm_num⟩, p := 1125713, hp := Block87296.hp1125713, r := 97157, t := 695129, hrt := by decide, hc1 := Block87296.hc11125713, hpExp := Block87296.hpExp1125713, ht := by decide },
  { original := ⟨87494, by norm_num⟩, p := 1125763, hp := Block87296.hp1125763, r := 217591, t := 558811, hrt := by decide, hc1 := Block87296.hc11125763, hpExp := Block87296.hpExp1125763, ht := by decide },
  { original := ⟨87495, by norm_num⟩, p := 1125767, hp := Block87296.hp1125767, r := 867055, t := 506961, hrt := by decide, hc1 := Block87296.hc11125767, hpExp := Block87296.hpExp1125767, ht := by decide },
  { original := ⟨87496, by norm_num⟩, p := 1125793, hp := Block87296.hp1125793, r := 526834, t := 858148, hrt := by decide, hc1 := Block87296.hc11125793, hpExp := Block87296.hpExp1125793, ht := by decide },
  { original := ⟨87497, by norm_num⟩, p := 1125797, hp := Block87296.hp1125797, r := 769544, t := 436571, hrt := by decide, hc1 := Block87296.hc11125797, hpExp := Block87296.hpExp1125797, ht := by decide },
  { original := ⟨87498, by norm_num⟩, p := 1125811, hp := Block87296.hp1125811, r := 686442, t := 1001891, hrt := by decide, hc1 := Block87296.hc11125811, hpExp := Block87296.hpExp1125811, ht := by decide },
  { original := ⟨87499, by norm_num⟩, p := 1125823, hp := Block87296.hp1125823, r := 49810, t := 163316, hrt := by decide, hc1 := Block87296.hc11125823, hpExp := Block87296.hpExp1125823, ht := by decide },
  { original := ⟨87500, by norm_num⟩, p := 1125833, hp := Block87296.hp1125833, r := 674343, t := 597765, hrt := by decide, hc1 := Block87296.hc11125833, hpExp := Block87296.hpExp1125833, ht := by decide },
  { original := ⟨87501, by norm_num⟩, p := 1125857, hp := Block87296.hp1125857, r := 87335, t := 206607, hrt := by decide, hc1 := Block87296.hc11125857, hpExp := Block87296.hpExp1125857, ht := by decide },
  { original := ⟨87502, by norm_num⟩, p := 1125857, hp := Block87296.hp1125857, r := 110435, t := 552442, hrt := by decide, hc1 := Block87296.hc11125857, hpExp := Block87296.hpExp1125857, ht := by decide },
  { original := ⟨87503, by norm_num⟩, p := 1125857, hp := Block87296.hp1125857, r := 813361, t := 366808, hrt := by decide, hc1 := Block87296.hc11125857, hpExp := Block87296.hpExp1125857, ht := by decide },
  { original := ⟨87504, by norm_num⟩, p := 1125899, hp := Block87296.hp1125899, r := 263284, t := 712294, hrt := by decide, hc1 := Block87296.hc11125899, hpExp := Block87296.hpExp1125899, ht := by decide },
  { original := ⟨87505, by norm_num⟩, p := 1125899, hp := Block87296.hp1125899, r := 458856, t := 147337, hrt := by decide, hc1 := Block87296.hc11125899, hpExp := Block87296.hpExp1125899, ht := by decide },
  { original := ⟨87506, by norm_num⟩, p := 1125899, hp := Block87296.hp1125899, r := 501947, t := 266268, hrt := by decide, hc1 := Block87296.hc11125899, hpExp := Block87296.hpExp1125899, ht := by decide },
  { original := ⟨87507, by norm_num⟩, p := 1125923, hp := Block87296.hp1125923, r := 828856, t := 415145, hrt := by decide, hc1 := Block87296.hc11125923, hpExp := Block87296.hpExp1125923, ht := by decide },
  { original := ⟨87508, by norm_num⟩, p := 1125953, hp := Block87296.hp1125953, r := 230249, t := 841596, hrt := by decide, hc1 := Block87296.hc11125953, hpExp := Block87296.hpExp1125953, ht := by decide },
  { original := ⟨87509, by norm_num⟩, p := 1126033, hp := Block87296.hp1126033, r := 597443, t := 18124, hrt := by decide, hc1 := Block87296.hc11126033, hpExp := Block87296.hpExp1126033, ht := by decide },
  { original := ⟨87510, by norm_num⟩, p := 1126043, hp := Block87296.hp1126043, r := 645355, t := 748773, hrt := by decide, hc1 := Block87296.hc11126043, hpExp := Block87296.hpExp1126043, ht := by decide },
  { original := ⟨87511, by norm_num⟩, p := 1126093, hp := Block87296.hp1126093, r := 457448, t := 912318, hrt := by decide, hc1 := Block87296.hc11126093, hpExp := Block87296.hpExp1126093, ht := by decide },
  { original := ⟨87512, by norm_num⟩, p := 1126189, hp := Block87296.hp1126189, r := 565932, t := 1101823, hrt := by decide, hc1 := Block87296.hc11126189, hpExp := Block87296.hpExp1126189, ht := by decide },
  { original := ⟨87513, by norm_num⟩, p := 1126201, hp := Block87296.hp1126201, r := 660117, t := 1017164, hrt := by decide, hc1 := Block87296.hc11126201, hpExp := Block87296.hpExp1126201, ht := by decide },
  { original := ⟨87514, by norm_num⟩, p := 1126211, hp := Block87296.hp1126211, r := 538037, t := 722251, hrt := by decide, hc1 := Block87296.hc11126211, hpExp := Block87296.hpExp1126211, ht := by decide },
  { original := ⟨87515, by norm_num⟩, p := 1126211, hp := Block87296.hp1126211, r := 740122, t := 1119146, hrt := by decide, hc1 := Block87296.hc11126211, hpExp := Block87296.hpExp1126211, ht := by decide },
  { original := ⟨87516, by norm_num⟩, p := 1126211, hp := Block87296.hp1126211, r := 903753, t := 411025, hrt := by decide, hc1 := Block87296.hc11126211, hpExp := Block87296.hpExp1126211, ht := by decide },
  { original := ⟨87517, by norm_num⟩, p := 1126219, hp := Block87296.hp1126219, r := 877414, t := 597588, hrt := by decide, hc1 := Block87296.hc11126219, hpExp := Block87296.hpExp1126219, ht := by decide },
  { original := ⟨87518, by norm_num⟩, p := 1126247, hp := Block87296.hp1126247, r := 499960, t := 772061, hrt := by decide, hc1 := Block87296.hc11126247, hpExp := Block87296.hpExp1126247, ht := by decide },
  { original := ⟨87519, by norm_num⟩, p := 1126259, hp := Block87296.hp1126259, r := 489681, t := 239478, hrt := by decide, hc1 := Block87296.hc11126259, hpExp := Block87296.hpExp1126259, ht := by decide },
  { original := ⟨87520, by norm_num⟩, p := 1126283, hp := Block87296.hp1126283, r := 370050, t := 378349, hrt := by decide, hc1 := Block87296.hc11126283, hpExp := Block87296.hpExp1126283, ht := by decide },
  { original := ⟨87521, by norm_num⟩, p := 1126319, hp := Block87296.hp1126319, r := 713063, t := 602412, hrt := by decide, hc1 := Block87296.hc11126319, hpExp := Block87296.hpExp1126319, ht := by decide },
  { original := ⟨87522, by norm_num⟩, p := 1126343, hp := Block87296.hp1126343, r := 1116621, t := 756020, hrt := by decide, hc1 := Block87296.hc11126343, hpExp := Block87296.hpExp1126343, ht := by decide },
  { original := ⟨87523, by norm_num⟩, p := 1126351, hp := Block87296.hp1126351, r := 826466, t := 815162, hrt := by decide, hc1 := Block87296.hc11126351, hpExp := Block87296.hpExp1126351, ht := by decide },
  { original := ⟨87524, by norm_num⟩, p := 1126357, hp := Block87296.hp1126357, r := 671423, t := 686809, hrt := by decide, hc1 := Block87296.hc11126357, hpExp := Block87296.hpExp1126357, ht := by decide },
  { original := ⟨87525, by norm_num⟩, p := 1126357, hp := Block87296.hp1126357, r := 1047155, t := 905839, hrt := by decide, hc1 := Block87296.hc11126357, hpExp := Block87296.hpExp1126357, ht := by decide },
  { original := ⟨87526, by norm_num⟩, p := 1126357, hp := Block87296.hp1126357, r := 1074578, t := 660066, hrt := by decide, hc1 := Block87296.hc11126357, hpExp := Block87296.hpExp1126357, ht := by decide },
  { original := ⟨87527, by norm_num⟩, p := 1126387, hp := Block87296.hp1126387, r := 1089665, t := 665079, hrt := by decide, hc1 := Block87296.hc11126387, hpExp := Block87296.hpExp1126387, ht := by decide },
  { original := ⟨87528, by norm_num⟩, p := 1126397, hp := Block87296.hp1126397, r := 172420, t := 653040, hrt := by decide, hc1 := Block87296.hc11126397, hpExp := Block87296.hpExp1126397, ht := by decide },
  { original := ⟨87529, by norm_num⟩, p := 1126399, hp := Block87296.hp1126399, r := 176865, t := 915955, hrt := by decide, hc1 := Block87296.hc11126399, hpExp := Block87296.hpExp1126399, ht := by decide },
  { original := ⟨87530, by norm_num⟩, p := 1126399, hp := Block87296.hp1126399, r := 643348, t := 598725, hrt := by decide, hc1 := Block87296.hc11126399, hpExp := Block87296.hpExp1126399, ht := by decide },
  { original := ⟨87531, by norm_num⟩, p := 1126399, hp := Block87296.hp1126399, r := 926353, t := 738118, hrt := by decide, hc1 := Block87296.hc11126399, hpExp := Block87296.hpExp1126399, ht := by decide },
  { original := ⟨87532, by norm_num⟩, p := 1126421, hp := Block87296.hp1126421, r := 333785, t := 884371, hrt := by decide, hc1 := Block87296.hc11126421, hpExp := Block87296.hpExp1126421, ht := by decide },
  { original := ⟨87533, by norm_num⟩, p := 1126421, hp := Block87296.hp1126421, r := 435178, t := 391104, hrt := by decide, hc1 := Block87296.hc11126421, hpExp := Block87296.hpExp1126421, ht := by decide },
  { original := ⟨87534, by norm_num⟩, p := 1126421, hp := Block87296.hp1126421, r := 845680, t := 977367, hrt := by decide, hc1 := Block87296.hc11126421, hpExp := Block87296.hpExp1126421, ht := by decide },
  { original := ⟨87535, by norm_num⟩, p := 1126441, hp := Block87296.hp1126441, r := 35738, t := 379742, hrt := by decide, hc1 := Block87296.hc11126441, hpExp := Block87296.hpExp1126441, ht := by decide },
  { original := ⟨87536, by norm_num⟩, p := 1126483, hp := Block87296.hp1126483, r := 436283, t := 1095138, hrt := by decide, hc1 := Block87296.hc11126483, hpExp := Block87296.hpExp1126483, ht := by decide },
  { original := ⟨87537, by norm_num⟩, p := 1126483, hp := Block87296.hp1126483, r := 824164, t := 583145, hrt := by decide, hc1 := Block87296.hc11126483, hpExp := Block87296.hpExp1126483, ht := by decide },
  { original := ⟨87538, by norm_num⟩, p := 1126483, hp := Block87296.hp1126483, r := 968749, t := 574683, hrt := by decide, hc1 := Block87296.hc11126483, hpExp := Block87296.hpExp1126483, ht := by decide },
  { original := ⟨87539, by norm_num⟩, p := 1126501, hp := Block87296.hp1126501, r := 285055, t := 1026850, hrt := by decide, hc1 := Block87296.hc11126501, hpExp := Block87296.hpExp1126501, ht := by decide },
  { original := ⟨87540, by norm_num⟩, p := 1126513, hp := Block87296.hp1126513, r := 130366, t := 485474, hrt := by decide, hc1 := Block87296.hc11126513, hpExp := Block87296.hpExp1126513, ht := by decide },
  { original := ⟨87541, by norm_num⟩, p := 1126519, hp := Block87296.hp1126519, r := 670657, t := 498207, hrt := by decide, hc1 := Block87296.hc11126519, hpExp := Block87296.hpExp1126519, ht := by decide },
  { original := ⟨87542, by norm_num⟩, p := 1126537, hp := Block87296.hp1126537, r := 705077, t := 637776, hrt := by decide, hc1 := Block87296.hc11126537, hpExp := Block87296.hpExp1126537, ht := by decide },
  { original := ⟨87543, by norm_num⟩, p := 1126553, hp := Block87296.hp1126553, r := 963685, t := 905053, hrt := by decide, hc1 := Block87296.hc11126553, hpExp := Block87296.hpExp1126553, ht := by decide },
  { original := ⟨87544, by norm_num⟩, p := 1126561, hp := Block87296.hp1126561, r := 210037, t := 1061569, hrt := by decide, hc1 := Block87296.hc11126561, hpExp := Block87296.hpExp1126561, ht := by decide },
  { original := ⟨87545, by norm_num⟩, p := 1126579, hp := Block87296.hp1126579, r := 998025, t := 189566, hrt := by decide, hc1 := Block87296.hc11126579, hpExp := Block87296.hpExp1126579, ht := by decide },
  { original := ⟨87546, by norm_num⟩, p := 1126627, hp := Block87296.hp1126627, r := 300699, t := 685337, hrt := by decide, hc1 := Block87296.hc11126627, hpExp := Block87296.hpExp1126627, ht := by decide },
  { original := ⟨87547, by norm_num⟩, p := 1126649, hp := Block87296.hp1126649, r := 989741, t := 225298, hrt := by decide, hc1 := Block87296.hc11126649, hpExp := Block87296.hpExp1126649, ht := by decide },
  { original := ⟨87548, by norm_num⟩, p := 1126661, hp := Block87296.hp1126661, r := 1070711, t := 892484, hrt := by decide, hc1 := Block87296.hc11126661, hpExp := Block87296.hpExp1126661, ht := by decide },
  { original := ⟨87549, by norm_num⟩, p := 1126667, hp := Block87296.hp1126667, r := 345778, t := 241184, hrt := by decide, hc1 := Block87296.hc11126667, hpExp := Block87296.hpExp1126667, ht := by decide },
  { original := ⟨87550, by norm_num⟩, p := 1126693, hp := Block87296.hp1126693, r := 1125480, t := 528499, hrt := by decide, hc1 := Block87296.hc11126693, hpExp := Block87296.hpExp1126693, ht := by decide },
  { original := ⟨87551, by norm_num⟩, p := 1126703, hp := Block87296.hp1126703, r := 84627, t := 545107, hrt := by decide, hc1 := Block87296.hc11126703, hpExp := Block87296.hpExp1126703, ht := by decide },
  { original := ⟨87552, by norm_num⟩, p := 1126711, hp := Block87296.hp1126711, r := 505587, t := 556511, hrt := by decide, hc1 := Block87296.hc11126711, hpExp := Block87296.hpExp1126711, ht := by decide },
  { original := ⟨87553, by norm_num⟩, p := 1126751, hp := Block87296.hp1126751, r := 998986, t := 931029, hrt := by decide, hc1 := Block87296.hc11126751, hpExp := Block87296.hpExp1126751, ht := by decide },
  { original := ⟨87554, by norm_num⟩, p := 1126759, hp := Block87296.hp1126759, r := 912766, t := 132716, hrt := by decide, hc1 := Block87296.hc11126759, hpExp := Block87296.hpExp1126759, ht := by decide },
  { original := ⟨87555, by norm_num⟩, p := 1126823, hp := Block87296.hp1126823, r := 785785, t := 1095655, hrt := by decide, hc1 := Block87296.hc11126823, hpExp := Block87296.hpExp1126823, ht := by decide },
  { original := ⟨87556, by norm_num⟩, p := 1126831, hp := Block87296.hp1126831, r := 259882, t := 447572, hrt := by decide, hc1 := Block87296.hc11126831, hpExp := Block87296.hpExp1126831, ht := by decide },
  { original := ⟨87557, by norm_num⟩, p := 1126847, hp := Block87296.hp1126847, r := 1067767, t := 179846, hrt := by decide, hc1 := Block87296.hc11126847, hpExp := Block87296.hpExp1126847, ht := by decide },
  { original := ⟨87558, by norm_num⟩, p := 1126889, hp := Block87296.hp1126889, r := 953959, t := 292021, hrt := by decide, hc1 := Block87296.hc11126889, hpExp := Block87296.hpExp1126889, ht := by decide },
  { original := ⟨87559, by norm_num⟩, p := 1126897, hp := Block87296.hp1126897, r := 940482, t := 693626, hrt := by decide, hc1 := Block87296.hc11126897, hpExp := Block87296.hpExp1126897, ht := by decide },
  { original := ⟨87560, by norm_num⟩, p := 1126963, hp := Block87296.hp1126963, r := 563029, t := 773195, hrt := by decide, hc1 := Block87296.hc11126963, hpExp := Block87296.hpExp1126963, ht := by decide },
  { original := ⟨87561, by norm_num⟩, p := 1126999, hp := Block87296.hp1126999, r := 756539, t := 813925, hrt := by decide, hc1 := Block87296.hc11126999, hpExp := Block87296.hpExp1126999, ht := by decide },
  { original := ⟨87562, by norm_num⟩, p := 1127033, hp := Block87296.hp1127033, r := 62306, t := 52128, hrt := by decide, hc1 := Block87296.hc11127033, hpExp := Block87296.hpExp1127033, ht := by decide },
  { original := ⟨87563, by norm_num⟩, p := 1127033, hp := Block87296.hp1127033, r := 699316, t := 825056, hrt := by decide, hc1 := Block87296.hc11127033, hpExp := Block87296.hpExp1127033, ht := by decide },
  { original := ⟨87564, by norm_num⟩, p := 1127033, hp := Block87296.hp1127033, r := 845254, t := 249849, hrt := by decide, hc1 := Block87296.hc11127033, hpExp := Block87296.hpExp1127033, ht := by decide },
  { original := ⟨87565, by norm_num⟩, p := 1127051, hp := Block87296.hp1127051, r := 116487, t := 64720, hrt := by decide, hc1 := Block87296.hc11127051, hpExp := Block87296.hpExp1127051, ht := by decide },
  { original := ⟨87566, by norm_num⟩, p := 1127051, hp := Block87296.hp1127051, r := 567652, t := 662180, hrt := by decide, hc1 := Block87296.hc11127051, hpExp := Block87296.hpExp1127051, ht := by decide },
  { original := ⟨87567, by norm_num⟩, p := 1127051, hp := Block87296.hp1127051, r := 893327, t := 400151, hrt := by decide, hc1 := Block87296.hc11127051, hpExp := Block87296.hpExp1127051, ht := by decide },
  { original := ⟨87568, by norm_num⟩, p := 1127101, hp := Block87296.hp1127101, r := 1043572, t := 405932, hrt := by decide, hc1 := Block87296.hc11127101, hpExp := Block87296.hpExp1127101, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime87296 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert87296 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert87296_original : CertSeq 87296 cert87296 := by intro i; fin_cases i <;> rfl

theorem cert87296_rawRoot (i : Fin 256) : rawEval (cert87296 i).p (cert87296 i).r = 0 := by
  exact cert_rawRoot (cert87296 i)

@[simp] theorem prime87296_absNorm (i : Fin 256) :
    (prime87296 i).asIdeal.absNorm = (cert87296 i).p := by
  simp [prime87296]

@[simp] theorem prime87296_inertiaDeg (i : Fin 256) :
    (prime87296 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime87296]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert87296_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert87296_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime87296_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime87296_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
