import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block81920
theorem hp1048391 : Nat.Prime 1048391 := by norm_num
theorem hc11048391 : (K28Cubic.c1 : ZMod 1048391) ≠ 0 := by decide
theorem hpExp1048391 : ¬ 1048391 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1048391 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1048559 : Nat.Prime 1048559 := by norm_num
theorem hc11048559 : (K28Cubic.c1 : ZMod 1048559) ≠ 0 := by decide
theorem hpExp1048559 : ¬ 1048559 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1048559 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1048571 : Nat.Prime 1048571 := by norm_num
theorem hc11048571 : (K28Cubic.c1 : ZMod 1048571) ≠ 0 := by decide
theorem hpExp1048571 : ¬ 1048571 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1048571 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1048583 : Nat.Prime 1048583 := by norm_num
theorem hc11048583 : (K28Cubic.c1 : ZMod 1048583) ≠ 0 := by decide
theorem hpExp1048583 : ¬ 1048583 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1048583 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1048589 : Nat.Prime 1048589 := by norm_num
theorem hc11048589 : (K28Cubic.c1 : ZMod 1048589) ≠ 0 := by decide
theorem hpExp1048589 : ¬ 1048589 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1048589 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1048601 : Nat.Prime 1048601 := by norm_num
theorem hc11048601 : (K28Cubic.c1 : ZMod 1048601) ≠ 0 := by decide
theorem hpExp1048601 : ¬ 1048601 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1048601 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1048613 : Nat.Prime 1048613 := by norm_num
theorem hc11048613 : (K28Cubic.c1 : ZMod 1048613) ≠ 0 := by decide
theorem hpExp1048613 : ¬ 1048613 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1048613 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1048633 : Nat.Prime 1048633 := by norm_num
theorem hc11048633 : (K28Cubic.c1 : ZMod 1048633) ≠ 0 := by decide
theorem hpExp1048633 : ¬ 1048633 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1048633 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1048661 : Nat.Prime 1048661 := by norm_num
theorem hc11048661 : (K28Cubic.c1 : ZMod 1048661) ≠ 0 := by decide
theorem hpExp1048661 : ¬ 1048661 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1048661 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1048681 : Nat.Prime 1048681 := by norm_num
theorem hc11048681 : (K28Cubic.c1 : ZMod 1048681) ≠ 0 := by decide
theorem hpExp1048681 : ¬ 1048681 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1048681 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1048709 : Nat.Prime 1048709 := by norm_num
theorem hc11048709 : (K28Cubic.c1 : ZMod 1048709) ≠ 0 := by decide
theorem hpExp1048709 : ¬ 1048709 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1048709 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1048717 : Nat.Prime 1048717 := by norm_num
theorem hc11048717 : (K28Cubic.c1 : ZMod 1048717) ≠ 0 := by decide
theorem hpExp1048717 : ¬ 1048717 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1048717 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1048759 : Nat.Prime 1048759 := by norm_num
theorem hc11048759 : (K28Cubic.c1 : ZMod 1048759) ≠ 0 := by decide
theorem hpExp1048759 : ¬ 1048759 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1048759 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1048783 : Nat.Prime 1048783 := by norm_num
theorem hc11048783 : (K28Cubic.c1 : ZMod 1048783) ≠ 0 := by decide
theorem hpExp1048783 : ¬ 1048783 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1048783 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1048807 : Nat.Prime 1048807 := by norm_num
theorem hc11048807 : (K28Cubic.c1 : ZMod 1048807) ≠ 0 := by decide
theorem hpExp1048807 : ¬ 1048807 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1048807 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1048829 : Nat.Prime 1048829 := by norm_num
theorem hc11048829 : (K28Cubic.c1 : ZMod 1048829) ≠ 0 := by decide
theorem hpExp1048829 : ¬ 1048829 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1048829 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1048837 : Nat.Prime 1048837 := by norm_num
theorem hc11048837 : (K28Cubic.c1 : ZMod 1048837) ≠ 0 := by decide
theorem hpExp1048837 : ¬ 1048837 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1048837 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1048867 : Nat.Prime 1048867 := by norm_num
theorem hc11048867 : (K28Cubic.c1 : ZMod 1048867) ≠ 0 := by decide
theorem hpExp1048867 : ¬ 1048867 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1048867 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1048889 : Nat.Prime 1048889 := by norm_num
theorem hc11048889 : (K28Cubic.c1 : ZMod 1048889) ≠ 0 := by decide
theorem hpExp1048889 : ¬ 1048889 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1048889 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1048891 : Nat.Prime 1048891 := by norm_num
theorem hc11048891 : (K28Cubic.c1 : ZMod 1048891) ≠ 0 := by decide
theorem hpExp1048891 : ¬ 1048891 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1048891 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1048909 : Nat.Prime 1048909 := by norm_num
theorem hc11048909 : (K28Cubic.c1 : ZMod 1048909) ≠ 0 := by decide
theorem hpExp1048909 : ¬ 1048909 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1048909 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1048919 : Nat.Prime 1048919 := by norm_num
theorem hc11048919 : (K28Cubic.c1 : ZMod 1048919) ≠ 0 := by decide
theorem hpExp1048919 : ¬ 1048919 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1048919 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1048963 : Nat.Prime 1048963 := by norm_num
theorem hc11048963 : (K28Cubic.c1 : ZMod 1048963) ≠ 0 := by decide
theorem hpExp1048963 : ¬ 1048963 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1048963 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1048991 : Nat.Prime 1048991 := by norm_num
theorem hc11048991 : (K28Cubic.c1 : ZMod 1048991) ≠ 0 := by decide
theorem hpExp1048991 : ¬ 1048991 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1048991 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1049039 : Nat.Prime 1049039 := by norm_num
theorem hc11049039 : (K28Cubic.c1 : ZMod 1049039) ≠ 0 := by decide
theorem hpExp1049039 : ¬ 1049039 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1049039 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1049063 : Nat.Prime 1049063 := by norm_num
theorem hc11049063 : (K28Cubic.c1 : ZMod 1049063) ≠ 0 := by decide
theorem hpExp1049063 : ¬ 1049063 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1049063 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1049077 : Nat.Prime 1049077 := by norm_num
theorem hc11049077 : (K28Cubic.c1 : ZMod 1049077) ≠ 0 := by decide
theorem hpExp1049077 : ¬ 1049077 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1049077 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1049089 : Nat.Prime 1049089 := by norm_num
theorem hc11049089 : (K28Cubic.c1 : ZMod 1049089) ≠ 0 := by decide
theorem hpExp1049089 : ¬ 1049089 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1049089 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1049093 : Nat.Prime 1049093 := by norm_num
theorem hc11049093 : (K28Cubic.c1 : ZMod 1049093) ≠ 0 := by decide
theorem hpExp1049093 : ¬ 1049093 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1049093 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1049131 : Nat.Prime 1049131 := by norm_num
theorem hc11049131 : (K28Cubic.c1 : ZMod 1049131) ≠ 0 := by decide
theorem hpExp1049131 : ¬ 1049131 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1049131 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1049141 : Nat.Prime 1049141 := by norm_num
theorem hc11049141 : (K28Cubic.c1 : ZMod 1049141) ≠ 0 := by decide
theorem hpExp1049141 : ¬ 1049141 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1049141 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1049171 : Nat.Prime 1049171 := by norm_num
theorem hc11049171 : (K28Cubic.c1 : ZMod 1049171) ≠ 0 := by decide
theorem hpExp1049171 : ¬ 1049171 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1049171 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1049173 : Nat.Prime 1049173 := by norm_num
theorem hc11049173 : (K28Cubic.c1 : ZMod 1049173) ≠ 0 := by decide
theorem hpExp1049173 : ¬ 1049173 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1049173 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1049177 : Nat.Prime 1049177 := by norm_num
theorem hc11049177 : (K28Cubic.c1 : ZMod 1049177) ≠ 0 := by decide
theorem hpExp1049177 : ¬ 1049177 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1049177 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1049219 : Nat.Prime 1049219 := by norm_num
theorem hc11049219 : (K28Cubic.c1 : ZMod 1049219) ≠ 0 := by decide
theorem hpExp1049219 : ¬ 1049219 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1049219 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1049227 : Nat.Prime 1049227 := by norm_num
theorem hc11049227 : (K28Cubic.c1 : ZMod 1049227) ≠ 0 := by decide
theorem hpExp1049227 : ¬ 1049227 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1049227 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1049281 : Nat.Prime 1049281 := by norm_num
theorem hc11049281 : (K28Cubic.c1 : ZMod 1049281) ≠ 0 := by decide
theorem hpExp1049281 : ¬ 1049281 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1049281 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1049297 : Nat.Prime 1049297 := by norm_num
theorem hc11049297 : (K28Cubic.c1 : ZMod 1049297) ≠ 0 := by decide
theorem hpExp1049297 : ¬ 1049297 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1049297 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1049339 : Nat.Prime 1049339 := by norm_num
theorem hc11049339 : (K28Cubic.c1 : ZMod 1049339) ≠ 0 := by decide
theorem hpExp1049339 : ¬ 1049339 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1049339 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1049387 : Nat.Prime 1049387 := by norm_num
theorem hc11049387 : (K28Cubic.c1 : ZMod 1049387) ≠ 0 := by decide
theorem hpExp1049387 : ¬ 1049387 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1049387 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1049429 : Nat.Prime 1049429 := by norm_num
theorem hc11049429 : (K28Cubic.c1 : ZMod 1049429) ≠ 0 := by decide
theorem hpExp1049429 : ¬ 1049429 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1049429 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1049437 : Nat.Prime 1049437 := by norm_num
theorem hc11049437 : (K28Cubic.c1 : ZMod 1049437) ≠ 0 := by decide
theorem hpExp1049437 : ¬ 1049437 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1049437 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1049471 : Nat.Prime 1049471 := by norm_num
theorem hc11049471 : (K28Cubic.c1 : ZMod 1049471) ≠ 0 := by decide
theorem hpExp1049471 : ¬ 1049471 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1049471 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1049473 : Nat.Prime 1049473 := by norm_num
theorem hc11049473 : (K28Cubic.c1 : ZMod 1049473) ≠ 0 := by decide
theorem hpExp1049473 : ¬ 1049473 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1049473 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1049479 : Nat.Prime 1049479 := by norm_num
theorem hc11049479 : (K28Cubic.c1 : ZMod 1049479) ≠ 0 := by decide
theorem hpExp1049479 : ¬ 1049479 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1049479 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1049483 : Nat.Prime 1049483 := by norm_num
theorem hc11049483 : (K28Cubic.c1 : ZMod 1049483) ≠ 0 := by decide
theorem hpExp1049483 : ¬ 1049483 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1049483 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1049497 : Nat.Prime 1049497 := by norm_num
theorem hc11049497 : (K28Cubic.c1 : ZMod 1049497) ≠ 0 := by decide
theorem hpExp1049497 : ¬ 1049497 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1049497 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1049509 : Nat.Prime 1049509 := by norm_num
theorem hc11049509 : (K28Cubic.c1 : ZMod 1049509) ≠ 0 := by decide
theorem hpExp1049509 : ¬ 1049509 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1049509 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1049519 : Nat.Prime 1049519 := by norm_num
theorem hc11049519 : (K28Cubic.c1 : ZMod 1049519) ≠ 0 := by decide
theorem hpExp1049519 : ¬ 1049519 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1049519 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1049527 : Nat.Prime 1049527 := by norm_num
theorem hc11049527 : (K28Cubic.c1 : ZMod 1049527) ≠ 0 := by decide
theorem hpExp1049527 : ¬ 1049527 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1049527 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1049533 : Nat.Prime 1049533 := by norm_num
theorem hc11049533 : (K28Cubic.c1 : ZMod 1049533) ≠ 0 := by decide
theorem hpExp1049533 : ¬ 1049533 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1049533 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1049549 : Nat.Prime 1049549 := by norm_num
theorem hc11049549 : (K28Cubic.c1 : ZMod 1049549) ≠ 0 := by decide
theorem hpExp1049549 : ¬ 1049549 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1049549 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1049569 : Nat.Prime 1049569 := by norm_num
theorem hc11049569 : (K28Cubic.c1 : ZMod 1049569) ≠ 0 := by decide
theorem hpExp1049569 : ¬ 1049569 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1049569 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1049599 : Nat.Prime 1049599 := by norm_num
theorem hc11049599 : (K28Cubic.c1 : ZMod 1049599) ≠ 0 := by decide
theorem hpExp1049599 : ¬ 1049599 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1049599 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1049603 : Nat.Prime 1049603 := by norm_num
theorem hc11049603 : (K28Cubic.c1 : ZMod 1049603) ≠ 0 := by decide
theorem hpExp1049603 : ¬ 1049603 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1049603 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1049611 : Nat.Prime 1049611 := by norm_num
theorem hc11049611 : (K28Cubic.c1 : ZMod 1049611) ≠ 0 := by decide
theorem hpExp1049611 : ¬ 1049611 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1049611 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1049639 : Nat.Prime 1049639 := by norm_num
theorem hc11049639 : (K28Cubic.c1 : ZMod 1049639) ≠ 0 := by decide
theorem hpExp1049639 : ¬ 1049639 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1049639 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1049663 : Nat.Prime 1049663 := by norm_num
theorem hc11049663 : (K28Cubic.c1 : ZMod 1049663) ≠ 0 := by decide
theorem hpExp1049663 : ¬ 1049663 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1049663 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1049677 : Nat.Prime 1049677 := by norm_num
theorem hc11049677 : (K28Cubic.c1 : ZMod 1049677) ≠ 0 := by decide
theorem hpExp1049677 : ¬ 1049677 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1049677 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1049681 : Nat.Prime 1049681 := by norm_num
theorem hc11049681 : (K28Cubic.c1 : ZMod 1049681) ≠ 0 := by decide
theorem hpExp1049681 : ¬ 1049681 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1049681 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1049683 : Nat.Prime 1049683 := by norm_num
theorem hc11049683 : (K28Cubic.c1 : ZMod 1049683) ≠ 0 := by decide
theorem hpExp1049683 : ¬ 1049683 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1049683 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1049707 : Nat.Prime 1049707 := by norm_num
theorem hc11049707 : (K28Cubic.c1 : ZMod 1049707) ≠ 0 := by decide
theorem hpExp1049707 : ¬ 1049707 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1049707 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1049717 : Nat.Prime 1049717 := by norm_num
theorem hc11049717 : (K28Cubic.c1 : ZMod 1049717) ≠ 0 := by decide
theorem hpExp1049717 : ¬ 1049717 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1049717 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1049747 : Nat.Prime 1049747 := by norm_num
theorem hc11049747 : (K28Cubic.c1 : ZMod 1049747) ≠ 0 := by decide
theorem hpExp1049747 : ¬ 1049747 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1049747 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1049773 : Nat.Prime 1049773 := by norm_num
theorem hc11049773 : (K28Cubic.c1 : ZMod 1049773) ≠ 0 := by decide
theorem hpExp1049773 : ¬ 1049773 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1049773 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1049791 : Nat.Prime 1049791 := by norm_num
theorem hc11049791 : (K28Cubic.c1 : ZMod 1049791) ≠ 0 := by decide
theorem hpExp1049791 : ¬ 1049791 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1049791 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1049809 : Nat.Prime 1049809 := by norm_num
theorem hc11049809 : (K28Cubic.c1 : ZMod 1049809) ≠ 0 := by decide
theorem hpExp1049809 : ¬ 1049809 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1049809 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1049827 : Nat.Prime 1049827 := by norm_num
theorem hc11049827 : (K28Cubic.c1 : ZMod 1049827) ≠ 0 := by decide
theorem hpExp1049827 : ¬ 1049827 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1049827 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1049833 : Nat.Prime 1049833 := by norm_num
theorem hc11049833 : (K28Cubic.c1 : ZMod 1049833) ≠ 0 := by decide
theorem hpExp1049833 : ¬ 1049833 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1049833 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1049837 : Nat.Prime 1049837 := by norm_num
theorem hc11049837 : (K28Cubic.c1 : ZMod 1049837) ≠ 0 := by decide
theorem hpExp1049837 : ¬ 1049837 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1049837 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1049897 : Nat.Prime 1049897 := by norm_num
theorem hc11049897 : (K28Cubic.c1 : ZMod 1049897) ≠ 0 := by decide
theorem hpExp1049897 : ¬ 1049897 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1049897 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1049941 : Nat.Prime 1049941 := by norm_num
theorem hc11049941 : (K28Cubic.c1 : ZMod 1049941) ≠ 0 := by decide
theorem hpExp1049941 : ¬ 1049941 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1049941 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1049953 : Nat.Prime 1049953 := by norm_num
theorem hc11049953 : (K28Cubic.c1 : ZMod 1049953) ≠ 0 := by decide
theorem hpExp1049953 : ¬ 1049953 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1049953 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1049963 : Nat.Prime 1049963 := by norm_num
theorem hc11049963 : (K28Cubic.c1 : ZMod 1049963) ≠ 0 := by decide
theorem hpExp1049963 : ¬ 1049963 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1049963 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1049999 : Nat.Prime 1049999 := by norm_num
theorem hc11049999 : (K28Cubic.c1 : ZMod 1049999) ≠ 0 := by decide
theorem hpExp1049999 : ¬ 1049999 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1049999 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1050031 : Nat.Prime 1050031 := by norm_num
theorem hc11050031 : (K28Cubic.c1 : ZMod 1050031) ≠ 0 := by decide
theorem hpExp1050031 : ¬ 1050031 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1050031 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1050083 : Nat.Prime 1050083 := by norm_num
theorem hc11050083 : (K28Cubic.c1 : ZMod 1050083) ≠ 0 := by decide
theorem hpExp1050083 : ¬ 1050083 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1050083 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1050139 : Nat.Prime 1050139 := by norm_num
theorem hc11050139 : (K28Cubic.c1 : ZMod 1050139) ≠ 0 := by decide
theorem hpExp1050139 : ¬ 1050139 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1050139 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1050167 : Nat.Prime 1050167 := by norm_num
theorem hc11050167 : (K28Cubic.c1 : ZMod 1050167) ≠ 0 := by decide
theorem hpExp1050167 : ¬ 1050167 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1050167 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1050169 : Nat.Prime 1050169 := by norm_num
theorem hc11050169 : (K28Cubic.c1 : ZMod 1050169) ≠ 0 := by decide
theorem hpExp1050169 : ¬ 1050169 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1050169 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1050229 : Nat.Prime 1050229 := by norm_num
theorem hc11050229 : (K28Cubic.c1 : ZMod 1050229) ≠ 0 := by decide
theorem hpExp1050229 : ¬ 1050229 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1050229 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1050239 : Nat.Prime 1050239 := by norm_num
theorem hc11050239 : (K28Cubic.c1 : ZMod 1050239) ≠ 0 := by decide
theorem hpExp1050239 : ¬ 1050239 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1050239 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1050281 : Nat.Prime 1050281 := by norm_num
theorem hc11050281 : (K28Cubic.c1 : ZMod 1050281) ≠ 0 := by decide
theorem hpExp1050281 : ¬ 1050281 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1050281 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1050323 : Nat.Prime 1050323 := by norm_num
theorem hc11050323 : (K28Cubic.c1 : ZMod 1050323) ≠ 0 := by decide
theorem hpExp1050323 : ¬ 1050323 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1050323 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1050331 : Nat.Prime 1050331 := by norm_num
theorem hc11050331 : (K28Cubic.c1 : ZMod 1050331) ≠ 0 := by decide
theorem hpExp1050331 : ¬ 1050331 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1050331 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1050391 : Nat.Prime 1050391 := by norm_num
theorem hc11050391 : (K28Cubic.c1 : ZMod 1050391) ≠ 0 := by decide
theorem hpExp1050391 : ¬ 1050391 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1050391 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1050473 : Nat.Prime 1050473 := by norm_num
theorem hc11050473 : (K28Cubic.c1 : ZMod 1050473) ≠ 0 := by decide
theorem hpExp1050473 : ¬ 1050473 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1050473 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1050509 : Nat.Prime 1050509 := by norm_num
theorem hc11050509 : (K28Cubic.c1 : ZMod 1050509) ≠ 0 := by decide
theorem hpExp1050509 : ¬ 1050509 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1050509 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1050563 : Nat.Prime 1050563 := by norm_num
theorem hc11050563 : (K28Cubic.c1 : ZMod 1050563) ≠ 0 := by decide
theorem hpExp1050563 : ¬ 1050563 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1050563 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1050593 : Nat.Prime 1050593 := by norm_num
theorem hc11050593 : (K28Cubic.c1 : ZMod 1050593) ≠ 0 := by decide
theorem hpExp1050593 : ¬ 1050593 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1050593 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1050611 : Nat.Prime 1050611 := by norm_num
theorem hc11050611 : (K28Cubic.c1 : ZMod 1050611) ≠ 0 := by decide
theorem hpExp1050611 : ¬ 1050611 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1050611 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1050631 : Nat.Prime 1050631 := by norm_num
theorem hc11050631 : (K28Cubic.c1 : ZMod 1050631) ≠ 0 := by decide
theorem hpExp1050631 : ¬ 1050631 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1050631 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1050713 : Nat.Prime 1050713 := by norm_num
theorem hc11050713 : (K28Cubic.c1 : ZMod 1050713) ≠ 0 := by decide
theorem hpExp1050713 : ¬ 1050713 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1050713 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1050727 : Nat.Prime 1050727 := by norm_num
theorem hc11050727 : (K28Cubic.c1 : ZMod 1050727) ≠ 0 := by decide
theorem hpExp1050727 : ¬ 1050727 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1050727 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1050733 : Nat.Prime 1050733 := by norm_num
theorem hc11050733 : (K28Cubic.c1 : ZMod 1050733) ≠ 0 := by decide
theorem hpExp1050733 : ¬ 1050733 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1050733 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1050739 : Nat.Prime 1050739 := by norm_num
theorem hc11050739 : (K28Cubic.c1 : ZMod 1050739) ≠ 0 := by decide
theorem hpExp1050739 : ¬ 1050739 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1050739 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1050769 : Nat.Prime 1050769 := by norm_num
theorem hc11050769 : (K28Cubic.c1 : ZMod 1050769) ≠ 0 := by decide
theorem hpExp1050769 : ¬ 1050769 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1050769 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1050773 : Nat.Prime 1050773 := by norm_num
theorem hc11050773 : (K28Cubic.c1 : ZMod 1050773) ≠ 0 := by decide
theorem hpExp1050773 : ¬ 1050773 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1050773 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1050781 : Nat.Prime 1050781 := by norm_num
theorem hc11050781 : (K28Cubic.c1 : ZMod 1050781) ≠ 0 := by decide
theorem hpExp1050781 : ¬ 1050781 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1050781 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1050811 : Nat.Prime 1050811 := by norm_num
theorem hc11050811 : (K28Cubic.c1 : ZMod 1050811) ≠ 0 := by decide
theorem hpExp1050811 : ¬ 1050811 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1050811 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1050817 : Nat.Prime 1050817 := by norm_num
theorem hc11050817 : (K28Cubic.c1 : ZMod 1050817) ≠ 0 := by decide
theorem hpExp1050817 : ¬ 1050817 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1050817 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1050851 : Nat.Prime 1050851 := by norm_num
theorem hc11050851 : (K28Cubic.c1 : ZMod 1050851) ≠ 0 := by decide
theorem hpExp1050851 : ¬ 1050851 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1050851 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1050887 : Nat.Prime 1050887 := by norm_num
theorem hc11050887 : (K28Cubic.c1 : ZMod 1050887) ≠ 0 := by decide
theorem hpExp1050887 : ¬ 1050887 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1050887 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1050899 : Nat.Prime 1050899 := by norm_num
theorem hc11050899 : (K28Cubic.c1 : ZMod 1050899) ≠ 0 := by decide
theorem hpExp1050899 : ¬ 1050899 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1050899 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1050901 : Nat.Prime 1050901 := by norm_num
theorem hc11050901 : (K28Cubic.c1 : ZMod 1050901) ≠ 0 := by decide
theorem hpExp1050901 : ¬ 1050901 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1050901 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1050913 : Nat.Prime 1050913 := by norm_num
theorem hc11050913 : (K28Cubic.c1 : ZMod 1050913) ≠ 0 := by decide
theorem hpExp1050913 : ¬ 1050913 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1050913 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1050949 : Nat.Prime 1050949 := by norm_num
theorem hc11050949 : (K28Cubic.c1 : ZMod 1050949) ≠ 0 := by decide
theorem hpExp1050949 : ¬ 1050949 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1050949 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1050961 : Nat.Prime 1050961 := by norm_num
theorem hc11050961 : (K28Cubic.c1 : ZMod 1050961) ≠ 0 := by decide
theorem hpExp1050961 : ¬ 1050961 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1050961 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1050977 : Nat.Prime 1050977 := by norm_num
theorem hc11050977 : (K28Cubic.c1 : ZMod 1050977) ≠ 0 := by decide
theorem hpExp1050977 : ¬ 1050977 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1050977 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1051003 : Nat.Prime 1051003 := by norm_num
theorem hc11051003 : (K28Cubic.c1 : ZMod 1051003) ≠ 0 := by decide
theorem hpExp1051003 : ¬ 1051003 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1051003 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1051007 : Nat.Prime 1051007 := by norm_num
theorem hc11051007 : (K28Cubic.c1 : ZMod 1051007) ≠ 0 := by decide
theorem hpExp1051007 : ¬ 1051007 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1051007 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1051009 : Nat.Prime 1051009 := by norm_num
theorem hc11051009 : (K28Cubic.c1 : ZMod 1051009) ≠ 0 := by decide
theorem hpExp1051009 : ¬ 1051009 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1051009 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1051019 : Nat.Prime 1051019 := by norm_num
theorem hc11051019 : (K28Cubic.c1 : ZMod 1051019) ≠ 0 := by decide
theorem hpExp1051019 : ¬ 1051019 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1051019 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1051051 : Nat.Prime 1051051 := by norm_num
theorem hc11051051 : (K28Cubic.c1 : ZMod 1051051) ≠ 0 := by decide
theorem hpExp1051051 : ¬ 1051051 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1051051 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1051069 : Nat.Prime 1051069 := by norm_num
theorem hc11051069 : (K28Cubic.c1 : ZMod 1051069) ≠ 0 := by decide
theorem hpExp1051069 : ¬ 1051069 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1051069 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1051079 : Nat.Prime 1051079 := by norm_num
theorem hc11051079 : (K28Cubic.c1 : ZMod 1051079) ≠ 0 := by decide
theorem hpExp1051079 : ¬ 1051079 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1051079 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1051151 : Nat.Prime 1051151 := by norm_num
theorem hc11051151 : (K28Cubic.c1 : ZMod 1051151) ≠ 0 := by decide
theorem hpExp1051151 : ¬ 1051151 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1051151 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1051157 : Nat.Prime 1051157 := by norm_num
theorem hc11051157 : (K28Cubic.c1 : ZMod 1051157) ≠ 0 := by decide
theorem hpExp1051157 : ¬ 1051157 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1051157 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1051177 : Nat.Prime 1051177 := by norm_num
theorem hc11051177 : (K28Cubic.c1 : ZMod 1051177) ≠ 0 := by decide
theorem hpExp1051177 : ¬ 1051177 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1051177 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1051181 : Nat.Prime 1051181 := by norm_num
theorem hc11051181 : (K28Cubic.c1 : ZMod 1051181) ≠ 0 := by decide
theorem hpExp1051181 : ¬ 1051181 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1051181 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1051247 : Nat.Prime 1051247 := by norm_num
theorem hc11051247 : (K28Cubic.c1 : ZMod 1051247) ≠ 0 := by decide
theorem hpExp1051247 : ¬ 1051247 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1051247 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1051277 : Nat.Prime 1051277 := by norm_num
theorem hc11051277 : (K28Cubic.c1 : ZMod 1051277) ≠ 0 := by decide
theorem hpExp1051277 : ¬ 1051277 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1051277 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1051283 : Nat.Prime 1051283 := by norm_num
theorem hc11051283 : (K28Cubic.c1 : ZMod 1051283) ≠ 0 := by decide
theorem hpExp1051283 : ¬ 1051283 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1051283 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1051291 : Nat.Prime 1051291 := by norm_num
theorem hc11051291 : (K28Cubic.c1 : ZMod 1051291) ≠ 0 := by decide
theorem hpExp1051291 : ¬ 1051291 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1051291 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1051301 : Nat.Prime 1051301 := by norm_num
theorem hc11051301 : (K28Cubic.c1 : ZMod 1051301) ≠ 0 := by decide
theorem hpExp1051301 : ¬ 1051301 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1051301 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1051313 : Nat.Prime 1051313 := by norm_num
theorem hc11051313 : (K28Cubic.c1 : ZMod 1051313) ≠ 0 := by decide
theorem hpExp1051313 : ¬ 1051313 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1051313 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1051319 : Nat.Prime 1051319 := by norm_num
theorem hc11051319 : (K28Cubic.c1 : ZMod 1051319) ≠ 0 := by decide
theorem hpExp1051319 : ¬ 1051319 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1051319 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1051333 : Nat.Prime 1051333 := by norm_num
theorem hc11051333 : (K28Cubic.c1 : ZMod 1051333) ≠ 0 := by decide
theorem hpExp1051333 : ¬ 1051333 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1051333 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1051373 : Nat.Prime 1051373 := by norm_num
theorem hc11051373 : (K28Cubic.c1 : ZMod 1051373) ≠ 0 := by decide
theorem hpExp1051373 : ¬ 1051373 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1051373 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1051397 : Nat.Prime 1051397 := by norm_num
theorem hc11051397 : (K28Cubic.c1 : ZMod 1051397) ≠ 0 := by decide
theorem hpExp1051397 : ¬ 1051397 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1051397 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1051409 : Nat.Prime 1051409 := by norm_num
theorem hc11051409 : (K28Cubic.c1 : ZMod 1051409) ≠ 0 := by decide
theorem hpExp1051409 : ¬ 1051409 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1051409 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1051423 : Nat.Prime 1051423 := by norm_num
theorem hc11051423 : (K28Cubic.c1 : ZMod 1051423) ≠ 0 := by decide
theorem hpExp1051423 : ¬ 1051423 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1051423 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1051459 : Nat.Prime 1051459 := by norm_num
theorem hc11051459 : (K28Cubic.c1 : ZMod 1051459) ≠ 0 := by decide
theorem hpExp1051459 : ¬ 1051459 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1051459 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1051469 : Nat.Prime 1051469 := by norm_num
theorem hc11051469 : (K28Cubic.c1 : ZMod 1051469) ≠ 0 := by decide
theorem hpExp1051469 : ¬ 1051469 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1051469 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1051471 : Nat.Prime 1051471 := by norm_num
theorem hc11051471 : (K28Cubic.c1 : ZMod 1051471) ≠ 0 := by decide
theorem hpExp1051471 : ¬ 1051471 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1051471 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1051543 : Nat.Prime 1051543 := by norm_num
theorem hc11051543 : (K28Cubic.c1 : ZMod 1051543) ≠ 0 := by decide
theorem hpExp1051543 : ¬ 1051543 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1051543 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1051553 : Nat.Prime 1051553 := by norm_num
theorem hc11051553 : (K28Cubic.c1 : ZMod 1051553) ≠ 0 := by decide
theorem hpExp1051553 : ¬ 1051553 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1051553 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1051559 : Nat.Prime 1051559 := by norm_num
theorem hc11051559 : (K28Cubic.c1 : ZMod 1051559) ≠ 0 := by decide
theorem hpExp1051559 : ¬ 1051559 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1051559 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1051571 : Nat.Prime 1051571 := by norm_num
theorem hc11051571 : (K28Cubic.c1 : ZMod 1051571) ≠ 0 := by decide
theorem hpExp1051571 : ¬ 1051571 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1051571 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1051591 : Nat.Prime 1051591 := by norm_num
theorem hc11051591 : (K28Cubic.c1 : ZMod 1051591) ≠ 0 := by decide
theorem hpExp1051591 : ¬ 1051591 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1051591 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1051607 : Nat.Prime 1051607 := by norm_num
theorem hc11051607 : (K28Cubic.c1 : ZMod 1051607) ≠ 0 := by decide
theorem hpExp1051607 : ¬ 1051607 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1051607 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1051619 : Nat.Prime 1051619 := by norm_num
theorem hc11051619 : (K28Cubic.c1 : ZMod 1051619) ≠ 0 := by decide
theorem hpExp1051619 : ¬ 1051619 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1051619 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1051621 : Nat.Prime 1051621 := by norm_num
theorem hc11051621 : (K28Cubic.c1 : ZMod 1051621) ≠ 0 := by decide
theorem hpExp1051621 : ¬ 1051621 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1051621 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1051639 : Nat.Prime 1051639 := by norm_num
theorem hc11051639 : (K28Cubic.c1 : ZMod 1051639) ≠ 0 := by decide
theorem hpExp1051639 : ¬ 1051639 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1051639 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1051643 : Nat.Prime 1051643 := by norm_num
theorem hc11051643 : (K28Cubic.c1 : ZMod 1051643) ≠ 0 := by decide
theorem hpExp1051643 : ¬ 1051643 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1051643 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1051697 : Nat.Prime 1051697 := by norm_num
theorem hc11051697 : (K28Cubic.c1 : ZMod 1051697) ≠ 0 := by decide
theorem hpExp1051697 : ¬ 1051697 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1051697 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1051709 : Nat.Prime 1051709 := by norm_num
theorem hc11051709 : (K28Cubic.c1 : ZMod 1051709) ≠ 0 := by decide
theorem hpExp1051709 : ¬ 1051709 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1051709 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1051717 : Nat.Prime 1051717 := by norm_num
theorem hc11051717 : (K28Cubic.c1 : ZMod 1051717) ≠ 0 := by decide
theorem hpExp1051717 : ¬ 1051717 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1051717 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1051747 : Nat.Prime 1051747 := by norm_num
theorem hc11051747 : (K28Cubic.c1 : ZMod 1051747) ≠ 0 := by decide
theorem hpExp1051747 : ¬ 1051747 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1051747 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1051763 : Nat.Prime 1051763 := by norm_num
theorem hc11051763 : (K28Cubic.c1 : ZMod 1051763) ≠ 0 := by decide
theorem hpExp1051763 : ¬ 1051763 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1051763 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1051781 : Nat.Prime 1051781 := by norm_num
theorem hc11051781 : (K28Cubic.c1 : ZMod 1051781) ≠ 0 := by decide
theorem hpExp1051781 : ¬ 1051781 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1051781 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1051789 : Nat.Prime 1051789 := by norm_num
theorem hc11051789 : (K28Cubic.c1 : ZMod 1051789) ≠ 0 := by decide
theorem hpExp1051789 : ¬ 1051789 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1051789 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1051819 : Nat.Prime 1051819 := by norm_num
theorem hc11051819 : (K28Cubic.c1 : ZMod 1051819) ≠ 0 := by decide
theorem hpExp1051819 : ¬ 1051819 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1051819 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1051829 : Nat.Prime 1051829 := by norm_num
theorem hc11051829 : (K28Cubic.c1 : ZMod 1051829) ≠ 0 := by decide
theorem hpExp1051829 : ¬ 1051829 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1051829 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1051847 : Nat.Prime 1051847 := by norm_num
theorem hc11051847 : (K28Cubic.c1 : ZMod 1051847) ≠ 0 := by decide
theorem hpExp1051847 : ¬ 1051847 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1051847 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1051849 : Nat.Prime 1051849 := by norm_num
theorem hc11051849 : (K28Cubic.c1 : ZMod 1051849) ≠ 0 := by decide
theorem hpExp1051849 : ¬ 1051849 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1051849 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1051879 : Nat.Prime 1051879 := by norm_num
theorem hc11051879 : (K28Cubic.c1 : ZMod 1051879) ≠ 0 := by decide
theorem hpExp1051879 : ¬ 1051879 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1051879 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1051889 : Nat.Prime 1051889 := by norm_num
theorem hc11051889 : (K28Cubic.c1 : ZMod 1051889) ≠ 0 := by decide
theorem hpExp1051889 : ¬ 1051889 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1051889 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1051903 : Nat.Prime 1051903 := by norm_num
theorem hc11051903 : (K28Cubic.c1 : ZMod 1051903) ≠ 0 := by decide
theorem hpExp1051903 : ¬ 1051903 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1051903 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1051927 : Nat.Prime 1051927 := by norm_num
theorem hc11051927 : (K28Cubic.c1 : ZMod 1051927) ≠ 0 := by decide
theorem hpExp1051927 : ¬ 1051927 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1051927 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1051949 : Nat.Prime 1051949 := by norm_num
theorem hc11051949 : (K28Cubic.c1 : ZMod 1051949) ≠ 0 := by decide
theorem hpExp1051949 : ¬ 1051949 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1051949 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1051957 : Nat.Prime 1051957 := by norm_num
theorem hc11051957 : (K28Cubic.c1 : ZMod 1051957) ≠ 0 := by decide
theorem hpExp1051957 : ¬ 1051957 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1051957 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1051961 : Nat.Prime 1051961 := by norm_num
theorem hc11051961 : (K28Cubic.c1 : ZMod 1051961) ≠ 0 := by decide
theorem hpExp1051961 : ¬ 1051961 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1051961 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1051979 : Nat.Prime 1051979 := by norm_num
theorem hc11051979 : (K28Cubic.c1 : ZMod 1051979) ≠ 0 := by decide
theorem hpExp1051979 : ¬ 1051979 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1051979 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block81920

/-- Raw-root certificates 81920 through 82175; original columns are stored explicitly. -/
def cert81920 : Fin 256 → RootCert := ![
  { original := ⟨81937, by norm_num⟩, p := 1048391, hp := Block81920.hp1048391, r := 371434, t := 246936, hrt := by decide, hc1 := Block81920.hc11048391, hpExp := Block81920.hpExp1048391, ht := by decide },
  { original := ⟨81938, by norm_num⟩, p := 1048391, hp := Block81920.hp1048391, r := 932489, t := 967756, hrt := by decide, hc1 := Block81920.hc11048391, hpExp := Block81920.hpExp1048391, ht := by decide },
  { original := ⟨81939, by norm_num⟩, p := 1048391, hp := Block81920.hp1048391, r := 939216, t := 882090, hrt := by decide, hc1 := Block81920.hc11048391, hpExp := Block81920.hpExp1048391, ht := by decide },
  { original := ⟨81940, by norm_num⟩, p := 1048559, hp := Block81920.hp1048559, r := 149767, t := 594177, hrt := by decide, hc1 := Block81920.hc11048559, hpExp := Block81920.hpExp1048559, ht := by decide },
  { original := ⟨81941, by norm_num⟩, p := 1048571, hp := Block81920.hp1048571, r := 79428, t := 989989, hrt := by decide, hc1 := Block81920.hc11048571, hpExp := Block81920.hpExp1048571, ht := by decide },
  { original := ⟨81942, by norm_num⟩, p := 1048583, hp := Block81920.hp1048583, r := 773127, t := 247764, hrt := by decide, hc1 := Block81920.hc11048583, hpExp := Block81920.hpExp1048583, ht := by decide },
  { original := ⟨81943, by norm_num⟩, p := 1048589, hp := Block81920.hp1048589, r := 670141, t := 19165, hrt := by decide, hc1 := Block81920.hc11048589, hpExp := Block81920.hpExp1048589, ht := by decide },
  { original := ⟨81944, by norm_num⟩, p := 1048601, hp := Block81920.hp1048601, r := 95020, t := 1042272, hrt := by decide, hc1 := Block81920.hc11048601, hpExp := Block81920.hpExp1048601, ht := by decide },
  { original := ⟨81945, by norm_num⟩, p := 1048601, hp := Block81920.hp1048601, r := 462766, t := 594833, hrt := by decide, hc1 := Block81920.hc11048601, hpExp := Block81920.hpExp1048601, ht := by decide },
  { original := ⟨81946, by norm_num⟩, p := 1048601, hp := Block81920.hp1048601, r := 563359, t := 460097, hrt := by decide, hc1 := Block81920.hc11048601, hpExp := Block81920.hpExp1048601, ht := by decide },
  { original := ⟨81947, by norm_num⟩, p := 1048613, hp := Block81920.hp1048613, r := 193346, t := 49477, hrt := by decide, hc1 := Block81920.hc11048613, hpExp := Block81920.hpExp1048613, ht := by decide },
  { original := ⟨81948, by norm_num⟩, p := 1048633, hp := Block81920.hp1048633, r := 752898, t := 345879, hrt := by decide, hc1 := Block81920.hc11048633, hpExp := Block81920.hpExp1048633, ht := by decide },
  { original := ⟨81949, by norm_num⟩, p := 1048661, hp := Block81920.hp1048661, r := 298636, t := 730074, hrt := by decide, hc1 := Block81920.hc11048661, hpExp := Block81920.hpExp1048661, ht := by decide },
  { original := ⟨81950, by norm_num⟩, p := 1048681, hp := Block81920.hp1048681, r := 339894, t := 657436, hrt := by decide, hc1 := Block81920.hc11048681, hpExp := Block81920.hpExp1048681, ht := by decide },
  { original := ⟨81951, by norm_num⟩, p := 1048681, hp := Block81920.hp1048681, r := 611407, t := 384211, hrt := by decide, hc1 := Block81920.hc11048681, hpExp := Block81920.hpExp1048681, ht := by decide },
  { original := ⟨81952, by norm_num⟩, p := 1048681, hp := Block81920.hp1048681, r := 986236, t := 7034, hrt := by decide, hc1 := Block81920.hc11048681, hpExp := Block81920.hpExp1048681, ht := by decide },
  { original := ⟨81953, by norm_num⟩, p := 1048709, hp := Block81920.hp1048709, r := 409122, t := 897076, hrt := by decide, hc1 := Block81920.hc11048709, hpExp := Block81920.hpExp1048709, ht := by decide },
  { original := ⟨81954, by norm_num⟩, p := 1048717, hp := Block81920.hp1048717, r := 149476, t := 107804, hrt := by decide, hc1 := Block81920.hc11048717, hpExp := Block81920.hpExp1048717, ht := by decide },
  { original := ⟨81955, by norm_num⟩, p := 1048717, hp := Block81920.hp1048717, r := 236668, t := 391999, hrt := by decide, hc1 := Block81920.hc11048717, hpExp := Block81920.hpExp1048717, ht := by decide },
  { original := ⟨81956, by norm_num⟩, p := 1048717, hp := Block81920.hp1048717, r := 767590, t := 548914, hrt := by decide, hc1 := Block81920.hc11048717, hpExp := Block81920.hpExp1048717, ht := by decide },
  { original := ⟨81957, by norm_num⟩, p := 1048759, hp := Block81920.hp1048759, r := 509613, t := 641956, hrt := by decide, hc1 := Block81920.hc11048759, hpExp := Block81920.hpExp1048759, ht := by decide },
  { original := ⟨81958, by norm_num⟩, p := 1048783, hp := Block81920.hp1048783, r := 294884, t := 673483, hrt := by decide, hc1 := Block81920.hc11048783, hpExp := Block81920.hpExp1048783, ht := by decide },
  { original := ⟨81959, by norm_num⟩, p := 1048807, hp := Block81920.hp1048807, r := 763559, t := 552670, hrt := by decide, hc1 := Block81920.hc11048807, hpExp := Block81920.hpExp1048807, ht := by decide },
  { original := ⟨81960, by norm_num⟩, p := 1048829, hp := Block81920.hp1048829, r := 244397, t := 396546, hrt := by decide, hc1 := Block81920.hc11048829, hpExp := Block81920.hpExp1048829, ht := by decide },
  { original := ⟨81961, by norm_num⟩, p := 1048829, hp := Block81920.hp1048829, r := 281310, t := 759542, hrt := by decide, hc1 := Block81920.hc11048829, hpExp := Block81920.hpExp1048829, ht := by decide },
  { original := ⟨81962, by norm_num⟩, p := 1048829, hp := Block81920.hp1048829, r := 773931, t := 941570, hrt := by decide, hc1 := Block81920.hc11048829, hpExp := Block81920.hpExp1048829, ht := by decide },
  { original := ⟨81963, by norm_num⟩, p := 1048837, hp := Block81920.hp1048837, r := 727466, t := 197525, hrt := by decide, hc1 := Block81920.hc11048837, hpExp := Block81920.hpExp1048837, ht := by decide },
  { original := ⟨81964, by norm_num⟩, p := 1048867, hp := Block81920.hp1048867, r := 141902, t := 352448, hrt := by decide, hc1 := Block81920.hc11048867, hpExp := Block81920.hpExp1048867, ht := by decide },
  { original := ⟨81965, by norm_num⟩, p := 1048867, hp := Block81920.hp1048867, r := 246071, t := 1019332, hrt := by decide, hc1 := Block81920.hc11048867, hpExp := Block81920.hpExp1048867, ht := by decide },
  { original := ⟨81966, by norm_num⟩, p := 1048867, hp := Block81920.hp1048867, r := 550495, t := 725954, hrt := by decide, hc1 := Block81920.hc11048867, hpExp := Block81920.hpExp1048867, ht := by decide },
  { original := ⟨81967, by norm_num⟩, p := 1048889, hp := Block81920.hp1048889, r := 585052, t := 607619, hrt := by decide, hc1 := Block81920.hc11048889, hpExp := Block81920.hpExp1048889, ht := by decide },
  { original := ⟨81968, by norm_num⟩, p := 1048891, hp := Block81920.hp1048891, r := 401274, t := 985003, hrt := by decide, hc1 := Block81920.hc11048891, hpExp := Block81920.hpExp1048891, ht := by decide },
  { original := ⟨81969, by norm_num⟩, p := 1048891, hp := Block81920.hp1048891, r := 660129, t := 107368, hrt := by decide, hc1 := Block81920.hc11048891, hpExp := Block81920.hpExp1048891, ht := by decide },
  { original := ⟨81970, by norm_num⟩, p := 1048891, hp := Block81920.hp1048891, r := 833068, t := 1005411, hrt := by decide, hc1 := Block81920.hc11048891, hpExp := Block81920.hpExp1048891, ht := by decide },
  { original := ⟨81971, by norm_num⟩, p := 1048909, hp := Block81920.hp1048909, r := 305987, t := 728379, hrt := by decide, hc1 := Block81920.hc11048909, hpExp := Block81920.hpExp1048909, ht := by decide },
  { original := ⟨81972, by norm_num⟩, p := 1048919, hp := Block81920.hp1048919, r := 617835, t := 881554, hrt := by decide, hc1 := Block81920.hc11048919, hpExp := Block81920.hpExp1048919, ht := by decide },
  { original := ⟨81973, by norm_num⟩, p := 1048963, hp := Block81920.hp1048963, r := 655750, t := 177239, hrt := by decide, hc1 := Block81920.hc11048963, hpExp := Block81920.hpExp1048963, ht := by decide },
  { original := ⟨81974, by norm_num⟩, p := 1048991, hp := Block81920.hp1048991, r := 281317, t := 907341, hrt := by decide, hc1 := Block81920.hc11048991, hpExp := Block81920.hpExp1048991, ht := by decide },
  { original := ⟨81975, by norm_num⟩, p := 1048991, hp := Block81920.hp1048991, r := 354147, t := 877184, hrt := by decide, hc1 := Block81920.hc11048991, hpExp := Block81920.hpExp1048991, ht := by decide },
  { original := ⟨81976, by norm_num⟩, p := 1048991, hp := Block81920.hp1048991, r := 596656, t := 313457, hrt := by decide, hc1 := Block81920.hc11048991, hpExp := Block81920.hpExp1048991, ht := by decide },
  { original := ⟨81977, by norm_num⟩, p := 1049039, hp := Block81920.hp1049039, r := 520707, t := 118970, hrt := by decide, hc1 := Block81920.hc11049039, hpExp := Block81920.hpExp1049039, ht := by decide },
  { original := ⟨81978, by norm_num⟩, p := 1049063, hp := Block81920.hp1049063, r := 195920, t := 411515, hrt := by decide, hc1 := Block81920.hc11049063, hpExp := Block81920.hpExp1049063, ht := by decide },
  { original := ⟨81979, by norm_num⟩, p := 1049063, hp := Block81920.hp1049063, r := 216278, t := 564052, hrt := by decide, hc1 := Block81920.hc11049063, hpExp := Block81920.hpExp1049063, ht := by decide },
  { original := ⟨81980, by norm_num⟩, p := 1049063, hp := Block81920.hp1049063, r := 420203, t := 73496, hrt := by decide, hc1 := Block81920.hc11049063, hpExp := Block81920.hpExp1049063, ht := by decide },
  { original := ⟨81981, by norm_num⟩, p := 1049077, hp := Block81920.hp1049077, r := 470671, t := 862852, hrt := by decide, hc1 := Block81920.hc11049077, hpExp := Block81920.hpExp1049077, ht := by decide },
  { original := ⟨81982, by norm_num⟩, p := 1049089, hp := Block81920.hp1049089, r := 509549, t := 625285, hrt := by decide, hc1 := Block81920.hc11049089, hpExp := Block81920.hpExp1049089, ht := by decide },
  { original := ⟨81983, by norm_num⟩, p := 1049093, hp := Block81920.hp1049093, r := 142493, t := 212692, hrt := by decide, hc1 := Block81920.hc11049093, hpExp := Block81920.hpExp1049093, ht := by decide },
  { original := ⟨81984, by norm_num⟩, p := 1049131, hp := Block81920.hp1049131, r := 830937, t := 295146, hrt := by decide, hc1 := Block81920.hc11049131, hpExp := Block81920.hpExp1049131, ht := by decide },
  { original := ⟨81985, by norm_num⟩, p := 1049141, hp := Block81920.hp1049141, r := 520945, t := 435939, hrt := by decide, hc1 := Block81920.hc11049141, hpExp := Block81920.hpExp1049141, ht := by decide },
  { original := ⟨81986, by norm_num⟩, p := 1049171, hp := Block81920.hp1049171, r := 68181, t := 1035731, hrt := by decide, hc1 := Block81920.hc11049171, hpExp := Block81920.hpExp1049171, ht := by decide },
  { original := ⟨81987, by norm_num⟩, p := 1049171, hp := Block81920.hp1049171, r := 243154, t := 600831, hrt := by decide, hc1 := Block81920.hc11049171, hpExp := Block81920.hpExp1049171, ht := by decide },
  { original := ⟨81988, by norm_num⟩, p := 1049171, hp := Block81920.hp1049171, r := 784209, t := 461780, hrt := by decide, hc1 := Block81920.hc11049171, hpExp := Block81920.hpExp1049171, ht := by decide },
  { original := ⟨81989, by norm_num⟩, p := 1049173, hp := Block81920.hp1049173, r := 1034252, t := 272479, hrt := by decide, hc1 := Block81920.hc11049173, hpExp := Block81920.hpExp1049173, ht := by decide },
  { original := ⟨81990, by norm_num⟩, p := 1049177, hp := Block81920.hp1049177, r := 485677, t := 539215, hrt := by decide, hc1 := Block81920.hc11049177, hpExp := Block81920.hpExp1049177, ht := by decide },
  { original := ⟨81991, by norm_num⟩, p := 1049219, hp := Block81920.hp1049219, r := 819087, t := 959659, hrt := by decide, hc1 := Block81920.hc11049219, hpExp := Block81920.hpExp1049219, ht := by decide },
  { original := ⟨81992, by norm_num⟩, p := 1049227, hp := Block81920.hp1049227, r := 127607, t := 452644, hrt := by decide, hc1 := Block81920.hc11049227, hpExp := Block81920.hpExp1049227, ht := by decide },
  { original := ⟨81993, by norm_num⟩, p := 1049281, hp := Block81920.hp1049281, r := 668355, t := 148646, hrt := by decide, hc1 := Block81920.hc11049281, hpExp := Block81920.hpExp1049281, ht := by decide },
  { original := ⟨81994, by norm_num⟩, p := 1049297, hp := Block81920.hp1049297, r := 106422, t := 413975, hrt := by decide, hc1 := Block81920.hc11049297, hpExp := Block81920.hpExp1049297, ht := by decide },
  { original := ⟨81995, by norm_num⟩, p := 1049339, hp := Block81920.hp1049339, r := 435603, t := 209271, hrt := by decide, hc1 := Block81920.hc11049339, hpExp := Block81920.hpExp1049339, ht := by decide },
  { original := ⟨81996, by norm_num⟩, p := 1049387, hp := Block81920.hp1049387, r := 492790, t := 121916, hrt := by decide, hc1 := Block81920.hc11049387, hpExp := Block81920.hpExp1049387, ht := by decide },
  { original := ⟨81997, by norm_num⟩, p := 1049429, hp := Block81920.hp1049429, r := 900945, t := 91702, hrt := by decide, hc1 := Block81920.hc11049429, hpExp := Block81920.hpExp1049429, ht := by decide },
  { original := ⟨81998, by norm_num⟩, p := 1049437, hp := Block81920.hp1049437, r := 121812, t := 597965, hrt := by decide, hc1 := Block81920.hc11049437, hpExp := Block81920.hpExp1049437, ht := by decide },
  { original := ⟨81999, by norm_num⟩, p := 1049471, hp := Block81920.hp1049471, r := 651061, t := 232764, hrt := by decide, hc1 := Block81920.hc11049471, hpExp := Block81920.hpExp1049471, ht := by decide },
  { original := ⟨82000, by norm_num⟩, p := 1049473, hp := Block81920.hp1049473, r := 127963, t := 110786, hrt := by decide, hc1 := Block81920.hc11049473, hpExp := Block81920.hpExp1049473, ht := by decide },
  { original := ⟨82001, by norm_num⟩, p := 1049473, hp := Block81920.hp1049473, r := 331405, t := 196078, hrt := by decide, hc1 := Block81920.hc11049473, hpExp := Block81920.hpExp1049473, ht := by decide },
  { original := ⟨82002, by norm_num⟩, p := 1049473, hp := Block81920.hp1049473, r := 956717, t := 742609, hrt := by decide, hc1 := Block81920.hc11049473, hpExp := Block81920.hpExp1049473, ht := by decide },
  { original := ⟨82003, by norm_num⟩, p := 1049479, hp := Block81920.hp1049479, r := 846486, t := 638110, hrt := by decide, hc1 := Block81920.hc11049479, hpExp := Block81920.hpExp1049479, ht := by decide },
  { original := ⟨82004, by norm_num⟩, p := 1049483, hp := Block81920.hp1049483, r := 685827, t := 392615, hrt := by decide, hc1 := Block81920.hc11049483, hpExp := Block81920.hpExp1049483, ht := by decide },
  { original := ⟨82005, by norm_num⟩, p := 1049497, hp := Block81920.hp1049497, r := 584984, t := 764437, hrt := by decide, hc1 := Block81920.hc11049497, hpExp := Block81920.hpExp1049497, ht := by decide },
  { original := ⟨82006, by norm_num⟩, p := 1049509, hp := Block81920.hp1049509, r := 662759, t := 507183, hrt := by decide, hc1 := Block81920.hc11049509, hpExp := Block81920.hpExp1049509, ht := by decide },
  { original := ⟨82007, by norm_num⟩, p := 1049519, hp := Block81920.hp1049519, r := 99288, t := 945944, hrt := by decide, hc1 := Block81920.hc11049519, hpExp := Block81920.hpExp1049519, ht := by decide },
  { original := ⟨82008, by norm_num⟩, p := 1049527, hp := Block81920.hp1049527, r := 338587, t := 262478, hrt := by decide, hc1 := Block81920.hc11049527, hpExp := Block81920.hpExp1049527, ht := by decide },
  { original := ⟨82009, by norm_num⟩, p := 1049533, hp := Block81920.hp1049533, r := 220568, t := 549642, hrt := by decide, hc1 := Block81920.hc11049533, hpExp := Block81920.hpExp1049533, ht := by decide },
  { original := ⟨82010, by norm_num⟩, p := 1049549, hp := Block81920.hp1049549, r := 372921, t := 291858, hrt := by decide, hc1 := Block81920.hc11049549, hpExp := Block81920.hpExp1049549, ht := by decide },
  { original := ⟨82011, by norm_num⟩, p := 1049549, hp := Block81920.hp1049549, r := 693384, t := 777066, hrt := by decide, hc1 := Block81920.hc11049549, hpExp := Block81920.hpExp1049549, ht := by decide },
  { original := ⟨82012, by norm_num⟩, p := 1049549, hp := Block81920.hp1049549, r := 994258, t := 1030174, hrt := by decide, hc1 := Block81920.hc11049549, hpExp := Block81920.hpExp1049549, ht := by decide },
  { original := ⟨82013, by norm_num⟩, p := 1049569, hp := Block81920.hp1049569, r := 107666, t := 721624, hrt := by decide, hc1 := Block81920.hc11049569, hpExp := Block81920.hpExp1049569, ht := by decide },
  { original := ⟨82014, by norm_num⟩, p := 1049569, hp := Block81920.hp1049569, r := 140600, t := 57225, hrt := by decide, hc1 := Block81920.hc11049569, hpExp := Block81920.hpExp1049569, ht := by decide },
  { original := ⟨82015, by norm_num⟩, p := 1049569, hp := Block81920.hp1049569, r := 631116, t := 270720, hrt := by decide, hc1 := Block81920.hc11049569, hpExp := Block81920.hpExp1049569, ht := by decide },
  { original := ⟨82016, by norm_num⟩, p := 1049599, hp := Block81920.hp1049599, r := 550042, t := 222205, hrt := by decide, hc1 := Block81920.hc11049599, hpExp := Block81920.hpExp1049599, ht := by decide },
  { original := ⟨82017, by norm_num⟩, p := 1049603, hp := Block81920.hp1049603, r := 254115, t := 565980, hrt := by decide, hc1 := Block81920.hc11049603, hpExp := Block81920.hpExp1049603, ht := by decide },
  { original := ⟨82018, by norm_num⟩, p := 1049611, hp := Block81920.hp1049611, r := 149620, t := 630627, hrt := by decide, hc1 := Block81920.hc11049611, hpExp := Block81920.hpExp1049611, ht := by decide },
  { original := ⟨82019, by norm_num⟩, p := 1049639, hp := Block81920.hp1049639, r := 364594, t := 173135, hrt := by decide, hc1 := Block81920.hc11049639, hpExp := Block81920.hpExp1049639, ht := by decide },
  { original := ⟨82020, by norm_num⟩, p := 1049663, hp := Block81920.hp1049663, r := 950055, t := 407636, hrt := by decide, hc1 := Block81920.hc11049663, hpExp := Block81920.hpExp1049663, ht := by decide },
  { original := ⟨82021, by norm_num⟩, p := 1049677, hp := Block81920.hp1049677, r := 604061, t := 74407, hrt := by decide, hc1 := Block81920.hc11049677, hpExp := Block81920.hpExp1049677, ht := by decide },
  { original := ⟨82022, by norm_num⟩, p := 1049677, hp := Block81920.hp1049677, r := 774740, t := 298079, hrt := by decide, hc1 := Block81920.hc11049677, hpExp := Block81920.hpExp1049677, ht := by decide },
  { original := ⟨82023, by norm_num⟩, p := 1049677, hp := Block81920.hp1049677, r := 776036, t := 677191, hrt := by decide, hc1 := Block81920.hc11049677, hpExp := Block81920.hpExp1049677, ht := by decide },
  { original := ⟨82024, by norm_num⟩, p := 1049681, hp := Block81920.hp1049681, r := 434335, t := 14411, hrt := by decide, hc1 := Block81920.hc11049681, hpExp := Block81920.hpExp1049681, ht := by decide },
  { original := ⟨82025, by norm_num⟩, p := 1049681, hp := Block81920.hp1049681, r := 564073, t := 169979, hrt := by decide, hc1 := Block81920.hc11049681, hpExp := Block81920.hpExp1049681, ht := by decide },
  { original := ⟨82026, by norm_num⟩, p := 1049681, hp := Block81920.hp1049681, r := 747190, t := 865291, hrt := by decide, hc1 := Block81920.hc11049681, hpExp := Block81920.hpExp1049681, ht := by decide },
  { original := ⟨82027, by norm_num⟩, p := 1049683, hp := Block81920.hp1049683, r := 658216, t := 338677, hrt := by decide, hc1 := Block81920.hc11049683, hpExp := Block81920.hpExp1049683, ht := by decide },
  { original := ⟨82028, by norm_num⟩, p := 1049707, hp := Block81920.hp1049707, r := 382716, t := 557552, hrt := by decide, hc1 := Block81920.hc11049707, hpExp := Block81920.hpExp1049707, ht := by decide },
  { original := ⟨82029, by norm_num⟩, p := 1049717, hp := Block81920.hp1049717, r := 849258, t := 326149, hrt := by decide, hc1 := Block81920.hc11049717, hpExp := Block81920.hpExp1049717, ht := by decide },
  { original := ⟨82030, by norm_num⟩, p := 1049747, hp := Block81920.hp1049747, r := 98744, t := 44375, hrt := by decide, hc1 := Block81920.hc11049747, hpExp := Block81920.hpExp1049747, ht := by decide },
  { original := ⟨82031, by norm_num⟩, p := 1049773, hp := Block81920.hp1049773, r := 74560, t := 792598, hrt := by decide, hc1 := Block81920.hc11049773, hpExp := Block81920.hpExp1049773, ht := by decide },
  { original := ⟨82032, by norm_num⟩, p := 1049773, hp := Block81920.hp1049773, r := 243109, t := 981941, hrt := by decide, hc1 := Block81920.hc11049773, hpExp := Block81920.hpExp1049773, ht := by decide },
  { original := ⟨82033, by norm_num⟩, p := 1049773, hp := Block81920.hp1049773, r := 747497, t := 325007, hrt := by decide, hc1 := Block81920.hc11049773, hpExp := Block81920.hpExp1049773, ht := by decide },
  { original := ⟨82034, by norm_num⟩, p := 1049791, hp := Block81920.hp1049791, r := 711004, t := 75644, hrt := by decide, hc1 := Block81920.hc11049791, hpExp := Block81920.hpExp1049791, ht := by decide },
  { original := ⟨82035, by norm_num⟩, p := 1049809, hp := Block81920.hp1049809, r := 788704, t := 398410, hrt := by decide, hc1 := Block81920.hc11049809, hpExp := Block81920.hpExp1049809, ht := by decide },
  { original := ⟨82036, by norm_num⟩, p := 1049827, hp := Block81920.hp1049827, r := 76642, t := 485187, hrt := by decide, hc1 := Block81920.hc11049827, hpExp := Block81920.hpExp1049827, ht := by decide },
  { original := ⟨82037, by norm_num⟩, p := 1049833, hp := Block81920.hp1049833, r := 75573, t := 149973, hrt := by decide, hc1 := Block81920.hc11049833, hpExp := Block81920.hpExp1049833, ht := by decide },
  { original := ⟨82038, by norm_num⟩, p := 1049833, hp := Block81920.hp1049833, r := 297587, t := 416914, hrt := by decide, hc1 := Block81920.hc11049833, hpExp := Block81920.hpExp1049833, ht := by decide },
  { original := ⟨82039, by norm_num⟩, p := 1049833, hp := Block81920.hp1049833, r := 524264, t := 482946, hrt := by decide, hc1 := Block81920.hc11049833, hpExp := Block81920.hpExp1049833, ht := by decide },
  { original := ⟨82040, by norm_num⟩, p := 1049837, hp := Block81920.hp1049837, r := 753503, t := 884833, hrt := by decide, hc1 := Block81920.hc11049837, hpExp := Block81920.hpExp1049837, ht := by decide },
  { original := ⟨82041, by norm_num⟩, p := 1049897, hp := Block81920.hp1049897, r := 841163, t := 539581, hrt := by decide, hc1 := Block81920.hc11049897, hpExp := Block81920.hpExp1049897, ht := by decide },
  { original := ⟨82042, by norm_num⟩, p := 1049941, hp := Block81920.hp1049941, r := 162412, t := 49450, hrt := by decide, hc1 := Block81920.hc11049941, hpExp := Block81920.hpExp1049941, ht := by decide },
  { original := ⟨82043, by norm_num⟩, p := 1049953, hp := Block81920.hp1049953, r := 111410, t := 782435, hrt := by decide, hc1 := Block81920.hc11049953, hpExp := Block81920.hpExp1049953, ht := by decide },
  { original := ⟨82044, by norm_num⟩, p := 1049963, hp := Block81920.hp1049963, r := 1017549, t := 1043638, hrt := by decide, hc1 := Block81920.hc11049963, hpExp := Block81920.hpExp1049963, ht := by decide },
  { original := ⟨82045, by norm_num⟩, p := 1049999, hp := Block81920.hp1049999, r := 217030, t := 697183, hrt := by decide, hc1 := Block81920.hc11049999, hpExp := Block81920.hpExp1049999, ht := by decide },
  { original := ⟨82046, by norm_num⟩, p := 1050031, hp := Block81920.hp1050031, r := 429466, t := 224010, hrt := by decide, hc1 := Block81920.hc11050031, hpExp := Block81920.hpExp1050031, ht := by decide },
  { original := ⟨82047, by norm_num⟩, p := 1050083, hp := Block81920.hp1050083, r := 677526, t := 838921, hrt := by decide, hc1 := Block81920.hc11050083, hpExp := Block81920.hpExp1050083, ht := by decide },
  { original := ⟨82048, by norm_num⟩, p := 1050139, hp := Block81920.hp1050139, r := 790644, t := 245020, hrt := by decide, hc1 := Block81920.hc11050139, hpExp := Block81920.hpExp1050139, ht := by decide },
  { original := ⟨82049, by norm_num⟩, p := 1050167, hp := Block81920.hp1050167, r := 1261, t := 185470, hrt := by decide, hc1 := Block81920.hc11050167, hpExp := Block81920.hpExp1050167, ht := by decide },
  { original := ⟨82050, by norm_num⟩, p := 1050167, hp := Block81920.hp1050167, r := 346819, t := 358943, hrt := by decide, hc1 := Block81920.hc11050167, hpExp := Block81920.hpExp1050167, ht := by decide },
  { original := ⟨82051, by norm_num⟩, p := 1050167, hp := Block81920.hp1050167, r := 966921, t := 505754, hrt := by decide, hc1 := Block81920.hc11050167, hpExp := Block81920.hpExp1050167, ht := by decide },
  { original := ⟨82052, by norm_num⟩, p := 1050169, hp := Block81920.hp1050169, r := 217165, t := 736595, hrt := by decide, hc1 := Block81920.hc11050169, hpExp := Block81920.hpExp1050169, ht := by decide },
  { original := ⟨82053, by norm_num⟩, p := 1050229, hp := Block81920.hp1050229, r := 72539, t := 1006898, hrt := by decide, hc1 := Block81920.hc11050229, hpExp := Block81920.hpExp1050229, ht := by decide },
  { original := ⟨82054, by norm_num⟩, p := 1050229, hp := Block81920.hp1050229, r := 507839, t := 593804, hrt := by decide, hc1 := Block81920.hc11050229, hpExp := Block81920.hpExp1050229, ht := by decide },
  { original := ⟨82055, by norm_num⟩, p := 1050229, hp := Block81920.hp1050229, r := 849864, t := 499756, hrt := by decide, hc1 := Block81920.hc11050229, hpExp := Block81920.hpExp1050229, ht := by decide },
  { original := ⟨82056, by norm_num⟩, p := 1050239, hp := Block81920.hp1050239, r := 857077, t := 235351, hrt := by decide, hc1 := Block81920.hc11050239, hpExp := Block81920.hpExp1050239, ht := by decide },
  { original := ⟨82057, by norm_num⟩, p := 1050281, hp := Block81920.hp1050281, r := 46137, t := 72359, hrt := by decide, hc1 := Block81920.hc11050281, hpExp := Block81920.hpExp1050281, ht := by decide },
  { original := ⟨82058, by norm_num⟩, p := 1050323, hp := Block81920.hp1050323, r := 371843, t := 301114, hrt := by decide, hc1 := Block81920.hc11050323, hpExp := Block81920.hpExp1050323, ht := by decide },
  { original := ⟨82059, by norm_num⟩, p := 1050331, hp := Block81920.hp1050331, r := 534502, t := 116142, hrt := by decide, hc1 := Block81920.hc11050331, hpExp := Block81920.hpExp1050331, ht := by decide },
  { original := ⟨82060, by norm_num⟩, p := 1050391, hp := Block81920.hp1050391, r := 329143, t := 782526, hrt := by decide, hc1 := Block81920.hc11050391, hpExp := Block81920.hpExp1050391, ht := by decide },
  { original := ⟨82061, by norm_num⟩, p := 1050473, hp := Block81920.hp1050473, r := 58342, t := 374035, hrt := by decide, hc1 := Block81920.hc11050473, hpExp := Block81920.hpExp1050473, ht := by decide },
  { original := ⟨82062, by norm_num⟩, p := 1050509, hp := Block81920.hp1050509, r := 291633, t := 842984, hrt := by decide, hc1 := Block81920.hc11050509, hpExp := Block81920.hpExp1050509, ht := by decide },
  { original := ⟨82063, by norm_num⟩, p := 1050563, hp := Block81920.hp1050563, r := 1026498, t := 386465, hrt := by decide, hc1 := Block81920.hc11050563, hpExp := Block81920.hpExp1050563, ht := by decide },
  { original := ⟨82064, by norm_num⟩, p := 1050593, hp := Block81920.hp1050593, r := 486541, t := 381732, hrt := by decide, hc1 := Block81920.hc11050593, hpExp := Block81920.hpExp1050593, ht := by decide },
  { original := ⟨82065, by norm_num⟩, p := 1050593, hp := Block81920.hp1050593, r := 828379, t := 603831, hrt := by decide, hc1 := Block81920.hc11050593, hpExp := Block81920.hpExp1050593, ht := by decide },
  { original := ⟨82066, by norm_num⟩, p := 1050593, hp := Block81920.hp1050593, r := 838530, t := 65030, hrt := by decide, hc1 := Block81920.hc11050593, hpExp := Block81920.hpExp1050593, ht := by decide },
  { original := ⟨82067, by norm_num⟩, p := 1050611, hp := Block81920.hp1050611, r := 925655, t := 545621, hrt := by decide, hc1 := Block81920.hc11050611, hpExp := Block81920.hpExp1050611, ht := by decide },
  { original := ⟨82068, by norm_num⟩, p := 1050631, hp := Block81920.hp1050631, r := 42090, t := 647477, hrt := by decide, hc1 := Block81920.hc11050631, hpExp := Block81920.hpExp1050631, ht := by decide },
  { original := ⟨82069, by norm_num⟩, p := 1050631, hp := Block81920.hp1050631, r := 800659, t := 495287, hrt := by decide, hc1 := Block81920.hc11050631, hpExp := Block81920.hpExp1050631, ht := by decide },
  { original := ⟨82070, by norm_num⟩, p := 1050631, hp := Block81920.hp1050631, r := 924470, t := 958498, hrt := by decide, hc1 := Block81920.hc11050631, hpExp := Block81920.hpExp1050631, ht := by decide },
  { original := ⟨82071, by norm_num⟩, p := 1050713, hp := Block81920.hp1050713, r := 136412, t := 1030610, hrt := by decide, hc1 := Block81920.hc11050713, hpExp := Block81920.hpExp1050713, ht := by decide },
  { original := ⟨82072, by norm_num⟩, p := 1050727, hp := Block81920.hp1050727, r := 199750, t := 1013404, hrt := by decide, hc1 := Block81920.hc11050727, hpExp := Block81920.hpExp1050727, ht := by decide },
  { original := ⟨82073, by norm_num⟩, p := 1050733, hp := Block81920.hp1050733, r := 552668, t := 343113, hrt := by decide, hc1 := Block81920.hc11050733, hpExp := Block81920.hpExp1050733, ht := by decide },
  { original := ⟨82074, by norm_num⟩, p := 1050739, hp := Block81920.hp1050739, r := 294628, t := 111864, hrt := by decide, hc1 := Block81920.hc11050739, hpExp := Block81920.hpExp1050739, ht := by decide },
  { original := ⟨82075, by norm_num⟩, p := 1050739, hp := Block81920.hp1050739, r := 921419, t := 121537, hrt := by decide, hc1 := Block81920.hc11050739, hpExp := Block81920.hpExp1050739, ht := by decide },
  { original := ⟨82076, by norm_num⟩, p := 1050739, hp := Block81920.hp1050739, r := 987135, t := 817338, hrt := by decide, hc1 := Block81920.hc11050739, hpExp := Block81920.hpExp1050739, ht := by decide },
  { original := ⟨82077, by norm_num⟩, p := 1050769, hp := Block81920.hp1050769, r := 349090, t := 395480, hrt := by decide, hc1 := Block81920.hc11050769, hpExp := Block81920.hpExp1050769, ht := by decide },
  { original := ⟨82078, by norm_num⟩, p := 1050773, hp := Block81920.hp1050773, r := 598168, t := 25758, hrt := by decide, hc1 := Block81920.hc11050773, hpExp := Block81920.hpExp1050773, ht := by decide },
  { original := ⟨82079, by norm_num⟩, p := 1050781, hp := Block81920.hp1050781, r := 289225, t := 402862, hrt := by decide, hc1 := Block81920.hc11050781, hpExp := Block81920.hpExp1050781, ht := by decide },
  { original := ⟨82080, by norm_num⟩, p := 1050781, hp := Block81920.hp1050781, r := 334551, t := 898197, hrt := by decide, hc1 := Block81920.hc11050781, hpExp := Block81920.hpExp1050781, ht := by decide },
  { original := ⟨82081, by norm_num⟩, p := 1050781, hp := Block81920.hp1050781, r := 377434, t := 800503, hrt := by decide, hc1 := Block81920.hc11050781, hpExp := Block81920.hpExp1050781, ht := by decide },
  { original := ⟨82082, by norm_num⟩, p := 1050811, hp := Block81920.hp1050811, r := 994900, t := 988405, hrt := by decide, hc1 := Block81920.hc11050811, hpExp := Block81920.hpExp1050811, ht := by decide },
  { original := ⟨82083, by norm_num⟩, p := 1050817, hp := Block81920.hp1050817, r := 464632, t := 718619, hrt := by decide, hc1 := Block81920.hc11050817, hpExp := Block81920.hpExp1050817, ht := by decide },
  { original := ⟨82084, by norm_num⟩, p := 1050817, hp := Block81920.hp1050817, r := 751470, t := 330690, hrt := by decide, hc1 := Block81920.hc11050817, hpExp := Block81920.hpExp1050817, ht := by decide },
  { original := ⟨82085, by norm_num⟩, p := 1050817, hp := Block81920.hp1050817, r := 767126, t := 1508, hrt := by decide, hc1 := Block81920.hc11050817, hpExp := Block81920.hpExp1050817, ht := by decide },
  { original := ⟨82086, by norm_num⟩, p := 1050851, hp := Block81920.hp1050851, r := 832923, t := 500469, hrt := by decide, hc1 := Block81920.hc11050851, hpExp := Block81920.hpExp1050851, ht := by decide },
  { original := ⟨82087, by norm_num⟩, p := 1050887, hp := Block81920.hp1050887, r := 415559, t := 708533, hrt := by decide, hc1 := Block81920.hc11050887, hpExp := Block81920.hpExp1050887, ht := by decide },
  { original := ⟨82088, by norm_num⟩, p := 1050887, hp := Block81920.hp1050887, r := 563362, t := 934004, hrt := by decide, hc1 := Block81920.hc11050887, hpExp := Block81920.hpExp1050887, ht := by decide },
  { original := ⟨82089, by norm_num⟩, p := 1050887, hp := Block81920.hp1050887, r := 1004297, t := 459237, hrt := by decide, hc1 := Block81920.hc11050887, hpExp := Block81920.hpExp1050887, ht := by decide },
  { original := ⟨82090, by norm_num⟩, p := 1050899, hp := Block81920.hp1050899, r := 833915, t := 47964, hrt := by decide, hc1 := Block81920.hc11050899, hpExp := Block81920.hpExp1050899, ht := by decide },
  { original := ⟨82091, by norm_num⟩, p := 1050901, hp := Block81920.hp1050901, r := 388857, t := 324901, hrt := by decide, hc1 := Block81920.hc11050901, hpExp := Block81920.hpExp1050901, ht := by decide },
  { original := ⟨82092, by norm_num⟩, p := 1050901, hp := Block81920.hp1050901, r := 622200, t := 176293, hrt := by decide, hc1 := Block81920.hc11050901, hpExp := Block81920.hpExp1050901, ht := by decide },
  { original := ⟨82093, by norm_num⟩, p := 1050901, hp := Block81920.hp1050901, r := 783439, t := 549707, hrt := by decide, hc1 := Block81920.hc11050901, hpExp := Block81920.hpExp1050901, ht := by decide },
  { original := ⟨82094, by norm_num⟩, p := 1050913, hp := Block81920.hp1050913, r := 248185, t := 659777, hrt := by decide, hc1 := Block81920.hc11050913, hpExp := Block81920.hpExp1050913, ht := by decide },
  { original := ⟨82095, by norm_num⟩, p := 1050949, hp := Block81920.hp1050949, r := 531681, t := 747079, hrt := by decide, hc1 := Block81920.hc11050949, hpExp := Block81920.hpExp1050949, ht := by decide },
  { original := ⟨82096, by norm_num⟩, p := 1050961, hp := Block81920.hp1050961, r := 858852, t := 654676, hrt := by decide, hc1 := Block81920.hc11050961, hpExp := Block81920.hpExp1050961, ht := by decide },
  { original := ⟨82097, by norm_num⟩, p := 1050977, hp := Block81920.hp1050977, r := 662809, t := 848578, hrt := by decide, hc1 := Block81920.hc11050977, hpExp := Block81920.hpExp1050977, ht := by decide },
  { original := ⟨82098, by norm_num⟩, p := 1050977, hp := Block81920.hp1050977, r := 722770, t := 143580, hrt := by decide, hc1 := Block81920.hc11050977, hpExp := Block81920.hpExp1050977, ht := by decide },
  { original := ⟨82099, by norm_num⟩, p := 1050977, hp := Block81920.hp1050977, r := 749247, t := 58819, hrt := by decide, hc1 := Block81920.hc11050977, hpExp := Block81920.hpExp1050977, ht := by decide },
  { original := ⟨82100, by norm_num⟩, p := 1051003, hp := Block81920.hp1051003, r := 105531, t := 313131, hrt := by decide, hc1 := Block81920.hc11051003, hpExp := Block81920.hpExp1051003, ht := by decide },
  { original := ⟨82101, by norm_num⟩, p := 1051003, hp := Block81920.hp1051003, r := 230547, t := 688283, hrt := by decide, hc1 := Block81920.hc11051003, hpExp := Block81920.hpExp1051003, ht := by decide },
  { original := ⟨82102, by norm_num⟩, p := 1051003, hp := Block81920.hp1051003, r := 663855, t := 49589, hrt := by decide, hc1 := Block81920.hc11051003, hpExp := Block81920.hpExp1051003, ht := by decide },
  { original := ⟨82103, by norm_num⟩, p := 1051007, hp := Block81920.hp1051007, r := 317160, t := 37573, hrt := by decide, hc1 := Block81920.hc11051007, hpExp := Block81920.hpExp1051007, ht := by decide },
  { original := ⟨82104, by norm_num⟩, p := 1051009, hp := Block81920.hp1051009, r := 199208, t := 846254, hrt := by decide, hc1 := Block81920.hc11051009, hpExp := Block81920.hpExp1051009, ht := by decide },
  { original := ⟨82105, by norm_num⟩, p := 1051009, hp := Block81920.hp1051009, r := 214661, t := 154375, hrt := by decide, hc1 := Block81920.hc11051009, hpExp := Block81920.hpExp1051009, ht := by decide },
  { original := ⟨82106, by norm_num⟩, p := 1051009, hp := Block81920.hp1051009, r := 686437, t := 50380, hrt := by decide, hc1 := Block81920.hc11051009, hpExp := Block81920.hpExp1051009, ht := by decide },
  { original := ⟨82107, by norm_num⟩, p := 1051019, hp := Block81920.hp1051019, r := 875498, t := 247463, hrt := by decide, hc1 := Block81920.hc11051019, hpExp := Block81920.hpExp1051019, ht := by decide },
  { original := ⟨82108, by norm_num⟩, p := 1051051, hp := Block81920.hp1051051, r := 161663, t := 514405, hrt := by decide, hc1 := Block81920.hc11051051, hpExp := Block81920.hpExp1051051, ht := by decide },
  { original := ⟨82109, by norm_num⟩, p := 1051051, hp := Block81920.hp1051051, r := 807792, t := 483575, hrt := by decide, hc1 := Block81920.hc11051051, hpExp := Block81920.hpExp1051051, ht := by decide },
  { original := ⟨82110, by norm_num⟩, p := 1051051, hp := Block81920.hp1051051, r := 1002608, t := 53071, hrt := by decide, hc1 := Block81920.hc11051051, hpExp := Block81920.hpExp1051051, ht := by decide },
  { original := ⟨82111, by norm_num⟩, p := 1051069, hp := Block81920.hp1051069, r := 1026852, t := 586372, hrt := by decide, hc1 := Block81920.hc11051069, hpExp := Block81920.hpExp1051069, ht := by decide },
  { original := ⟨82112, by norm_num⟩, p := 1051079, hp := Block81920.hp1051079, r := 77142, t := 725078, hrt := by decide, hc1 := Block81920.hc11051079, hpExp := Block81920.hpExp1051079, ht := by decide },
  { original := ⟨82113, by norm_num⟩, p := 1051151, hp := Block81920.hp1051151, r := 480156, t := 1031105, hrt := by decide, hc1 := Block81920.hc11051151, hpExp := Block81920.hpExp1051151, ht := by decide },
  { original := ⟨82114, by norm_num⟩, p := 1051157, hp := Block81920.hp1051157, r := 37664, t := 727461, hrt := by decide, hc1 := Block81920.hc11051157, hpExp := Block81920.hpExp1051157, ht := by decide },
  { original := ⟨82115, by norm_num⟩, p := 1051157, hp := Block81920.hp1051157, r := 173576, t := 291351, hrt := by decide, hc1 := Block81920.hc11051157, hpExp := Block81920.hpExp1051157, ht := by decide },
  { original := ⟨82116, by norm_num⟩, p := 1051157, hp := Block81920.hp1051157, r := 987783, t := 32345, hrt := by decide, hc1 := Block81920.hc11051157, hpExp := Block81920.hpExp1051157, ht := by decide },
  { original := ⟨82117, by norm_num⟩, p := 1051177, hp := Block81920.hp1051177, r := 436474, t := 236707, hrt := by decide, hc1 := Block81920.hc11051177, hpExp := Block81920.hpExp1051177, ht := by decide },
  { original := ⟨82118, by norm_num⟩, p := 1051181, hp := Block81920.hp1051181, r := 100591, t := 944188, hrt := by decide, hc1 := Block81920.hc11051181, hpExp := Block81920.hpExp1051181, ht := by decide },
  { original := ⟨82119, by norm_num⟩, p := 1051247, hp := Block81920.hp1051247, r := 153787, t := 801074, hrt := by decide, hc1 := Block81920.hc11051247, hpExp := Block81920.hpExp1051247, ht := by decide },
  { original := ⟨82120, by norm_num⟩, p := 1051247, hp := Block81920.hp1051247, r := 635314, t := 595564, hrt := by decide, hc1 := Block81920.hc11051247, hpExp := Block81920.hpExp1051247, ht := by decide },
  { original := ⟨82121, by norm_num⟩, p := 1051247, hp := Block81920.hp1051247, r := 803978, t := 705856, hrt := by decide, hc1 := Block81920.hc11051247, hpExp := Block81920.hpExp1051247, ht := by decide },
  { original := ⟨82122, by norm_num⟩, p := 1051277, hp := Block81920.hp1051277, r := 1033784, t := 631839, hrt := by decide, hc1 := Block81920.hc11051277, hpExp := Block81920.hpExp1051277, ht := by decide },
  { original := ⟨82123, by norm_num⟩, p := 1051283, hp := Block81920.hp1051283, r := 626531, t := 383840, hrt := by decide, hc1 := Block81920.hc11051283, hpExp := Block81920.hpExp1051283, ht := by decide },
  { original := ⟨82124, by norm_num⟩, p := 1051283, hp := Block81920.hp1051283, r := 694989, t := 112981, hrt := by decide, hc1 := Block81920.hc11051283, hpExp := Block81920.hpExp1051283, ht := by decide },
  { original := ⟨82125, by norm_num⟩, p := 1051283, hp := Block81920.hp1051283, r := 728556, t := 554462, hrt := by decide, hc1 := Block81920.hc11051283, hpExp := Block81920.hpExp1051283, ht := by decide },
  { original := ⟨82126, by norm_num⟩, p := 1051291, hp := Block81920.hp1051291, r := 691554, t := 1011249, hrt := by decide, hc1 := Block81920.hc11051291, hpExp := Block81920.hpExp1051291, ht := by decide },
  { original := ⟨82127, by norm_num⟩, p := 1051301, hp := Block81920.hp1051301, r := 374520, t := 396381, hrt := by decide, hc1 := Block81920.hc11051301, hpExp := Block81920.hpExp1051301, ht := by decide },
  { original := ⟨82128, by norm_num⟩, p := 1051301, hp := Block81920.hp1051301, r := 827391, t := 415076, hrt := by decide, hc1 := Block81920.hc11051301, hpExp := Block81920.hpExp1051301, ht := by decide },
  { original := ⟨82129, by norm_num⟩, p := 1051301, hp := Block81920.hp1051301, r := 952623, t := 239844, hrt := by decide, hc1 := Block81920.hc11051301, hpExp := Block81920.hpExp1051301, ht := by decide },
  { original := ⟨82130, by norm_num⟩, p := 1051313, hp := Block81920.hp1051313, r := 162351, t := 927595, hrt := by decide, hc1 := Block81920.hc11051313, hpExp := Block81920.hpExp1051313, ht := by decide },
  { original := ⟨82131, by norm_num⟩, p := 1051313, hp := Block81920.hp1051313, r := 273326, t := 344517, hrt := by decide, hc1 := Block81920.hc11051313, hpExp := Block81920.hpExp1051313, ht := by decide },
  { original := ⟨82132, by norm_num⟩, p := 1051313, hp := Block81920.hp1051313, r := 637713, t := 830514, hrt := by decide, hc1 := Block81920.hc11051313, hpExp := Block81920.hpExp1051313, ht := by decide },
  { original := ⟨82133, by norm_num⟩, p := 1051319, hp := Block81920.hp1051319, r := 82075, t := 537295, hrt := by decide, hc1 := Block81920.hc11051319, hpExp := Block81920.hpExp1051319, ht := by decide },
  { original := ⟨82134, by norm_num⟩, p := 1051319, hp := Block81920.hp1051319, r := 325573, t := 561064, hrt := by decide, hc1 := Block81920.hc11051319, hpExp := Block81920.hpExp1051319, ht := by decide },
  { original := ⟨82135, by norm_num⟩, p := 1051319, hp := Block81920.hp1051319, r := 566138, t := 1004279, hrt := by decide, hc1 := Block81920.hc11051319, hpExp := Block81920.hpExp1051319, ht := by decide },
  { original := ⟨82136, by norm_num⟩, p := 1051333, hp := Block81920.hp1051333, r := 581251, t := 554862, hrt := by decide, hc1 := Block81920.hc11051333, hpExp := Block81920.hpExp1051333, ht := by decide },
  { original := ⟨82137, by norm_num⟩, p := 1051373, hp := Block81920.hp1051373, r := 98346, t := 686233, hrt := by decide, hc1 := Block81920.hc11051373, hpExp := Block81920.hpExp1051373, ht := by decide },
  { original := ⟨82138, by norm_num⟩, p := 1051373, hp := Block81920.hp1051373, r := 627321, t := 123457, hrt := by decide, hc1 := Block81920.hc11051373, hpExp := Block81920.hpExp1051373, ht := by decide },
  { original := ⟨82139, by norm_num⟩, p := 1051373, hp := Block81920.hp1051373, r := 792221, t := 241683, hrt := by decide, hc1 := Block81920.hc11051373, hpExp := Block81920.hpExp1051373, ht := by decide },
  { original := ⟨82140, by norm_num⟩, p := 1051397, hp := Block81920.hp1051397, r := 632177, t := 718712, hrt := by decide, hc1 := Block81920.hc11051397, hpExp := Block81920.hpExp1051397, ht := by decide },
  { original := ⟨82141, by norm_num⟩, p := 1051409, hp := Block81920.hp1051409, r := 160157, t := 463370, hrt := by decide, hc1 := Block81920.hc11051409, hpExp := Block81920.hpExp1051409, ht := by decide },
  { original := ⟨82142, by norm_num⟩, p := 1051409, hp := Block81920.hp1051409, r := 555892, t := 358205, hrt := by decide, hc1 := Block81920.hc11051409, hpExp := Block81920.hpExp1051409, ht := by decide },
  { original := ⟨82143, by norm_num⟩, p := 1051409, hp := Block81920.hp1051409, r := 938524, t := 229834, hrt := by decide, hc1 := Block81920.hc11051409, hpExp := Block81920.hpExp1051409, ht := by decide },
  { original := ⟨82144, by norm_num⟩, p := 1051423, hp := Block81920.hp1051423, r := 287809, t := 666293, hrt := by decide, hc1 := Block81920.hc11051423, hpExp := Block81920.hpExp1051423, ht := by decide },
  { original := ⟨82145, by norm_num⟩, p := 1051459, hp := Block81920.hp1051459, r := 1045502, t := 415707, hrt := by decide, hc1 := Block81920.hc11051459, hpExp := Block81920.hpExp1051459, ht := by decide },
  { original := ⟨82146, by norm_num⟩, p := 1051469, hp := Block81920.hp1051469, r := 835320, t := 240258, hrt := by decide, hc1 := Block81920.hc11051469, hpExp := Block81920.hpExp1051469, ht := by decide },
  { original := ⟨82147, by norm_num⟩, p := 1051471, hp := Block81920.hp1051471, r := 609860, t := 851737, hrt := by decide, hc1 := Block81920.hc11051471, hpExp := Block81920.hpExp1051471, ht := by decide },
  { original := ⟨82148, by norm_num⟩, p := 1051543, hp := Block81920.hp1051543, r := 923704, t := 701511, hrt := by decide, hc1 := Block81920.hc11051543, hpExp := Block81920.hpExp1051543, ht := by decide },
  { original := ⟨82149, by norm_num⟩, p := 1051553, hp := Block81920.hp1051553, r := 375559, t := 670022, hrt := by decide, hc1 := Block81920.hc11051553, hpExp := Block81920.hpExp1051553, ht := by decide },
  { original := ⟨82150, by norm_num⟩, p := 1051553, hp := Block81920.hp1051553, r := 757471, t := 706968, hrt := by decide, hc1 := Block81920.hc11051553, hpExp := Block81920.hpExp1051553, ht := by decide },
  { original := ⟨82151, by norm_num⟩, p := 1051553, hp := Block81920.hp1051553, r := 977434, t := 726116, hrt := by decide, hc1 := Block81920.hc11051553, hpExp := Block81920.hpExp1051553, ht := by decide },
  { original := ⟨82152, by norm_num⟩, p := 1051559, hp := Block81920.hp1051559, r := 951390, t := 680589, hrt := by decide, hc1 := Block81920.hc11051559, hpExp := Block81920.hpExp1051559, ht := by decide },
  { original := ⟨82153, by norm_num⟩, p := 1051571, hp := Block81920.hp1051571, r := 954183, t := 922169, hrt := by decide, hc1 := Block81920.hc11051571, hpExp := Block81920.hpExp1051571, ht := by decide },
  { original := ⟨82154, by norm_num⟩, p := 1051591, hp := Block81920.hp1051591, r := 109658, t := 1007714, hrt := by decide, hc1 := Block81920.hc11051591, hpExp := Block81920.hpExp1051591, ht := by decide },
  { original := ⟨82155, by norm_num⟩, p := 1051607, hp := Block81920.hp1051607, r := 345450, t := 133763, hrt := by decide, hc1 := Block81920.hc11051607, hpExp := Block81920.hpExp1051607, ht := by decide },
  { original := ⟨82156, by norm_num⟩, p := 1051607, hp := Block81920.hp1051607, r := 582948, t := 399519, hrt := by decide, hc1 := Block81920.hc11051607, hpExp := Block81920.hpExp1051607, ht := by decide },
  { original := ⟨82157, by norm_num⟩, p := 1051607, hp := Block81920.hp1051607, r := 956079, t := 518325, hrt := by decide, hc1 := Block81920.hc11051607, hpExp := Block81920.hpExp1051607, ht := by decide },
  { original := ⟨82158, by norm_num⟩, p := 1051619, hp := Block81920.hp1051619, r := 122666, t := 380133, hrt := by decide, hc1 := Block81920.hc11051619, hpExp := Block81920.hpExp1051619, ht := by decide },
  { original := ⟨82159, by norm_num⟩, p := 1051619, hp := Block81920.hp1051619, r := 176392, t := 754094, hrt := by decide, hc1 := Block81920.hc11051619, hpExp := Block81920.hpExp1051619, ht := by decide },
  { original := ⟨82160, by norm_num⟩, p := 1051619, hp := Block81920.hp1051619, r := 821360, t := 969011, hrt := by decide, hc1 := Block81920.hc11051619, hpExp := Block81920.hpExp1051619, ht := by decide },
  { original := ⟨82161, by norm_num⟩, p := 1051621, hp := Block81920.hp1051621, r := 16042, t := 732701, hrt := by decide, hc1 := Block81920.hc11051621, hpExp := Block81920.hpExp1051621, ht := by decide },
  { original := ⟨82162, by norm_num⟩, p := 1051621, hp := Block81920.hp1051621, r := 139538, t := 487410, hrt := by decide, hc1 := Block81920.hc11051621, hpExp := Block81920.hpExp1051621, ht := by decide },
  { original := ⟨82163, by norm_num⟩, p := 1051621, hp := Block81920.hp1051621, r := 254993, t := 883131, hrt := by decide, hc1 := Block81920.hc11051621, hpExp := Block81920.hpExp1051621, ht := by decide },
  { original := ⟨82164, by norm_num⟩, p := 1051639, hp := Block81920.hp1051639, r := 1014741, t := 770022, hrt := by decide, hc1 := Block81920.hc11051639, hpExp := Block81920.hpExp1051639, ht := by decide },
  { original := ⟨82165, by norm_num⟩, p := 1051643, hp := Block81920.hp1051643, r := 348665, t := 176749, hrt := by decide, hc1 := Block81920.hc11051643, hpExp := Block81920.hpExp1051643, ht := by decide },
  { original := ⟨82166, by norm_num⟩, p := 1051697, hp := Block81920.hp1051697, r := 858773, t := 227686, hrt := by decide, hc1 := Block81920.hc11051697, hpExp := Block81920.hpExp1051697, ht := by decide },
  { original := ⟨82167, by norm_num⟩, p := 1051709, hp := Block81920.hp1051709, r := 228453, t := 262366, hrt := by decide, hc1 := Block81920.hc11051709, hpExp := Block81920.hpExp1051709, ht := by decide },
  { original := ⟨82168, by norm_num⟩, p := 1051717, hp := Block81920.hp1051717, r := 871050, t := 690393, hrt := by decide, hc1 := Block81920.hc11051717, hpExp := Block81920.hpExp1051717, ht := by decide },
  { original := ⟨82169, by norm_num⟩, p := 1051747, hp := Block81920.hp1051747, r := 288872, t := 105487, hrt := by decide, hc1 := Block81920.hc11051747, hpExp := Block81920.hpExp1051747, ht := by decide },
  { original := ⟨82170, by norm_num⟩, p := 1051763, hp := Block81920.hp1051763, r := 265672, t := 884330, hrt := by decide, hc1 := Block81920.hc11051763, hpExp := Block81920.hpExp1051763, ht := by decide },
  { original := ⟨82171, by norm_num⟩, p := 1051781, hp := Block81920.hp1051781, r := 439612, t := 56620, hrt := by decide, hc1 := Block81920.hc11051781, hpExp := Block81920.hpExp1051781, ht := by decide },
  { original := ⟨82172, by norm_num⟩, p := 1051781, hp := Block81920.hp1051781, r := 574162, t := 418757, hrt := by decide, hc1 := Block81920.hc11051781, hpExp := Block81920.hpExp1051781, ht := by decide },
  { original := ⟨82173, by norm_num⟩, p := 1051781, hp := Block81920.hp1051781, r := 628570, t := 576404, hrt := by decide, hc1 := Block81920.hc11051781, hpExp := Block81920.hpExp1051781, ht := by decide },
  { original := ⟨82174, by norm_num⟩, p := 1051789, hp := Block81920.hp1051789, r := 670784, t := 976870, hrt := by decide, hc1 := Block81920.hc11051789, hpExp := Block81920.hpExp1051789, ht := by decide },
  { original := ⟨82175, by norm_num⟩, p := 1051819, hp := Block81920.hp1051819, r := 18976, t := 81589, hrt := by decide, hc1 := Block81920.hc11051819, hpExp := Block81920.hpExp1051819, ht := by decide },
  { original := ⟨82176, by norm_num⟩, p := 1051829, hp := Block81920.hp1051829, r := 418603, t := 1032200, hrt := by decide, hc1 := Block81920.hc11051829, hpExp := Block81920.hpExp1051829, ht := by decide },
  { original := ⟨82177, by norm_num⟩, p := 1051829, hp := Block81920.hp1051829, r := 486011, t := 865526, hrt := by decide, hc1 := Block81920.hc11051829, hpExp := Block81920.hpExp1051829, ht := by decide },
  { original := ⟨82178, by norm_num⟩, p := 1051829, hp := Block81920.hp1051829, r := 848504, t := 205932, hrt := by decide, hc1 := Block81920.hc11051829, hpExp := Block81920.hpExp1051829, ht := by decide },
  { original := ⟨82179, by norm_num⟩, p := 1051847, hp := Block81920.hp1051847, r := 10788, t := 281241, hrt := by decide, hc1 := Block81920.hc11051847, hpExp := Block81920.hpExp1051847, ht := by decide },
  { original := ⟨82180, by norm_num⟩, p := 1051849, hp := Block81920.hp1051849, r := 35785, t := 889351, hrt := by decide, hc1 := Block81920.hc11051849, hpExp := Block81920.hpExp1051849, ht := by decide },
  { original := ⟨82181, by norm_num⟩, p := 1051849, hp := Block81920.hp1051849, r := 168250, t := 211469, hrt := by decide, hc1 := Block81920.hc11051849, hpExp := Block81920.hpExp1051849, ht := by decide },
  { original := ⟨82182, by norm_num⟩, p := 1051849, hp := Block81920.hp1051849, r := 335943, t := 1002878, hrt := by decide, hc1 := Block81920.hc11051849, hpExp := Block81920.hpExp1051849, ht := by decide },
  { original := ⟨82183, by norm_num⟩, p := 1051879, hp := Block81920.hp1051879, r := 939888, t := 679824, hrt := by decide, hc1 := Block81920.hc11051879, hpExp := Block81920.hpExp1051879, ht := by decide },
  { original := ⟨82184, by norm_num⟩, p := 1051889, hp := Block81920.hp1051889, r := 867841, t := 55514, hrt := by decide, hc1 := Block81920.hc11051889, hpExp := Block81920.hpExp1051889, ht := by decide },
  { original := ⟨82185, by norm_num⟩, p := 1051903, hp := Block81920.hp1051903, r := 735297, t := 477939, hrt := by decide, hc1 := Block81920.hc11051903, hpExp := Block81920.hpExp1051903, ht := by decide },
  { original := ⟨82186, by norm_num⟩, p := 1051927, hp := Block81920.hp1051927, r := 468844, t := 984082, hrt := by decide, hc1 := Block81920.hc11051927, hpExp := Block81920.hpExp1051927, ht := by decide },
  { original := ⟨82187, by norm_num⟩, p := 1051949, hp := Block81920.hp1051949, r := 321626, t := 453483, hrt := by decide, hc1 := Block81920.hc11051949, hpExp := Block81920.hpExp1051949, ht := by decide },
  { original := ⟨82188, by norm_num⟩, p := 1051957, hp := Block81920.hp1051957, r := 872158, t := 61459, hrt := by decide, hc1 := Block81920.hc11051957, hpExp := Block81920.hpExp1051957, ht := by decide },
  { original := ⟨82189, by norm_num⟩, p := 1051957, hp := Block81920.hp1051957, r := 876767, t := 249622, hrt := by decide, hc1 := Block81920.hc11051957, hpExp := Block81920.hpExp1051957, ht := by decide },
  { original := ⟨82190, by norm_num⟩, p := 1051957, hp := Block81920.hp1051957, r := 936209, t := 740876, hrt := by decide, hc1 := Block81920.hc11051957, hpExp := Block81920.hpExp1051957, ht := by decide },
  { original := ⟨82191, by norm_num⟩, p := 1051961, hp := Block81920.hp1051961, r := 16649, t := 90589, hrt := by decide, hc1 := Block81920.hc11051961, hpExp := Block81920.hpExp1051961, ht := by decide },
  { original := ⟨82192, by norm_num⟩, p := 1051979, hp := Block81920.hp1051979, r := 743616, t := 391906, hrt := by decide, hc1 := Block81920.hc11051979, hpExp := Block81920.hpExp1051979, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime81920 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert81920 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert81920_original : CertSeq 81920 cert81920 := by intro i; fin_cases i <;> rfl

theorem cert81920_rawRoot (i : Fin 256) : rawEval (cert81920 i).p (cert81920 i).r = 0 := by
  exact cert_rawRoot (cert81920 i)

@[simp] theorem prime81920_absNorm (i : Fin 256) :
    (prime81920 i).asIdeal.absNorm = (cert81920 i).p := by
  simp [prime81920]

@[simp] theorem prime81920_inertiaDeg (i : Fin 256) :
    (prime81920 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime81920]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert81920_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert81920_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime81920_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime81920_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
