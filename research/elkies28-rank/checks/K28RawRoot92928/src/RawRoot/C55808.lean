import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block55808
theorem hp692711 : Nat.Prime 692711 := by norm_num
theorem hc1692711 : (K28Cubic.c1 : ZMod 692711) ≠ 0 := by decide
theorem hpExp692711 : ¬ 692711 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 692711 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp692729 : Nat.Prime 692729 := by norm_num
theorem hc1692729 : (K28Cubic.c1 : ZMod 692729) ≠ 0 := by decide
theorem hpExp692729 : ¬ 692729 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 692729 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp692743 : Nat.Prime 692743 := by norm_num
theorem hc1692743 : (K28Cubic.c1 : ZMod 692743) ≠ 0 := by decide
theorem hpExp692743 : ¬ 692743 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 692743 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp692761 : Nat.Prime 692761 := by norm_num
theorem hc1692761 : (K28Cubic.c1 : ZMod 692761) ≠ 0 := by decide
theorem hpExp692761 : ¬ 692761 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 692761 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp692771 : Nat.Prime 692771 := by norm_num
theorem hc1692771 : (K28Cubic.c1 : ZMod 692771) ≠ 0 := by decide
theorem hpExp692771 : ¬ 692771 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 692771 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp692779 : Nat.Prime 692779 := by norm_num
theorem hc1692779 : (K28Cubic.c1 : ZMod 692779) ≠ 0 := by decide
theorem hpExp692779 : ¬ 692779 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 692779 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp692789 : Nat.Prime 692789 := by norm_num
theorem hc1692789 : (K28Cubic.c1 : ZMod 692789) ≠ 0 := by decide
theorem hpExp692789 : ¬ 692789 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 692789 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp692821 : Nat.Prime 692821 := by norm_num
theorem hc1692821 : (K28Cubic.c1 : ZMod 692821) ≠ 0 := by decide
theorem hpExp692821 : ¬ 692821 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 692821 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp692851 : Nat.Prime 692851 := by norm_num
theorem hc1692851 : (K28Cubic.c1 : ZMod 692851) ≠ 0 := by decide
theorem hpExp692851 : ¬ 692851 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 692851 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp692917 : Nat.Prime 692917 := by norm_num
theorem hc1692917 : (K28Cubic.c1 : ZMod 692917) ≠ 0 := by decide
theorem hpExp692917 : ¬ 692917 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 692917 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp692929 : Nat.Prime 692929 := by norm_num
theorem hc1692929 : (K28Cubic.c1 : ZMod 692929) ≠ 0 := by decide
theorem hpExp692929 : ¬ 692929 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 692929 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp692933 : Nat.Prime 692933 := by norm_num
theorem hc1692933 : (K28Cubic.c1 : ZMod 692933) ≠ 0 := by decide
theorem hpExp692933 : ¬ 692933 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 692933 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp692957 : Nat.Prime 692957 := by norm_num
theorem hc1692957 : (K28Cubic.c1 : ZMod 692957) ≠ 0 := by decide
theorem hpExp692957 : ¬ 692957 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 692957 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp692963 : Nat.Prime 692963 := by norm_num
theorem hc1692963 : (K28Cubic.c1 : ZMod 692963) ≠ 0 := by decide
theorem hpExp692963 : ¬ 692963 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 692963 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp693019 : Nat.Prime 693019 := by norm_num
theorem hc1693019 : (K28Cubic.c1 : ZMod 693019) ≠ 0 := by decide
theorem hpExp693019 : ¬ 693019 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 693019 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp693041 : Nat.Prime 693041 := by norm_num
theorem hc1693041 : (K28Cubic.c1 : ZMod 693041) ≠ 0 := by decide
theorem hpExp693041 : ¬ 693041 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 693041 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp693089 : Nat.Prime 693089 := by norm_num
theorem hc1693089 : (K28Cubic.c1 : ZMod 693089) ≠ 0 := by decide
theorem hpExp693089 : ¬ 693089 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 693089 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp693097 : Nat.Prime 693097 := by norm_num
theorem hc1693097 : (K28Cubic.c1 : ZMod 693097) ≠ 0 := by decide
theorem hpExp693097 : ¬ 693097 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 693097 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp693103 : Nat.Prime 693103 := by norm_num
theorem hc1693103 : (K28Cubic.c1 : ZMod 693103) ≠ 0 := by decide
theorem hpExp693103 : ¬ 693103 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 693103 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp693137 : Nat.Prime 693137 := by norm_num
theorem hc1693137 : (K28Cubic.c1 : ZMod 693137) ≠ 0 := by decide
theorem hpExp693137 : ¬ 693137 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 693137 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp693157 : Nat.Prime 693157 := by norm_num
theorem hc1693157 : (K28Cubic.c1 : ZMod 693157) ≠ 0 := by decide
theorem hpExp693157 : ¬ 693157 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 693157 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp693167 : Nat.Prime 693167 := by norm_num
theorem hc1693167 : (K28Cubic.c1 : ZMod 693167) ≠ 0 := by decide
theorem hpExp693167 : ¬ 693167 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 693167 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp693179 : Nat.Prime 693179 := by norm_num
theorem hc1693179 : (K28Cubic.c1 : ZMod 693179) ≠ 0 := by decide
theorem hpExp693179 : ¬ 693179 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 693179 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp693223 : Nat.Prime 693223 := by norm_num
theorem hc1693223 : (K28Cubic.c1 : ZMod 693223) ≠ 0 := by decide
theorem hpExp693223 : ¬ 693223 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 693223 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp693257 : Nat.Prime 693257 := by norm_num
theorem hc1693257 : (K28Cubic.c1 : ZMod 693257) ≠ 0 := by decide
theorem hpExp693257 : ¬ 693257 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 693257 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp693283 : Nat.Prime 693283 := by norm_num
theorem hc1693283 : (K28Cubic.c1 : ZMod 693283) ≠ 0 := by decide
theorem hpExp693283 : ¬ 693283 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 693283 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp693353 : Nat.Prime 693353 := by norm_num
theorem hc1693353 : (K28Cubic.c1 : ZMod 693353) ≠ 0 := by decide
theorem hpExp693353 : ¬ 693353 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 693353 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp693359 : Nat.Prime 693359 := by norm_num
theorem hc1693359 : (K28Cubic.c1 : ZMod 693359) ≠ 0 := by decide
theorem hpExp693359 : ¬ 693359 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 693359 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp693401 : Nat.Prime 693401 := by norm_num
theorem hc1693401 : (K28Cubic.c1 : ZMod 693401) ≠ 0 := by decide
theorem hpExp693401 : ¬ 693401 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 693401 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp693403 : Nat.Prime 693403 := by norm_num
theorem hc1693403 : (K28Cubic.c1 : ZMod 693403) ≠ 0 := by decide
theorem hpExp693403 : ¬ 693403 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 693403 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp693409 : Nat.Prime 693409 := by norm_num
theorem hc1693409 : (K28Cubic.c1 : ZMod 693409) ≠ 0 := by decide
theorem hpExp693409 : ¬ 693409 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 693409 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp693431 : Nat.Prime 693431 := by norm_num
theorem hc1693431 : (K28Cubic.c1 : ZMod 693431) ≠ 0 := by decide
theorem hpExp693431 : ¬ 693431 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 693431 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp693437 : Nat.Prime 693437 := by norm_num
theorem hc1693437 : (K28Cubic.c1 : ZMod 693437) ≠ 0 := by decide
theorem hpExp693437 : ¬ 693437 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 693437 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp693487 : Nat.Prime 693487 := by norm_num
theorem hc1693487 : (K28Cubic.c1 : ZMod 693487) ≠ 0 := by decide
theorem hpExp693487 : ¬ 693487 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 693487 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp693493 : Nat.Prime 693493 := by norm_num
theorem hc1693493 : (K28Cubic.c1 : ZMod 693493) ≠ 0 := by decide
theorem hpExp693493 : ¬ 693493 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 693493 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp693527 : Nat.Prime 693527 := by norm_num
theorem hc1693527 : (K28Cubic.c1 : ZMod 693527) ≠ 0 := by decide
theorem hpExp693527 : ¬ 693527 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 693527 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp693533 : Nat.Prime 693533 := by norm_num
theorem hc1693533 : (K28Cubic.c1 : ZMod 693533) ≠ 0 := by decide
theorem hpExp693533 : ¬ 693533 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 693533 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp693601 : Nat.Prime 693601 := by norm_num
theorem hc1693601 : (K28Cubic.c1 : ZMod 693601) ≠ 0 := by decide
theorem hpExp693601 : ¬ 693601 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 693601 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp693607 : Nat.Prime 693607 := by norm_num
theorem hc1693607 : (K28Cubic.c1 : ZMod 693607) ≠ 0 := by decide
theorem hpExp693607 : ¬ 693607 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 693607 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp693619 : Nat.Prime 693619 := by norm_num
theorem hc1693619 : (K28Cubic.c1 : ZMod 693619) ≠ 0 := by decide
theorem hpExp693619 : ¬ 693619 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 693619 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp693659 : Nat.Prime 693659 := by norm_num
theorem hc1693659 : (K28Cubic.c1 : ZMod 693659) ≠ 0 := by decide
theorem hpExp693659 : ¬ 693659 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 693659 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp693677 : Nat.Prime 693677 := by norm_num
theorem hc1693677 : (K28Cubic.c1 : ZMod 693677) ≠ 0 := by decide
theorem hpExp693677 : ¬ 693677 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 693677 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp693683 : Nat.Prime 693683 := by norm_num
theorem hc1693683 : (K28Cubic.c1 : ZMod 693683) ≠ 0 := by decide
theorem hpExp693683 : ¬ 693683 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 693683 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp693689 : Nat.Prime 693689 := by norm_num
theorem hc1693689 : (K28Cubic.c1 : ZMod 693689) ≠ 0 := by decide
theorem hpExp693689 : ¬ 693689 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 693689 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp693691 : Nat.Prime 693691 := by norm_num
theorem hc1693691 : (K28Cubic.c1 : ZMod 693691) ≠ 0 := by decide
theorem hpExp693691 : ¬ 693691 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 693691 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp693701 : Nat.Prime 693701 := by norm_num
theorem hc1693701 : (K28Cubic.c1 : ZMod 693701) ≠ 0 := by decide
theorem hpExp693701 : ¬ 693701 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 693701 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp693727 : Nat.Prime 693727 := by norm_num
theorem hc1693727 : (K28Cubic.c1 : ZMod 693727) ≠ 0 := by decide
theorem hpExp693727 : ¬ 693727 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 693727 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp693731 : Nat.Prime 693731 := by norm_num
theorem hc1693731 : (K28Cubic.c1 : ZMod 693731) ≠ 0 := by decide
theorem hpExp693731 : ¬ 693731 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 693731 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp693739 : Nat.Prime 693739 := by norm_num
theorem hc1693739 : (K28Cubic.c1 : ZMod 693739) ≠ 0 := by decide
theorem hpExp693739 : ¬ 693739 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 693739 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp693743 : Nat.Prime 693743 := by norm_num
theorem hc1693743 : (K28Cubic.c1 : ZMod 693743) ≠ 0 := by decide
theorem hpExp693743 : ¬ 693743 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 693743 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp693757 : Nat.Prime 693757 := by norm_num
theorem hc1693757 : (K28Cubic.c1 : ZMod 693757) ≠ 0 := by decide
theorem hpExp693757 : ¬ 693757 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 693757 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp693779 : Nat.Prime 693779 := by norm_num
theorem hc1693779 : (K28Cubic.c1 : ZMod 693779) ≠ 0 := by decide
theorem hpExp693779 : ¬ 693779 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 693779 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp693793 : Nat.Prime 693793 := by norm_num
theorem hc1693793 : (K28Cubic.c1 : ZMod 693793) ≠ 0 := by decide
theorem hpExp693793 : ¬ 693793 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 693793 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp693799 : Nat.Prime 693799 := by norm_num
theorem hc1693799 : (K28Cubic.c1 : ZMod 693799) ≠ 0 := by decide
theorem hpExp693799 : ¬ 693799 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 693799 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp693829 : Nat.Prime 693829 := by norm_num
theorem hc1693829 : (K28Cubic.c1 : ZMod 693829) ≠ 0 := by decide
theorem hpExp693829 : ¬ 693829 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 693829 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp693851 : Nat.Prime 693851 := by norm_num
theorem hc1693851 : (K28Cubic.c1 : ZMod 693851) ≠ 0 := by decide
theorem hpExp693851 : ¬ 693851 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 693851 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp693859 : Nat.Prime 693859 := by norm_num
theorem hc1693859 : (K28Cubic.c1 : ZMod 693859) ≠ 0 := by decide
theorem hpExp693859 : ¬ 693859 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 693859 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp693877 : Nat.Prime 693877 := by norm_num
theorem hc1693877 : (K28Cubic.c1 : ZMod 693877) ≠ 0 := by decide
theorem hpExp693877 : ¬ 693877 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 693877 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp693881 : Nat.Prime 693881 := by norm_num
theorem hc1693881 : (K28Cubic.c1 : ZMod 693881) ≠ 0 := by decide
theorem hpExp693881 : ¬ 693881 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 693881 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp693943 : Nat.Prime 693943 := by norm_num
theorem hc1693943 : (K28Cubic.c1 : ZMod 693943) ≠ 0 := by decide
theorem hpExp693943 : ¬ 693943 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 693943 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp693989 : Nat.Prime 693989 := by norm_num
theorem hc1693989 : (K28Cubic.c1 : ZMod 693989) ≠ 0 := by decide
theorem hpExp693989 : ¬ 693989 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 693989 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp694019 : Nat.Prime 694019 := by norm_num
theorem hc1694019 : (K28Cubic.c1 : ZMod 694019) ≠ 0 := by decide
theorem hpExp694019 : ¬ 694019 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 694019 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp694033 : Nat.Prime 694033 := by norm_num
theorem hc1694033 : (K28Cubic.c1 : ZMod 694033) ≠ 0 := by decide
theorem hpExp694033 : ¬ 694033 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 694033 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp694061 : Nat.Prime 694061 := by norm_num
theorem hc1694061 : (K28Cubic.c1 : ZMod 694061) ≠ 0 := by decide
theorem hpExp694061 : ¬ 694061 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 694061 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp694069 : Nat.Prime 694069 := by norm_num
theorem hc1694069 : (K28Cubic.c1 : ZMod 694069) ≠ 0 := by decide
theorem hpExp694069 : ¬ 694069 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 694069 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp694079 : Nat.Prime 694079 := by norm_num
theorem hc1694079 : (K28Cubic.c1 : ZMod 694079) ≠ 0 := by decide
theorem hpExp694079 : ¬ 694079 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 694079 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp694081 : Nat.Prime 694081 := by norm_num
theorem hc1694081 : (K28Cubic.c1 : ZMod 694081) ≠ 0 := by decide
theorem hpExp694081 : ¬ 694081 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 694081 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp694087 : Nat.Prime 694087 := by norm_num
theorem hc1694087 : (K28Cubic.c1 : ZMod 694087) ≠ 0 := by decide
theorem hpExp694087 : ¬ 694087 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 694087 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp694091 : Nat.Prime 694091 := by norm_num
theorem hc1694091 : (K28Cubic.c1 : ZMod 694091) ≠ 0 := by decide
theorem hpExp694091 : ¬ 694091 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 694091 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp694123 : Nat.Prime 694123 := by norm_num
theorem hc1694123 : (K28Cubic.c1 : ZMod 694123) ≠ 0 := by decide
theorem hpExp694123 : ¬ 694123 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 694123 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp694189 : Nat.Prime 694189 := by norm_num
theorem hc1694189 : (K28Cubic.c1 : ZMod 694189) ≠ 0 := by decide
theorem hpExp694189 : ¬ 694189 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 694189 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp694193 : Nat.Prime 694193 := by norm_num
theorem hc1694193 : (K28Cubic.c1 : ZMod 694193) ≠ 0 := by decide
theorem hpExp694193 : ¬ 694193 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 694193 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp694201 : Nat.Prime 694201 := by norm_num
theorem hc1694201 : (K28Cubic.c1 : ZMod 694201) ≠ 0 := by decide
theorem hpExp694201 : ¬ 694201 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 694201 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp694207 : Nat.Prime 694207 := by norm_num
theorem hc1694207 : (K28Cubic.c1 : ZMod 694207) ≠ 0 := by decide
theorem hpExp694207 : ¬ 694207 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 694207 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp694223 : Nat.Prime 694223 := by norm_num
theorem hc1694223 : (K28Cubic.c1 : ZMod 694223) ≠ 0 := by decide
theorem hpExp694223 : ¬ 694223 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 694223 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp694259 : Nat.Prime 694259 := by norm_num
theorem hc1694259 : (K28Cubic.c1 : ZMod 694259) ≠ 0 := by decide
theorem hpExp694259 : ¬ 694259 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 694259 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp694261 : Nat.Prime 694261 := by norm_num
theorem hc1694261 : (K28Cubic.c1 : ZMod 694261) ≠ 0 := by decide
theorem hpExp694261 : ¬ 694261 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 694261 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp694273 : Nat.Prime 694273 := by norm_num
theorem hc1694273 : (K28Cubic.c1 : ZMod 694273) ≠ 0 := by decide
theorem hpExp694273 : ¬ 694273 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 694273 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp694313 : Nat.Prime 694313 := by norm_num
theorem hc1694313 : (K28Cubic.c1 : ZMod 694313) ≠ 0 := by decide
theorem hpExp694313 : ¬ 694313 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 694313 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp694319 : Nat.Prime 694319 := by norm_num
theorem hc1694319 : (K28Cubic.c1 : ZMod 694319) ≠ 0 := by decide
theorem hpExp694319 : ¬ 694319 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 694319 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp694333 : Nat.Prime 694333 := by norm_num
theorem hc1694333 : (K28Cubic.c1 : ZMod 694333) ≠ 0 := by decide
theorem hpExp694333 : ¬ 694333 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 694333 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp694349 : Nat.Prime 694349 := by norm_num
theorem hc1694349 : (K28Cubic.c1 : ZMod 694349) ≠ 0 := by decide
theorem hpExp694349 : ¬ 694349 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 694349 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp694361 : Nat.Prime 694361 := by norm_num
theorem hc1694361 : (K28Cubic.c1 : ZMod 694361) ≠ 0 := by decide
theorem hpExp694361 : ¬ 694361 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 694361 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp694367 : Nat.Prime 694367 := by norm_num
theorem hc1694367 : (K28Cubic.c1 : ZMod 694367) ≠ 0 := by decide
theorem hpExp694367 : ¬ 694367 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 694367 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp694373 : Nat.Prime 694373 := by norm_num
theorem hc1694373 : (K28Cubic.c1 : ZMod 694373) ≠ 0 := by decide
theorem hpExp694373 : ¬ 694373 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 694373 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp694381 : Nat.Prime 694381 := by norm_num
theorem hc1694381 : (K28Cubic.c1 : ZMod 694381) ≠ 0 := by decide
theorem hpExp694381 : ¬ 694381 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 694381 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp694387 : Nat.Prime 694387 := by norm_num
theorem hc1694387 : (K28Cubic.c1 : ZMod 694387) ≠ 0 := by decide
theorem hpExp694387 : ¬ 694387 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 694387 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp694391 : Nat.Prime 694391 := by norm_num
theorem hc1694391 : (K28Cubic.c1 : ZMod 694391) ≠ 0 := by decide
theorem hpExp694391 : ¬ 694391 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 694391 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp694409 : Nat.Prime 694409 := by norm_num
theorem hc1694409 : (K28Cubic.c1 : ZMod 694409) ≠ 0 := by decide
theorem hpExp694409 : ¬ 694409 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 694409 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp694457 : Nat.Prime 694457 := by norm_num
theorem hc1694457 : (K28Cubic.c1 : ZMod 694457) ≠ 0 := by decide
theorem hpExp694457 : ¬ 694457 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 694457 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp694481 : Nat.Prime 694481 := by norm_num
theorem hc1694481 : (K28Cubic.c1 : ZMod 694481) ≠ 0 := by decide
theorem hpExp694481 : ¬ 694481 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 694481 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp694483 : Nat.Prime 694483 := by norm_num
theorem hc1694483 : (K28Cubic.c1 : ZMod 694483) ≠ 0 := by decide
theorem hpExp694483 : ¬ 694483 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 694483 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp694487 : Nat.Prime 694487 := by norm_num
theorem hc1694487 : (K28Cubic.c1 : ZMod 694487) ≠ 0 := by decide
theorem hpExp694487 : ¬ 694487 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 694487 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp694511 : Nat.Prime 694511 := by norm_num
theorem hc1694511 : (K28Cubic.c1 : ZMod 694511) ≠ 0 := by decide
theorem hpExp694511 : ¬ 694511 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 694511 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp694513 : Nat.Prime 694513 := by norm_num
theorem hc1694513 : (K28Cubic.c1 : ZMod 694513) ≠ 0 := by decide
theorem hpExp694513 : ¬ 694513 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 694513 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp694541 : Nat.Prime 694541 := by norm_num
theorem hc1694541 : (K28Cubic.c1 : ZMod 694541) ≠ 0 := by decide
theorem hpExp694541 : ¬ 694541 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 694541 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp694549 : Nat.Prime 694549 := by norm_num
theorem hc1694549 : (K28Cubic.c1 : ZMod 694549) ≠ 0 := by decide
theorem hpExp694549 : ¬ 694549 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 694549 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp694567 : Nat.Prime 694567 := by norm_num
theorem hc1694567 : (K28Cubic.c1 : ZMod 694567) ≠ 0 := by decide
theorem hpExp694567 : ¬ 694567 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 694567 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp694571 : Nat.Prime 694571 := by norm_num
theorem hc1694571 : (K28Cubic.c1 : ZMod 694571) ≠ 0 := by decide
theorem hpExp694571 : ¬ 694571 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 694571 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp694591 : Nat.Prime 694591 := by norm_num
theorem hc1694591 : (K28Cubic.c1 : ZMod 694591) ≠ 0 := by decide
theorem hpExp694591 : ¬ 694591 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 694591 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp694597 : Nat.Prime 694597 := by norm_num
theorem hc1694597 : (K28Cubic.c1 : ZMod 694597) ≠ 0 := by decide
theorem hpExp694597 : ¬ 694597 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 694597 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp694609 : Nat.Prime 694609 := by norm_num
theorem hc1694609 : (K28Cubic.c1 : ZMod 694609) ≠ 0 := by decide
theorem hpExp694609 : ¬ 694609 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 694609 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp694619 : Nat.Prime 694619 := by norm_num
theorem hc1694619 : (K28Cubic.c1 : ZMod 694619) ≠ 0 := by decide
theorem hpExp694619 : ¬ 694619 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 694619 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp694633 : Nat.Prime 694633 := by norm_num
theorem hc1694633 : (K28Cubic.c1 : ZMod 694633) ≠ 0 := by decide
theorem hpExp694633 : ¬ 694633 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 694633 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp694649 : Nat.Prime 694649 := by norm_num
theorem hc1694649 : (K28Cubic.c1 : ZMod 694649) ≠ 0 := by decide
theorem hpExp694649 : ¬ 694649 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 694649 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp694651 : Nat.Prime 694651 := by norm_num
theorem hc1694651 : (K28Cubic.c1 : ZMod 694651) ≠ 0 := by decide
theorem hpExp694651 : ¬ 694651 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 694651 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp694717 : Nat.Prime 694717 := by norm_num
theorem hc1694717 : (K28Cubic.c1 : ZMod 694717) ≠ 0 := by decide
theorem hpExp694717 : ¬ 694717 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 694717 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp694721 : Nat.Prime 694721 := by norm_num
theorem hc1694721 : (K28Cubic.c1 : ZMod 694721) ≠ 0 := by decide
theorem hpExp694721 : ¬ 694721 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 694721 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp694763 : Nat.Prime 694763 := by norm_num
theorem hc1694763 : (K28Cubic.c1 : ZMod 694763) ≠ 0 := by decide
theorem hpExp694763 : ¬ 694763 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 694763 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp694781 : Nat.Prime 694781 := by norm_num
theorem hc1694781 : (K28Cubic.c1 : ZMod 694781) ≠ 0 := by decide
theorem hpExp694781 : ¬ 694781 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 694781 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp694783 : Nat.Prime 694783 := by norm_num
theorem hc1694783 : (K28Cubic.c1 : ZMod 694783) ≠ 0 := by decide
theorem hpExp694783 : ¬ 694783 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 694783 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp694789 : Nat.Prime 694789 := by norm_num
theorem hc1694789 : (K28Cubic.c1 : ZMod 694789) ≠ 0 := by decide
theorem hpExp694789 : ¬ 694789 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 694789 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp694829 : Nat.Prime 694829 := by norm_num
theorem hc1694829 : (K28Cubic.c1 : ZMod 694829) ≠ 0 := by decide
theorem hpExp694829 : ¬ 694829 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 694829 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp694831 : Nat.Prime 694831 := by norm_num
theorem hc1694831 : (K28Cubic.c1 : ZMod 694831) ≠ 0 := by decide
theorem hpExp694831 : ¬ 694831 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 694831 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp694867 : Nat.Prime 694867 := by norm_num
theorem hc1694867 : (K28Cubic.c1 : ZMod 694867) ≠ 0 := by decide
theorem hpExp694867 : ¬ 694867 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 694867 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp694871 : Nat.Prime 694871 := by norm_num
theorem hc1694871 : (K28Cubic.c1 : ZMod 694871) ≠ 0 := by decide
theorem hpExp694871 : ¬ 694871 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 694871 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp694879 : Nat.Prime 694879 := by norm_num
theorem hc1694879 : (K28Cubic.c1 : ZMod 694879) ≠ 0 := by decide
theorem hpExp694879 : ¬ 694879 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 694879 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp694951 : Nat.Prime 694951 := by norm_num
theorem hc1694951 : (K28Cubic.c1 : ZMod 694951) ≠ 0 := by decide
theorem hpExp694951 : ¬ 694951 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 694951 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp694957 : Nat.Prime 694957 := by norm_num
theorem hc1694957 : (K28Cubic.c1 : ZMod 694957) ≠ 0 := by decide
theorem hpExp694957 : ¬ 694957 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 694957 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp694997 : Nat.Prime 694997 := by norm_num
theorem hc1694997 : (K28Cubic.c1 : ZMod 694997) ≠ 0 := by decide
theorem hpExp694997 : ¬ 694997 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 694997 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp694999 : Nat.Prime 694999 := by norm_num
theorem hc1694999 : (K28Cubic.c1 : ZMod 694999) ≠ 0 := by decide
theorem hpExp694999 : ¬ 694999 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 694999 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp695003 : Nat.Prime 695003 := by norm_num
theorem hc1695003 : (K28Cubic.c1 : ZMod 695003) ≠ 0 := by decide
theorem hpExp695003 : ¬ 695003 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 695003 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp695017 : Nat.Prime 695017 := by norm_num
theorem hc1695017 : (K28Cubic.c1 : ZMod 695017) ≠ 0 := by decide
theorem hpExp695017 : ¬ 695017 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 695017 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp695021 : Nat.Prime 695021 := by norm_num
theorem hc1695021 : (K28Cubic.c1 : ZMod 695021) ≠ 0 := by decide
theorem hpExp695021 : ¬ 695021 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 695021 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp695059 : Nat.Prime 695059 := by norm_num
theorem hc1695059 : (K28Cubic.c1 : ZMod 695059) ≠ 0 := by decide
theorem hpExp695059 : ¬ 695059 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 695059 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp695069 : Nat.Prime 695069 := by norm_num
theorem hc1695069 : (K28Cubic.c1 : ZMod 695069) ≠ 0 := by decide
theorem hpExp695069 : ¬ 695069 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 695069 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp695081 : Nat.Prime 695081 := by norm_num
theorem hc1695081 : (K28Cubic.c1 : ZMod 695081) ≠ 0 := by decide
theorem hpExp695081 : ¬ 695081 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 695081 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp695087 : Nat.Prime 695087 := by norm_num
theorem hc1695087 : (K28Cubic.c1 : ZMod 695087) ≠ 0 := by decide
theorem hpExp695087 : ¬ 695087 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 695087 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp695089 : Nat.Prime 695089 := by norm_num
theorem hc1695089 : (K28Cubic.c1 : ZMod 695089) ≠ 0 := by decide
theorem hpExp695089 : ¬ 695089 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 695089 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp695111 : Nat.Prime 695111 := by norm_num
theorem hc1695111 : (K28Cubic.c1 : ZMod 695111) ≠ 0 := by decide
theorem hpExp695111 : ¬ 695111 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 695111 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp695131 : Nat.Prime 695131 := by norm_num
theorem hc1695131 : (K28Cubic.c1 : ZMod 695131) ≠ 0 := by decide
theorem hpExp695131 : ¬ 695131 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 695131 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp695141 : Nat.Prime 695141 := by norm_num
theorem hc1695141 : (K28Cubic.c1 : ZMod 695141) ≠ 0 := by decide
theorem hpExp695141 : ¬ 695141 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 695141 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp695171 : Nat.Prime 695171 := by norm_num
theorem hc1695171 : (K28Cubic.c1 : ZMod 695171) ≠ 0 := by decide
theorem hpExp695171 : ¬ 695171 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 695171 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp695207 : Nat.Prime 695207 := by norm_num
theorem hc1695207 : (K28Cubic.c1 : ZMod 695207) ≠ 0 := by decide
theorem hpExp695207 : ¬ 695207 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 695207 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp695239 : Nat.Prime 695239 := by norm_num
theorem hc1695239 : (K28Cubic.c1 : ZMod 695239) ≠ 0 := by decide
theorem hpExp695239 : ¬ 695239 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 695239 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp695263 : Nat.Prime 695263 := by norm_num
theorem hc1695263 : (K28Cubic.c1 : ZMod 695263) ≠ 0 := by decide
theorem hpExp695263 : ¬ 695263 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 695263 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp695269 : Nat.Prime 695269 := by norm_num
theorem hc1695269 : (K28Cubic.c1 : ZMod 695269) ≠ 0 := by decide
theorem hpExp695269 : ¬ 695269 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 695269 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp695281 : Nat.Prime 695281 := by norm_num
theorem hc1695281 : (K28Cubic.c1 : ZMod 695281) ≠ 0 := by decide
theorem hpExp695281 : ¬ 695281 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 695281 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp695297 : Nat.Prime 695297 := by norm_num
theorem hc1695297 : (K28Cubic.c1 : ZMod 695297) ≠ 0 := by decide
theorem hpExp695297 : ¬ 695297 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 695297 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp695309 : Nat.Prime 695309 := by norm_num
theorem hc1695309 : (K28Cubic.c1 : ZMod 695309) ≠ 0 := by decide
theorem hpExp695309 : ¬ 695309 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 695309 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp695323 : Nat.Prime 695323 := by norm_num
theorem hc1695323 : (K28Cubic.c1 : ZMod 695323) ≠ 0 := by decide
theorem hpExp695323 : ¬ 695323 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 695323 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp695329 : Nat.Prime 695329 := by norm_num
theorem hc1695329 : (K28Cubic.c1 : ZMod 695329) ≠ 0 := by decide
theorem hpExp695329 : ¬ 695329 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 695329 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp695347 : Nat.Prime 695347 := by norm_num
theorem hc1695347 : (K28Cubic.c1 : ZMod 695347) ≠ 0 := by decide
theorem hpExp695347 : ¬ 695347 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 695347 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp695369 : Nat.Prime 695369 := by norm_num
theorem hc1695369 : (K28Cubic.c1 : ZMod 695369) ≠ 0 := by decide
theorem hpExp695369 : ¬ 695369 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 695369 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp695371 : Nat.Prime 695371 := by norm_num
theorem hc1695371 : (K28Cubic.c1 : ZMod 695371) ≠ 0 := by decide
theorem hpExp695371 : ¬ 695371 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 695371 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp695377 : Nat.Prime 695377 := by norm_num
theorem hc1695377 : (K28Cubic.c1 : ZMod 695377) ≠ 0 := by decide
theorem hpExp695377 : ¬ 695377 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 695377 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp695389 : Nat.Prime 695389 := by norm_num
theorem hc1695389 : (K28Cubic.c1 : ZMod 695389) ≠ 0 := by decide
theorem hpExp695389 : ¬ 695389 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 695389 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp695407 : Nat.Prime 695407 := by norm_num
theorem hc1695407 : (K28Cubic.c1 : ZMod 695407) ≠ 0 := by decide
theorem hpExp695407 : ¬ 695407 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 695407 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp695411 : Nat.Prime 695411 := by norm_num
theorem hc1695411 : (K28Cubic.c1 : ZMod 695411) ≠ 0 := by decide
theorem hpExp695411 : ¬ 695411 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 695411 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp695441 : Nat.Prime 695441 := by norm_num
theorem hc1695441 : (K28Cubic.c1 : ZMod 695441) ≠ 0 := by decide
theorem hpExp695441 : ¬ 695441 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 695441 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp695447 : Nat.Prime 695447 := by norm_num
theorem hc1695447 : (K28Cubic.c1 : ZMod 695447) ≠ 0 := by decide
theorem hpExp695447 : ¬ 695447 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 695447 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp695503 : Nat.Prime 695503 := by norm_num
theorem hc1695503 : (K28Cubic.c1 : ZMod 695503) ≠ 0 := by decide
theorem hpExp695503 : ¬ 695503 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 695503 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp695509 : Nat.Prime 695509 := by norm_num
theorem hc1695509 : (K28Cubic.c1 : ZMod 695509) ≠ 0 := by decide
theorem hpExp695509 : ¬ 695509 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 695509 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp695573 : Nat.Prime 695573 := by norm_num
theorem hc1695573 : (K28Cubic.c1 : ZMod 695573) ≠ 0 := by decide
theorem hpExp695573 : ¬ 695573 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 695573 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp695593 : Nat.Prime 695593 := by norm_num
theorem hc1695593 : (K28Cubic.c1 : ZMod 695593) ≠ 0 := by decide
theorem hpExp695593 : ¬ 695593 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 695593 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp695599 : Nat.Prime 695599 := by norm_num
theorem hc1695599 : (K28Cubic.c1 : ZMod 695599) ≠ 0 := by decide
theorem hpExp695599 : ¬ 695599 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 695599 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp695603 : Nat.Prime 695603 := by norm_num
theorem hc1695603 : (K28Cubic.c1 : ZMod 695603) ≠ 0 := by decide
theorem hpExp695603 : ¬ 695603 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 695603 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp695627 : Nat.Prime 695627 := by norm_num
theorem hc1695627 : (K28Cubic.c1 : ZMod 695627) ≠ 0 := by decide
theorem hpExp695627 : ¬ 695627 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 695627 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp695641 : Nat.Prime 695641 := by norm_num
theorem hc1695641 : (K28Cubic.c1 : ZMod 695641) ≠ 0 := by decide
theorem hpExp695641 : ¬ 695641 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 695641 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp695659 : Nat.Prime 695659 := by norm_num
theorem hc1695659 : (K28Cubic.c1 : ZMod 695659) ≠ 0 := by decide
theorem hpExp695659 : ¬ 695659 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 695659 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp695663 : Nat.Prime 695663 := by norm_num
theorem hc1695663 : (K28Cubic.c1 : ZMod 695663) ≠ 0 := by decide
theorem hpExp695663 : ¬ 695663 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 695663 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp695719 : Nat.Prime 695719 := by norm_num
theorem hc1695719 : (K28Cubic.c1 : ZMod 695719) ≠ 0 := by decide
theorem hpExp695719 : ¬ 695719 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 695719 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp695777 : Nat.Prime 695777 := by norm_num
theorem hc1695777 : (K28Cubic.c1 : ZMod 695777) ≠ 0 := by decide
theorem hpExp695777 : ¬ 695777 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 695777 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp695791 : Nat.Prime 695791 := by norm_num
theorem hc1695791 : (K28Cubic.c1 : ZMod 695791) ≠ 0 := by decide
theorem hpExp695791 : ¬ 695791 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 695791 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp695801 : Nat.Prime 695801 := by norm_num
theorem hc1695801 : (K28Cubic.c1 : ZMod 695801) ≠ 0 := by decide
theorem hpExp695801 : ¬ 695801 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 695801 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp695839 : Nat.Prime 695839 := by norm_num
theorem hc1695839 : (K28Cubic.c1 : ZMod 695839) ≠ 0 := by decide
theorem hpExp695839 : ¬ 695839 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 695839 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp695873 : Nat.Prime 695873 := by norm_num
theorem hc1695873 : (K28Cubic.c1 : ZMod 695873) ≠ 0 := by decide
theorem hpExp695873 : ¬ 695873 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 695873 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp695879 : Nat.Prime 695879 := by norm_num
theorem hc1695879 : (K28Cubic.c1 : ZMod 695879) ≠ 0 := by decide
theorem hpExp695879 : ¬ 695879 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 695879 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp695881 : Nat.Prime 695881 := by norm_num
theorem hc1695881 : (K28Cubic.c1 : ZMod 695881) ≠ 0 := by decide
theorem hpExp695881 : ¬ 695881 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 695881 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp695899 : Nat.Prime 695899 := by norm_num
theorem hc1695899 : (K28Cubic.c1 : ZMod 695899) ≠ 0 := by decide
theorem hpExp695899 : ¬ 695899 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 695899 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp695927 : Nat.Prime 695927 := by norm_num
theorem hc1695927 : (K28Cubic.c1 : ZMod 695927) ≠ 0 := by decide
theorem hpExp695927 : ¬ 695927 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 695927 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp695939 : Nat.Prime 695939 := by norm_num
theorem hc1695939 : (K28Cubic.c1 : ZMod 695939) ≠ 0 := by decide
theorem hpExp695939 : ¬ 695939 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 695939 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp695999 : Nat.Prime 695999 := by norm_num
theorem hc1695999 : (K28Cubic.c1 : ZMod 695999) ≠ 0 := by decide
theorem hpExp695999 : ¬ 695999 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 695999 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp696019 : Nat.Prime 696019 := by norm_num
theorem hc1696019 : (K28Cubic.c1 : ZMod 696019) ≠ 0 := by decide
theorem hpExp696019 : ¬ 696019 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 696019 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp696061 : Nat.Prime 696061 := by norm_num
theorem hc1696061 : (K28Cubic.c1 : ZMod 696061) ≠ 0 := by decide
theorem hpExp696061 : ¬ 696061 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 696061 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp696077 : Nat.Prime 696077 := by norm_num
theorem hc1696077 : (K28Cubic.c1 : ZMod 696077) ≠ 0 := by decide
theorem hpExp696077 : ¬ 696077 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 696077 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block55808

/-- Raw-root certificates 55808 through 56063; original columns are stored explicitly. -/
def cert55808 : Fin 256 → RootCert := ![
  { original := ⟨55825, by norm_num⟩, p := 692711, hp := Block55808.hp692711, r := 548175, t := 17635, hrt := by decide, hc1 := Block55808.hc1692711, hpExp := Block55808.hpExp692711, ht := by decide },
  { original := ⟨55826, by norm_num⟩, p := 692729, hp := Block55808.hp692729, r := 305380, t := 382798, hrt := by decide, hc1 := Block55808.hc1692729, hpExp := Block55808.hpExp692729, ht := by decide },
  { original := ⟨55827, by norm_num⟩, p := 692743, hp := Block55808.hp692743, r := 260990, t := 287901, hrt := by decide, hc1 := Block55808.hc1692743, hpExp := Block55808.hpExp692743, ht := by decide },
  { original := ⟨55828, by norm_num⟩, p := 692761, hp := Block55808.hp692761, r := 285798, t := 548131, hrt := by decide, hc1 := Block55808.hc1692761, hpExp := Block55808.hpExp692761, ht := by decide },
  { original := ⟨55829, by norm_num⟩, p := 692771, hp := Block55808.hp692771, r := 61143, t := 415287, hrt := by decide, hc1 := Block55808.hc1692771, hpExp := Block55808.hpExp692771, ht := by decide },
  { original := ⟨55830, by norm_num⟩, p := 692779, hp := Block55808.hp692779, r := 46226, t := 445373, hrt := by decide, hc1 := Block55808.hc1692779, hpExp := Block55808.hpExp692779, ht := by decide },
  { original := ⟨55831, by norm_num⟩, p := 692789, hp := Block55808.hp692789, r := 417763, t := 58128, hrt := by decide, hc1 := Block55808.hc1692789, hpExp := Block55808.hpExp692789, ht := by decide },
  { original := ⟨55832, by norm_num⟩, p := 692821, hp := Block55808.hp692821, r := 100640, t := 412589, hrt := by decide, hc1 := Block55808.hc1692821, hpExp := Block55808.hpExp692821, ht := by decide },
  { original := ⟨55833, by norm_num⟩, p := 692821, hp := Block55808.hp692821, r := 273156, t := 812, hrt := by decide, hc1 := Block55808.hc1692821, hpExp := Block55808.hpExp692821, ht := by decide },
  { original := ⟨55834, by norm_num⟩, p := 692821, hp := Block55808.hp692821, r := 333037, t := 279420, hrt := by decide, hc1 := Block55808.hc1692821, hpExp := Block55808.hpExp692821, ht := by decide },
  { original := ⟨55835, by norm_num⟩, p := 692851, hp := Block55808.hp692851, r := 82390, t := 439826, hrt := by decide, hc1 := Block55808.hc1692851, hpExp := Block55808.hpExp692851, ht := by decide },
  { original := ⟨55836, by norm_num⟩, p := 692851, hp := Block55808.hp692851, r := 269405, t := 505914, hrt := by decide, hc1 := Block55808.hc1692851, hpExp := Block55808.hpExp692851, ht := by decide },
  { original := ⟨55837, by norm_num⟩, p := 692851, hp := Block55808.hp692851, r := 305450, t := 439962, hrt := by decide, hc1 := Block55808.hc1692851, hpExp := Block55808.hpExp692851, ht := by decide },
  { original := ⟨55838, by norm_num⟩, p := 692917, hp := Block55808.hp692917, r := 67118, t := 678674, hrt := by decide, hc1 := Block55808.hc1692917, hpExp := Block55808.hpExp692917, ht := by decide },
  { original := ⟨55839, by norm_num⟩, p := 692917, hp := Block55808.hp692917, r := 152207, t := 404817, hrt := by decide, hc1 := Block55808.hc1692917, hpExp := Block55808.hpExp692917, ht := by decide },
  { original := ⟨55840, by norm_num⟩, p := 692917, hp := Block55808.hp692917, r := 628605, t := 302343, hrt := by decide, hc1 := Block55808.hc1692917, hpExp := Block55808.hpExp692917, ht := by decide },
  { original := ⟨55841, by norm_num⟩, p := 692929, hp := Block55808.hp692929, r := 420958, t := 198898, hrt := by decide, hc1 := Block55808.hc1692929, hpExp := Block55808.hpExp692929, ht := by decide },
  { original := ⟨55842, by norm_num⟩, p := 692933, hp := Block55808.hp692933, r := 276683, t := 573416, hrt := by decide, hc1 := Block55808.hc1692933, hpExp := Block55808.hpExp692933, ht := by decide },
  { original := ⟨55843, by norm_num⟩, p := 692957, hp := Block55808.hp692957, r := 591985, t := 423428, hrt := by decide, hc1 := Block55808.hc1692957, hpExp := Block55808.hpExp692957, ht := by decide },
  { original := ⟨55844, by norm_num⟩, p := 692963, hp := Block55808.hp692963, r := 361413, t := 249363, hrt := by decide, hc1 := Block55808.hc1692963, hpExp := Block55808.hpExp692963, ht := by decide },
  { original := ⟨55845, by norm_num⟩, p := 693019, hp := Block55808.hp693019, r := 195961, t := 162220, hrt := by decide, hc1 := Block55808.hc1693019, hpExp := Block55808.hpExp693019, ht := by decide },
  { original := ⟨55846, by norm_num⟩, p := 693041, hp := Block55808.hp693041, r := 362837, t := 301853, hrt := by decide, hc1 := Block55808.hc1693041, hpExp := Block55808.hpExp693041, ht := by decide },
  { original := ⟨55847, by norm_num⟩, p := 693089, hp := Block55808.hp693089, r := 262639, t := 257486, hrt := by decide, hc1 := Block55808.hc1693089, hpExp := Block55808.hpExp693089, ht := by decide },
  { original := ⟨55848, by norm_num⟩, p := 693097, hp := Block55808.hp693097, r := 189994, t := 139758, hrt := by decide, hc1 := Block55808.hc1693097, hpExp := Block55808.hpExp693097, ht := by decide },
  { original := ⟨55849, by norm_num⟩, p := 693097, hp := Block55808.hp693097, r := 282008, t := 252724, hrt := by decide, hc1 := Block55808.hc1693097, hpExp := Block55808.hpExp693097, ht := by decide },
  { original := ⟨55850, by norm_num⟩, p := 693097, hp := Block55808.hp693097, r := 446057, t := 300615, hrt := by decide, hc1 := Block55808.hc1693097, hpExp := Block55808.hpExp693097, ht := by decide },
  { original := ⟨55851, by norm_num⟩, p := 693103, hp := Block55808.hp693103, r := 334717, t := 515353, hrt := by decide, hc1 := Block55808.hc1693103, hpExp := Block55808.hpExp693103, ht := by decide },
  { original := ⟨55852, by norm_num⟩, p := 693137, hp := Block55808.hp693137, r := 283859, t := 482627, hrt := by decide, hc1 := Block55808.hc1693137, hpExp := Block55808.hpExp693137, ht := by decide },
  { original := ⟨55853, by norm_num⟩, p := 693157, hp := Block55808.hp693157, r := 290737, t := 152927, hrt := by decide, hc1 := Block55808.hc1693157, hpExp := Block55808.hpExp693157, ht := by decide },
  { original := ⟨55854, by norm_num⟩, p := 693167, hp := Block55808.hp693167, r := 477855, t := 688687, hrt := by decide, hc1 := Block55808.hc1693167, hpExp := Block55808.hpExp693167, ht := by decide },
  { original := ⟨55855, by norm_num⟩, p := 693179, hp := Block55808.hp693179, r := 641608, t := 314740, hrt := by decide, hc1 := Block55808.hc1693179, hpExp := Block55808.hpExp693179, ht := by decide },
  { original := ⟨55856, by norm_num⟩, p := 693223, hp := Block55808.hp693223, r := 356037, t := 477049, hrt := by decide, hc1 := Block55808.hc1693223, hpExp := Block55808.hpExp693223, ht := by decide },
  { original := ⟨55857, by norm_num⟩, p := 693257, hp := Block55808.hp693257, r := 110641, t := 382129, hrt := by decide, hc1 := Block55808.hc1693257, hpExp := Block55808.hpExp693257, ht := by decide },
  { original := ⟨55858, by norm_num⟩, p := 693283, hp := Block55808.hp693283, r := 469004, t := 430131, hrt := by decide, hc1 := Block55808.hc1693283, hpExp := Block55808.hpExp693283, ht := by decide },
  { original := ⟨55859, by norm_num⟩, p := 693283, hp := Block55808.hp693283, r := 554586, t := 126056, hrt := by decide, hc1 := Block55808.hc1693283, hpExp := Block55808.hpExp693283, ht := by decide },
  { original := ⟨55860, by norm_num⟩, p := 693283, hp := Block55808.hp693283, r := 689155, t := 137096, hrt := by decide, hc1 := Block55808.hc1693283, hpExp := Block55808.hpExp693283, ht := by decide },
  { original := ⟨55861, by norm_num⟩, p := 693353, hp := Block55808.hp693353, r := 414522, t := 485493, hrt := by decide, hc1 := Block55808.hc1693353, hpExp := Block55808.hpExp693353, ht := by decide },
  { original := ⟨55862, by norm_num⟩, p := 693359, hp := Block55808.hp693359, r := 549799, t := 96349, hrt := by decide, hc1 := Block55808.hc1693359, hpExp := Block55808.hpExp693359, ht := by decide },
  { original := ⟨55863, by norm_num⟩, p := 693401, hp := Block55808.hp693401, r := 287875, t := 686491, hrt := by decide, hc1 := Block55808.hc1693401, hpExp := Block55808.hpExp693401, ht := by decide },
  { original := ⟨55864, by norm_num⟩, p := 693403, hp := Block55808.hp693403, r := 490415, t := 14774, hrt := by decide, hc1 := Block55808.hc1693403, hpExp := Block55808.hpExp693403, ht := by decide },
  { original := ⟨55865, by norm_num⟩, p := 693409, hp := Block55808.hp693409, r := 94798, t := 10986, hrt := by decide, hc1 := Block55808.hc1693409, hpExp := Block55808.hpExp693409, ht := by decide },
  { original := ⟨55866, by norm_num⟩, p := 693431, hp := Block55808.hp693431, r := 429567, t := 536187, hrt := by decide, hc1 := Block55808.hc1693431, hpExp := Block55808.hpExp693431, ht := by decide },
  { original := ⟨55867, by norm_num⟩, p := 693437, hp := Block55808.hp693437, r := 266879, t := 439123, hrt := by decide, hc1 := Block55808.hc1693437, hpExp := Block55808.hpExp693437, ht := by decide },
  { original := ⟨55868, by norm_num⟩, p := 693487, hp := Block55808.hp693487, r := 684657, t := 254199, hrt := by decide, hc1 := Block55808.hc1693487, hpExp := Block55808.hpExp693487, ht := by decide },
  { original := ⟨55869, by norm_num⟩, p := 693493, hp := Block55808.hp693493, r := 547047, t := 74044, hrt := by decide, hc1 := Block55808.hc1693493, hpExp := Block55808.hpExp693493, ht := by decide },
  { original := ⟨55870, by norm_num⟩, p := 693527, hp := Block55808.hp693527, r := 244497, t := 250235, hrt := by decide, hc1 := Block55808.hc1693527, hpExp := Block55808.hpExp693527, ht := by decide },
  { original := ⟨55871, by norm_num⟩, p := 693533, hp := Block55808.hp693533, r := 223138, t := 185659, hrt := by decide, hc1 := Block55808.hc1693533, hpExp := Block55808.hpExp693533, ht := by decide },
  { original := ⟨55872, by norm_num⟩, p := 693601, hp := Block55808.hp693601, r := 214511, t := 577379, hrt := by decide, hc1 := Block55808.hc1693601, hpExp := Block55808.hpExp693601, ht := by decide },
  { original := ⟨55873, by norm_num⟩, p := 693607, hp := Block55808.hp693607, r := 600905, t := 148318, hrt := by decide, hc1 := Block55808.hc1693607, hpExp := Block55808.hpExp693607, ht := by decide },
  { original := ⟨55874, by norm_num⟩, p := 693607, hp := Block55808.hp693607, r := 651711, t := 436112, hrt := by decide, hc1 := Block55808.hc1693607, hpExp := Block55808.hpExp693607, ht := by decide },
  { original := ⟨55875, by norm_num⟩, p := 693607, hp := Block55808.hp693607, r := 654763, t := 109177, hrt := by decide, hc1 := Block55808.hc1693607, hpExp := Block55808.hpExp693607, ht := by decide },
  { original := ⟨55876, by norm_num⟩, p := 693619, hp := Block55808.hp693619, r := 502114, t := 229146, hrt := by decide, hc1 := Block55808.hc1693619, hpExp := Block55808.hpExp693619, ht := by decide },
  { original := ⟨55877, by norm_num⟩, p := 693659, hp := Block55808.hp693659, r := 512687, t := 584235, hrt := by decide, hc1 := Block55808.hc1693659, hpExp := Block55808.hpExp693659, ht := by decide },
  { original := ⟨55878, by norm_num⟩, p := 693677, hp := Block55808.hp693677, r := 601212, t := 104245, hrt := by decide, hc1 := Block55808.hc1693677, hpExp := Block55808.hpExp693677, ht := by decide },
  { original := ⟨55879, by norm_num⟩, p := 693683, hp := Block55808.hp693683, r := 93068, t := 499649, hrt := by decide, hc1 := Block55808.hc1693683, hpExp := Block55808.hpExp693683, ht := by decide },
  { original := ⟨55880, by norm_num⟩, p := 693689, hp := Block55808.hp693689, r := 212285, t := 320826, hrt := by decide, hc1 := Block55808.hc1693689, hpExp := Block55808.hpExp693689, ht := by decide },
  { original := ⟨55881, by norm_num⟩, p := 693691, hp := Block55808.hp693691, r := 380194, t := 439288, hrt := by decide, hc1 := Block55808.hc1693691, hpExp := Block55808.hpExp693691, ht := by decide },
  { original := ⟨55882, by norm_num⟩, p := 693701, hp := Block55808.hp693701, r := 299129, t := 410833, hrt := by decide, hc1 := Block55808.hc1693701, hpExp := Block55808.hpExp693701, ht := by decide },
  { original := ⟨55883, by norm_num⟩, p := 693701, hp := Block55808.hp693701, r := 436095, t := 257254, hrt := by decide, hc1 := Block55808.hc1693701, hpExp := Block55808.hpExp693701, ht := by decide },
  { original := ⟨55884, by norm_num⟩, p := 693701, hp := Block55808.hp693701, r := 471903, t := 25614, hrt := by decide, hc1 := Block55808.hc1693701, hpExp := Block55808.hpExp693701, ht := by decide },
  { original := ⟨55885, by norm_num⟩, p := 693727, hp := Block55808.hp693727, r := 135721, t := 178073, hrt := by decide, hc1 := Block55808.hc1693727, hpExp := Block55808.hpExp693727, ht := by decide },
  { original := ⟨55886, by norm_num⟩, p := 693727, hp := Block55808.hp693727, r := 318750, t := 111917, hrt := by decide, hc1 := Block55808.hc1693727, hpExp := Block55808.hpExp693727, ht := by decide },
  { original := ⟨55887, by norm_num⟩, p := 693727, hp := Block55808.hp693727, r := 690045, t := 403737, hrt := by decide, hc1 := Block55808.hc1693727, hpExp := Block55808.hpExp693727, ht := by decide },
  { original := ⟨55888, by norm_num⟩, p := 693731, hp := Block55808.hp693731, r := 3061, t := 689673, hrt := by decide, hc1 := Block55808.hc1693731, hpExp := Block55808.hpExp693731, ht := by decide },
  { original := ⟨55889, by norm_num⟩, p := 693739, hp := Block55808.hp693739, r := 3350, t := 283436, hrt := by decide, hc1 := Block55808.hc1693739, hpExp := Block55808.hpExp693739, ht := by decide },
  { original := ⟨55890, by norm_num⟩, p := 693739, hp := Block55808.hp693739, r := 400598, t := 603972, hrt := by decide, hc1 := Block55808.hc1693739, hpExp := Block55808.hpExp693739, ht := by decide },
  { original := ⟨55891, by norm_num⟩, p := 693739, hp := Block55808.hp693739, r := 670028, t := 500070, hrt := by decide, hc1 := Block55808.hc1693739, hpExp := Block55808.hpExp693739, ht := by decide },
  { original := ⟨55892, by norm_num⟩, p := 693743, hp := Block55808.hp693743, r := 185923, t := 24419, hrt := by decide, hc1 := Block55808.hc1693743, hpExp := Block55808.hpExp693743, ht := by decide },
  { original := ⟨55893, by norm_num⟩, p := 693743, hp := Block55808.hp693743, r := 221790, t := 624918, hrt := by decide, hc1 := Block55808.hc1693743, hpExp := Block55808.hpExp693743, ht := by decide },
  { original := ⟨55894, by norm_num⟩, p := 693743, hp := Block55808.hp693743, r := 678439, t := 44406, hrt := by decide, hc1 := Block55808.hc1693743, hpExp := Block55808.hpExp693743, ht := by decide },
  { original := ⟨55895, by norm_num⟩, p := 693757, hp := Block55808.hp693757, r := 500700, t := 305804, hrt := by decide, hc1 := Block55808.hc1693757, hpExp := Block55808.hpExp693757, ht := by decide },
  { original := ⟨55896, by norm_num⟩, p := 693779, hp := Block55808.hp693779, r := 8742, t := 109241, hrt := by decide, hc1 := Block55808.hc1693779, hpExp := Block55808.hpExp693779, ht := by decide },
  { original := ⟨55897, by norm_num⟩, p := 693793, hp := Block55808.hp693793, r := 190720, t := 437244, hrt := by decide, hc1 := Block55808.hc1693793, hpExp := Block55808.hpExp693793, ht := by decide },
  { original := ⟨55898, by norm_num⟩, p := 693799, hp := Block55808.hp693799, r := 262098, t := 65419, hrt := by decide, hc1 := Block55808.hc1693799, hpExp := Block55808.hpExp693799, ht := by decide },
  { original := ⟨55899, by norm_num⟩, p := 693829, hp := Block55808.hp693829, r := 346734, t := 614578, hrt := by decide, hc1 := Block55808.hc1693829, hpExp := Block55808.hpExp693829, ht := by decide },
  { original := ⟨55900, by norm_num⟩, p := 693851, hp := Block55808.hp693851, r := 601080, t := 16795, hrt := by decide, hc1 := Block55808.hc1693851, hpExp := Block55808.hpExp693851, ht := by decide },
  { original := ⟨55901, by norm_num⟩, p := 693859, hp := Block55808.hp693859, r := 596528, t := 358073, hrt := by decide, hc1 := Block55808.hc1693859, hpExp := Block55808.hpExp693859, ht := by decide },
  { original := ⟨55902, by norm_num⟩, p := 693877, hp := Block55808.hp693877, r := 389903, t := 472359, hrt := by decide, hc1 := Block55808.hc1693877, hpExp := Block55808.hpExp693877, ht := by decide },
  { original := ⟨55903, by norm_num⟩, p := 693877, hp := Block55808.hp693877, r := 473043, t := 110148, hrt := by decide, hc1 := Block55808.hc1693877, hpExp := Block55808.hpExp693877, ht := by decide },
  { original := ⟨55904, by norm_num⟩, p := 693877, hp := Block55808.hp693877, r := 475023, t := 111370, hrt := by decide, hc1 := Block55808.hc1693877, hpExp := Block55808.hpExp693877, ht := by decide },
  { original := ⟨55905, by norm_num⟩, p := 693881, hp := Block55808.hp693881, r := 182885, t := 482229, hrt := by decide, hc1 := Block55808.hc1693881, hpExp := Block55808.hpExp693881, ht := by decide },
  { original := ⟨55906, by norm_num⟩, p := 693881, hp := Block55808.hp693881, r := 445184, t := 574856, hrt := by decide, hc1 := Block55808.hc1693881, hpExp := Block55808.hpExp693881, ht := by decide },
  { original := ⟨55907, by norm_num⟩, p := 693881, hp := Block55808.hp693881, r := 627976, t := 330677, hrt := by decide, hc1 := Block55808.hc1693881, hpExp := Block55808.hpExp693881, ht := by decide },
  { original := ⟨55908, by norm_num⟩, p := 693943, hp := Block55808.hp693943, r := 165313, t := 204021, hrt := by decide, hc1 := Block55808.hc1693943, hpExp := Block55808.hpExp693943, ht := by decide },
  { original := ⟨55909, by norm_num⟩, p := 693989, hp := Block55808.hp693989, r := 567641, t := 5279, hrt := by decide, hc1 := Block55808.hc1693989, hpExp := Block55808.hpExp693989, ht := by decide },
  { original := ⟨55910, by norm_num⟩, p := 694019, hp := Block55808.hp694019, r := 361488, t := 52330, hrt := by decide, hc1 := Block55808.hc1694019, hpExp := Block55808.hpExp694019, ht := by decide },
  { original := ⟨55911, by norm_num⟩, p := 694033, hp := Block55808.hp694033, r := 30790, t := 173978, hrt := by decide, hc1 := Block55808.hc1694033, hpExp := Block55808.hpExp694033, ht := by decide },
  { original := ⟨55912, by norm_num⟩, p := 694061, hp := Block55808.hp694061, r := 452940, t := 217499, hrt := by decide, hc1 := Block55808.hc1694061, hpExp := Block55808.hpExp694061, ht := by decide },
  { original := ⟨55913, by norm_num⟩, p := 694069, hp := Block55808.hp694069, r := 360422, t := 564559, hrt := by decide, hc1 := Block55808.hc1694069, hpExp := Block55808.hpExp694069, ht := by decide },
  { original := ⟨55914, by norm_num⟩, p := 694069, hp := Block55808.hp694069, r := 430841, t := 406789, hrt := by decide, hc1 := Block55808.hc1694069, hpExp := Block55808.hpExp694069, ht := by decide },
  { original := ⟨55915, by norm_num⟩, p := 694069, hp := Block55808.hp694069, r := 552112, t := 416790, hrt := by decide, hc1 := Block55808.hc1694069, hpExp := Block55808.hpExp694069, ht := by decide },
  { original := ⟨55916, by norm_num⟩, p := 694079, hp := Block55808.hp694079, r := 691724, t := 693979, hrt := by decide, hc1 := Block55808.hc1694079, hpExp := Block55808.hpExp694079, ht := by decide },
  { original := ⟨55917, by norm_num⟩, p := 694081, hp := Block55808.hp694081, r := 510937, t := 31728, hrt := by decide, hc1 := Block55808.hc1694081, hpExp := Block55808.hpExp694081, ht := by decide },
  { original := ⟨55918, by norm_num⟩, p := 694081, hp := Block55808.hp694081, r := 534276, t := 49213, hrt := by decide, hc1 := Block55808.hc1694081, hpExp := Block55808.hpExp694081, ht := by decide },
  { original := ⟨55919, by norm_num⟩, p := 694081, hp := Block55808.hp694081, r := 667236, t := 613140, hrt := by decide, hc1 := Block55808.hc1694081, hpExp := Block55808.hpExp694081, ht := by decide },
  { original := ⟨55920, by norm_num⟩, p := 694087, hp := Block55808.hp694087, r := 43831, t := 537192, hrt := by decide, hc1 := Block55808.hc1694087, hpExp := Block55808.hpExp694087, ht := by decide },
  { original := ⟨55921, by norm_num⟩, p := 694091, hp := Block55808.hp694091, r := 434264, t := 486629, hrt := by decide, hc1 := Block55808.hc1694091, hpExp := Block55808.hpExp694091, ht := by decide },
  { original := ⟨55922, by norm_num⟩, p := 694123, hp := Block55808.hp694123, r := 557401, t := 208708, hrt := by decide, hc1 := Block55808.hc1694123, hpExp := Block55808.hpExp694123, ht := by decide },
  { original := ⟨55923, by norm_num⟩, p := 694189, hp := Block55808.hp694189, r := 46629, t := 430622, hrt := by decide, hc1 := Block55808.hc1694189, hpExp := Block55808.hpExp694189, ht := by decide },
  { original := ⟨55924, by norm_num⟩, p := 694189, hp := Block55808.hp694189, r := 136867, t := 336550, hrt := by decide, hc1 := Block55808.hc1694189, hpExp := Block55808.hpExp694189, ht := by decide },
  { original := ⟨55925, by norm_num⟩, p := 694189, hp := Block55808.hp694189, r := 235672, t := 621206, hrt := by decide, hc1 := Block55808.hc1694189, hpExp := Block55808.hpExp694189, ht := by decide },
  { original := ⟨55926, by norm_num⟩, p := 694193, hp := Block55808.hp694193, r := 121359, t := 111627, hrt := by decide, hc1 := Block55808.hc1694193, hpExp := Block55808.hpExp694193, ht := by decide },
  { original := ⟨55927, by norm_num⟩, p := 694193, hp := Block55808.hp694193, r := 135066, t := 352185, hrt := by decide, hc1 := Block55808.hc1694193, hpExp := Block55808.hpExp694193, ht := by decide },
  { original := ⟨55928, by norm_num⟩, p := 694193, hp := Block55808.hp694193, r := 244947, t := 230381, hrt := by decide, hc1 := Block55808.hc1694193, hpExp := Block55808.hpExp694193, ht := by decide },
  { original := ⟨55929, by norm_num⟩, p := 694201, hp := Block55808.hp694201, r := 5003, t := 462261, hrt := by decide, hc1 := Block55808.hc1694201, hpExp := Block55808.hpExp694201, ht := by decide },
  { original := ⟨55930, by norm_num⟩, p := 694201, hp := Block55808.hp694201, r := 144836, t := 354438, hrt := by decide, hc1 := Block55808.hc1694201, hpExp := Block55808.hpExp694201, ht := by decide },
  { original := ⟨55931, by norm_num⟩, p := 694201, hp := Block55808.hp694201, r := 380848, t := 571703, hrt := by decide, hc1 := Block55808.hc1694201, hpExp := Block55808.hpExp694201, ht := by decide },
  { original := ⟨55932, by norm_num⟩, p := 694207, hp := Block55808.hp694207, r := 130883, t := 153364, hrt := by decide, hc1 := Block55808.hc1694207, hpExp := Block55808.hpExp694207, ht := by decide },
  { original := ⟨55933, by norm_num⟩, p := 694223, hp := Block55808.hp694223, r := 545721, t := 340318, hrt := by decide, hc1 := Block55808.hc1694223, hpExp := Block55808.hpExp694223, ht := by decide },
  { original := ⟨55934, by norm_num⟩, p := 694223, hp := Block55808.hp694223, r := 596977, t := 46207, hrt := by decide, hc1 := Block55808.hc1694223, hpExp := Block55808.hpExp694223, ht := by decide },
  { original := ⟨55935, by norm_num⟩, p := 694223, hp := Block55808.hp694223, r := 684762, t := 307698, hrt := by decide, hc1 := Block55808.hc1694223, hpExp := Block55808.hpExp694223, ht := by decide },
  { original := ⟨55936, by norm_num⟩, p := 694259, hp := Block55808.hp694259, r := 529358, t := 687266, hrt := by decide, hc1 := Block55808.hc1694259, hpExp := Block55808.hpExp694259, ht := by decide },
  { original := ⟨55937, by norm_num⟩, p := 694261, hp := Block55808.hp694261, r := 620990, t := 409289, hrt := by decide, hc1 := Block55808.hc1694261, hpExp := Block55808.hpExp694261, ht := by decide },
  { original := ⟨55938, by norm_num⟩, p := 694273, hp := Block55808.hp694273, r := 247177, t := 640320, hrt := by decide, hc1 := Block55808.hc1694273, hpExp := Block55808.hpExp694273, ht := by decide },
  { original := ⟨55939, by norm_num⟩, p := 694313, hp := Block55808.hp694313, r := 278372, t := 71281, hrt := by decide, hc1 := Block55808.hc1694313, hpExp := Block55808.hpExp694313, ht := by decide },
  { original := ⟨55940, by norm_num⟩, p := 694319, hp := Block55808.hp694319, r := 32237, t := 282589, hrt := by decide, hc1 := Block55808.hc1694319, hpExp := Block55808.hpExp694319, ht := by decide },
  { original := ⟨55941, by norm_num⟩, p := 694319, hp := Block55808.hp694319, r := 131133, t := 662482, hrt := by decide, hc1 := Block55808.hc1694319, hpExp := Block55808.hpExp694319, ht := by decide },
  { original := ⟨55942, by norm_num⟩, p := 694319, hp := Block55808.hp694319, r := 249081, t := 443567, hrt := by decide, hc1 := Block55808.hc1694319, hpExp := Block55808.hpExp694319, ht := by decide },
  { original := ⟨55943, by norm_num⟩, p := 694333, hp := Block55808.hp694333, r := 358422, t := 610425, hrt := by decide, hc1 := Block55808.hc1694333, hpExp := Block55808.hpExp694333, ht := by decide },
  { original := ⟨55944, by norm_num⟩, p := 694349, hp := Block55808.hp694349, r := 642430, t := 215083, hrt := by decide, hc1 := Block55808.hc1694349, hpExp := Block55808.hpExp694349, ht := by decide },
  { original := ⟨55945, by norm_num⟩, p := 694361, hp := Block55808.hp694361, r := 645127, t := 693367, hrt := by decide, hc1 := Block55808.hc1694361, hpExp := Block55808.hpExp694361, ht := by decide },
  { original := ⟨55946, by norm_num⟩, p := 694367, hp := Block55808.hp694367, r := 89960, t := 167429, hrt := by decide, hc1 := Block55808.hc1694367, hpExp := Block55808.hpExp694367, ht := by decide },
  { original := ⟨55947, by norm_num⟩, p := 694367, hp := Block55808.hp694367, r := 347296, t := 429160, hrt := by decide, hc1 := Block55808.hc1694367, hpExp := Block55808.hpExp694367, ht := by decide },
  { original := ⟨55948, by norm_num⟩, p := 694367, hp := Block55808.hp694367, r := 370035, t := 97778, hrt := by decide, hc1 := Block55808.hc1694367, hpExp := Block55808.hpExp694367, ht := by decide },
  { original := ⟨55949, by norm_num⟩, p := 694373, hp := Block55808.hp694373, r := 215920, t := 339910, hrt := by decide, hc1 := Block55808.hc1694373, hpExp := Block55808.hpExp694373, ht := by decide },
  { original := ⟨55950, by norm_num⟩, p := 694373, hp := Block55808.hp694373, r := 361471, t := 80113, hrt := by decide, hc1 := Block55808.hc1694373, hpExp := Block55808.hpExp694373, ht := by decide },
  { original := ⟨55951, by norm_num⟩, p := 694373, hp := Block55808.hp694373, r := 491169, t := 274350, hrt := by decide, hc1 := Block55808.hc1694373, hpExp := Block55808.hpExp694373, ht := by decide },
  { original := ⟨55952, by norm_num⟩, p := 694381, hp := Block55808.hp694381, r := 87021, t := 165954, hrt := by decide, hc1 := Block55808.hc1694381, hpExp := Block55808.hpExp694381, ht := by decide },
  { original := ⟨55953, by norm_num⟩, p := 694381, hp := Block55808.hp694381, r := 184467, t := 561442, hrt := by decide, hc1 := Block55808.hc1694381, hpExp := Block55808.hpExp694381, ht := by decide },
  { original := ⟨55954, by norm_num⟩, p := 694381, hp := Block55808.hp694381, r := 550421, t := 661366, hrt := by decide, hc1 := Block55808.hc1694381, hpExp := Block55808.hpExp694381, ht := by decide },
  { original := ⟨55955, by norm_num⟩, p := 694387, hp := Block55808.hp694387, r := 678327, t := 120258, hrt := by decide, hc1 := Block55808.hc1694387, hpExp := Block55808.hpExp694387, ht := by decide },
  { original := ⟨55956, by norm_num⟩, p := 694391, hp := Block55808.hp694391, r := 23111, t := 554998, hrt := by decide, hc1 := Block55808.hc1694391, hpExp := Block55808.hpExp694391, ht := by decide },
  { original := ⟨55957, by norm_num⟩, p := 694409, hp := Block55808.hp694409, r := 456775, t := 70109, hrt := by decide, hc1 := Block55808.hc1694409, hpExp := Block55808.hpExp694409, ht := by decide },
  { original := ⟨55958, by norm_num⟩, p := 694457, hp := Block55808.hp694457, r := 289241, t := 52050, hrt := by decide, hc1 := Block55808.hc1694457, hpExp := Block55808.hpExp694457, ht := by decide },
  { original := ⟨55959, by norm_num⟩, p := 694481, hp := Block55808.hp694481, r := 551522, t := 677541, hrt := by decide, hc1 := Block55808.hc1694481, hpExp := Block55808.hpExp694481, ht := by decide },
  { original := ⟨55960, by norm_num⟩, p := 694483, hp := Block55808.hp694483, r := 204654, t := 455095, hrt := by decide, hc1 := Block55808.hc1694483, hpExp := Block55808.hpExp694483, ht := by decide },
  { original := ⟨55961, by norm_num⟩, p := 694483, hp := Block55808.hp694483, r := 210704, t := 397430, hrt := by decide, hc1 := Block55808.hc1694483, hpExp := Block55808.hpExp694483, ht := by decide },
  { original := ⟨55962, by norm_num⟩, p := 694483, hp := Block55808.hp694483, r := 354972, t := 536441, hrt := by decide, hc1 := Block55808.hc1694483, hpExp := Block55808.hpExp694483, ht := by decide },
  { original := ⟨55963, by norm_num⟩, p := 694487, hp := Block55808.hp694487, r := 356721, t := 501997, hrt := by decide, hc1 := Block55808.hc1694487, hpExp := Block55808.hpExp694487, ht := by decide },
  { original := ⟨55964, by norm_num⟩, p := 694487, hp := Block55808.hp694487, r := 519401, t := 442447, hrt := by decide, hc1 := Block55808.hc1694487, hpExp := Block55808.hpExp694487, ht := by decide },
  { original := ⟨55965, by norm_num⟩, p := 694487, hp := Block55808.hp694487, r := 664970, t := 444530, hrt := by decide, hc1 := Block55808.hc1694487, hpExp := Block55808.hpExp694487, ht := by decide },
  { original := ⟨55966, by norm_num⟩, p := 694511, hp := Block55808.hp694511, r := 176723, t := 194410, hrt := by decide, hc1 := Block55808.hc1694511, hpExp := Block55808.hpExp694511, ht := by decide },
  { original := ⟨55967, by norm_num⟩, p := 694511, hp := Block55808.hp694511, r := 249656, t := 209355, hrt := by decide, hc1 := Block55808.hc1694511, hpExp := Block55808.hpExp694511, ht := by decide },
  { original := ⟨55968, by norm_num⟩, p := 694511, hp := Block55808.hp694511, r := 261699, t := 290746, hrt := by decide, hc1 := Block55808.hc1694511, hpExp := Block55808.hpExp694511, ht := by decide },
  { original := ⟨55969, by norm_num⟩, p := 694513, hp := Block55808.hp694513, r := 22305, t := 614498, hrt := by decide, hc1 := Block55808.hc1694513, hpExp := Block55808.hpExp694513, ht := by decide },
  { original := ⟨55970, by norm_num⟩, p := 694541, hp := Block55808.hp694541, r := 556464, t := 598171, hrt := by decide, hc1 := Block55808.hc1694541, hpExp := Block55808.hpExp694541, ht := by decide },
  { original := ⟨55971, by norm_num⟩, p := 694549, hp := Block55808.hp694549, r := 160705, t := 20206, hrt := by decide, hc1 := Block55808.hc1694549, hpExp := Block55808.hpExp694549, ht := by decide },
  { original := ⟨55972, by norm_num⟩, p := 694567, hp := Block55808.hp694567, r := 167358, t := 322034, hrt := by decide, hc1 := Block55808.hc1694567, hpExp := Block55808.hpExp694567, ht := by decide },
  { original := ⟨55973, by norm_num⟩, p := 694567, hp := Block55808.hp694567, r := 518826, t := 518189, hrt := by decide, hc1 := Block55808.hc1694567, hpExp := Block55808.hpExp694567, ht := by decide },
  { original := ⟨55974, by norm_num⟩, p := 694567, hp := Block55808.hp694567, r := 625436, t := 548911, hrt := by decide, hc1 := Block55808.hc1694567, hpExp := Block55808.hpExp694567, ht := by decide },
  { original := ⟨55975, by norm_num⟩, p := 694571, hp := Block55808.hp694571, r := 142698, t := 631305, hrt := by decide, hc1 := Block55808.hc1694571, hpExp := Block55808.hpExp694571, ht := by decide },
  { original := ⟨55976, by norm_num⟩, p := 694591, hp := Block55808.hp694591, r := 162537, t := 599228, hrt := by decide, hc1 := Block55808.hc1694591, hpExp := Block55808.hpExp694591, ht := by decide },
  { original := ⟨55977, by norm_num⟩, p := 694597, hp := Block55808.hp694597, r := 111854, t := 133808, hrt := by decide, hc1 := Block55808.hc1694597, hpExp := Block55808.hpExp694597, ht := by decide },
  { original := ⟨55978, by norm_num⟩, p := 694609, hp := Block55808.hp694609, r := 96795, t := 142894, hrt := by decide, hc1 := Block55808.hc1694609, hpExp := Block55808.hpExp694609, ht := by decide },
  { original := ⟨55979, by norm_num⟩, p := 694609, hp := Block55808.hp694609, r := 423881, t := 496133, hrt := by decide, hc1 := Block55808.hc1694609, hpExp := Block55808.hpExp694609, ht := by decide },
  { original := ⟨55980, by norm_num⟩, p := 694609, hp := Block55808.hp694609, r := 519267, t := 55582, hrt := by decide, hc1 := Block55808.hc1694609, hpExp := Block55808.hpExp694609, ht := by decide },
  { original := ⟨55981, by norm_num⟩, p := 694619, hp := Block55808.hp694619, r := 110808, t := 576332, hrt := by decide, hc1 := Block55808.hc1694619, hpExp := Block55808.hpExp694619, ht := by decide },
  { original := ⟨55982, by norm_num⟩, p := 694633, hp := Block55808.hp694633, r := 622743, t := 609562, hrt := by decide, hc1 := Block55808.hc1694633, hpExp := Block55808.hpExp694633, ht := by decide },
  { original := ⟨55983, by norm_num⟩, p := 694649, hp := Block55808.hp694649, r := 80372, t := 341388, hrt := by decide, hc1 := Block55808.hc1694649, hpExp := Block55808.hpExp694649, ht := by decide },
  { original := ⟨55984, by norm_num⟩, p := 694651, hp := Block55808.hp694651, r := 514077, t := 2243, hrt := by decide, hc1 := Block55808.hc1694651, hpExp := Block55808.hpExp694651, ht := by decide },
  { original := ⟨55985, by norm_num⟩, p := 694717, hp := Block55808.hp694717, r := 595963, t := 670934, hrt := by decide, hc1 := Block55808.hc1694717, hpExp := Block55808.hpExp694717, ht := by decide },
  { original := ⟨55986, by norm_num⟩, p := 694721, hp := Block55808.hp694721, r := 184677, t := 44531, hrt := by decide, hc1 := Block55808.hc1694721, hpExp := Block55808.hpExp694721, ht := by decide },
  { original := ⟨55987, by norm_num⟩, p := 694763, hp := Block55808.hp694763, r := 148417, t := 470795, hrt := by decide, hc1 := Block55808.hc1694763, hpExp := Block55808.hpExp694763, ht := by decide },
  { original := ⟨55988, by norm_num⟩, p := 694781, hp := Block55808.hp694781, r := 133592, t := 438530, hrt := by decide, hc1 := Block55808.hc1694781, hpExp := Block55808.hpExp694781, ht := by decide },
  { original := ⟨55989, by norm_num⟩, p := 694783, hp := Block55808.hp694783, r := 329226, t := 321120, hrt := by decide, hc1 := Block55808.hc1694783, hpExp := Block55808.hpExp694783, ht := by decide },
  { original := ⟨55990, by norm_num⟩, p := 694789, hp := Block55808.hp694789, r := 493364, t := 480094, hrt := by decide, hc1 := Block55808.hc1694789, hpExp := Block55808.hpExp694789, ht := by decide },
  { original := ⟨55991, by norm_num⟩, p := 694829, hp := Block55808.hp694829, r := 121730, t := 613598, hrt := by decide, hc1 := Block55808.hc1694829, hpExp := Block55808.hpExp694829, ht := by decide },
  { original := ⟨55992, by norm_num⟩, p := 694829, hp := Block55808.hp694829, r := 448890, t := 495341, hrt := by decide, hc1 := Block55808.hc1694829, hpExp := Block55808.hpExp694829, ht := by decide },
  { original := ⟨55993, by norm_num⟩, p := 694829, hp := Block55808.hp694829, r := 577399, t := 280719, hrt := by decide, hc1 := Block55808.hc1694829, hpExp := Block55808.hpExp694829, ht := by decide },
  { original := ⟨55994, by norm_num⟩, p := 694831, hp := Block55808.hp694831, r := 224253, t := 156073, hrt := by decide, hc1 := Block55808.hc1694831, hpExp := Block55808.hpExp694831, ht := by decide },
  { original := ⟨55995, by norm_num⟩, p := 694867, hp := Block55808.hp694867, r := 3996, t := 164001, hrt := by decide, hc1 := Block55808.hc1694867, hpExp := Block55808.hpExp694867, ht := by decide },
  { original := ⟨55996, by norm_num⟩, p := 694867, hp := Block55808.hp694867, r := 319726, t := 420853, hrt := by decide, hc1 := Block55808.hc1694867, hpExp := Block55808.hpExp694867, ht := by decide },
  { original := ⟨55997, by norm_num⟩, p := 694867, hp := Block55808.hp694867, r := 464315, t := 110013, hrt := by decide, hc1 := Block55808.hc1694867, hpExp := Block55808.hpExp694867, ht := by decide },
  { original := ⟨55998, by norm_num⟩, p := 694871, hp := Block55808.hp694871, r := 624735, t := 573289, hrt := by decide, hc1 := Block55808.hc1694871, hpExp := Block55808.hpExp694871, ht := by decide },
  { original := ⟨55999, by norm_num⟩, p := 694879, hp := Block55808.hp694879, r := 307961, t := 281581, hrt := by decide, hc1 := Block55808.hc1694879, hpExp := Block55808.hpExp694879, ht := by decide },
  { original := ⟨56000, by norm_num⟩, p := 694951, hp := Block55808.hp694951, r := 550343, t := 3190, hrt := by decide, hc1 := Block55808.hc1694951, hpExp := Block55808.hpExp694951, ht := by decide },
  { original := ⟨56001, by norm_num⟩, p := 694957, hp := Block55808.hp694957, r := 459539, t := 541392, hrt := by decide, hc1 := Block55808.hc1694957, hpExp := Block55808.hpExp694957, ht := by decide },
  { original := ⟨56002, by norm_num⟩, p := 694997, hp := Block55808.hp694997, r := 425684, t := 58757, hrt := by decide, hc1 := Block55808.hc1694997, hpExp := Block55808.hpExp694997, ht := by decide },
  { original := ⟨56003, by norm_num⟩, p := 694997, hp := Block55808.hp694997, r := 617524, t := 247255, hrt := by decide, hc1 := Block55808.hc1694997, hpExp := Block55808.hpExp694997, ht := by decide },
  { original := ⟨56004, by norm_num⟩, p := 694997, hp := Block55808.hp694997, r := 642757, t := 388985, hrt := by decide, hc1 := Block55808.hc1694997, hpExp := Block55808.hpExp694997, ht := by decide },
  { original := ⟨56005, by norm_num⟩, p := 694999, hp := Block55808.hp694999, r := 507351, t := 456653, hrt := by decide, hc1 := Block55808.hc1694999, hpExp := Block55808.hpExp694999, ht := by decide },
  { original := ⟨56006, by norm_num⟩, p := 695003, hp := Block55808.hp695003, r := 633779, t := 623763, hrt := by decide, hc1 := Block55808.hc1695003, hpExp := Block55808.hpExp695003, ht := by decide },
  { original := ⟨56007, by norm_num⟩, p := 695017, hp := Block55808.hp695017, r := 389005, t := 331493, hrt := by decide, hc1 := Block55808.hc1695017, hpExp := Block55808.hpExp695017, ht := by decide },
  { original := ⟨56008, by norm_num⟩, p := 695021, hp := Block55808.hp695021, r := 620031, t := 386172, hrt := by decide, hc1 := Block55808.hc1695021, hpExp := Block55808.hpExp695021, ht := by decide },
  { original := ⟨56009, by norm_num⟩, p := 695059, hp := Block55808.hp695059, r := 327550, t := 434684, hrt := by decide, hc1 := Block55808.hc1695059, hpExp := Block55808.hpExp695059, ht := by decide },
  { original := ⟨56010, by norm_num⟩, p := 695069, hp := Block55808.hp695069, r := 19001, t := 328755, hrt := by decide, hc1 := Block55808.hc1695069, hpExp := Block55808.hpExp695069, ht := by decide },
  { original := ⟨56011, by norm_num⟩, p := 695069, hp := Block55808.hp695069, r := 255762, t := 603374, hrt := by decide, hc1 := Block55808.hc1695069, hpExp := Block55808.hpExp695069, ht := by decide },
  { original := ⟨56012, by norm_num⟩, p := 695069, hp := Block55808.hp695069, r := 502298, t := 458009, hrt := by decide, hc1 := Block55808.hc1695069, hpExp := Block55808.hpExp695069, ht := by decide },
  { original := ⟨56013, by norm_num⟩, p := 695081, hp := Block55808.hp695081, r := 500681, t := 142040, hrt := by decide, hc1 := Block55808.hc1695081, hpExp := Block55808.hpExp695081, ht := by decide },
  { original := ⟨56014, by norm_num⟩, p := 695087, hp := Block55808.hp695087, r := 155497, t := 209915, hrt := by decide, hc1 := Block55808.hc1695087, hpExp := Block55808.hpExp695087, ht := by decide },
  { original := ⟨56015, by norm_num⟩, p := 695087, hp := Block55808.hp695087, r := 349204, t := 252706, hrt := by decide, hc1 := Block55808.hc1695087, hpExp := Block55808.hpExp695087, ht := by decide },
  { original := ⟨56016, by norm_num⟩, p := 695087, hp := Block55808.hp695087, r := 434086, t := 232466, hrt := by decide, hc1 := Block55808.hc1695087, hpExp := Block55808.hpExp695087, ht := by decide },
  { original := ⟨56017, by norm_num⟩, p := 695089, hp := Block55808.hp695089, r := 532188, t := 44952, hrt := by decide, hc1 := Block55808.hc1695089, hpExp := Block55808.hpExp695089, ht := by decide },
  { original := ⟨56018, by norm_num⟩, p := 695111, hp := Block55808.hp695111, r := 57328, t := 493469, hrt := by decide, hc1 := Block55808.hc1695111, hpExp := Block55808.hpExp695111, ht := by decide },
  { original := ⟨56019, by norm_num⟩, p := 695111, hp := Block55808.hp695111, r := 499024, t := 308708, hrt := by decide, hc1 := Block55808.hc1695111, hpExp := Block55808.hpExp695111, ht := by decide },
  { original := ⟨56020, by norm_num⟩, p := 695111, hp := Block55808.hp695111, r := 582200, t := 588045, hrt := by decide, hc1 := Block55808.hc1695111, hpExp := Block55808.hpExp695111, ht := by decide },
  { original := ⟨56021, by norm_num⟩, p := 695131, hp := Block55808.hp695131, r := 92621, t := 473134, hrt := by decide, hc1 := Block55808.hc1695131, hpExp := Block55808.hpExp695131, ht := by decide },
  { original := ⟨56022, by norm_num⟩, p := 695131, hp := Block55808.hp695131, r := 229115, t := 585115, hrt := by decide, hc1 := Block55808.hc1695131, hpExp := Block55808.hpExp695131, ht := by decide },
  { original := ⟨56023, by norm_num⟩, p := 695131, hp := Block55808.hp695131, r := 517169, t := 332013, hrt := by decide, hc1 := Block55808.hc1695131, hpExp := Block55808.hpExp695131, ht := by decide },
  { original := ⟨56024, by norm_num⟩, p := 695141, hp := Block55808.hp695141, r := 358065, t := 241883, hrt := by decide, hc1 := Block55808.hc1695141, hpExp := Block55808.hpExp695141, ht := by decide },
  { original := ⟨56025, by norm_num⟩, p := 695171, hp := Block55808.hp695171, r := 175932, t := 388270, hrt := by decide, hc1 := Block55808.hc1695171, hpExp := Block55808.hpExp695171, ht := by decide },
  { original := ⟨56026, by norm_num⟩, p := 695207, hp := Block55808.hp695207, r := 275375, t := 312765, hrt := by decide, hc1 := Block55808.hc1695207, hpExp := Block55808.hpExp695207, ht := by decide },
  { original := ⟨56027, by norm_num⟩, p := 695239, hp := Block55808.hp695239, r := 557443, t := 577334, hrt := by decide, hc1 := Block55808.hc1695239, hpExp := Block55808.hpExp695239, ht := by decide },
  { original := ⟨56028, by norm_num⟩, p := 695263, hp := Block55808.hp695263, r := 537588, t := 492415, hrt := by decide, hc1 := Block55808.hc1695263, hpExp := Block55808.hpExp695263, ht := by decide },
  { original := ⟨56029, by norm_num⟩, p := 695269, hp := Block55808.hp695269, r := 441704, t := 86321, hrt := by decide, hc1 := Block55808.hc1695269, hpExp := Block55808.hpExp695269, ht := by decide },
  { original := ⟨56030, by norm_num⟩, p := 695281, hp := Block55808.hp695281, r := 689511, t := 21751, hrt := by decide, hc1 := Block55808.hc1695281, hpExp := Block55808.hpExp695281, ht := by decide },
  { original := ⟨56031, by norm_num⟩, p := 695297, hp := Block55808.hp695297, r := 651054, t := 215384, hrt := by decide, hc1 := Block55808.hc1695297, hpExp := Block55808.hpExp695297, ht := by decide },
  { original := ⟨56032, by norm_num⟩, p := 695309, hp := Block55808.hp695309, r := 646258, t := 527418, hrt := by decide, hc1 := Block55808.hc1695309, hpExp := Block55808.hpExp695309, ht := by decide },
  { original := ⟨56033, by norm_num⟩, p := 695323, hp := Block55808.hp695323, r := 200011, t := 135407, hrt := by decide, hc1 := Block55808.hc1695323, hpExp := Block55808.hpExp695323, ht := by decide },
  { original := ⟨56034, by norm_num⟩, p := 695329, hp := Block55808.hp695329, r := 595132, t := 175099, hrt := by decide, hc1 := Block55808.hc1695329, hpExp := Block55808.hpExp695329, ht := by decide },
  { original := ⟨56035, by norm_num⟩, p := 695347, hp := Block55808.hp695347, r := 195010, t := 669365, hrt := by decide, hc1 := Block55808.hc1695347, hpExp := Block55808.hpExp695347, ht := by decide },
  { original := ⟨56036, by norm_num⟩, p := 695369, hp := Block55808.hp695369, r := 55451, t := 228817, hrt := by decide, hc1 := Block55808.hc1695369, hpExp := Block55808.hpExp695369, ht := by decide },
  { original := ⟨56037, by norm_num⟩, p := 695369, hp := Block55808.hp695369, r := 119273, t := 576407, hrt := by decide, hc1 := Block55808.hc1695369, hpExp := Block55808.hpExp695369, ht := by decide },
  { original := ⟨56038, by norm_num⟩, p := 695369, hp := Block55808.hp695369, r := 149781, t := 585514, hrt := by decide, hc1 := Block55808.hc1695369, hpExp := Block55808.hpExp695369, ht := by decide },
  { original := ⟨56039, by norm_num⟩, p := 695371, hp := Block55808.hp695371, r := 638584, t := 466212, hrt := by decide, hc1 := Block55808.hc1695371, hpExp := Block55808.hpExp695371, ht := by decide },
  { original := ⟨56040, by norm_num⟩, p := 695377, hp := Block55808.hp695377, r := 587984, t := 459618, hrt := by decide, hc1 := Block55808.hc1695377, hpExp := Block55808.hpExp695377, ht := by decide },
  { original := ⟨56041, by norm_num⟩, p := 695389, hp := Block55808.hp695389, r := 264806, t := 325988, hrt := by decide, hc1 := Block55808.hc1695389, hpExp := Block55808.hpExp695389, ht := by decide },
  { original := ⟨56042, by norm_num⟩, p := 695389, hp := Block55808.hp695389, r := 670123, t := 52126, hrt := by decide, hc1 := Block55808.hc1695389, hpExp := Block55808.hpExp695389, ht := by decide },
  { original := ⟨56043, by norm_num⟩, p := 695389, hp := Block55808.hp695389, r := 694340, t := 317275, hrt := by decide, hc1 := Block55808.hc1695389, hpExp := Block55808.hpExp695389, ht := by decide },
  { original := ⟨56044, by norm_num⟩, p := 695407, hp := Block55808.hp695407, r := 164125, t := 199549, hrt := by decide, hc1 := Block55808.hc1695407, hpExp := Block55808.hpExp695407, ht := by decide },
  { original := ⟨56045, by norm_num⟩, p := 695411, hp := Block55808.hp695411, r := 498637, t := 87918, hrt := by decide, hc1 := Block55808.hc1695411, hpExp := Block55808.hpExp695411, ht := by decide },
  { original := ⟨56046, by norm_num⟩, p := 695441, hp := Block55808.hp695441, r := 388127, t := 199096, hrt := by decide, hc1 := Block55808.hc1695441, hpExp := Block55808.hpExp695441, ht := by decide },
  { original := ⟨56047, by norm_num⟩, p := 695447, hp := Block55808.hp695447, r := 288062, t := 692367, hrt := by decide, hc1 := Block55808.hc1695447, hpExp := Block55808.hpExp695447, ht := by decide },
  { original := ⟨56048, by norm_num⟩, p := 695447, hp := Block55808.hp695447, r := 448792, t := 687257, hrt := by decide, hc1 := Block55808.hc1695447, hpExp := Block55808.hpExp695447, ht := by decide },
  { original := ⟨56049, by norm_num⟩, p := 695447, hp := Block55808.hp695447, r := 675044, t := 11270, hrt := by decide, hc1 := Block55808.hc1695447, hpExp := Block55808.hpExp695447, ht := by decide },
  { original := ⟨56050, by norm_num⟩, p := 695503, hp := Block55808.hp695503, r := 628781, t := 531763, hrt := by decide, hc1 := Block55808.hc1695503, hpExp := Block55808.hpExp695503, ht := by decide },
  { original := ⟨56051, by norm_num⟩, p := 695509, hp := Block55808.hp695509, r := 302436, t := 208715, hrt := by decide, hc1 := Block55808.hc1695509, hpExp := Block55808.hpExp695509, ht := by decide },
  { original := ⟨56052, by norm_num⟩, p := 695573, hp := Block55808.hp695573, r := 223396, t := 28635, hrt := by decide, hc1 := Block55808.hc1695573, hpExp := Block55808.hpExp695573, ht := by decide },
  { original := ⟨56053, by norm_num⟩, p := 695573, hp := Block55808.hp695573, r := 578418, t := 332584, hrt := by decide, hc1 := Block55808.hc1695573, hpExp := Block55808.hpExp695573, ht := by decide },
  { original := ⟨56054, by norm_num⟩, p := 695573, hp := Block55808.hp695573, r := 660952, t := 334354, hrt := by decide, hc1 := Block55808.hc1695573, hpExp := Block55808.hpExp695573, ht := by decide },
  { original := ⟨56055, by norm_num⟩, p := 695593, hp := Block55808.hp695593, r := 62438, t := 74418, hrt := by decide, hc1 := Block55808.hc1695593, hpExp := Block55808.hpExp695593, ht := by decide },
  { original := ⟨56056, by norm_num⟩, p := 695593, hp := Block55808.hp695593, r := 160224, t := 551424, hrt := by decide, hc1 := Block55808.hc1695593, hpExp := Block55808.hpExp695593, ht := by decide },
  { original := ⟨56057, by norm_num⟩, p := 695593, hp := Block55808.hp695593, r := 444423, t := 69751, hrt := by decide, hc1 := Block55808.hc1695593, hpExp := Block55808.hpExp695593, ht := by decide },
  { original := ⟨56058, by norm_num⟩, p := 695599, hp := Block55808.hp695599, r := 682294, t := 441235, hrt := by decide, hc1 := Block55808.hc1695599, hpExp := Block55808.hpExp695599, ht := by decide },
  { original := ⟨56059, by norm_num⟩, p := 695603, hp := Block55808.hp695603, r := 26755, t := 103993, hrt := by decide, hc1 := Block55808.hc1695603, hpExp := Block55808.hpExp695603, ht := by decide },
  { original := ⟨56060, by norm_num⟩, p := 695627, hp := Block55808.hp695627, r := 624688, t := 283799, hrt := by decide, hc1 := Block55808.hc1695627, hpExp := Block55808.hpExp695627, ht := by decide },
  { original := ⟨56061, by norm_num⟩, p := 695641, hp := Block55808.hp695641, r := 389051, t := 648585, hrt := by decide, hc1 := Block55808.hc1695641, hpExp := Block55808.hpExp695641, ht := by decide },
  { original := ⟨56062, by norm_num⟩, p := 695659, hp := Block55808.hp695659, r := 110282, t := 83692, hrt := by decide, hc1 := Block55808.hc1695659, hpExp := Block55808.hpExp695659, ht := by decide },
  { original := ⟨56063, by norm_num⟩, p := 695663, hp := Block55808.hp695663, r := 644, t := 480163, hrt := by decide, hc1 := Block55808.hc1695663, hpExp := Block55808.hpExp695663, ht := by decide },
  { original := ⟨56064, by norm_num⟩, p := 695663, hp := Block55808.hp695663, r := 425065, t := 249488, hrt := by decide, hc1 := Block55808.hc1695663, hpExp := Block55808.hpExp695663, ht := by decide },
  { original := ⟨56065, by norm_num⟩, p := 695663, hp := Block55808.hp695663, r := 458632, t := 661675, hrt := by decide, hc1 := Block55808.hc1695663, hpExp := Block55808.hpExp695663, ht := by decide },
  { original := ⟨56066, by norm_num⟩, p := 695719, hp := Block55808.hp695719, r := 517785, t := 177469, hrt := by decide, hc1 := Block55808.hc1695719, hpExp := Block55808.hpExp695719, ht := by decide },
  { original := ⟨56067, by norm_num⟩, p := 695777, hp := Block55808.hp695777, r := 468324, t := 103610, hrt := by decide, hc1 := Block55808.hc1695777, hpExp := Block55808.hpExp695777, ht := by decide },
  { original := ⟨56068, by norm_num⟩, p := 695791, hp := Block55808.hp695791, r := 642572, t := 675120, hrt := by decide, hc1 := Block55808.hc1695791, hpExp := Block55808.hpExp695791, ht := by decide },
  { original := ⟨56069, by norm_num⟩, p := 695801, hp := Block55808.hp695801, r := 694052, t := 536011, hrt := by decide, hc1 := Block55808.hc1695801, hpExp := Block55808.hpExp695801, ht := by decide },
  { original := ⟨56070, by norm_num⟩, p := 695839, hp := Block55808.hp695839, r := 309755, t := 641823, hrt := by decide, hc1 := Block55808.hc1695839, hpExp := Block55808.hpExp695839, ht := by decide },
  { original := ⟨56071, by norm_num⟩, p := 695873, hp := Block55808.hp695873, r := 399035, t := 295404, hrt := by decide, hc1 := Block55808.hc1695873, hpExp := Block55808.hpExp695873, ht := by decide },
  { original := ⟨56072, by norm_num⟩, p := 695879, hp := Block55808.hp695879, r := 219218, t := 264645, hrt := by decide, hc1 := Block55808.hc1695879, hpExp := Block55808.hpExp695879, ht := by decide },
  { original := ⟨56073, by norm_num⟩, p := 695881, hp := Block55808.hp695881, r := 558237, t := 609280, hrt := by decide, hc1 := Block55808.hc1695881, hpExp := Block55808.hpExp695881, ht := by decide },
  { original := ⟨56074, by norm_num⟩, p := 695899, hp := Block55808.hp695899, r := 293522, t := 365293, hrt := by decide, hc1 := Block55808.hc1695899, hpExp := Block55808.hpExp695899, ht := by decide },
  { original := ⟨56075, by norm_num⟩, p := 695927, hp := Block55808.hp695927, r := 451973, t := 594017, hrt := by decide, hc1 := Block55808.hc1695927, hpExp := Block55808.hpExp695927, ht := by decide },
  { original := ⟨56076, by norm_num⟩, p := 695939, hp := Block55808.hp695939, r := 282089, t := 251393, hrt := by decide, hc1 := Block55808.hc1695939, hpExp := Block55808.hpExp695939, ht := by decide },
  { original := ⟨56077, by norm_num⟩, p := 695999, hp := Block55808.hp695999, r := 572668, t := 674336, hrt := by decide, hc1 := Block55808.hc1695999, hpExp := Block55808.hpExp695999, ht := by decide },
  { original := ⟨56078, by norm_num⟩, p := 696019, hp := Block55808.hp696019, r := 162207, t := 263343, hrt := by decide, hc1 := Block55808.hc1696019, hpExp := Block55808.hpExp696019, ht := by decide },
  { original := ⟨56079, by norm_num⟩, p := 696061, hp := Block55808.hp696061, r := 129618, t := 688902, hrt := by decide, hc1 := Block55808.hc1696061, hpExp := Block55808.hpExp696061, ht := by decide },
  { original := ⟨56080, by norm_num⟩, p := 696077, hp := Block55808.hp696077, r := 2586, t := 52434, hrt := by decide, hc1 := Block55808.hc1696077, hpExp := Block55808.hpExp696077, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime55808 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert55808 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert55808_original : CertSeq 55808 cert55808 := by intro i; fin_cases i <;> rfl

theorem cert55808_rawRoot (i : Fin 256) : rawEval (cert55808 i).p (cert55808 i).r = 0 := by
  exact cert_rawRoot (cert55808 i)

@[simp] theorem prime55808_absNorm (i : Fin 256) :
    (prime55808 i).asIdeal.absNorm = (cert55808 i).p := by
  simp [prime55808]

@[simp] theorem prime55808_inertiaDeg (i : Fin 256) :
    (prime55808 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime55808]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert55808_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert55808_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime55808_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime55808_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
