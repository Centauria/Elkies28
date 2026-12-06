import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block83968
theorem hp1076381 : Nat.Prime 1076381 := by norm_num
theorem hc11076381 : (K28Cubic.c1 : ZMod 1076381) ≠ 0 := by decide
theorem hpExp1076381 : ¬ 1076381 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1076381 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1076399 : Nat.Prime 1076399 := by norm_num
theorem hc11076399 : (K28Cubic.c1 : ZMod 1076399) ≠ 0 := by decide
theorem hpExp1076399 : ¬ 1076399 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1076399 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1076401 : Nat.Prime 1076401 := by norm_num
theorem hc11076401 : (K28Cubic.c1 : ZMod 1076401) ≠ 0 := by decide
theorem hpExp1076401 : ¬ 1076401 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1076401 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1076429 : Nat.Prime 1076429 := by norm_num
theorem hc11076429 : (K28Cubic.c1 : ZMod 1076429) ≠ 0 := by decide
theorem hpExp1076429 : ¬ 1076429 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1076429 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1076447 : Nat.Prime 1076447 := by norm_num
theorem hc11076447 : (K28Cubic.c1 : ZMod 1076447) ≠ 0 := by decide
theorem hpExp1076447 : ¬ 1076447 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1076447 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1076473 : Nat.Prime 1076473 := by norm_num
theorem hc11076473 : (K28Cubic.c1 : ZMod 1076473) ≠ 0 := by decide
theorem hpExp1076473 : ¬ 1076473 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1076473 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1076477 : Nat.Prime 1076477 := by norm_num
theorem hc11076477 : (K28Cubic.c1 : ZMod 1076477) ≠ 0 := by decide
theorem hpExp1076477 : ¬ 1076477 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1076477 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1076501 : Nat.Prime 1076501 := by norm_num
theorem hc11076501 : (K28Cubic.c1 : ZMod 1076501) ≠ 0 := by decide
theorem hpExp1076501 : ¬ 1076501 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1076501 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1076503 : Nat.Prime 1076503 := by norm_num
theorem hc11076503 : (K28Cubic.c1 : ZMod 1076503) ≠ 0 := by decide
theorem hpExp1076503 : ¬ 1076503 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1076503 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1076507 : Nat.Prime 1076507 := by norm_num
theorem hc11076507 : (K28Cubic.c1 : ZMod 1076507) ≠ 0 := by decide
theorem hpExp1076507 : ¬ 1076507 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1076507 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1076513 : Nat.Prime 1076513 := by norm_num
theorem hc11076513 : (K28Cubic.c1 : ZMod 1076513) ≠ 0 := by decide
theorem hpExp1076513 : ¬ 1076513 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1076513 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1076557 : Nat.Prime 1076557 := by norm_num
theorem hc11076557 : (K28Cubic.c1 : ZMod 1076557) ≠ 0 := by decide
theorem hpExp1076557 : ¬ 1076557 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1076557 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1076587 : Nat.Prime 1076587 := by norm_num
theorem hc11076587 : (K28Cubic.c1 : ZMod 1076587) ≠ 0 := by decide
theorem hpExp1076587 : ¬ 1076587 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1076587 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1076611 : Nat.Prime 1076611 := by norm_num
theorem hc11076611 : (K28Cubic.c1 : ZMod 1076611) ≠ 0 := by decide
theorem hpExp1076611 : ¬ 1076611 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1076611 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1076639 : Nat.Prime 1076639 := by norm_num
theorem hc11076639 : (K28Cubic.c1 : ZMod 1076639) ≠ 0 := by decide
theorem hpExp1076639 : ¬ 1076639 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1076639 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1076657 : Nat.Prime 1076657 := by norm_num
theorem hc11076657 : (K28Cubic.c1 : ZMod 1076657) ≠ 0 := by decide
theorem hpExp1076657 : ¬ 1076657 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1076657 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1076707 : Nat.Prime 1076707 := by norm_num
theorem hc11076707 : (K28Cubic.c1 : ZMod 1076707) ≠ 0 := by decide
theorem hpExp1076707 : ¬ 1076707 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1076707 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1076717 : Nat.Prime 1076717 := by norm_num
theorem hc11076717 : (K28Cubic.c1 : ZMod 1076717) ≠ 0 := by decide
theorem hpExp1076717 : ¬ 1076717 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1076717 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1076767 : Nat.Prime 1076767 := by norm_num
theorem hc11076767 : (K28Cubic.c1 : ZMod 1076767) ≠ 0 := by decide
theorem hpExp1076767 : ¬ 1076767 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1076767 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1076771 : Nat.Prime 1076771 := by norm_num
theorem hc11076771 : (K28Cubic.c1 : ZMod 1076771) ≠ 0 := by decide
theorem hpExp1076771 : ¬ 1076771 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1076771 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1076773 : Nat.Prime 1076773 := by norm_num
theorem hc11076773 : (K28Cubic.c1 : ZMod 1076773) ≠ 0 := by decide
theorem hpExp1076773 : ¬ 1076773 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1076773 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1076813 : Nat.Prime 1076813 := by norm_num
theorem hc11076813 : (K28Cubic.c1 : ZMod 1076813) ≠ 0 := by decide
theorem hpExp1076813 : ¬ 1076813 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1076813 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1076821 : Nat.Prime 1076821 := by norm_num
theorem hc11076821 : (K28Cubic.c1 : ZMod 1076821) ≠ 0 := by decide
theorem hpExp1076821 : ¬ 1076821 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1076821 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1076843 : Nat.Prime 1076843 := by norm_num
theorem hc11076843 : (K28Cubic.c1 : ZMod 1076843) ≠ 0 := by decide
theorem hpExp1076843 : ¬ 1076843 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1076843 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1076861 : Nat.Prime 1076861 := by norm_num
theorem hc11076861 : (K28Cubic.c1 : ZMod 1076861) ≠ 0 := by decide
theorem hpExp1076861 : ¬ 1076861 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1076861 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1076869 : Nat.Prime 1076869 := by norm_num
theorem hc11076869 : (K28Cubic.c1 : ZMod 1076869) ≠ 0 := by decide
theorem hpExp1076869 : ¬ 1076869 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1076869 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1076879 : Nat.Prime 1076879 := by norm_num
theorem hc11076879 : (K28Cubic.c1 : ZMod 1076879) ≠ 0 := by decide
theorem hpExp1076879 : ¬ 1076879 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1076879 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1076917 : Nat.Prime 1076917 := by norm_num
theorem hc11076917 : (K28Cubic.c1 : ZMod 1076917) ≠ 0 := by decide
theorem hpExp1076917 : ¬ 1076917 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1076917 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1076921 : Nat.Prime 1076921 := by norm_num
theorem hc11076921 : (K28Cubic.c1 : ZMod 1076921) ≠ 0 := by decide
theorem hpExp1076921 : ¬ 1076921 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1076921 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1076981 : Nat.Prime 1076981 := by norm_num
theorem hc11076981 : (K28Cubic.c1 : ZMod 1076981) ≠ 0 := by decide
theorem hpExp1076981 : ¬ 1076981 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1076981 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1077017 : Nat.Prime 1077017 := by norm_num
theorem hc11077017 : (K28Cubic.c1 : ZMod 1077017) ≠ 0 := by decide
theorem hpExp1077017 : ¬ 1077017 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1077017 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1077059 : Nat.Prime 1077059 := by norm_num
theorem hc11077059 : (K28Cubic.c1 : ZMod 1077059) ≠ 0 := by decide
theorem hpExp1077059 : ¬ 1077059 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1077059 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1077079 : Nat.Prime 1077079 := by norm_num
theorem hc11077079 : (K28Cubic.c1 : ZMod 1077079) ≠ 0 := by decide
theorem hpExp1077079 : ¬ 1077079 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1077079 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1077101 : Nat.Prime 1077101 := by norm_num
theorem hc11077101 : (K28Cubic.c1 : ZMod 1077101) ≠ 0 := by decide
theorem hpExp1077101 : ¬ 1077101 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1077101 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1077161 : Nat.Prime 1077161 := by norm_num
theorem hc11077161 : (K28Cubic.c1 : ZMod 1077161) ≠ 0 := by decide
theorem hpExp1077161 : ¬ 1077161 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1077161 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1077203 : Nat.Prime 1077203 := by norm_num
theorem hc11077203 : (K28Cubic.c1 : ZMod 1077203) ≠ 0 := by decide
theorem hpExp1077203 : ¬ 1077203 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1077203 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1077227 : Nat.Prime 1077227 := by norm_num
theorem hc11077227 : (K28Cubic.c1 : ZMod 1077227) ≠ 0 := by decide
theorem hpExp1077227 : ¬ 1077227 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1077227 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1077233 : Nat.Prime 1077233 := by norm_num
theorem hc11077233 : (K28Cubic.c1 : ZMod 1077233) ≠ 0 := by decide
theorem hpExp1077233 : ¬ 1077233 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1077233 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1077337 : Nat.Prime 1077337 := by norm_num
theorem hc11077337 : (K28Cubic.c1 : ZMod 1077337) ≠ 0 := by decide
theorem hpExp1077337 : ¬ 1077337 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1077337 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1077347 : Nat.Prime 1077347 := by norm_num
theorem hc11077347 : (K28Cubic.c1 : ZMod 1077347) ≠ 0 := by decide
theorem hpExp1077347 : ¬ 1077347 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1077347 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1077353 : Nat.Prime 1077353 := by norm_num
theorem hc11077353 : (K28Cubic.c1 : ZMod 1077353) ≠ 0 := by decide
theorem hpExp1077353 : ¬ 1077353 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1077353 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1077397 : Nat.Prime 1077397 := by norm_num
theorem hc11077397 : (K28Cubic.c1 : ZMod 1077397) ≠ 0 := by decide
theorem hpExp1077397 : ¬ 1077397 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1077397 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1077413 : Nat.Prime 1077413 := by norm_num
theorem hc11077413 : (K28Cubic.c1 : ZMod 1077413) ≠ 0 := by decide
theorem hpExp1077413 : ¬ 1077413 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1077413 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1077499 : Nat.Prime 1077499 := by norm_num
theorem hc11077499 : (K28Cubic.c1 : ZMod 1077499) ≠ 0 := by decide
theorem hpExp1077499 : ¬ 1077499 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1077499 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1077533 : Nat.Prime 1077533 := by norm_num
theorem hc11077533 : (K28Cubic.c1 : ZMod 1077533) ≠ 0 := by decide
theorem hpExp1077533 : ¬ 1077533 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1077533 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1077541 : Nat.Prime 1077541 := by norm_num
theorem hc11077541 : (K28Cubic.c1 : ZMod 1077541) ≠ 0 := by decide
theorem hpExp1077541 : ¬ 1077541 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1077541 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1077563 : Nat.Prime 1077563 := by norm_num
theorem hc11077563 : (K28Cubic.c1 : ZMod 1077563) ≠ 0 := by decide
theorem hpExp1077563 : ¬ 1077563 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1077563 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1077641 : Nat.Prime 1077641 := by norm_num
theorem hc11077641 : (K28Cubic.c1 : ZMod 1077641) ≠ 0 := by decide
theorem hpExp1077641 : ¬ 1077641 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1077641 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1077673 : Nat.Prime 1077673 := by norm_num
theorem hc11077673 : (K28Cubic.c1 : ZMod 1077673) ≠ 0 := by decide
theorem hpExp1077673 : ¬ 1077673 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1077673 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1077677 : Nat.Prime 1077677 := by norm_num
theorem hc11077677 : (K28Cubic.c1 : ZMod 1077677) ≠ 0 := by decide
theorem hpExp1077677 : ¬ 1077677 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1077677 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1077707 : Nat.Prime 1077707 := by norm_num
theorem hc11077707 : (K28Cubic.c1 : ZMod 1077707) ≠ 0 := by decide
theorem hpExp1077707 : ¬ 1077707 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1077707 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1077719 : Nat.Prime 1077719 := by norm_num
theorem hc11077719 : (K28Cubic.c1 : ZMod 1077719) ≠ 0 := by decide
theorem hpExp1077719 : ¬ 1077719 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1077719 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1077721 : Nat.Prime 1077721 := by norm_num
theorem hc11077721 : (K28Cubic.c1 : ZMod 1077721) ≠ 0 := by decide
theorem hpExp1077721 : ¬ 1077721 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1077721 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1077733 : Nat.Prime 1077733 := by norm_num
theorem hc11077733 : (K28Cubic.c1 : ZMod 1077733) ≠ 0 := by decide
theorem hpExp1077733 : ¬ 1077733 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1077733 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1077743 : Nat.Prime 1077743 := by norm_num
theorem hc11077743 : (K28Cubic.c1 : ZMod 1077743) ≠ 0 := by decide
theorem hpExp1077743 : ¬ 1077743 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1077743 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1077751 : Nat.Prime 1077751 := by norm_num
theorem hc11077751 : (K28Cubic.c1 : ZMod 1077751) ≠ 0 := by decide
theorem hpExp1077751 : ¬ 1077751 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1077751 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1077761 : Nat.Prime 1077761 := by norm_num
theorem hc11077761 : (K28Cubic.c1 : ZMod 1077761) ≠ 0 := by decide
theorem hpExp1077761 : ¬ 1077761 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1077761 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1077763 : Nat.Prime 1077763 := by norm_num
theorem hc11077763 : (K28Cubic.c1 : ZMod 1077763) ≠ 0 := by decide
theorem hpExp1077763 : ¬ 1077763 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1077763 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1077793 : Nat.Prime 1077793 := by norm_num
theorem hc11077793 : (K28Cubic.c1 : ZMod 1077793) ≠ 0 := by decide
theorem hpExp1077793 : ¬ 1077793 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1077793 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1077841 : Nat.Prime 1077841 := by norm_num
theorem hc11077841 : (K28Cubic.c1 : ZMod 1077841) ≠ 0 := by decide
theorem hpExp1077841 : ¬ 1077841 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1077841 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1077893 : Nat.Prime 1077893 := by norm_num
theorem hc11077893 : (K28Cubic.c1 : ZMod 1077893) ≠ 0 := by decide
theorem hpExp1077893 : ¬ 1077893 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1077893 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1077911 : Nat.Prime 1077911 := by norm_num
theorem hc11077911 : (K28Cubic.c1 : ZMod 1077911) ≠ 0 := by decide
theorem hpExp1077911 : ¬ 1077911 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1077911 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1077917 : Nat.Prime 1077917 := by norm_num
theorem hc11077917 : (K28Cubic.c1 : ZMod 1077917) ≠ 0 := by decide
theorem hpExp1077917 : ¬ 1077917 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1077917 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1077943 : Nat.Prime 1077943 := by norm_num
theorem hc11077943 : (K28Cubic.c1 : ZMod 1077943) ≠ 0 := by decide
theorem hpExp1077943 : ¬ 1077943 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1077943 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1077971 : Nat.Prime 1077971 := by norm_num
theorem hc11077971 : (K28Cubic.c1 : ZMod 1077971) ≠ 0 := by decide
theorem hpExp1077971 : ¬ 1077971 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1077971 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1077977 : Nat.Prime 1077977 := by norm_num
theorem hc11077977 : (K28Cubic.c1 : ZMod 1077977) ≠ 0 := by decide
theorem hpExp1077977 : ¬ 1077977 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1077977 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1077997 : Nat.Prime 1077997 := by norm_num
theorem hc11077997 : (K28Cubic.c1 : ZMod 1077997) ≠ 0 := by decide
theorem hpExp1077997 : ¬ 1077997 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1077997 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1078001 : Nat.Prime 1078001 := by norm_num
theorem hc11078001 : (K28Cubic.c1 : ZMod 1078001) ≠ 0 := by decide
theorem hpExp1078001 : ¬ 1078001 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1078001 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1078009 : Nat.Prime 1078009 := by norm_num
theorem hc11078009 : (K28Cubic.c1 : ZMod 1078009) ≠ 0 := by decide
theorem hpExp1078009 : ¬ 1078009 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1078009 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1078031 : Nat.Prime 1078031 := by norm_num
theorem hc11078031 : (K28Cubic.c1 : ZMod 1078031) ≠ 0 := by decide
theorem hpExp1078031 : ¬ 1078031 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1078031 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1078043 : Nat.Prime 1078043 := by norm_num
theorem hc11078043 : (K28Cubic.c1 : ZMod 1078043) ≠ 0 := by decide
theorem hpExp1078043 : ¬ 1078043 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1078043 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1078081 : Nat.Prime 1078081 := by norm_num
theorem hc11078081 : (K28Cubic.c1 : ZMod 1078081) ≠ 0 := by decide
theorem hpExp1078081 : ¬ 1078081 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1078081 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1078111 : Nat.Prime 1078111 := by norm_num
theorem hc11078111 : (K28Cubic.c1 : ZMod 1078111) ≠ 0 := by decide
theorem hpExp1078111 : ¬ 1078111 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1078111 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1078127 : Nat.Prime 1078127 := by norm_num
theorem hc11078127 : (K28Cubic.c1 : ZMod 1078127) ≠ 0 := by decide
theorem hpExp1078127 : ¬ 1078127 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1078127 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1078151 : Nat.Prime 1078151 := by norm_num
theorem hc11078151 : (K28Cubic.c1 : ZMod 1078151) ≠ 0 := by decide
theorem hpExp1078151 : ¬ 1078151 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1078151 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1078153 : Nat.Prime 1078153 := by norm_num
theorem hc11078153 : (K28Cubic.c1 : ZMod 1078153) ≠ 0 := by decide
theorem hpExp1078153 : ¬ 1078153 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1078153 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1078159 : Nat.Prime 1078159 := by norm_num
theorem hc11078159 : (K28Cubic.c1 : ZMod 1078159) ≠ 0 := by decide
theorem hpExp1078159 : ¬ 1078159 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1078159 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1078169 : Nat.Prime 1078169 := by norm_num
theorem hc11078169 : (K28Cubic.c1 : ZMod 1078169) ≠ 0 := by decide
theorem hpExp1078169 : ¬ 1078169 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1078169 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1078199 : Nat.Prime 1078199 := by norm_num
theorem hc11078199 : (K28Cubic.c1 : ZMod 1078199) ≠ 0 := by decide
theorem hpExp1078199 : ¬ 1078199 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1078199 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1078219 : Nat.Prime 1078219 := by norm_num
theorem hc11078219 : (K28Cubic.c1 : ZMod 1078219) ≠ 0 := by decide
theorem hpExp1078219 : ¬ 1078219 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1078219 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1078247 : Nat.Prime 1078247 := by norm_num
theorem hc11078247 : (K28Cubic.c1 : ZMod 1078247) ≠ 0 := by decide
theorem hpExp1078247 : ¬ 1078247 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1078247 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1078331 : Nat.Prime 1078331 := by norm_num
theorem hc11078331 : (K28Cubic.c1 : ZMod 1078331) ≠ 0 := by decide
theorem hpExp1078331 : ¬ 1078331 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1078331 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1078333 : Nat.Prime 1078333 := by norm_num
theorem hc11078333 : (K28Cubic.c1 : ZMod 1078333) ≠ 0 := by decide
theorem hpExp1078333 : ¬ 1078333 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1078333 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1078367 : Nat.Prime 1078367 := by norm_num
theorem hc11078367 : (K28Cubic.c1 : ZMod 1078367) ≠ 0 := by decide
theorem hpExp1078367 : ¬ 1078367 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1078367 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1078387 : Nat.Prime 1078387 := by norm_num
theorem hc11078387 : (K28Cubic.c1 : ZMod 1078387) ≠ 0 := by decide
theorem hpExp1078387 : ¬ 1078387 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1078387 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1078403 : Nat.Prime 1078403 := by norm_num
theorem hc11078403 : (K28Cubic.c1 : ZMod 1078403) ≠ 0 := by decide
theorem hpExp1078403 : ¬ 1078403 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1078403 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1078409 : Nat.Prime 1078409 := by norm_num
theorem hc11078409 : (K28Cubic.c1 : ZMod 1078409) ≠ 0 := by decide
theorem hpExp1078409 : ¬ 1078409 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1078409 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1078417 : Nat.Prime 1078417 := by norm_num
theorem hc11078417 : (K28Cubic.c1 : ZMod 1078417) ≠ 0 := by decide
theorem hpExp1078417 : ¬ 1078417 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1078417 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1078471 : Nat.Prime 1078471 := by norm_num
theorem hc11078471 : (K28Cubic.c1 : ZMod 1078471) ≠ 0 := by decide
theorem hpExp1078471 : ¬ 1078471 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1078471 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1078489 : Nat.Prime 1078489 := by norm_num
theorem hc11078489 : (K28Cubic.c1 : ZMod 1078489) ≠ 0 := by decide
theorem hpExp1078489 : ¬ 1078489 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1078489 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1078507 : Nat.Prime 1078507 := by norm_num
theorem hc11078507 : (K28Cubic.c1 : ZMod 1078507) ≠ 0 := by decide
theorem hpExp1078507 : ¬ 1078507 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1078507 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1078537 : Nat.Prime 1078537 := by norm_num
theorem hc11078537 : (K28Cubic.c1 : ZMod 1078537) ≠ 0 := by decide
theorem hpExp1078537 : ¬ 1078537 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1078537 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1078589 : Nat.Prime 1078589 := by norm_num
theorem hc11078589 : (K28Cubic.c1 : ZMod 1078589) ≠ 0 := by decide
theorem hpExp1078589 : ¬ 1078589 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1078589 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1078643 : Nat.Prime 1078643 := by norm_num
theorem hc11078643 : (K28Cubic.c1 : ZMod 1078643) ≠ 0 := by decide
theorem hpExp1078643 : ¬ 1078643 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1078643 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1078673 : Nat.Prime 1078673 := by norm_num
theorem hc11078673 : (K28Cubic.c1 : ZMod 1078673) ≠ 0 := by decide
theorem hpExp1078673 : ¬ 1078673 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1078673 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1078681 : Nat.Prime 1078681 := by norm_num
theorem hc11078681 : (K28Cubic.c1 : ZMod 1078681) ≠ 0 := by decide
theorem hpExp1078681 : ¬ 1078681 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1078681 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1078691 : Nat.Prime 1078691 := by norm_num
theorem hc11078691 : (K28Cubic.c1 : ZMod 1078691) ≠ 0 := by decide
theorem hpExp1078691 : ¬ 1078691 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1078691 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1078699 : Nat.Prime 1078699 := by norm_num
theorem hc11078699 : (K28Cubic.c1 : ZMod 1078699) ≠ 0 := by decide
theorem hpExp1078699 : ¬ 1078699 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1078699 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1078717 : Nat.Prime 1078717 := by norm_num
theorem hc11078717 : (K28Cubic.c1 : ZMod 1078717) ≠ 0 := by decide
theorem hpExp1078717 : ¬ 1078717 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1078717 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1078733 : Nat.Prime 1078733 := by norm_num
theorem hc11078733 : (K28Cubic.c1 : ZMod 1078733) ≠ 0 := by decide
theorem hpExp1078733 : ¬ 1078733 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1078733 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1078757 : Nat.Prime 1078757 := by norm_num
theorem hc11078757 : (K28Cubic.c1 : ZMod 1078757) ≠ 0 := by decide
theorem hpExp1078757 : ¬ 1078757 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1078757 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1078789 : Nat.Prime 1078789 := by norm_num
theorem hc11078789 : (K28Cubic.c1 : ZMod 1078789) ≠ 0 := by decide
theorem hpExp1078789 : ¬ 1078789 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1078789 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1078813 : Nat.Prime 1078813 := by norm_num
theorem hc11078813 : (K28Cubic.c1 : ZMod 1078813) ≠ 0 := by decide
theorem hpExp1078813 : ¬ 1078813 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1078813 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1078841 : Nat.Prime 1078841 := by norm_num
theorem hc11078841 : (K28Cubic.c1 : ZMod 1078841) ≠ 0 := by decide
theorem hpExp1078841 : ¬ 1078841 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1078841 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1078849 : Nat.Prime 1078849 := by norm_num
theorem hc11078849 : (K28Cubic.c1 : ZMod 1078849) ≠ 0 := by decide
theorem hpExp1078849 : ¬ 1078849 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1078849 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1078879 : Nat.Prime 1078879 := by norm_num
theorem hc11078879 : (K28Cubic.c1 : ZMod 1078879) ≠ 0 := by decide
theorem hpExp1078879 : ¬ 1078879 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1078879 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1078943 : Nat.Prime 1078943 := by norm_num
theorem hc11078943 : (K28Cubic.c1 : ZMod 1078943) ≠ 0 := by decide
theorem hpExp1078943 : ¬ 1078943 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1078943 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1078951 : Nat.Prime 1078951 := by norm_num
theorem hc11078951 : (K28Cubic.c1 : ZMod 1078951) ≠ 0 := by decide
theorem hpExp1078951 : ¬ 1078951 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1078951 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1078967 : Nat.Prime 1078967 := by norm_num
theorem hc11078967 : (K28Cubic.c1 : ZMod 1078967) ≠ 0 := by decide
theorem hpExp1078967 : ¬ 1078967 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1078967 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1078981 : Nat.Prime 1078981 := by norm_num
theorem hc11078981 : (K28Cubic.c1 : ZMod 1078981) ≠ 0 := by decide
theorem hpExp1078981 : ¬ 1078981 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1078981 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1079009 : Nat.Prime 1079009 := by norm_num
theorem hc11079009 : (K28Cubic.c1 : ZMod 1079009) ≠ 0 := by decide
theorem hpExp1079009 : ¬ 1079009 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1079009 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1079021 : Nat.Prime 1079021 := by norm_num
theorem hc11079021 : (K28Cubic.c1 : ZMod 1079021) ≠ 0 := by decide
theorem hpExp1079021 : ¬ 1079021 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1079021 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1079033 : Nat.Prime 1079033 := by norm_num
theorem hc11079033 : (K28Cubic.c1 : ZMod 1079033) ≠ 0 := by decide
theorem hpExp1079033 : ¬ 1079033 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1079033 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1079053 : Nat.Prime 1079053 := by norm_num
theorem hc11079053 : (K28Cubic.c1 : ZMod 1079053) ≠ 0 := by decide
theorem hpExp1079053 : ¬ 1079053 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1079053 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1079059 : Nat.Prime 1079059 := by norm_num
theorem hc11079059 : (K28Cubic.c1 : ZMod 1079059) ≠ 0 := by decide
theorem hpExp1079059 : ¬ 1079059 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1079059 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1079077 : Nat.Prime 1079077 := by norm_num
theorem hc11079077 : (K28Cubic.c1 : ZMod 1079077) ≠ 0 := by decide
theorem hpExp1079077 : ¬ 1079077 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1079077 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1079093 : Nat.Prime 1079093 := by norm_num
theorem hc11079093 : (K28Cubic.c1 : ZMod 1079093) ≠ 0 := by decide
theorem hpExp1079093 : ¬ 1079093 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1079093 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1079107 : Nat.Prime 1079107 := by norm_num
theorem hc11079107 : (K28Cubic.c1 : ZMod 1079107) ≠ 0 := by decide
theorem hpExp1079107 : ¬ 1079107 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1079107 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1079123 : Nat.Prime 1079123 := by norm_num
theorem hc11079123 : (K28Cubic.c1 : ZMod 1079123) ≠ 0 := by decide
theorem hpExp1079123 : ¬ 1079123 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1079123 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1079147 : Nat.Prime 1079147 := by norm_num
theorem hc11079147 : (K28Cubic.c1 : ZMod 1079147) ≠ 0 := by decide
theorem hpExp1079147 : ¬ 1079147 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1079147 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1079173 : Nat.Prime 1079173 := by norm_num
theorem hc11079173 : (K28Cubic.c1 : ZMod 1079173) ≠ 0 := by decide
theorem hpExp1079173 : ¬ 1079173 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1079173 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1079189 : Nat.Prime 1079189 := by norm_num
theorem hc11079189 : (K28Cubic.c1 : ZMod 1079189) ≠ 0 := by decide
theorem hpExp1079189 : ¬ 1079189 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1079189 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1079213 : Nat.Prime 1079213 := by norm_num
theorem hc11079213 : (K28Cubic.c1 : ZMod 1079213) ≠ 0 := by decide
theorem hpExp1079213 : ¬ 1079213 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1079213 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1079227 : Nat.Prime 1079227 := by norm_num
theorem hc11079227 : (K28Cubic.c1 : ZMod 1079227) ≠ 0 := by decide
theorem hpExp1079227 : ¬ 1079227 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1079227 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1079233 : Nat.Prime 1079233 := by norm_num
theorem hc11079233 : (K28Cubic.c1 : ZMod 1079233) ≠ 0 := by decide
theorem hpExp1079233 : ¬ 1079233 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1079233 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1079251 : Nat.Prime 1079251 := by norm_num
theorem hc11079251 : (K28Cubic.c1 : ZMod 1079251) ≠ 0 := by decide
theorem hpExp1079251 : ¬ 1079251 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1079251 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1079291 : Nat.Prime 1079291 := by norm_num
theorem hc11079291 : (K28Cubic.c1 : ZMod 1079291) ≠ 0 := by decide
theorem hpExp1079291 : ¬ 1079291 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1079291 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1079297 : Nat.Prime 1079297 := by norm_num
theorem hc11079297 : (K28Cubic.c1 : ZMod 1079297) ≠ 0 := by decide
theorem hpExp1079297 : ¬ 1079297 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1079297 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1079311 : Nat.Prime 1079311 := by norm_num
theorem hc11079311 : (K28Cubic.c1 : ZMod 1079311) ≠ 0 := by decide
theorem hpExp1079311 : ¬ 1079311 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1079311 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1079317 : Nat.Prime 1079317 := by norm_num
theorem hc11079317 : (K28Cubic.c1 : ZMod 1079317) ≠ 0 := by decide
theorem hpExp1079317 : ¬ 1079317 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1079317 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1079329 : Nat.Prime 1079329 := by norm_num
theorem hc11079329 : (K28Cubic.c1 : ZMod 1079329) ≠ 0 := by decide
theorem hpExp1079329 : ¬ 1079329 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1079329 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1079357 : Nat.Prime 1079357 := by norm_num
theorem hc11079357 : (K28Cubic.c1 : ZMod 1079357) ≠ 0 := by decide
theorem hpExp1079357 : ¬ 1079357 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1079357 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1079359 : Nat.Prime 1079359 := by norm_num
theorem hc11079359 : (K28Cubic.c1 : ZMod 1079359) ≠ 0 := by decide
theorem hpExp1079359 : ¬ 1079359 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1079359 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1079369 : Nat.Prime 1079369 := by norm_num
theorem hc11079369 : (K28Cubic.c1 : ZMod 1079369) ≠ 0 := by decide
theorem hpExp1079369 : ¬ 1079369 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1079369 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1079383 : Nat.Prime 1079383 := by norm_num
theorem hc11079383 : (K28Cubic.c1 : ZMod 1079383) ≠ 0 := by decide
theorem hpExp1079383 : ¬ 1079383 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1079383 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1079417 : Nat.Prime 1079417 := by norm_num
theorem hc11079417 : (K28Cubic.c1 : ZMod 1079417) ≠ 0 := by decide
theorem hpExp1079417 : ¬ 1079417 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1079417 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1079431 : Nat.Prime 1079431 := by norm_num
theorem hc11079431 : (K28Cubic.c1 : ZMod 1079431) ≠ 0 := by decide
theorem hpExp1079431 : ¬ 1079431 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1079431 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1079453 : Nat.Prime 1079453 := by norm_num
theorem hc11079453 : (K28Cubic.c1 : ZMod 1079453) ≠ 0 := by decide
theorem hpExp1079453 : ¬ 1079453 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1079453 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1079473 : Nat.Prime 1079473 := by norm_num
theorem hc11079473 : (K28Cubic.c1 : ZMod 1079473) ≠ 0 := by decide
theorem hpExp1079473 : ¬ 1079473 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1079473 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1079503 : Nat.Prime 1079503 := by norm_num
theorem hc11079503 : (K28Cubic.c1 : ZMod 1079503) ≠ 0 := by decide
theorem hpExp1079503 : ¬ 1079503 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1079503 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1079531 : Nat.Prime 1079531 := by norm_num
theorem hc11079531 : (K28Cubic.c1 : ZMod 1079531) ≠ 0 := by decide
theorem hpExp1079531 : ¬ 1079531 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1079531 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1079539 : Nat.Prime 1079539 := by norm_num
theorem hc11079539 : (K28Cubic.c1 : ZMod 1079539) ≠ 0 := by decide
theorem hpExp1079539 : ¬ 1079539 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1079539 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1079569 : Nat.Prime 1079569 := by norm_num
theorem hc11079569 : (K28Cubic.c1 : ZMod 1079569) ≠ 0 := by decide
theorem hpExp1079569 : ¬ 1079569 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1079569 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1079621 : Nat.Prime 1079621 := by norm_num
theorem hc11079621 : (K28Cubic.c1 : ZMod 1079621) ≠ 0 := by decide
theorem hpExp1079621 : ¬ 1079621 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1079621 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1079633 : Nat.Prime 1079633 := by norm_num
theorem hc11079633 : (K28Cubic.c1 : ZMod 1079633) ≠ 0 := by decide
theorem hpExp1079633 : ¬ 1079633 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1079633 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1079651 : Nat.Prime 1079651 := by norm_num
theorem hc11079651 : (K28Cubic.c1 : ZMod 1079651) ≠ 0 := by decide
theorem hpExp1079651 : ¬ 1079651 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1079651 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1079669 : Nat.Prime 1079669 := by norm_num
theorem hc11079669 : (K28Cubic.c1 : ZMod 1079669) ≠ 0 := by decide
theorem hpExp1079669 : ¬ 1079669 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1079669 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1079681 : Nat.Prime 1079681 := by norm_num
theorem hc11079681 : (K28Cubic.c1 : ZMod 1079681) ≠ 0 := by decide
theorem hpExp1079681 : ¬ 1079681 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1079681 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1079711 : Nat.Prime 1079711 := by norm_num
theorem hc11079711 : (K28Cubic.c1 : ZMod 1079711) ≠ 0 := by decide
theorem hpExp1079711 : ¬ 1079711 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1079711 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1079717 : Nat.Prime 1079717 := by norm_num
theorem hc11079717 : (K28Cubic.c1 : ZMod 1079717) ≠ 0 := by decide
theorem hpExp1079717 : ¬ 1079717 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1079717 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1079753 : Nat.Prime 1079753 := by norm_num
theorem hc11079753 : (K28Cubic.c1 : ZMod 1079753) ≠ 0 := by decide
theorem hpExp1079753 : ¬ 1079753 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1079753 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1079777 : Nat.Prime 1079777 := by norm_num
theorem hc11079777 : (K28Cubic.c1 : ZMod 1079777) ≠ 0 := by decide
theorem hpExp1079777 : ¬ 1079777 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1079777 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1079779 : Nat.Prime 1079779 := by norm_num
theorem hc11079779 : (K28Cubic.c1 : ZMod 1079779) ≠ 0 := by decide
theorem hpExp1079779 : ¬ 1079779 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1079779 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1079783 : Nat.Prime 1079783 := by norm_num
theorem hc11079783 : (K28Cubic.c1 : ZMod 1079783) ≠ 0 := by decide
theorem hpExp1079783 : ¬ 1079783 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1079783 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1079809 : Nat.Prime 1079809 := by norm_num
theorem hc11079809 : (K28Cubic.c1 : ZMod 1079809) ≠ 0 := by decide
theorem hpExp1079809 : ¬ 1079809 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1079809 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1079821 : Nat.Prime 1079821 := by norm_num
theorem hc11079821 : (K28Cubic.c1 : ZMod 1079821) ≠ 0 := by decide
theorem hpExp1079821 : ¬ 1079821 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1079821 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1079849 : Nat.Prime 1079849 := by norm_num
theorem hc11079849 : (K28Cubic.c1 : ZMod 1079849) ≠ 0 := by decide
theorem hpExp1079849 : ¬ 1079849 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1079849 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1079861 : Nat.Prime 1079861 := by norm_num
theorem hc11079861 : (K28Cubic.c1 : ZMod 1079861) ≠ 0 := by decide
theorem hpExp1079861 : ¬ 1079861 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1079861 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1079867 : Nat.Prime 1079867 := by norm_num
theorem hc11079867 : (K28Cubic.c1 : ZMod 1079867) ≠ 0 := by decide
theorem hpExp1079867 : ¬ 1079867 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1079867 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1079879 : Nat.Prime 1079879 := by norm_num
theorem hc11079879 : (K28Cubic.c1 : ZMod 1079879) ≠ 0 := by decide
theorem hpExp1079879 : ¬ 1079879 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1079879 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1079887 : Nat.Prime 1079887 := by norm_num
theorem hc11079887 : (K28Cubic.c1 : ZMod 1079887) ≠ 0 := by decide
theorem hpExp1079887 : ¬ 1079887 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1079887 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1079927 : Nat.Prime 1079927 := by norm_num
theorem hc11079927 : (K28Cubic.c1 : ZMod 1079927) ≠ 0 := by decide
theorem hpExp1079927 : ¬ 1079927 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1079927 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1079929 : Nat.Prime 1079929 := by norm_num
theorem hc11079929 : (K28Cubic.c1 : ZMod 1079929) ≠ 0 := by decide
theorem hpExp1079929 : ¬ 1079929 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1079929 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block83968

/-- Raw-root certificates 83968 through 84223; original columns are stored explicitly. -/
def cert83968 : Fin 256 → RootCert := ![
  { original := ⟨83985, by norm_num⟩, p := 1076381, hp := Block83968.hp1076381, r := 30412, t := 395916, hrt := by decide, hc1 := Block83968.hc11076381, hpExp := Block83968.hpExp1076381, ht := by decide },
  { original := ⟨83986, by norm_num⟩, p := 1076381, hp := Block83968.hp1076381, r := 210208, t := 201180, hrt := by decide, hc1 := Block83968.hc11076381, hpExp := Block83968.hpExp1076381, ht := by decide },
  { original := ⟨83987, by norm_num⟩, p := 1076381, hp := Block83968.hp1076381, r := 874810, t := 479285, hrt := by decide, hc1 := Block83968.hc11076381, hpExp := Block83968.hpExp1076381, ht := by decide },
  { original := ⟨83988, by norm_num⟩, p := 1076399, hp := Block83968.hp1076399, r := 139408, t := 638159, hrt := by decide, hc1 := Block83968.hc11076399, hpExp := Block83968.hpExp1076399, ht := by decide },
  { original := ⟨83989, by norm_num⟩, p := 1076399, hp := Block83968.hp1076399, r := 186740, t := 817445, hrt := by decide, hc1 := Block83968.hc11076399, hpExp := Block83968.hpExp1076399, ht := by decide },
  { original := ⟨83990, by norm_num⟩, p := 1076399, hp := Block83968.hp1076399, r := 964415, t := 697194, hrt := by decide, hc1 := Block83968.hc11076399, hpExp := Block83968.hpExp1076399, ht := by decide },
  { original := ⟨83991, by norm_num⟩, p := 1076401, hp := Block83968.hp1076401, r := 462494, t := 494535, hrt := by decide, hc1 := Block83968.hc11076401, hpExp := Block83968.hpExp1076401, ht := by decide },
  { original := ⟨83992, by norm_num⟩, p := 1076429, hp := Block83968.hp1076429, r := 110669, t := 55260, hrt := by decide, hc1 := Block83968.hc11076429, hpExp := Block83968.hpExp1076429, ht := by decide },
  { original := ⟨83993, by norm_num⟩, p := 1076429, hp := Block83968.hp1076429, r := 404542, t := 78412, hrt := by decide, hc1 := Block83968.hc11076429, hpExp := Block83968.hpExp1076429, ht := by decide },
  { original := ⟨83994, by norm_num⟩, p := 1076429, hp := Block83968.hp1076429, r := 934551, t := 942757, hrt := by decide, hc1 := Block83968.hc11076429, hpExp := Block83968.hpExp1076429, ht := by decide },
  { original := ⟨83995, by norm_num⟩, p := 1076447, hp := Block83968.hp1076447, r := 705553, t := 197852, hrt := by decide, hc1 := Block83968.hc11076447, hpExp := Block83968.hpExp1076447, ht := by decide },
  { original := ⟨83996, by norm_num⟩, p := 1076473, hp := Block83968.hp1076473, r := 477085, t := 380304, hrt := by decide, hc1 := Block83968.hc11076473, hpExp := Block83968.hpExp1076473, ht := by decide },
  { original := ⟨83997, by norm_num⟩, p := 1076477, hp := Block83968.hp1076477, r := 239394, t := 217798, hrt := by decide, hc1 := Block83968.hc11076477, hpExp := Block83968.hpExp1076477, ht := by decide },
  { original := ⟨83998, by norm_num⟩, p := 1076501, hp := Block83968.hp1076501, r := 472077, t := 579630, hrt := by decide, hc1 := Block83968.hc11076501, hpExp := Block83968.hpExp1076501, ht := by decide },
  { original := ⟨83999, by norm_num⟩, p := 1076501, hp := Block83968.hp1076501, r := 493336, t := 807557, hrt := by decide, hc1 := Block83968.hc11076501, hpExp := Block83968.hpExp1076501, ht := by decide },
  { original := ⟨84000, by norm_num⟩, p := 1076501, hp := Block83968.hp1076501, r := 1006749, t := 765815, hrt := by decide, hc1 := Block83968.hc11076501, hpExp := Block83968.hpExp1076501, ht := by decide },
  { original := ⟨84001, by norm_num⟩, p := 1076503, hp := Block83968.hp1076503, r := 216656, t := 986940, hrt := by decide, hc1 := Block83968.hc11076503, hpExp := Block83968.hpExp1076503, ht := by decide },
  { original := ⟨84002, by norm_num⟩, p := 1076507, hp := Block83968.hp1076507, r := 666523, t := 513337, hrt := by decide, hc1 := Block83968.hc11076507, hpExp := Block83968.hpExp1076507, ht := by decide },
  { original := ⟨84003, by norm_num⟩, p := 1076513, hp := Block83968.hp1076513, r := 320885, t := 280458, hrt := by decide, hc1 := Block83968.hc11076513, hpExp := Block83968.hpExp1076513, ht := by decide },
  { original := ⟨84004, by norm_num⟩, p := 1076557, hp := Block83968.hp1076557, r := 79938, t := 728280, hrt := by decide, hc1 := Block83968.hc11076557, hpExp := Block83968.hpExp1076557, ht := by decide },
  { original := ⟨84005, by norm_num⟩, p := 1076587, hp := Block83968.hp1076587, r := 71813, t := 481435, hrt := by decide, hc1 := Block83968.hc11076587, hpExp := Block83968.hpExp1076587, ht := by decide },
  { original := ⟨84006, by norm_num⟩, p := 1076587, hp := Block83968.hp1076587, r := 338125, t := 983138, hrt := by decide, hc1 := Block83968.hc11076587, hpExp := Block83968.hpExp1076587, ht := by decide },
  { original := ⟨84007, by norm_num⟩, p := 1076587, hp := Block83968.hp1076587, r := 646774, t := 688601, hrt := by decide, hc1 := Block83968.hc11076587, hpExp := Block83968.hpExp1076587, ht := by decide },
  { original := ⟨84008, by norm_num⟩, p := 1076611, hp := Block83968.hp1076611, r := 231876, t := 716948, hrt := by decide, hc1 := Block83968.hc11076611, hpExp := Block83968.hpExp1076611, ht := by decide },
  { original := ⟨84009, by norm_num⟩, p := 1076611, hp := Block83968.hp1076611, r := 545041, t := 820689, hrt := by decide, hc1 := Block83968.hc11076611, hpExp := Block83968.hpExp1076611, ht := by decide },
  { original := ⟨84010, by norm_num⟩, p := 1076611, hp := Block83968.hp1076611, r := 1023661, t := 615585, hrt := by decide, hc1 := Block83968.hc11076611, hpExp := Block83968.hpExp1076611, ht := by decide },
  { original := ⟨84011, by norm_num⟩, p := 1076639, hp := Block83968.hp1076639, r := 21959, t := 280661, hrt := by decide, hc1 := Block83968.hc11076639, hpExp := Block83968.hpExp1076639, ht := by decide },
  { original := ⟨84012, by norm_num⟩, p := 1076639, hp := Block83968.hp1076639, r := 81240, t := 340503, hrt := by decide, hc1 := Block83968.hc11076639, hpExp := Block83968.hpExp1076639, ht := by decide },
  { original := ⟨84013, by norm_num⟩, p := 1076639, hp := Block83968.hp1076639, r := 676547, t := 455475, hrt := by decide, hc1 := Block83968.hc11076639, hpExp := Block83968.hpExp1076639, ht := by decide },
  { original := ⟨84014, by norm_num⟩, p := 1076657, hp := Block83968.hp1076657, r := 356730, t := 562066, hrt := by decide, hc1 := Block83968.hc11076657, hpExp := Block83968.hpExp1076657, ht := by decide },
  { original := ⟨84015, by norm_num⟩, p := 1076707, hp := Block83968.hp1076707, r := 122014, t := 672879, hrt := by decide, hc1 := Block83968.hc11076707, hpExp := Block83968.hpExp1076707, ht := by decide },
  { original := ⟨84016, by norm_num⟩, p := 1076717, hp := Block83968.hp1076717, r := 377489, t := 295959, hrt := by decide, hc1 := Block83968.hc11076717, hpExp := Block83968.hpExp1076717, ht := by decide },
  { original := ⟨84017, by norm_num⟩, p := 1076767, hp := Block83968.hp1076767, r := 244680, t := 205863, hrt := by decide, hc1 := Block83968.hc11076767, hpExp := Block83968.hpExp1076767, ht := by decide },
  { original := ⟨84018, by norm_num⟩, p := 1076771, hp := Block83968.hp1076771, r := 16234, t := 355864, hrt := by decide, hc1 := Block83968.hc11076771, hpExp := Block83968.hpExp1076771, ht := by decide },
  { original := ⟨84019, by norm_num⟩, p := 1076773, hp := Block83968.hp1076773, r := 846940, t := 367756, hrt := by decide, hc1 := Block83968.hc11076773, hpExp := Block83968.hpExp1076773, ht := by decide },
  { original := ⟨84020, by norm_num⟩, p := 1076813, hp := Block83968.hp1076813, r := 870152, t := 1009362, hrt := by decide, hc1 := Block83968.hc11076813, hpExp := Block83968.hpExp1076813, ht := by decide },
  { original := ⟨84021, by norm_num⟩, p := 1076821, hp := Block83968.hp1076821, r := 837047, t := 1072022, hrt := by decide, hc1 := Block83968.hc11076821, hpExp := Block83968.hpExp1076821, ht := by decide },
  { original := ⟨84022, by norm_num⟩, p := 1076821, hp := Block83968.hp1076821, r := 1001817, t := 750750, hrt := by decide, hc1 := Block83968.hc11076821, hpExp := Block83968.hpExp1076821, ht := by decide },
  { original := ⟨84023, by norm_num⟩, p := 1076821, hp := Block83968.hp1076821, r := 1059333, t := 330870, hrt := by decide, hc1 := Block83968.hc11076821, hpExp := Block83968.hpExp1076821, ht := by decide },
  { original := ⟨84024, by norm_num⟩, p := 1076843, hp := Block83968.hp1076843, r := 898899, t := 644214, hrt := by decide, hc1 := Block83968.hc11076843, hpExp := Block83968.hpExp1076843, ht := by decide },
  { original := ⟨84025, by norm_num⟩, p := 1076861, hp := Block83968.hp1076861, r := 833277, t := 123689, hrt := by decide, hc1 := Block83968.hc11076861, hpExp := Block83968.hpExp1076861, ht := by decide },
  { original := ⟨84026, by norm_num⟩, p := 1076869, hp := Block83968.hp1076869, r := 105855, t := 372931, hrt := by decide, hc1 := Block83968.hc11076869, hpExp := Block83968.hpExp1076869, ht := by decide },
  { original := ⟨84027, by norm_num⟩, p := 1076879, hp := Block83968.hp1076879, r := 51997, t := 452807, hrt := by decide, hc1 := Block83968.hc11076879, hpExp := Block83968.hpExp1076879, ht := by decide },
  { original := ⟨84028, by norm_num⟩, p := 1076879, hp := Block83968.hp1076879, r := 869105, t := 252935, hrt := by decide, hc1 := Block83968.hc11076879, hpExp := Block83968.hpExp1076879, ht := by decide },
  { original := ⟨84029, by norm_num⟩, p := 1076879, hp := Block83968.hp1076879, r := 1057202, t := 371137, hrt := by decide, hc1 := Block83968.hc11076879, hpExp := Block83968.hpExp1076879, ht := by decide },
  { original := ⟨84030, by norm_num⟩, p := 1076917, hp := Block83968.hp1076917, r := 746253, t := 724083, hrt := by decide, hc1 := Block83968.hc11076917, hpExp := Block83968.hpExp1076917, ht := by decide },
  { original := ⟨84031, by norm_num⟩, p := 1076921, hp := Block83968.hp1076921, r := 979433, t := 427502, hrt := by decide, hc1 := Block83968.hc11076921, hpExp := Block83968.hpExp1076921, ht := by decide },
  { original := ⟨84032, by norm_num⟩, p := 1076981, hp := Block83968.hp1076981, r := 1076979, t := 784931, hrt := by decide, hc1 := Block83968.hc11076981, hpExp := Block83968.hpExp1076981, ht := by decide },
  { original := ⟨84033, by norm_num⟩, p := 1077017, hp := Block83968.hp1077017, r := 671500, t := 917035, hrt := by decide, hc1 := Block83968.hc11077017, hpExp := Block83968.hpExp1077017, ht := by decide },
  { original := ⟨84034, by norm_num⟩, p := 1077059, hp := Block83968.hp1077059, r := 586832, t := 186537, hrt := by decide, hc1 := Block83968.hc11077059, hpExp := Block83968.hpExp1077059, ht := by decide },
  { original := ⟨84035, by norm_num⟩, p := 1077079, hp := Block83968.hp1077079, r := 515727, t := 857877, hrt := by decide, hc1 := Block83968.hc11077079, hpExp := Block83968.hpExp1077079, ht := by decide },
  { original := ⟨84036, by norm_num⟩, p := 1077079, hp := Block83968.hp1077079, r := 960278, t := 402425, hrt := by decide, hc1 := Block83968.hc11077079, hpExp := Block83968.hpExp1077079, ht := by decide },
  { original := ⟨84037, by norm_num⟩, p := 1077079, hp := Block83968.hp1077079, r := 1054009, t := 893856, hrt := by decide, hc1 := Block83968.hc11077079, hpExp := Block83968.hpExp1077079, ht := by decide },
  { original := ⟨84038, by norm_num⟩, p := 1077101, hp := Block83968.hp1077101, r := 937408, t := 711260, hrt := by decide, hc1 := Block83968.hc11077101, hpExp := Block83968.hpExp1077101, ht := by decide },
  { original := ⟨84039, by norm_num⟩, p := 1077161, hp := Block83968.hp1077161, r := 633191, t := 914595, hrt := by decide, hc1 := Block83968.hc11077161, hpExp := Block83968.hpExp1077161, ht := by decide },
  { original := ⟨84040, by norm_num⟩, p := 1077203, hp := Block83968.hp1077203, r := 993404, t := 934186, hrt := by decide, hc1 := Block83968.hc11077203, hpExp := Block83968.hpExp1077203, ht := by decide },
  { original := ⟨84041, by norm_num⟩, p := 1077227, hp := Block83968.hp1077227, r := 278918, t := 699832, hrt := by decide, hc1 := Block83968.hc11077227, hpExp := Block83968.hpExp1077227, ht := by decide },
  { original := ⟨84042, by norm_num⟩, p := 1077233, hp := Block83968.hp1077233, r := 18276, t := 649539, hrt := by decide, hc1 := Block83968.hc11077233, hpExp := Block83968.hpExp1077233, ht := by decide },
  { original := ⟨84043, by norm_num⟩, p := 1077337, hp := Block83968.hp1077337, r := 1014579, t := 570706, hrt := by decide, hc1 := Block83968.hc11077337, hpExp := Block83968.hpExp1077337, ht := by decide },
  { original := ⟨84044, by norm_num⟩, p := 1077347, hp := Block83968.hp1077347, r := 670579, t := 702250, hrt := by decide, hc1 := Block83968.hc11077347, hpExp := Block83968.hpExp1077347, ht := by decide },
  { original := ⟨84045, by norm_num⟩, p := 1077353, hp := Block83968.hp1077353, r := 172132, t := 726609, hrt := by decide, hc1 := Block83968.hc11077353, hpExp := Block83968.hpExp1077353, ht := by decide },
  { original := ⟨84046, by norm_num⟩, p := 1077397, hp := Block83968.hp1077397, r := 235641, t := 657323, hrt := by decide, hc1 := Block83968.hc11077397, hpExp := Block83968.hpExp1077397, ht := by decide },
  { original := ⟨84047, by norm_num⟩, p := 1077413, hp := Block83968.hp1077413, r := 253250, t := 66121, hrt := by decide, hc1 := Block83968.hc11077413, hpExp := Block83968.hpExp1077413, ht := by decide },
  { original := ⟨84048, by norm_num⟩, p := 1077499, hp := Block83968.hp1077499, r := 187519, t := 251358, hrt := by decide, hc1 := Block83968.hc11077499, hpExp := Block83968.hpExp1077499, ht := by decide },
  { original := ⟨84049, by norm_num⟩, p := 1077533, hp := Block83968.hp1077533, r := 742868, t := 253486, hrt := by decide, hc1 := Block83968.hc11077533, hpExp := Block83968.hpExp1077533, ht := by decide },
  { original := ⟨84050, by norm_num⟩, p := 1077533, hp := Block83968.hp1077533, r := 764432, t := 918126, hrt := by decide, hc1 := Block83968.hc11077533, hpExp := Block83968.hpExp1077533, ht := by decide },
  { original := ⟨84051, by norm_num⟩, p := 1077533, hp := Block83968.hp1077533, r := 1001461, t := 983454, hrt := by decide, hc1 := Block83968.hc11077533, hpExp := Block83968.hpExp1077533, ht := by decide },
  { original := ⟨84052, by norm_num⟩, p := 1077541, hp := Block83968.hp1077541, r := 393793, t := 10828, hrt := by decide, hc1 := Block83968.hc11077541, hpExp := Block83968.hpExp1077541, ht := by decide },
  { original := ⟨84053, by norm_num⟩, p := 1077541, hp := Block83968.hp1077541, r := 464919, t := 332484, hrt := by decide, hc1 := Block83968.hc11077541, hpExp := Block83968.hpExp1077541, ht := by decide },
  { original := ⟨84054, by norm_num⟩, p := 1077541, hp := Block83968.hp1077541, r := 1032862, t := 734229, hrt := by decide, hc1 := Block83968.hc11077541, hpExp := Block83968.hpExp1077541, ht := by decide },
  { original := ⟨84055, by norm_num⟩, p := 1077563, hp := Block83968.hp1077563, r := 340833, t := 894344, hrt := by decide, hc1 := Block83968.hc11077563, hpExp := Block83968.hpExp1077563, ht := by decide },
  { original := ⟨84056, by norm_num⟩, p := 1077563, hp := Block83968.hp1077563, r := 570121, t := 59640, hrt := by decide, hc1 := Block83968.hc11077563, hpExp := Block83968.hpExp1077563, ht := by decide },
  { original := ⟨84057, by norm_num⟩, p := 1077563, hp := Block83968.hp1077563, r := 869419, t := 123579, hrt := by decide, hc1 := Block83968.hc11077563, hpExp := Block83968.hpExp1077563, ht := by decide },
  { original := ⟨84058, by norm_num⟩, p := 1077641, hp := Block83968.hp1077641, r := 7633, t := 629809, hrt := by decide, hc1 := Block83968.hc11077641, hpExp := Block83968.hpExp1077641, ht := by decide },
  { original := ⟨84059, by norm_num⟩, p := 1077641, hp := Block83968.hp1077641, r := 483963, t := 209557, hrt := by decide, hc1 := Block83968.hc11077641, hpExp := Block83968.hpExp1077641, ht := by decide },
  { original := ⟨84060, by norm_num⟩, p := 1077641, hp := Block83968.hp1077641, r := 839090, t := 238275, hrt := by decide, hc1 := Block83968.hc11077641, hpExp := Block83968.hpExp1077641, ht := by decide },
  { original := ⟨84061, by norm_num⟩, p := 1077673, hp := Block83968.hp1077673, r := 577112, t := 304645, hrt := by decide, hc1 := Block83968.hc11077673, hpExp := Block83968.hpExp1077673, ht := by decide },
  { original := ⟨84062, by norm_num⟩, p := 1077677, hp := Block83968.hp1077677, r := 109842, t := 553913, hrt := by decide, hc1 := Block83968.hc11077677, hpExp := Block83968.hpExp1077677, ht := by decide },
  { original := ⟨84063, by norm_num⟩, p := 1077707, hp := Block83968.hp1077707, r := 780881, t := 465618, hrt := by decide, hc1 := Block83968.hc11077707, hpExp := Block83968.hpExp1077707, ht := by decide },
  { original := ⟨84064, by norm_num⟩, p := 1077719, hp := Block83968.hp1077719, r := 563096, t := 710697, hrt := by decide, hc1 := Block83968.hc11077719, hpExp := Block83968.hpExp1077719, ht := by decide },
  { original := ⟨84065, by norm_num⟩, p := 1077721, hp := Block83968.hp1077721, r := 380222, t := 145985, hrt := by decide, hc1 := Block83968.hc11077721, hpExp := Block83968.hpExp1077721, ht := by decide },
  { original := ⟨84066, by norm_num⟩, p := 1077733, hp := Block83968.hp1077733, r := 677340, t := 974127, hrt := by decide, hc1 := Block83968.hc11077733, hpExp := Block83968.hpExp1077733, ht := by decide },
  { original := ⟨84067, by norm_num⟩, p := 1077743, hp := Block83968.hp1077743, r := 36556, t := 931051, hrt := by decide, hc1 := Block83968.hc11077743, hpExp := Block83968.hpExp1077743, ht := by decide },
  { original := ⟨84068, by norm_num⟩, p := 1077743, hp := Block83968.hp1077743, r := 195315, t := 206267, hrt := by decide, hc1 := Block83968.hc11077743, hpExp := Block83968.hpExp1077743, ht := by decide },
  { original := ⟨84069, by norm_num⟩, p := 1077743, hp := Block83968.hp1077743, r := 873580, t := 1018168, hrt := by decide, hc1 := Block83968.hc11077743, hpExp := Block83968.hpExp1077743, ht := by decide },
  { original := ⟨84070, by norm_num⟩, p := 1077751, hp := Block83968.hp1077751, r := 248223, t := 682865, hrt := by decide, hc1 := Block83968.hc11077751, hpExp := Block83968.hpExp1077751, ht := by decide },
  { original := ⟨84071, by norm_num⟩, p := 1077751, hp := Block83968.hp1077751, r := 403943, t := 304344, hrt := by decide, hc1 := Block83968.hc11077751, hpExp := Block83968.hpExp1077751, ht := by decide },
  { original := ⟨84072, by norm_num⟩, p := 1077751, hp := Block83968.hp1077751, r := 506070, t := 90542, hrt := by decide, hc1 := Block83968.hc11077751, hpExp := Block83968.hpExp1077751, ht := by decide },
  { original := ⟨84073, by norm_num⟩, p := 1077761, hp := Block83968.hp1077761, r := 955887, t := 797980, hrt := by decide, hc1 := Block83968.hc11077761, hpExp := Block83968.hpExp1077761, ht := by decide },
  { original := ⟨84074, by norm_num⟩, p := 1077763, hp := Block83968.hp1077763, r := 862229, t := 1644, hrt := by decide, hc1 := Block83968.hc11077763, hpExp := Block83968.hpExp1077763, ht := by decide },
  { original := ⟨84075, by norm_num⟩, p := 1077793, hp := Block83968.hp1077793, r := 252047, t := 1052799, hrt := by decide, hc1 := Block83968.hc11077793, hpExp := Block83968.hpExp1077793, ht := by decide },
  { original := ⟨84076, by norm_num⟩, p := 1077793, hp := Block83968.hp1077793, r := 812761, t := 686420, hrt := by decide, hc1 := Block83968.hc11077793, hpExp := Block83968.hpExp1077793, ht := by decide },
  { original := ⟨84077, by norm_num⟩, p := 1077793, hp := Block83968.hp1077793, r := 842723, t := 416367, hrt := by decide, hc1 := Block83968.hc11077793, hpExp := Block83968.hpExp1077793, ht := by decide },
  { original := ⟨84078, by norm_num⟩, p := 1077841, hp := Block83968.hp1077841, r := 53742, t := 261858, hrt := by decide, hc1 := Block83968.hc11077841, hpExp := Block83968.hpExp1077841, ht := by decide },
  { original := ⟨84079, by norm_num⟩, p := 1077893, hp := Block83968.hp1077893, r := 836829, t := 87225, hrt := by decide, hc1 := Block83968.hc11077893, hpExp := Block83968.hpExp1077893, ht := by decide },
  { original := ⟨84080, by norm_num⟩, p := 1077911, hp := Block83968.hp1077911, r := 232827, t := 986811, hrt := by decide, hc1 := Block83968.hc11077911, hpExp := Block83968.hpExp1077911, ht := by decide },
  { original := ⟨84081, by norm_num⟩, p := 1077917, hp := Block83968.hp1077917, r := 1025042, t := 712975, hrt := by decide, hc1 := Block83968.hc11077917, hpExp := Block83968.hpExp1077917, ht := by decide },
  { original := ⟨84082, by norm_num⟩, p := 1077943, hp := Block83968.hp1077943, r := 219666, t := 25677, hrt := by decide, hc1 := Block83968.hc11077943, hpExp := Block83968.hpExp1077943, ht := by decide },
  { original := ⟨84083, by norm_num⟩, p := 1077971, hp := Block83968.hp1077971, r := 910506, t := 800595, hrt := by decide, hc1 := Block83968.hc11077971, hpExp := Block83968.hpExp1077971, ht := by decide },
  { original := ⟨84084, by norm_num⟩, p := 1077977, hp := Block83968.hp1077977, r := 481952, t := 782871, hrt := by decide, hc1 := Block83968.hc11077977, hpExp := Block83968.hpExp1077977, ht := by decide },
  { original := ⟨84085, by norm_num⟩, p := 1077997, hp := Block83968.hp1077997, r := 107608, t := 179245, hrt := by decide, hc1 := Block83968.hc11077997, hpExp := Block83968.hpExp1077997, ht := by decide },
  { original := ⟨84086, by norm_num⟩, p := 1077997, hp := Block83968.hp1077997, r := 896461, t := 878298, hrt := by decide, hc1 := Block83968.hc11077997, hpExp := Block83968.hpExp1077997, ht := by decide },
  { original := ⟨84087, by norm_num⟩, p := 1077997, hp := Block83968.hp1077997, r := 997922, t := 20454, hrt := by decide, hc1 := Block83968.hc11077997, hpExp := Block83968.hpExp1077997, ht := by decide },
  { original := ⟨84088, by norm_num⟩, p := 1078001, hp := Block83968.hp1078001, r := 997733, t := 843297, hrt := by decide, hc1 := Block83968.hc11078001, hpExp := Block83968.hpExp1078001, ht := by decide },
  { original := ⟨84089, by norm_num⟩, p := 1078009, hp := Block83968.hp1078009, r := 397183, t := 705919, hrt := by decide, hc1 := Block83968.hc11078009, hpExp := Block83968.hpExp1078009, ht := by decide },
  { original := ⟨84090, by norm_num⟩, p := 1078031, hp := Block83968.hp1078031, r := 770048, t := 808793, hrt := by decide, hc1 := Block83968.hc11078031, hpExp := Block83968.hpExp1078031, ht := by decide },
  { original := ⟨84091, by norm_num⟩, p := 1078043, hp := Block83968.hp1078043, r := 252192, t := 326425, hrt := by decide, hc1 := Block83968.hc11078043, hpExp := Block83968.hpExp1078043, ht := by decide },
  { original := ⟨84092, by norm_num⟩, p := 1078043, hp := Block83968.hp1078043, r := 330378, t := 873010, hrt := by decide, hc1 := Block83968.hc11078043, hpExp := Block83968.hpExp1078043, ht := by decide },
  { original := ⟨84093, by norm_num⟩, p := 1078043, hp := Block83968.hp1078043, r := 625653, t := 956651, hrt := by decide, hc1 := Block83968.hc11078043, hpExp := Block83968.hpExp1078043, ht := by decide },
  { original := ⟨84094, by norm_num⟩, p := 1078081, hp := Block83968.hp1078081, r := 746516, t := 966814, hrt := by decide, hc1 := Block83968.hc11078081, hpExp := Block83968.hpExp1078081, ht := by decide },
  { original := ⟨84095, by norm_num⟩, p := 1078111, hp := Block83968.hp1078111, r := 427368, t := 558374, hrt := by decide, hc1 := Block83968.hc11078111, hpExp := Block83968.hpExp1078111, ht := by decide },
  { original := ⟨84096, by norm_num⟩, p := 1078127, hp := Block83968.hp1078127, r := 245487, t := 150078, hrt := by decide, hc1 := Block83968.hc11078127, hpExp := Block83968.hpExp1078127, ht := by decide },
  { original := ⟨84097, by norm_num⟩, p := 1078127, hp := Block83968.hp1078127, r := 355968, t := 287327, hrt := by decide, hc1 := Block83968.hc11078127, hpExp := Block83968.hpExp1078127, ht := by decide },
  { original := ⟨84098, by norm_num⟩, p := 1078127, hp := Block83968.hp1078127, r := 926811, t := 640722, hrt := by decide, hc1 := Block83968.hc11078127, hpExp := Block83968.hpExp1078127, ht := by decide },
  { original := ⟨84099, by norm_num⟩, p := 1078151, hp := Block83968.hp1078151, r := 728734, t := 221403, hrt := by decide, hc1 := Block83968.hc11078151, hpExp := Block83968.hpExp1078151, ht := by decide },
  { original := ⟨84100, by norm_num⟩, p := 1078153, hp := Block83968.hp1078153, r := 653513, t := 55264, hrt := by decide, hc1 := Block83968.hc11078153, hpExp := Block83968.hpExp1078153, ht := by decide },
  { original := ⟨84101, by norm_num⟩, p := 1078159, hp := Block83968.hp1078159, r := 396075, t := 351478, hrt := by decide, hc1 := Block83968.hc11078159, hpExp := Block83968.hpExp1078159, ht := by decide },
  { original := ⟨84102, by norm_num⟩, p := 1078159, hp := Block83968.hp1078159, r := 1034927, t := 956511, hrt := by decide, hc1 := Block83968.hc11078159, hpExp := Block83968.hpExp1078159, ht := by decide },
  { original := ⟨84103, by norm_num⟩, p := 1078159, hp := Block83968.hp1078159, r := 1044439, t := 848329, hrt := by decide, hc1 := Block83968.hc11078159, hpExp := Block83968.hpExp1078159, ht := by decide },
  { original := ⟨84104, by norm_num⟩, p := 1078169, hp := Block83968.hp1078169, r := 878648, t := 883788, hrt := by decide, hc1 := Block83968.hc11078169, hpExp := Block83968.hpExp1078169, ht := by decide },
  { original := ⟨84105, by norm_num⟩, p := 1078199, hp := Block83968.hp1078199, r := 455845, t := 281656, hrt := by decide, hc1 := Block83968.hc11078199, hpExp := Block83968.hpExp1078199, ht := by decide },
  { original := ⟨84106, by norm_num⟩, p := 1078219, hp := Block83968.hp1078219, r := 100514, t := 195032, hrt := by decide, hc1 := Block83968.hc11078219, hpExp := Block83968.hpExp1078219, ht := by decide },
  { original := ⟨84107, by norm_num⟩, p := 1078247, hp := Block83968.hp1078247, r := 432570, t := 369226, hrt := by decide, hc1 := Block83968.hc11078247, hpExp := Block83968.hpExp1078247, ht := by decide },
  { original := ⟨84108, by norm_num⟩, p := 1078247, hp := Block83968.hp1078247, r := 516677, t := 761437, hrt := by decide, hc1 := Block83968.hc11078247, hpExp := Block83968.hpExp1078247, ht := by decide },
  { original := ⟨84109, by norm_num⟩, p := 1078247, hp := Block83968.hp1078247, r := 905043, t := 1025831, hrt := by decide, hc1 := Block83968.hc11078247, hpExp := Block83968.hpExp1078247, ht := by decide },
  { original := ⟨84110, by norm_num⟩, p := 1078331, hp := Block83968.hp1078331, r := 281472, t := 192806, hrt := by decide, hc1 := Block83968.hc11078331, hpExp := Block83968.hpExp1078331, ht := by decide },
  { original := ⟨84111, by norm_num⟩, p := 1078333, hp := Block83968.hp1078333, r := 902224, t := 742855, hrt := by decide, hc1 := Block83968.hc11078333, hpExp := Block83968.hpExp1078333, ht := by decide },
  { original := ⟨84112, by norm_num⟩, p := 1078367, hp := Block83968.hp1078367, r := 729344, t := 608280, hrt := by decide, hc1 := Block83968.hc11078367, hpExp := Block83968.hpExp1078367, ht := by decide },
  { original := ⟨84113, by norm_num⟩, p := 1078387, hp := Block83968.hp1078387, r := 899632, t := 493873, hrt := by decide, hc1 := Block83968.hc11078387, hpExp := Block83968.hpExp1078387, ht := by decide },
  { original := ⟨84114, by norm_num⟩, p := 1078403, hp := Block83968.hp1078403, r := 1067998, t := 646270, hrt := by decide, hc1 := Block83968.hc11078403, hpExp := Block83968.hpExp1078403, ht := by decide },
  { original := ⟨84115, by norm_num⟩, p := 1078409, hp := Block83968.hp1078409, r := 1026348, t := 155591, hrt := by decide, hc1 := Block83968.hc11078409, hpExp := Block83968.hpExp1078409, ht := by decide },
  { original := ⟨84116, by norm_num⟩, p := 1078417, hp := Block83968.hp1078417, r := 592146, t := 786244, hrt := by decide, hc1 := Block83968.hc11078417, hpExp := Block83968.hpExp1078417, ht := by decide },
  { original := ⟨84117, by norm_num⟩, p := 1078417, hp := Block83968.hp1078417, r := 877231, t := 893120, hrt := by decide, hc1 := Block83968.hc11078417, hpExp := Block83968.hpExp1078417, ht := by decide },
  { original := ⟨84118, by norm_num⟩, p := 1078417, hp := Block83968.hp1078417, r := 1075878, t := 477470, hrt := by decide, hc1 := Block83968.hc11078417, hpExp := Block83968.hpExp1078417, ht := by decide },
  { original := ⟨84119, by norm_num⟩, p := 1078471, hp := Block83968.hp1078471, r := 155415, t := 1041918, hrt := by decide, hc1 := Block83968.hc11078471, hpExp := Block83968.hpExp1078471, ht := by decide },
  { original := ⟨84120, by norm_num⟩, p := 1078471, hp := Block83968.hp1078471, r := 281588, t := 714282, hrt := by decide, hc1 := Block83968.hc11078471, hpExp := Block83968.hpExp1078471, ht := by decide },
  { original := ⟨84121, by norm_num⟩, p := 1078471, hp := Block83968.hp1078471, r := 928250, t := 400742, hrt := by decide, hc1 := Block83968.hc11078471, hpExp := Block83968.hpExp1078471, ht := by decide },
  { original := ⟨84122, by norm_num⟩, p := 1078489, hp := Block83968.hp1078489, r := 835853, t := 1011570, hrt := by decide, hc1 := Block83968.hc11078489, hpExp := Block83968.hpExp1078489, ht := by decide },
  { original := ⟨84123, by norm_num⟩, p := 1078507, hp := Block83968.hp1078507, r := 93170, t := 789260, hrt := by decide, hc1 := Block83968.hc11078507, hpExp := Block83968.hpExp1078507, ht := by decide },
  { original := ⟨84124, by norm_num⟩, p := 1078507, hp := Block83968.hp1078507, r := 611563, t := 573492, hrt := by decide, hc1 := Block83968.hc11078507, hpExp := Block83968.hpExp1078507, ht := by decide },
  { original := ⟨84125, by norm_num⟩, p := 1078507, hp := Block83968.hp1078507, r := 649407, t := 794262, hrt := by decide, hc1 := Block83968.hc11078507, hpExp := Block83968.hpExp1078507, ht := by decide },
  { original := ⟨84126, by norm_num⟩, p := 1078537, hp := Block83968.hp1078537, r := 407980, t := 958476, hrt := by decide, hc1 := Block83968.hc11078537, hpExp := Block83968.hpExp1078537, ht := by decide },
  { original := ⟨84127, by norm_num⟩, p := 1078589, hp := Block83968.hp1078589, r := 496215, t := 217334, hrt := by decide, hc1 := Block83968.hc11078589, hpExp := Block83968.hpExp1078589, ht := by decide },
  { original := ⟨84128, by norm_num⟩, p := 1078643, hp := Block83968.hp1078643, r := 841910, t := 536688, hrt := by decide, hc1 := Block83968.hc11078643, hpExp := Block83968.hpExp1078643, ht := by decide },
  { original := ⟨84129, by norm_num⟩, p := 1078673, hp := Block83968.hp1078673, r := 922829, t := 892863, hrt := by decide, hc1 := Block83968.hc11078673, hpExp := Block83968.hpExp1078673, ht := by decide },
  { original := ⟨84130, by norm_num⟩, p := 1078681, hp := Block83968.hp1078681, r := 383774, t := 37302, hrt := by decide, hc1 := Block83968.hc11078681, hpExp := Block83968.hpExp1078681, ht := by decide },
  { original := ⟨84131, by norm_num⟩, p := 1078681, hp := Block83968.hp1078681, r := 449908, t := 914219, hrt := by decide, hc1 := Block83968.hc11078681, hpExp := Block83968.hpExp1078681, ht := by decide },
  { original := ⟨84132, by norm_num⟩, p := 1078681, hp := Block83968.hp1078681, r := 702618, t := 127160, hrt := by decide, hc1 := Block83968.hc11078681, hpExp := Block83968.hpExp1078681, ht := by decide },
  { original := ⟨84133, by norm_num⟩, p := 1078691, hp := Block83968.hp1078691, r := 100573, t := 623011, hrt := by decide, hc1 := Block83968.hc11078691, hpExp := Block83968.hpExp1078691, ht := by decide },
  { original := ⟨84134, by norm_num⟩, p := 1078691, hp := Block83968.hp1078691, r := 719874, t := 697313, hrt := by decide, hc1 := Block83968.hc11078691, hpExp := Block83968.hpExp1078691, ht := by decide },
  { original := ⟨84135, by norm_num⟩, p := 1078691, hp := Block83968.hp1078691, r := 781716, t := 837058, hrt := by decide, hc1 := Block83968.hc11078691, hpExp := Block83968.hpExp1078691, ht := by decide },
  { original := ⟨84136, by norm_num⟩, p := 1078699, hp := Block83968.hp1078699, r := 181555, t := 212008, hrt := by decide, hc1 := Block83968.hc11078699, hpExp := Block83968.hpExp1078699, ht := by decide },
  { original := ⟨84137, by norm_num⟩, p := 1078717, hp := Block83968.hp1078717, r := 558009, t := 204939, hrt := by decide, hc1 := Block83968.hc11078717, hpExp := Block83968.hpExp1078717, ht := by decide },
  { original := ⟨84138, by norm_num⟩, p := 1078733, hp := Block83968.hp1078733, r := 551326, t := 479182, hrt := by decide, hc1 := Block83968.hc11078733, hpExp := Block83968.hpExp1078733, ht := by decide },
  { original := ⟨84139, by norm_num⟩, p := 1078757, hp := Block83968.hp1078757, r := 288613, t := 480143, hrt := by decide, hc1 := Block83968.hc11078757, hpExp := Block83968.hpExp1078757, ht := by decide },
  { original := ⟨84140, by norm_num⟩, p := 1078757, hp := Block83968.hp1078757, r := 338206, t := 613606, hrt := by decide, hc1 := Block83968.hc11078757, hpExp := Block83968.hpExp1078757, ht := by decide },
  { original := ⟨84141, by norm_num⟩, p := 1078757, hp := Block83968.hp1078757, r := 565615, t := 1063765, hrt := by decide, hc1 := Block83968.hc11078757, hpExp := Block83968.hpExp1078757, ht := by decide },
  { original := ⟨84142, by norm_num⟩, p := 1078789, hp := Block83968.hp1078789, r := 253040, t := 463631, hrt := by decide, hc1 := Block83968.hc11078789, hpExp := Block83968.hpExp1078789, ht := by decide },
  { original := ⟨84143, by norm_num⟩, p := 1078813, hp := Block83968.hp1078813, r := 386377, t := 250161, hrt := by decide, hc1 := Block83968.hc11078813, hpExp := Block83968.hpExp1078813, ht := by decide },
  { original := ⟨84144, by norm_num⟩, p := 1078813, hp := Block83968.hp1078813, r := 439425, t := 11935, hrt := by decide, hc1 := Block83968.hc11078813, hpExp := Block83968.hpExp1078813, ht := by decide },
  { original := ⟨84145, by norm_num⟩, p := 1078813, hp := Block83968.hp1078813, r := 648230, t := 816717, hrt := by decide, hc1 := Block83968.hc11078813, hpExp := Block83968.hpExp1078813, ht := by decide },
  { original := ⟨84146, by norm_num⟩, p := 1078841, hp := Block83968.hp1078841, r := 79212, t := 383938, hrt := by decide, hc1 := Block83968.hc11078841, hpExp := Block83968.hpExp1078841, ht := by decide },
  { original := ⟨84147, by norm_num⟩, p := 1078841, hp := Block83968.hp1078841, r := 238749, t := 819027, hrt := by decide, hc1 := Block83968.hc11078841, hpExp := Block83968.hpExp1078841, ht := by decide },
  { original := ⟨84148, by norm_num⟩, p := 1078841, hp := Block83968.hp1078841, r := 956757, t := 954717, hrt := by decide, hc1 := Block83968.hc11078841, hpExp := Block83968.hpExp1078841, ht := by decide },
  { original := ⟨84149, by norm_num⟩, p := 1078849, hp := Block83968.hp1078849, r := 669114, t := 388, hrt := by decide, hc1 := Block83968.hc11078849, hpExp := Block83968.hpExp1078849, ht := by decide },
  { original := ⟨84150, by norm_num⟩, p := 1078879, hp := Block83968.hp1078879, r := 20031, t := 137148, hrt := by decide, hc1 := Block83968.hc11078879, hpExp := Block83968.hpExp1078879, ht := by decide },
  { original := ⟨84151, by norm_num⟩, p := 1078879, hp := Block83968.hp1078879, r := 181782, t := 738106, hrt := by decide, hc1 := Block83968.hc11078879, hpExp := Block83968.hpExp1078879, ht := by decide },
  { original := ⟨84152, by norm_num⟩, p := 1078879, hp := Block83968.hp1078879, r := 229491, t := 203625, hrt := by decide, hc1 := Block83968.hc11078879, hpExp := Block83968.hpExp1078879, ht := by decide },
  { original := ⟨84153, by norm_num⟩, p := 1078943, hp := Block83968.hp1078943, r := 227164, t := 864919, hrt := by decide, hc1 := Block83968.hc11078943, hpExp := Block83968.hpExp1078943, ht := by decide },
  { original := ⟨84154, by norm_num⟩, p := 1078951, hp := Block83968.hp1078951, r := 473367, t := 908765, hrt := by decide, hc1 := Block83968.hc11078951, hpExp := Block83968.hpExp1078951, ht := by decide },
  { original := ⟨84155, by norm_num⟩, p := 1078967, hp := Block83968.hp1078967, r := 988005, t := 727785, hrt := by decide, hc1 := Block83968.hc11078967, hpExp := Block83968.hpExp1078967, ht := by decide },
  { original := ⟨84156, by norm_num⟩, p := 1078981, hp := Block83968.hp1078981, r := 3852, t := 72197, hrt := by decide, hc1 := Block83968.hc11078981, hpExp := Block83968.hpExp1078981, ht := by decide },
  { original := ⟨84157, by norm_num⟩, p := 1079009, hp := Block83968.hp1079009, r := 574098, t := 261768, hrt := by decide, hc1 := Block83968.hc11079009, hpExp := Block83968.hpExp1079009, ht := by decide },
  { original := ⟨84158, by norm_num⟩, p := 1079021, hp := Block83968.hp1079021, r := 433684, t := 783307, hrt := by decide, hc1 := Block83968.hc11079021, hpExp := Block83968.hpExp1079021, ht := by decide },
  { original := ⟨84159, by norm_num⟩, p := 1079033, hp := Block83968.hp1079033, r := 146395, t := 1043087, hrt := by decide, hc1 := Block83968.hc11079033, hpExp := Block83968.hpExp1079033, ht := by decide },
  { original := ⟨84160, by norm_num⟩, p := 1079053, hp := Block83968.hp1079053, r := 252608, t := 720931, hrt := by decide, hc1 := Block83968.hc11079053, hpExp := Block83968.hpExp1079053, ht := by decide },
  { original := ⟨84161, by norm_num⟩, p := 1079059, hp := Block83968.hp1079059, r := 178908, t := 144481, hrt := by decide, hc1 := Block83968.hc11079059, hpExp := Block83968.hpExp1079059, ht := by decide },
  { original := ⟨84162, by norm_num⟩, p := 1079077, hp := Block83968.hp1079077, r := 60587, t := 523123, hrt := by decide, hc1 := Block83968.hc11079077, hpExp := Block83968.hpExp1079077, ht := by decide },
  { original := ⟨84163, by norm_num⟩, p := 1079077, hp := Block83968.hp1079077, r := 638352, t := 175471, hrt := by decide, hc1 := Block83968.hc11079077, hpExp := Block83968.hpExp1079077, ht := by decide },
  { original := ⟨84164, by norm_num⟩, p := 1079077, hp := Block83968.hp1079077, r := 835274, t := 380483, hrt := by decide, hc1 := Block83968.hc11079077, hpExp := Block83968.hpExp1079077, ht := by decide },
  { original := ⟨84165, by norm_num⟩, p := 1079093, hp := Block83968.hp1079093, r := 544018, t := 691085, hrt := by decide, hc1 := Block83968.hc11079093, hpExp := Block83968.hpExp1079093, ht := by decide },
  { original := ⟨84166, by norm_num⟩, p := 1079107, hp := Block83968.hp1079107, r := 261593, t := 807327, hrt := by decide, hc1 := Block83968.hc11079107, hpExp := Block83968.hpExp1079107, ht := by decide },
  { original := ⟨84167, by norm_num⟩, p := 1079107, hp := Block83968.hp1079107, r := 394467, t := 397009, hrt := by decide, hc1 := Block83968.hc11079107, hpExp := Block83968.hpExp1079107, ht := by decide },
  { original := ⟨84168, by norm_num⟩, p := 1079107, hp := Block83968.hp1079107, r := 489678, t := 953878, hrt := by decide, hc1 := Block83968.hc11079107, hpExp := Block83968.hpExp1079107, ht := by decide },
  { original := ⟨84169, by norm_num⟩, p := 1079123, hp := Block83968.hp1079123, r := 443384, t := 254047, hrt := by decide, hc1 := Block83968.hc11079123, hpExp := Block83968.hpExp1079123, ht := by decide },
  { original := ⟨84170, by norm_num⟩, p := 1079123, hp := Block83968.hp1079123, r := 593286, t := 426816, hrt := by decide, hc1 := Block83968.hc11079123, hpExp := Block83968.hpExp1079123, ht := by decide },
  { original := ⟨84171, by norm_num⟩, p := 1079123, hp := Block83968.hp1079123, r := 656254, t := 398260, hrt := by decide, hc1 := Block83968.hc11079123, hpExp := Block83968.hpExp1079123, ht := by decide },
  { original := ⟨84172, by norm_num⟩, p := 1079147, hp := Block83968.hp1079147, r := 16290, t := 1027713, hrt := by decide, hc1 := Block83968.hc11079147, hpExp := Block83968.hpExp1079147, ht := by decide },
  { original := ⟨84173, by norm_num⟩, p := 1079173, hp := Block83968.hp1079173, r := 402278, t := 694928, hrt := by decide, hc1 := Block83968.hc11079173, hpExp := Block83968.hpExp1079173, ht := by decide },
  { original := ⟨84174, by norm_num⟩, p := 1079173, hp := Block83968.hp1079173, r := 650779, t := 756661, hrt := by decide, hc1 := Block83968.hc11079173, hpExp := Block83968.hpExp1079173, ht := by decide },
  { original := ⟨84175, by norm_num⟩, p := 1079173, hp := Block83968.hp1079173, r := 762705, t := 706757, hrt := by decide, hc1 := Block83968.hc11079173, hpExp := Block83968.hpExp1079173, ht := by decide },
  { original := ⟨84176, by norm_num⟩, p := 1079189, hp := Block83968.hp1079189, r := 809064, t := 326035, hrt := by decide, hc1 := Block83968.hc11079189, hpExp := Block83968.hpExp1079189, ht := by decide },
  { original := ⟨84177, by norm_num⟩, p := 1079213, hp := Block83968.hp1079213, r := 490458, t := 915631, hrt := by decide, hc1 := Block83968.hc11079213, hpExp := Block83968.hpExp1079213, ht := by decide },
  { original := ⟨84178, by norm_num⟩, p := 1079213, hp := Block83968.hp1079213, r := 584799, t := 128609, hrt := by decide, hc1 := Block83968.hc11079213, hpExp := Block83968.hpExp1079213, ht := by decide },
  { original := ⟨84179, by norm_num⟩, p := 1079213, hp := Block83968.hp1079213, r := 828932, t := 34973, hrt := by decide, hc1 := Block83968.hc11079213, hpExp := Block83968.hpExp1079213, ht := by decide },
  { original := ⟨84180, by norm_num⟩, p := 1079227, hp := Block83968.hp1079227, r := 447238, t := 25390, hrt := by decide, hc1 := Block83968.hc11079227, hpExp := Block83968.hpExp1079227, ht := by decide },
  { original := ⟨84181, by norm_num⟩, p := 1079233, hp := Block83968.hp1079233, r := 843839, t := 873050, hrt := by decide, hc1 := Block83968.hc11079233, hpExp := Block83968.hpExp1079233, ht := by decide },
  { original := ⟨84182, by norm_num⟩, p := 1079251, hp := Block83968.hp1079251, r := 42941, t := 602511, hrt := by decide, hc1 := Block83968.hc11079251, hpExp := Block83968.hpExp1079251, ht := by decide },
  { original := ⟨84183, by norm_num⟩, p := 1079251, hp := Block83968.hp1079251, r := 139722, t := 62768, hrt := by decide, hc1 := Block83968.hc11079251, hpExp := Block83968.hpExp1079251, ht := by decide },
  { original := ⟨84184, by norm_num⟩, p := 1079251, hp := Block83968.hp1079251, r := 1035753, t := 413972, hrt := by decide, hc1 := Block83968.hc11079251, hpExp := Block83968.hpExp1079251, ht := by decide },
  { original := ⟨84185, by norm_num⟩, p := 1079291, hp := Block83968.hp1079291, r := 366542, t := 300, hrt := by decide, hc1 := Block83968.hc11079291, hpExp := Block83968.hpExp1079291, ht := by decide },
  { original := ⟨84186, by norm_num⟩, p := 1079291, hp := Block83968.hp1079291, r := 481900, t := 496212, hrt := by decide, hc1 := Block83968.hc11079291, hpExp := Block83968.hpExp1079291, ht := by decide },
  { original := ⟨84187, by norm_num⟩, p := 1079291, hp := Block83968.hp1079291, r := 829142, t := 582779, hrt := by decide, hc1 := Block83968.hc11079291, hpExp := Block83968.hpExp1079291, ht := by decide },
  { original := ⟨84188, by norm_num⟩, p := 1079297, hp := Block83968.hp1079297, r := 694911, t := 573504, hrt := by decide, hc1 := Block83968.hc11079297, hpExp := Block83968.hpExp1079297, ht := by decide },
  { original := ⟨84189, by norm_num⟩, p := 1079311, hp := Block83968.hp1079311, r := 453066, t := 153410, hrt := by decide, hc1 := Block83968.hc11079311, hpExp := Block83968.hpExp1079311, ht := by decide },
  { original := ⟨84190, by norm_num⟩, p := 1079317, hp := Block83968.hp1079317, r := 317766, t := 1057021, hrt := by decide, hc1 := Block83968.hc11079317, hpExp := Block83968.hpExp1079317, ht := by decide },
  { original := ⟨84191, by norm_num⟩, p := 1079329, hp := Block83968.hp1079329, r := 89626, t := 168015, hrt := by decide, hc1 := Block83968.hc11079329, hpExp := Block83968.hpExp1079329, ht := by decide },
  { original := ⟨84192, by norm_num⟩, p := 1079357, hp := Block83968.hp1079357, r := 683841, t := 987135, hrt := by decide, hc1 := Block83968.hc11079357, hpExp := Block83968.hpExp1079357, ht := by decide },
  { original := ⟨84193, by norm_num⟩, p := 1079359, hp := Block83968.hp1079359, r := 239765, t := 322749, hrt := by decide, hc1 := Block83968.hc11079359, hpExp := Block83968.hpExp1079359, ht := by decide },
  { original := ⟨84194, by norm_num⟩, p := 1079359, hp := Block83968.hp1079359, r := 545064, t := 504526, hrt := by decide, hc1 := Block83968.hc11079359, hpExp := Block83968.hpExp1079359, ht := by decide },
  { original := ⟨84195, by norm_num⟩, p := 1079359, hp := Block83968.hp1079359, r := 990200, t := 252084, hrt := by decide, hc1 := Block83968.hc11079359, hpExp := Block83968.hpExp1079359, ht := by decide },
  { original := ⟨84196, by norm_num⟩, p := 1079369, hp := Block83968.hp1079369, r := 29179, t := 587725, hrt := by decide, hc1 := Block83968.hc11079369, hpExp := Block83968.hpExp1079369, ht := by decide },
  { original := ⟨84197, by norm_num⟩, p := 1079383, hp := Block83968.hp1079383, r := 1066615, t := 252470, hrt := by decide, hc1 := Block83968.hc11079383, hpExp := Block83968.hpExp1079383, ht := by decide },
  { original := ⟨84198, by norm_num⟩, p := 1079417, hp := Block83968.hp1079417, r := 987673, t := 928992, hrt := by decide, hc1 := Block83968.hc11079417, hpExp := Block83968.hpExp1079417, ht := by decide },
  { original := ⟨84199, by norm_num⟩, p := 1079431, hp := Block83968.hp1079431, r := 1058451, t := 250046, hrt := by decide, hc1 := Block83968.hc11079431, hpExp := Block83968.hpExp1079431, ht := by decide },
  { original := ⟨84200, by norm_num⟩, p := 1079453, hp := Block83968.hp1079453, r := 918824, t := 746598, hrt := by decide, hc1 := Block83968.hc11079453, hpExp := Block83968.hpExp1079453, ht := by decide },
  { original := ⟨84201, by norm_num⟩, p := 1079473, hp := Block83968.hp1079473, r := 1025022, t := 534215, hrt := by decide, hc1 := Block83968.hc11079473, hpExp := Block83968.hpExp1079473, ht := by decide },
  { original := ⟨84202, by norm_num⟩, p := 1079503, hp := Block83968.hp1079503, r := 442159, t := 740175, hrt := by decide, hc1 := Block83968.hc11079503, hpExp := Block83968.hpExp1079503, ht := by decide },
  { original := ⟨84203, by norm_num⟩, p := 1079531, hp := Block83968.hp1079531, r := 609407, t := 461935, hrt := by decide, hc1 := Block83968.hc11079531, hpExp := Block83968.hpExp1079531, ht := by decide },
  { original := ⟨84204, by norm_num⟩, p := 1079539, hp := Block83968.hp1079539, r := 548308, t := 525443, hrt := by decide, hc1 := Block83968.hc11079539, hpExp := Block83968.hpExp1079539, ht := by decide },
  { original := ⟨84205, by norm_num⟩, p := 1079539, hp := Block83968.hp1079539, r := 763929, t := 1032931, hrt := by decide, hc1 := Block83968.hc11079539, hpExp := Block83968.hpExp1079539, ht := by decide },
  { original := ⟨84206, by norm_num⟩, p := 1079539, hp := Block83968.hp1079539, r := 845194, t := 600704, hrt := by decide, hc1 := Block83968.hc11079539, hpExp := Block83968.hpExp1079539, ht := by decide },
  { original := ⟨84207, by norm_num⟩, p := 1079569, hp := Block83968.hp1079569, r := 793100, t := 239540, hrt := by decide, hc1 := Block83968.hc11079569, hpExp := Block83968.hpExp1079569, ht := by decide },
  { original := ⟨84208, by norm_num⟩, p := 1079621, hp := Block83968.hp1079621, r := 574876, t := 89764, hrt := by decide, hc1 := Block83968.hc11079621, hpExp := Block83968.hpExp1079621, ht := by decide },
  { original := ⟨84209, by norm_num⟩, p := 1079621, hp := Block83968.hp1079621, r := 736880, t := 3949, hrt := by decide, hc1 := Block83968.hc11079621, hpExp := Block83968.hpExp1079621, ht := by decide },
  { original := ⟨84210, by norm_num⟩, p := 1079621, hp := Block83968.hp1079621, r := 950273, t := 985908, hrt := by decide, hc1 := Block83968.hc11079621, hpExp := Block83968.hpExp1079621, ht := by decide },
  { original := ⟨84211, by norm_num⟩, p := 1079633, hp := Block83968.hp1079633, r := 1067666, t := 196095, hrt := by decide, hc1 := Block83968.hc11079633, hpExp := Block83968.hpExp1079633, ht := by decide },
  { original := ⟨84212, by norm_num⟩, p := 1079651, hp := Block83968.hp1079651, r := 428553, t := 775988, hrt := by decide, hc1 := Block83968.hc11079651, hpExp := Block83968.hpExp1079651, ht := by decide },
  { original := ⟨84213, by norm_num⟩, p := 1079669, hp := Block83968.hp1079669, r := 656125, t := 699782, hrt := by decide, hc1 := Block83968.hc11079669, hpExp := Block83968.hpExp1079669, ht := by decide },
  { original := ⟨84214, by norm_num⟩, p := 1079681, hp := Block83968.hp1079681, r := 436626, t := 591244, hrt := by decide, hc1 := Block83968.hc11079681, hpExp := Block83968.hpExp1079681, ht := by decide },
  { original := ⟨84215, by norm_num⟩, p := 1079681, hp := Block83968.hp1079681, r := 503580, t := 101137, hrt := by decide, hc1 := Block83968.hc11079681, hpExp := Block83968.hpExp1079681, ht := by decide },
  { original := ⟨84216, by norm_num⟩, p := 1079681, hp := Block83968.hp1079681, r := 861084, t := 387300, hrt := by decide, hc1 := Block83968.hc11079681, hpExp := Block83968.hpExp1079681, ht := by decide },
  { original := ⟨84217, by norm_num⟩, p := 1079711, hp := Block83968.hp1079711, r := 276761, t := 109663, hrt := by decide, hc1 := Block83968.hc11079711, hpExp := Block83968.hpExp1079711, ht := by decide },
  { original := ⟨84218, by norm_num⟩, p := 1079717, hp := Block83968.hp1079717, r := 1006916, t := 825092, hrt := by decide, hc1 := Block83968.hc11079717, hpExp := Block83968.hpExp1079717, ht := by decide },
  { original := ⟨84219, by norm_num⟩, p := 1079753, hp := Block83968.hp1079753, r := 451782, t := 278893, hrt := by decide, hc1 := Block83968.hc11079753, hpExp := Block83968.hpExp1079753, ht := by decide },
  { original := ⟨84220, by norm_num⟩, p := 1079777, hp := Block83968.hp1079777, r := 797210, t := 814178, hrt := by decide, hc1 := Block83968.hc11079777, hpExp := Block83968.hpExp1079777, ht := by decide },
  { original := ⟨84221, by norm_num⟩, p := 1079779, hp := Block83968.hp1079779, r := 371271, t := 893189, hrt := by decide, hc1 := Block83968.hc11079779, hpExp := Block83968.hpExp1079779, ht := by decide },
  { original := ⟨84222, by norm_num⟩, p := 1079783, hp := Block83968.hp1079783, r := 397963, t := 576500, hrt := by decide, hc1 := Block83968.hc11079783, hpExp := Block83968.hpExp1079783, ht := by decide },
  { original := ⟨84223, by norm_num⟩, p := 1079809, hp := Block83968.hp1079809, r := 199442, t := 254748, hrt := by decide, hc1 := Block83968.hc11079809, hpExp := Block83968.hpExp1079809, ht := by decide },
  { original := ⟨84224, by norm_num⟩, p := 1079809, hp := Block83968.hp1079809, r := 298864, t := 985833, hrt := by decide, hc1 := Block83968.hc11079809, hpExp := Block83968.hpExp1079809, ht := by decide },
  { original := ⟨84225, by norm_num⟩, p := 1079809, hp := Block83968.hp1079809, r := 941014, t := 919037, hrt := by decide, hc1 := Block83968.hc11079809, hpExp := Block83968.hpExp1079809, ht := by decide },
  { original := ⟨84226, by norm_num⟩, p := 1079821, hp := Block83968.hp1079821, r := 543611, t := 389111, hrt := by decide, hc1 := Block83968.hc11079821, hpExp := Block83968.hpExp1079821, ht := by decide },
  { original := ⟨84227, by norm_num⟩, p := 1079821, hp := Block83968.hp1079821, r := 576448, t := 799785, hrt := by decide, hc1 := Block83968.hc11079821, hpExp := Block83968.hpExp1079821, ht := by decide },
  { original := ⟨84228, by norm_num⟩, p := 1079821, hp := Block83968.hp1079821, r := 752706, t := 970746, hrt := by decide, hc1 := Block83968.hc11079821, hpExp := Block83968.hpExp1079821, ht := by decide },
  { original := ⟨84229, by norm_num⟩, p := 1079849, hp := Block83968.hp1079849, r := 764890, t := 836637, hrt := by decide, hc1 := Block83968.hc11079849, hpExp := Block83968.hpExp1079849, ht := by decide },
  { original := ⟨84230, by norm_num⟩, p := 1079861, hp := Block83968.hp1079861, r := 269800, t := 249110, hrt := by decide, hc1 := Block83968.hc11079861, hpExp := Block83968.hpExp1079861, ht := by decide },
  { original := ⟨84231, by norm_num⟩, p := 1079861, hp := Block83968.hp1079861, r := 541551, t := 858250, hrt := by decide, hc1 := Block83968.hc11079861, hpExp := Block83968.hpExp1079861, ht := by decide },
  { original := ⟨84232, by norm_num⟩, p := 1079861, hp := Block83968.hp1079861, r := 875357, t := 1052362, hrt := by decide, hc1 := Block83968.hc11079861, hpExp := Block83968.hpExp1079861, ht := by decide },
  { original := ⟨84233, by norm_num⟩, p := 1079867, hp := Block83968.hp1079867, r := 79906, t := 200463, hrt := by decide, hc1 := Block83968.hc11079867, hpExp := Block83968.hpExp1079867, ht := by decide },
  { original := ⟨84234, by norm_num⟩, p := 1079879, hp := Block83968.hp1079879, r := 815965, t := 444951, hrt := by decide, hc1 := Block83968.hc11079879, hpExp := Block83968.hpExp1079879, ht := by decide },
  { original := ⟨84235, by norm_num⟩, p := 1079879, hp := Block83968.hp1079879, r := 857830, t := 906414, hrt := by decide, hc1 := Block83968.hc11079879, hpExp := Block83968.hpExp1079879, ht := by decide },
  { original := ⟨84236, by norm_num⟩, p := 1079879, hp := Block83968.hp1079879, r := 952958, t := 808393, hrt := by decide, hc1 := Block83968.hc11079879, hpExp := Block83968.hpExp1079879, ht := by decide },
  { original := ⟨84237, by norm_num⟩, p := 1079887, hp := Block83968.hp1079887, r := 1053060, t := 433664, hrt := by decide, hc1 := Block83968.hc11079887, hpExp := Block83968.hpExp1079887, ht := by decide },
  { original := ⟨84238, by norm_num⟩, p := 1079927, hp := Block83968.hp1079927, r := 529742, t := 628947, hrt := by decide, hc1 := Block83968.hc11079927, hpExp := Block83968.hpExp1079927, ht := by decide },
  { original := ⟨84239, by norm_num⟩, p := 1079929, hp := Block83968.hp1079929, r := 204637, t := 579507, hrt := by decide, hc1 := Block83968.hc11079929, hpExp := Block83968.hpExp1079929, ht := by decide },
  { original := ⟨84240, by norm_num⟩, p := 1079929, hp := Block83968.hp1079929, r := 615085, t := 327915, hrt := by decide, hc1 := Block83968.hc11079929, hpExp := Block83968.hpExp1079929, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime83968 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert83968 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert83968_original : CertSeq 83968 cert83968 := by intro i; fin_cases i <;> rfl

theorem cert83968_rawRoot (i : Fin 256) : rawEval (cert83968 i).p (cert83968 i).r = 0 := by
  exact cert_rawRoot (cert83968 i)

@[simp] theorem prime83968_absNorm (i : Fin 256) :
    (prime83968 i).asIdeal.absNorm = (cert83968 i).p := by
  simp [prime83968]

@[simp] theorem prime83968_inertiaDeg (i : Fin 256) :
    (prime83968 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime83968]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert83968_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert83968_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime83968_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime83968_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
