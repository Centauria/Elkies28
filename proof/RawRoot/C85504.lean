import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block85504
theorem hp1097461 : Nat.Prime 1097461 := by norm_num
theorem hc11097461 : (K28Cubic.c1 : ZMod 1097461) ≠ 0 := by decide
theorem hpExp1097461 : ¬ 1097461 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1097461 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1097501 : Nat.Prime 1097501 := by norm_num
theorem hc11097501 : (K28Cubic.c1 : ZMod 1097501) ≠ 0 := by decide
theorem hpExp1097501 : ¬ 1097501 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1097501 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1097513 : Nat.Prime 1097513 := by norm_num
theorem hc11097513 : (K28Cubic.c1 : ZMod 1097513) ≠ 0 := by decide
theorem hpExp1097513 : ¬ 1097513 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1097513 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1097533 : Nat.Prime 1097533 := by norm_num
theorem hc11097533 : (K28Cubic.c1 : ZMod 1097533) ≠ 0 := by decide
theorem hpExp1097533 : ¬ 1097533 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1097533 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1097543 : Nat.Prime 1097543 := by norm_num
theorem hc11097543 : (K28Cubic.c1 : ZMod 1097543) ≠ 0 := by decide
theorem hpExp1097543 : ¬ 1097543 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1097543 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1097549 : Nat.Prime 1097549 := by norm_num
theorem hc11097549 : (K28Cubic.c1 : ZMod 1097549) ≠ 0 := by decide
theorem hpExp1097549 : ¬ 1097549 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1097549 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1097557 : Nat.Prime 1097557 := by norm_num
theorem hc11097557 : (K28Cubic.c1 : ZMod 1097557) ≠ 0 := by decide
theorem hpExp1097557 : ¬ 1097557 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1097557 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1097627 : Nat.Prime 1097627 := by norm_num
theorem hc11097627 : (K28Cubic.c1 : ZMod 1097627) ≠ 0 := by decide
theorem hpExp1097627 : ¬ 1097627 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1097627 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1097633 : Nat.Prime 1097633 := by norm_num
theorem hc11097633 : (K28Cubic.c1 : ZMod 1097633) ≠ 0 := by decide
theorem hpExp1097633 : ¬ 1097633 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1097633 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1097669 : Nat.Prime 1097669 := by norm_num
theorem hc11097669 : (K28Cubic.c1 : ZMod 1097669) ≠ 0 := by decide
theorem hpExp1097669 : ¬ 1097669 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1097669 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1097699 : Nat.Prime 1097699 := by norm_num
theorem hc11097699 : (K28Cubic.c1 : ZMod 1097699) ≠ 0 := by decide
theorem hpExp1097699 : ¬ 1097699 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1097699 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1097717 : Nat.Prime 1097717 := by norm_num
theorem hc11097717 : (K28Cubic.c1 : ZMod 1097717) ≠ 0 := by decide
theorem hpExp1097717 : ¬ 1097717 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1097717 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1097729 : Nat.Prime 1097729 := by norm_num
theorem hc11097729 : (K28Cubic.c1 : ZMod 1097729) ≠ 0 := by decide
theorem hpExp1097729 : ¬ 1097729 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1097729 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1097791 : Nat.Prime 1097791 := by norm_num
theorem hc11097791 : (K28Cubic.c1 : ZMod 1097791) ≠ 0 := by decide
theorem hpExp1097791 : ¬ 1097791 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1097791 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1097849 : Nat.Prime 1097849 := by norm_num
theorem hc11097849 : (K28Cubic.c1 : ZMod 1097849) ≠ 0 := by decide
theorem hpExp1097849 : ¬ 1097849 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1097849 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1097851 : Nat.Prime 1097851 := by norm_num
theorem hc11097851 : (K28Cubic.c1 : ZMod 1097851) ≠ 0 := by decide
theorem hpExp1097851 : ¬ 1097851 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1097851 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1097861 : Nat.Prime 1097861 := by norm_num
theorem hc11097861 : (K28Cubic.c1 : ZMod 1097861) ≠ 0 := by decide
theorem hpExp1097861 : ¬ 1097861 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1097861 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1097869 : Nat.Prime 1097869 := by norm_num
theorem hc11097869 : (K28Cubic.c1 : ZMod 1097869) ≠ 0 := by decide
theorem hpExp1097869 : ¬ 1097869 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1097869 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1097879 : Nat.Prime 1097879 := by norm_num
theorem hc11097879 : (K28Cubic.c1 : ZMod 1097879) ≠ 0 := by decide
theorem hpExp1097879 : ¬ 1097879 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1097879 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1097891 : Nat.Prime 1097891 := by norm_num
theorem hc11097891 : (K28Cubic.c1 : ZMod 1097891) ≠ 0 := by decide
theorem hpExp1097891 : ¬ 1097891 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1097891 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1097893 : Nat.Prime 1097893 := by norm_num
theorem hc11097893 : (K28Cubic.c1 : ZMod 1097893) ≠ 0 := by decide
theorem hpExp1097893 : ¬ 1097893 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1097893 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1097897 : Nat.Prime 1097897 := by norm_num
theorem hc11097897 : (K28Cubic.c1 : ZMod 1097897) ≠ 0 := by decide
theorem hpExp1097897 : ¬ 1097897 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1097897 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1097903 : Nat.Prime 1097903 := by norm_num
theorem hc11097903 : (K28Cubic.c1 : ZMod 1097903) ≠ 0 := by decide
theorem hpExp1097903 : ¬ 1097903 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1097903 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1097909 : Nat.Prime 1097909 := by norm_num
theorem hc11097909 : (K28Cubic.c1 : ZMod 1097909) ≠ 0 := by decide
theorem hpExp1097909 : ¬ 1097909 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1097909 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1097933 : Nat.Prime 1097933 := by norm_num
theorem hc11097933 : (K28Cubic.c1 : ZMod 1097933) ≠ 0 := by decide
theorem hpExp1097933 : ¬ 1097933 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1097933 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1097983 : Nat.Prime 1097983 := by norm_num
theorem hc11097983 : (K28Cubic.c1 : ZMod 1097983) ≠ 0 := by decide
theorem hpExp1097983 : ¬ 1097983 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1097983 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1098017 : Nat.Prime 1098017 := by norm_num
theorem hc11098017 : (K28Cubic.c1 : ZMod 1098017) ≠ 0 := by decide
theorem hpExp1098017 : ¬ 1098017 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1098017 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1098037 : Nat.Prime 1098037 := by norm_num
theorem hc11098037 : (K28Cubic.c1 : ZMod 1098037) ≠ 0 := by decide
theorem hpExp1098037 : ¬ 1098037 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1098037 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1098073 : Nat.Prime 1098073 := by norm_num
theorem hc11098073 : (K28Cubic.c1 : ZMod 1098073) ≠ 0 := by decide
theorem hpExp1098073 : ¬ 1098073 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1098073 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1098101 : Nat.Prime 1098101 := by norm_num
theorem hc11098101 : (K28Cubic.c1 : ZMod 1098101) ≠ 0 := by decide
theorem hpExp1098101 : ¬ 1098101 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1098101 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1098121 : Nat.Prime 1098121 := by norm_num
theorem hc11098121 : (K28Cubic.c1 : ZMod 1098121) ≠ 0 := by decide
theorem hpExp1098121 : ¬ 1098121 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1098121 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1098133 : Nat.Prime 1098133 := by norm_num
theorem hc11098133 : (K28Cubic.c1 : ZMod 1098133) ≠ 0 := by decide
theorem hpExp1098133 : ¬ 1098133 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1098133 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1098151 : Nat.Prime 1098151 := by norm_num
theorem hc11098151 : (K28Cubic.c1 : ZMod 1098151) ≠ 0 := by decide
theorem hpExp1098151 : ¬ 1098151 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1098151 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1098187 : Nat.Prime 1098187 := by norm_num
theorem hc11098187 : (K28Cubic.c1 : ZMod 1098187) ≠ 0 := by decide
theorem hpExp1098187 : ¬ 1098187 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1098187 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1098191 : Nat.Prime 1098191 := by norm_num
theorem hc11098191 : (K28Cubic.c1 : ZMod 1098191) ≠ 0 := by decide
theorem hpExp1098191 : ¬ 1098191 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1098191 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1098193 : Nat.Prime 1098193 := by norm_num
theorem hc11098193 : (K28Cubic.c1 : ZMod 1098193) ≠ 0 := by decide
theorem hpExp1098193 : ¬ 1098193 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1098193 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1098211 : Nat.Prime 1098211 := by norm_num
theorem hc11098211 : (K28Cubic.c1 : ZMod 1098211) ≠ 0 := by decide
theorem hpExp1098211 : ¬ 1098211 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1098211 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1098221 : Nat.Prime 1098221 := by norm_num
theorem hc11098221 : (K28Cubic.c1 : ZMod 1098221) ≠ 0 := by decide
theorem hpExp1098221 : ¬ 1098221 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1098221 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1098233 : Nat.Prime 1098233 := by norm_num
theorem hc11098233 : (K28Cubic.c1 : ZMod 1098233) ≠ 0 := by decide
theorem hpExp1098233 : ¬ 1098233 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1098233 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1098269 : Nat.Prime 1098269 := by norm_num
theorem hc11098269 : (K28Cubic.c1 : ZMod 1098269) ≠ 0 := by decide
theorem hpExp1098269 : ¬ 1098269 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1098269 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1098287 : Nat.Prime 1098287 := by norm_num
theorem hc11098287 : (K28Cubic.c1 : ZMod 1098287) ≠ 0 := by decide
theorem hpExp1098287 : ¬ 1098287 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1098287 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1098311 : Nat.Prime 1098311 := by norm_num
theorem hc11098311 : (K28Cubic.c1 : ZMod 1098311) ≠ 0 := by decide
theorem hpExp1098311 : ¬ 1098311 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1098311 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1098313 : Nat.Prime 1098313 := by norm_num
theorem hc11098313 : (K28Cubic.c1 : ZMod 1098313) ≠ 0 := by decide
theorem hpExp1098313 : ¬ 1098313 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1098313 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1098373 : Nat.Prime 1098373 := by norm_num
theorem hc11098373 : (K28Cubic.c1 : ZMod 1098373) ≠ 0 := by decide
theorem hpExp1098373 : ¬ 1098373 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1098373 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1098379 : Nat.Prime 1098379 := by norm_num
theorem hc11098379 : (K28Cubic.c1 : ZMod 1098379) ≠ 0 := by decide
theorem hpExp1098379 : ¬ 1098379 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1098379 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1098397 : Nat.Prime 1098397 := by norm_num
theorem hc11098397 : (K28Cubic.c1 : ZMod 1098397) ≠ 0 := by decide
theorem hpExp1098397 : ¬ 1098397 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1098397 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1098401 : Nat.Prime 1098401 := by norm_num
theorem hc11098401 : (K28Cubic.c1 : ZMod 1098401) ≠ 0 := by decide
theorem hpExp1098401 : ¬ 1098401 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1098401 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1098439 : Nat.Prime 1098439 := by norm_num
theorem hc11098439 : (K28Cubic.c1 : ZMod 1098439) ≠ 0 := by decide
theorem hpExp1098439 : ¬ 1098439 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1098439 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1098451 : Nat.Prime 1098451 := by norm_num
theorem hc11098451 : (K28Cubic.c1 : ZMod 1098451) ≠ 0 := by decide
theorem hpExp1098451 : ¬ 1098451 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1098451 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1098469 : Nat.Prime 1098469 := by norm_num
theorem hc11098469 : (K28Cubic.c1 : ZMod 1098469) ≠ 0 := by decide
theorem hpExp1098469 : ¬ 1098469 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1098469 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1098479 : Nat.Prime 1098479 := by norm_num
theorem hc11098479 : (K28Cubic.c1 : ZMod 1098479) ≠ 0 := by decide
theorem hpExp1098479 : ¬ 1098479 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1098479 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1098481 : Nat.Prime 1098481 := by norm_num
theorem hc11098481 : (K28Cubic.c1 : ZMod 1098481) ≠ 0 := by decide
theorem hpExp1098481 : ¬ 1098481 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1098481 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1098509 : Nat.Prime 1098509 := by norm_num
theorem hc11098509 : (K28Cubic.c1 : ZMod 1098509) ≠ 0 := by decide
theorem hpExp1098509 : ¬ 1098509 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1098509 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1098511 : Nat.Prime 1098511 := by norm_num
theorem hc11098511 : (K28Cubic.c1 : ZMod 1098511) ≠ 0 := by decide
theorem hpExp1098511 : ¬ 1098511 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1098511 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1098533 : Nat.Prime 1098533 := by norm_num
theorem hc11098533 : (K28Cubic.c1 : ZMod 1098533) ≠ 0 := by decide
theorem hpExp1098533 : ¬ 1098533 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1098533 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1098541 : Nat.Prime 1098541 := by norm_num
theorem hc11098541 : (K28Cubic.c1 : ZMod 1098541) ≠ 0 := by decide
theorem hpExp1098541 : ¬ 1098541 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1098541 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1098593 : Nat.Prime 1098593 := by norm_num
theorem hc11098593 : (K28Cubic.c1 : ZMod 1098593) ≠ 0 := by decide
theorem hpExp1098593 : ¬ 1098593 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1098593 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1098631 : Nat.Prime 1098631 := by norm_num
theorem hc11098631 : (K28Cubic.c1 : ZMod 1098631) ≠ 0 := by decide
theorem hpExp1098631 : ¬ 1098631 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1098631 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1098649 : Nat.Prime 1098649 := by norm_num
theorem hc11098649 : (K28Cubic.c1 : ZMod 1098649) ≠ 0 := by decide
theorem hpExp1098649 : ¬ 1098649 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1098649 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1098673 : Nat.Prime 1098673 := by norm_num
theorem hc11098673 : (K28Cubic.c1 : ZMod 1098673) ≠ 0 := by decide
theorem hpExp1098673 : ¬ 1098673 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1098673 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1098689 : Nat.Prime 1098689 := by norm_num
theorem hc11098689 : (K28Cubic.c1 : ZMod 1098689) ≠ 0 := by decide
theorem hpExp1098689 : ¬ 1098689 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1098689 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1098709 : Nat.Prime 1098709 := by norm_num
theorem hc11098709 : (K28Cubic.c1 : ZMod 1098709) ≠ 0 := by decide
theorem hpExp1098709 : ¬ 1098709 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1098709 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1098731 : Nat.Prime 1098731 := by norm_num
theorem hc11098731 : (K28Cubic.c1 : ZMod 1098731) ≠ 0 := by decide
theorem hpExp1098731 : ¬ 1098731 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1098731 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1098737 : Nat.Prime 1098737 := by norm_num
theorem hc11098737 : (K28Cubic.c1 : ZMod 1098737) ≠ 0 := by decide
theorem hpExp1098737 : ¬ 1098737 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1098737 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1098787 : Nat.Prime 1098787 := by norm_num
theorem hc11098787 : (K28Cubic.c1 : ZMod 1098787) ≠ 0 := by decide
theorem hpExp1098787 : ¬ 1098787 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1098787 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1098791 : Nat.Prime 1098791 := by norm_num
theorem hc11098791 : (K28Cubic.c1 : ZMod 1098791) ≠ 0 := by decide
theorem hpExp1098791 : ¬ 1098791 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1098791 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1098803 : Nat.Prime 1098803 := by norm_num
theorem hc11098803 : (K28Cubic.c1 : ZMod 1098803) ≠ 0 := by decide
theorem hpExp1098803 : ¬ 1098803 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1098803 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1098833 : Nat.Prime 1098833 := by norm_num
theorem hc11098833 : (K28Cubic.c1 : ZMod 1098833) ≠ 0 := by decide
theorem hpExp1098833 : ¬ 1098833 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1098833 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1098847 : Nat.Prime 1098847 := by norm_num
theorem hc11098847 : (K28Cubic.c1 : ZMod 1098847) ≠ 0 := by decide
theorem hpExp1098847 : ¬ 1098847 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1098847 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1098953 : Nat.Prime 1098953 := by norm_num
theorem hc11098953 : (K28Cubic.c1 : ZMod 1098953) ≠ 0 := by decide
theorem hpExp1098953 : ¬ 1098953 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1098953 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1098967 : Nat.Prime 1098967 := by norm_num
theorem hc11098967 : (K28Cubic.c1 : ZMod 1098967) ≠ 0 := by decide
theorem hpExp1098967 : ¬ 1098967 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1098967 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1098989 : Nat.Prime 1098989 := by norm_num
theorem hc11098989 : (K28Cubic.c1 : ZMod 1098989) ≠ 0 := by decide
theorem hpExp1098989 : ¬ 1098989 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1098989 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1099057 : Nat.Prime 1099057 := by norm_num
theorem hc11099057 : (K28Cubic.c1 : ZMod 1099057) ≠ 0 := by decide
theorem hpExp1099057 : ¬ 1099057 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1099057 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1099079 : Nat.Prime 1099079 := by norm_num
theorem hc11099079 : (K28Cubic.c1 : ZMod 1099079) ≠ 0 := by decide
theorem hpExp1099079 : ¬ 1099079 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1099079 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1099103 : Nat.Prime 1099103 := by norm_num
theorem hc11099103 : (K28Cubic.c1 : ZMod 1099103) ≠ 0 := by decide
theorem hpExp1099103 : ¬ 1099103 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1099103 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1099117 : Nat.Prime 1099117 := by norm_num
theorem hc11099117 : (K28Cubic.c1 : ZMod 1099117) ≠ 0 := by decide
theorem hpExp1099117 : ¬ 1099117 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1099117 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1099121 : Nat.Prime 1099121 := by norm_num
theorem hc11099121 : (K28Cubic.c1 : ZMod 1099121) ≠ 0 := by decide
theorem hpExp1099121 : ¬ 1099121 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1099121 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1099139 : Nat.Prime 1099139 := by norm_num
theorem hc11099139 : (K28Cubic.c1 : ZMod 1099139) ≠ 0 := by decide
theorem hpExp1099139 : ¬ 1099139 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1099139 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1099171 : Nat.Prime 1099171 := by norm_num
theorem hc11099171 : (K28Cubic.c1 : ZMod 1099171) ≠ 0 := by decide
theorem hpExp1099171 : ¬ 1099171 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1099171 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1099177 : Nat.Prime 1099177 := by norm_num
theorem hc11099177 : (K28Cubic.c1 : ZMod 1099177) ≠ 0 := by decide
theorem hpExp1099177 : ¬ 1099177 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1099177 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1099199 : Nat.Prime 1099199 := by norm_num
theorem hc11099199 : (K28Cubic.c1 : ZMod 1099199) ≠ 0 := by decide
theorem hpExp1099199 : ¬ 1099199 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1099199 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1099223 : Nat.Prime 1099223 := by norm_num
theorem hc11099223 : (K28Cubic.c1 : ZMod 1099223) ≠ 0 := by decide
theorem hpExp1099223 : ¬ 1099223 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1099223 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1099247 : Nat.Prime 1099247 := by norm_num
theorem hc11099247 : (K28Cubic.c1 : ZMod 1099247) ≠ 0 := by decide
theorem hpExp1099247 : ¬ 1099247 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1099247 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1099249 : Nat.Prime 1099249 := by norm_num
theorem hc11099249 : (K28Cubic.c1 : ZMod 1099249) ≠ 0 := by decide
theorem hpExp1099249 : ¬ 1099249 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1099249 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1099261 : Nat.Prime 1099261 := by norm_num
theorem hc11099261 : (K28Cubic.c1 : ZMod 1099261) ≠ 0 := by decide
theorem hpExp1099261 : ¬ 1099261 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1099261 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1099279 : Nat.Prime 1099279 := by norm_num
theorem hc11099279 : (K28Cubic.c1 : ZMod 1099279) ≠ 0 := by decide
theorem hpExp1099279 : ¬ 1099279 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1099279 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1099289 : Nat.Prime 1099289 := by norm_num
theorem hc11099289 : (K28Cubic.c1 : ZMod 1099289) ≠ 0 := by decide
theorem hpExp1099289 : ¬ 1099289 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1099289 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1099309 : Nat.Prime 1099309 := by norm_num
theorem hc11099309 : (K28Cubic.c1 : ZMod 1099309) ≠ 0 := by decide
theorem hpExp1099309 : ¬ 1099309 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1099309 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1099313 : Nat.Prime 1099313 := by norm_num
theorem hc11099313 : (K28Cubic.c1 : ZMod 1099313) ≠ 0 := by decide
theorem hpExp1099313 : ¬ 1099313 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1099313 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1099327 : Nat.Prime 1099327 := by norm_num
theorem hc11099327 : (K28Cubic.c1 : ZMod 1099327) ≠ 0 := by decide
theorem hpExp1099327 : ¬ 1099327 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1099327 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1099337 : Nat.Prime 1099337 := by norm_num
theorem hc11099337 : (K28Cubic.c1 : ZMod 1099337) ≠ 0 := by decide
theorem hpExp1099337 : ¬ 1099337 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1099337 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1099363 : Nat.Prime 1099363 := by norm_num
theorem hc11099363 : (K28Cubic.c1 : ZMod 1099363) ≠ 0 := by decide
theorem hpExp1099363 : ¬ 1099363 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1099363 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1099369 : Nat.Prime 1099369 := by norm_num
theorem hc11099369 : (K28Cubic.c1 : ZMod 1099369) ≠ 0 := by decide
theorem hpExp1099369 : ¬ 1099369 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1099369 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1099391 : Nat.Prime 1099391 := by norm_num
theorem hc11099391 : (K28Cubic.c1 : ZMod 1099391) ≠ 0 := by decide
theorem hpExp1099391 : ¬ 1099391 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1099391 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1099421 : Nat.Prime 1099421 := by norm_num
theorem hc11099421 : (K28Cubic.c1 : ZMod 1099421) ≠ 0 := by decide
theorem hpExp1099421 : ¬ 1099421 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1099421 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1099487 : Nat.Prime 1099487 := by norm_num
theorem hc11099487 : (K28Cubic.c1 : ZMod 1099487) ≠ 0 := by decide
theorem hpExp1099487 : ¬ 1099487 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1099487 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1099499 : Nat.Prime 1099499 := by norm_num
theorem hc11099499 : (K28Cubic.c1 : ZMod 1099499) ≠ 0 := by decide
theorem hpExp1099499 : ¬ 1099499 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1099499 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1099513 : Nat.Prime 1099513 := by norm_num
theorem hc11099513 : (K28Cubic.c1 : ZMod 1099513) ≠ 0 := by decide
theorem hpExp1099513 : ¬ 1099513 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1099513 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1099519 : Nat.Prime 1099519 := by norm_num
theorem hc11099519 : (K28Cubic.c1 : ZMod 1099519) ≠ 0 := by decide
theorem hpExp1099519 : ¬ 1099519 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1099519 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1099541 : Nat.Prime 1099541 := by norm_num
theorem hc11099541 : (K28Cubic.c1 : ZMod 1099541) ≠ 0 := by decide
theorem hpExp1099541 : ¬ 1099541 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1099541 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1099547 : Nat.Prime 1099547 := by norm_num
theorem hc11099547 : (K28Cubic.c1 : ZMod 1099547) ≠ 0 := by decide
theorem hpExp1099547 : ¬ 1099547 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1099547 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1099559 : Nat.Prime 1099559 := by norm_num
theorem hc11099559 : (K28Cubic.c1 : ZMod 1099559) ≠ 0 := by decide
theorem hpExp1099559 : ¬ 1099559 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1099559 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1099573 : Nat.Prime 1099573 := by norm_num
theorem hc11099573 : (K28Cubic.c1 : ZMod 1099573) ≠ 0 := by decide
theorem hpExp1099573 : ¬ 1099573 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1099573 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1099589 : Nat.Prime 1099589 := by norm_num
theorem hc11099589 : (K28Cubic.c1 : ZMod 1099589) ≠ 0 := by decide
theorem hpExp1099589 : ¬ 1099589 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1099589 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1099621 : Nat.Prime 1099621 := by norm_num
theorem hc11099621 : (K28Cubic.c1 : ZMod 1099621) ≠ 0 := by decide
theorem hpExp1099621 : ¬ 1099621 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1099621 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1099627 : Nat.Prime 1099627 := by norm_num
theorem hc11099627 : (K28Cubic.c1 : ZMod 1099627) ≠ 0 := by decide
theorem hpExp1099627 : ¬ 1099627 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1099627 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1099649 : Nat.Prime 1099649 := by norm_num
theorem hc11099649 : (K28Cubic.c1 : ZMod 1099649) ≠ 0 := by decide
theorem hpExp1099649 : ¬ 1099649 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1099649 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1099669 : Nat.Prime 1099669 := by norm_num
theorem hc11099669 : (K28Cubic.c1 : ZMod 1099669) ≠ 0 := by decide
theorem hpExp1099669 : ¬ 1099669 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1099669 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1099687 : Nat.Prime 1099687 := by norm_num
theorem hc11099687 : (K28Cubic.c1 : ZMod 1099687) ≠ 0 := by decide
theorem hpExp1099687 : ¬ 1099687 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1099687 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1099711 : Nat.Prime 1099711 := by norm_num
theorem hc11099711 : (K28Cubic.c1 : ZMod 1099711) ≠ 0 := by decide
theorem hpExp1099711 : ¬ 1099711 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1099711 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1099717 : Nat.Prime 1099717 := by norm_num
theorem hc11099717 : (K28Cubic.c1 : ZMod 1099717) ≠ 0 := by decide
theorem hpExp1099717 : ¬ 1099717 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1099717 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1099723 : Nat.Prime 1099723 := by norm_num
theorem hc11099723 : (K28Cubic.c1 : ZMod 1099723) ≠ 0 := by decide
theorem hpExp1099723 : ¬ 1099723 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1099723 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1099729 : Nat.Prime 1099729 := by norm_num
theorem hc11099729 : (K28Cubic.c1 : ZMod 1099729) ≠ 0 := by decide
theorem hpExp1099729 : ¬ 1099729 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1099729 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1099757 : Nat.Prime 1099757 := by norm_num
theorem hc11099757 : (K28Cubic.c1 : ZMod 1099757) ≠ 0 := by decide
theorem hpExp1099757 : ¬ 1099757 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1099757 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1099771 : Nat.Prime 1099771 := by norm_num
theorem hc11099771 : (K28Cubic.c1 : ZMod 1099771) ≠ 0 := by decide
theorem hpExp1099771 : ¬ 1099771 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1099771 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1099783 : Nat.Prime 1099783 := by norm_num
theorem hc11099783 : (K28Cubic.c1 : ZMod 1099783) ≠ 0 := by decide
theorem hpExp1099783 : ¬ 1099783 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1099783 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1099793 : Nat.Prime 1099793 := by norm_num
theorem hc11099793 : (K28Cubic.c1 : ZMod 1099793) ≠ 0 := by decide
theorem hpExp1099793 : ¬ 1099793 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1099793 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1099799 : Nat.Prime 1099799 := by norm_num
theorem hc11099799 : (K28Cubic.c1 : ZMod 1099799) ≠ 0 := by decide
theorem hpExp1099799 : ¬ 1099799 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1099799 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1099807 : Nat.Prime 1099807 := by norm_num
theorem hc11099807 : (K28Cubic.c1 : ZMod 1099807) ≠ 0 := by decide
theorem hpExp1099807 : ¬ 1099807 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1099807 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1099823 : Nat.Prime 1099823 := by norm_num
theorem hc11099823 : (K28Cubic.c1 : ZMod 1099823) ≠ 0 := by decide
theorem hpExp1099823 : ¬ 1099823 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1099823 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1099841 : Nat.Prime 1099841 := by norm_num
theorem hc11099841 : (K28Cubic.c1 : ZMod 1099841) ≠ 0 := by decide
theorem hpExp1099841 : ¬ 1099841 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1099841 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1099843 : Nat.Prime 1099843 := by norm_num
theorem hc11099843 : (K28Cubic.c1 : ZMod 1099843) ≠ 0 := by decide
theorem hpExp1099843 : ¬ 1099843 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1099843 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1099867 : Nat.Prime 1099867 := by norm_num
theorem hc11099867 : (K28Cubic.c1 : ZMod 1099867) ≠ 0 := by decide
theorem hpExp1099867 : ¬ 1099867 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1099867 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1099933 : Nat.Prime 1099933 := by norm_num
theorem hc11099933 : (K28Cubic.c1 : ZMod 1099933) ≠ 0 := by decide
theorem hpExp1099933 : ¬ 1099933 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1099933 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1099961 : Nat.Prime 1099961 := by norm_num
theorem hc11099961 : (K28Cubic.c1 : ZMod 1099961) ≠ 0 := by decide
theorem hpExp1099961 : ¬ 1099961 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1099961 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1099997 : Nat.Prime 1099997 := by norm_num
theorem hc11099997 : (K28Cubic.c1 : ZMod 1099997) ≠ 0 := by decide
theorem hpExp1099997 : ¬ 1099997 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1099997 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1100009 : Nat.Prime 1100009 := by norm_num
theorem hc11100009 : (K28Cubic.c1 : ZMod 1100009) ≠ 0 := by decide
theorem hpExp1100009 : ¬ 1100009 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1100009 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1100027 : Nat.Prime 1100027 := by norm_num
theorem hc11100027 : (K28Cubic.c1 : ZMod 1100027) ≠ 0 := by decide
theorem hpExp1100027 : ¬ 1100027 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1100027 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1100041 : Nat.Prime 1100041 := by norm_num
theorem hc11100041 : (K28Cubic.c1 : ZMod 1100041) ≠ 0 := by decide
theorem hpExp1100041 : ¬ 1100041 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1100041 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1100089 : Nat.Prime 1100089 := by norm_num
theorem hc11100089 : (K28Cubic.c1 : ZMod 1100089) ≠ 0 := by decide
theorem hpExp1100089 : ¬ 1100089 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1100089 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1100093 : Nat.Prime 1100093 := by norm_num
theorem hc11100093 : (K28Cubic.c1 : ZMod 1100093) ≠ 0 := by decide
theorem hpExp1100093 : ¬ 1100093 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1100093 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1100123 : Nat.Prime 1100123 := by norm_num
theorem hc11100123 : (K28Cubic.c1 : ZMod 1100123) ≠ 0 := by decide
theorem hpExp1100123 : ¬ 1100123 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1100123 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1100161 : Nat.Prime 1100161 := by norm_num
theorem hc11100161 : (K28Cubic.c1 : ZMod 1100161) ≠ 0 := by decide
theorem hpExp1100161 : ¬ 1100161 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1100161 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1100179 : Nat.Prime 1100179 := by norm_num
theorem hc11100179 : (K28Cubic.c1 : ZMod 1100179) ≠ 0 := by decide
theorem hpExp1100179 : ¬ 1100179 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1100179 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1100219 : Nat.Prime 1100219 := by norm_num
theorem hc11100219 : (K28Cubic.c1 : ZMod 1100219) ≠ 0 := by decide
theorem hpExp1100219 : ¬ 1100219 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1100219 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1100243 : Nat.Prime 1100243 := by norm_num
theorem hc11100243 : (K28Cubic.c1 : ZMod 1100243) ≠ 0 := by decide
theorem hpExp1100243 : ¬ 1100243 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1100243 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1100249 : Nat.Prime 1100249 := by norm_num
theorem hc11100249 : (K28Cubic.c1 : ZMod 1100249) ≠ 0 := by decide
theorem hpExp1100249 : ¬ 1100249 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1100249 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1100273 : Nat.Prime 1100273 := by norm_num
theorem hc11100273 : (K28Cubic.c1 : ZMod 1100273) ≠ 0 := by decide
theorem hpExp1100273 : ¬ 1100273 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1100273 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1100311 : Nat.Prime 1100311 := by norm_num
theorem hc11100311 : (K28Cubic.c1 : ZMod 1100311) ≠ 0 := by decide
theorem hpExp1100311 : ¬ 1100311 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1100311 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1100353 : Nat.Prime 1100353 := by norm_num
theorem hc11100353 : (K28Cubic.c1 : ZMod 1100353) ≠ 0 := by decide
theorem hpExp1100353 : ¬ 1100353 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1100353 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1100357 : Nat.Prime 1100357 := by norm_num
theorem hc11100357 : (K28Cubic.c1 : ZMod 1100357) ≠ 0 := by decide
theorem hpExp1100357 : ¬ 1100357 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1100357 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1100381 : Nat.Prime 1100381 := by norm_num
theorem hc11100381 : (K28Cubic.c1 : ZMod 1100381) ≠ 0 := by decide
theorem hpExp1100381 : ¬ 1100381 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1100381 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1100387 : Nat.Prime 1100387 := by norm_num
theorem hc11100387 : (K28Cubic.c1 : ZMod 1100387) ≠ 0 := by decide
theorem hpExp1100387 : ¬ 1100387 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1100387 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1100441 : Nat.Prime 1100441 := by norm_num
theorem hc11100441 : (K28Cubic.c1 : ZMod 1100441) ≠ 0 := by decide
theorem hpExp1100441 : ¬ 1100441 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1100441 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1100443 : Nat.Prime 1100443 := by norm_num
theorem hc11100443 : (K28Cubic.c1 : ZMod 1100443) ≠ 0 := by decide
theorem hpExp1100443 : ¬ 1100443 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1100443 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1100447 : Nat.Prime 1100447 := by norm_num
theorem hc11100447 : (K28Cubic.c1 : ZMod 1100447) ≠ 0 := by decide
theorem hpExp1100447 : ¬ 1100447 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1100447 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1100467 : Nat.Prime 1100467 := by norm_num
theorem hc11100467 : (K28Cubic.c1 : ZMod 1100467) ≠ 0 := by decide
theorem hpExp1100467 : ¬ 1100467 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1100467 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1100471 : Nat.Prime 1100471 := by norm_num
theorem hc11100471 : (K28Cubic.c1 : ZMod 1100471) ≠ 0 := by decide
theorem hpExp1100471 : ¬ 1100471 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1100471 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1100503 : Nat.Prime 1100503 := by norm_num
theorem hc11100503 : (K28Cubic.c1 : ZMod 1100503) ≠ 0 := by decide
theorem hpExp1100503 : ¬ 1100503 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1100503 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1100509 : Nat.Prime 1100509 := by norm_num
theorem hc11100509 : (K28Cubic.c1 : ZMod 1100509) ≠ 0 := by decide
theorem hpExp1100509 : ¬ 1100509 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1100509 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1100513 : Nat.Prime 1100513 := by norm_num
theorem hc11100513 : (K28Cubic.c1 : ZMod 1100513) ≠ 0 := by decide
theorem hpExp1100513 : ¬ 1100513 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1100513 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1100641 : Nat.Prime 1100641 := by norm_num
theorem hc11100641 : (K28Cubic.c1 : ZMod 1100641) ≠ 0 := by decide
theorem hpExp1100641 : ¬ 1100641 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1100641 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1100653 : Nat.Prime 1100653 := by norm_num
theorem hc11100653 : (K28Cubic.c1 : ZMod 1100653) ≠ 0 := by decide
theorem hpExp1100653 : ¬ 1100653 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1100653 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1100683 : Nat.Prime 1100683 := by norm_num
theorem hc11100683 : (K28Cubic.c1 : ZMod 1100683) ≠ 0 := by decide
theorem hpExp1100683 : ¬ 1100683 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1100683 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1100747 : Nat.Prime 1100747 := by norm_num
theorem hc11100747 : (K28Cubic.c1 : ZMod 1100747) ≠ 0 := by decide
theorem hpExp1100747 : ¬ 1100747 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1100747 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1100773 : Nat.Prime 1100773 := by norm_num
theorem hc11100773 : (K28Cubic.c1 : ZMod 1100773) ≠ 0 := by decide
theorem hpExp1100773 : ¬ 1100773 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1100773 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1100777 : Nat.Prime 1100777 := by norm_num
theorem hc11100777 : (K28Cubic.c1 : ZMod 1100777) ≠ 0 := by decide
theorem hpExp1100777 : ¬ 1100777 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1100777 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1100797 : Nat.Prime 1100797 := by norm_num
theorem hc11100797 : (K28Cubic.c1 : ZMod 1100797) ≠ 0 := by decide
theorem hpExp1100797 : ¬ 1100797 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1100797 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1100833 : Nat.Prime 1100833 := by norm_num
theorem hc11100833 : (K28Cubic.c1 : ZMod 1100833) ≠ 0 := by decide
theorem hpExp1100833 : ¬ 1100833 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1100833 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1100837 : Nat.Prime 1100837 := by norm_num
theorem hc11100837 : (K28Cubic.c1 : ZMod 1100837) ≠ 0 := by decide
theorem hpExp1100837 : ¬ 1100837 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1100837 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1100839 : Nat.Prime 1100839 := by norm_num
theorem hc11100839 : (K28Cubic.c1 : ZMod 1100839) ≠ 0 := by decide
theorem hpExp1100839 : ¬ 1100839 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1100839 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1100851 : Nat.Prime 1100851 := by norm_num
theorem hc11100851 : (K28Cubic.c1 : ZMod 1100851) ≠ 0 := by decide
theorem hpExp1100851 : ¬ 1100851 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1100851 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1100857 : Nat.Prime 1100857 := by norm_num
theorem hc11100857 : (K28Cubic.c1 : ZMod 1100857) ≠ 0 := by decide
theorem hpExp1100857 : ¬ 1100857 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1100857 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1100887 : Nat.Prime 1100887 := by norm_num
theorem hc11100887 : (K28Cubic.c1 : ZMod 1100887) ≠ 0 := by decide
theorem hpExp1100887 : ¬ 1100887 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1100887 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1100893 : Nat.Prime 1100893 := by norm_num
theorem hc11100893 : (K28Cubic.c1 : ZMod 1100893) ≠ 0 := by decide
theorem hpExp1100893 : ¬ 1100893 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1100893 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1100899 : Nat.Prime 1100899 := by norm_num
theorem hc11100899 : (K28Cubic.c1 : ZMod 1100899) ≠ 0 := by decide
theorem hpExp1100899 : ¬ 1100899 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1100899 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1100933 : Nat.Prime 1100933 := by norm_num
theorem hc11100933 : (K28Cubic.c1 : ZMod 1100933) ≠ 0 := by decide
theorem hpExp1100933 : ¬ 1100933 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1100933 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1100947 : Nat.Prime 1100947 := by norm_num
theorem hc11100947 : (K28Cubic.c1 : ZMod 1100947) ≠ 0 := by decide
theorem hpExp1100947 : ¬ 1100947 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1100947 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1101071 : Nat.Prime 1101071 := by norm_num
theorem hc11101071 : (K28Cubic.c1 : ZMod 1101071) ≠ 0 := by decide
theorem hpExp1101071 : ¬ 1101071 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1101071 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1101091 : Nat.Prime 1101091 := by norm_num
theorem hc11101091 : (K28Cubic.c1 : ZMod 1101091) ≠ 0 := by decide
theorem hpExp1101091 : ¬ 1101091 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1101091 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1101097 : Nat.Prime 1101097 := by norm_num
theorem hc11101097 : (K28Cubic.c1 : ZMod 1101097) ≠ 0 := by decide
theorem hpExp1101097 : ¬ 1101097 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1101097 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1101109 : Nat.Prime 1101109 := by norm_num
theorem hc11101109 : (K28Cubic.c1 : ZMod 1101109) ≠ 0 := by decide
theorem hpExp1101109 : ¬ 1101109 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1101109 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1101127 : Nat.Prime 1101127 := by norm_num
theorem hc11101127 : (K28Cubic.c1 : ZMod 1101127) ≠ 0 := by decide
theorem hpExp1101127 : ¬ 1101127 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1101127 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1101143 : Nat.Prime 1101143 := by norm_num
theorem hc11101143 : (K28Cubic.c1 : ZMod 1101143) ≠ 0 := by decide
theorem hpExp1101143 : ¬ 1101143 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1101143 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1101211 : Nat.Prime 1101211 := by norm_num
theorem hc11101211 : (K28Cubic.c1 : ZMod 1101211) ≠ 0 := by decide
theorem hpExp1101211 : ¬ 1101211 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1101211 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1101229 : Nat.Prime 1101229 := by norm_num
theorem hc11101229 : (K28Cubic.c1 : ZMod 1101229) ≠ 0 := by decide
theorem hpExp1101229 : ¬ 1101229 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1101229 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block85504

/-- Raw-root certificates 85504 through 85759; original columns are stored explicitly. -/
def cert85504 : Fin 256 → RootCert := ![
  { original := ⟨85521, by norm_num⟩, p := 1097461, hp := Block85504.hp1097461, r := 303092, t := 537269, hrt := by decide, hc1 := Block85504.hc11097461, hpExp := Block85504.hpExp1097461, ht := by decide },
  { original := ⟨85522, by norm_num⟩, p := 1097461, hp := Block85504.hp1097461, r := 443146, t := 977757, hrt := by decide, hc1 := Block85504.hc11097461, hpExp := Block85504.hpExp1097461, ht := by decide },
  { original := ⟨85523, by norm_num⟩, p := 1097501, hp := Block85504.hp1097501, r := 588914, t := 663933, hrt := by decide, hc1 := Block85504.hc11097501, hpExp := Block85504.hpExp1097501, ht := by decide },
  { original := ⟨85524, by norm_num⟩, p := 1097513, hp := Block85504.hp1097513, r := 842168, t := 544167, hrt := by decide, hc1 := Block85504.hc11097513, hpExp := Block85504.hpExp1097513, ht := by decide },
  { original := ⟨85525, by norm_num⟩, p := 1097533, hp := Block85504.hp1097533, r := 266184, t := 784731, hrt := by decide, hc1 := Block85504.hc11097533, hpExp := Block85504.hpExp1097533, ht := by decide },
  { original := ⟨85526, by norm_num⟩, p := 1097543, hp := Block85504.hp1097543, r := 106633, t := 215627, hrt := by decide, hc1 := Block85504.hc11097543, hpExp := Block85504.hpExp1097543, ht := by decide },
  { original := ⟨85527, by norm_num⟩, p := 1097543, hp := Block85504.hp1097543, r := 528847, t := 115923, hrt := by decide, hc1 := Block85504.hc11097543, hpExp := Block85504.hpExp1097543, ht := by decide },
  { original := ⟨85528, by norm_num⟩, p := 1097543, hp := Block85504.hp1097543, r := 585037, t := 765993, hrt := by decide, hc1 := Block85504.hc11097543, hpExp := Block85504.hpExp1097543, ht := by decide },
  { original := ⟨85529, by norm_num⟩, p := 1097549, hp := Block85504.hp1097549, r := 387620, t := 468113, hrt := by decide, hc1 := Block85504.hc11097549, hpExp := Block85504.hpExp1097549, ht := by decide },
  { original := ⟨85530, by norm_num⟩, p := 1097557, hp := Block85504.hp1097557, r := 1019518, t := 795256, hrt := by decide, hc1 := Block85504.hc11097557, hpExp := Block85504.hpExp1097557, ht := by decide },
  { original := ⟨85531, by norm_num⟩, p := 1097627, hp := Block85504.hp1097627, r := 115919, t := 82815, hrt := by decide, hc1 := Block85504.hc11097627, hpExp := Block85504.hpExp1097627, ht := by decide },
  { original := ⟨85532, by norm_num⟩, p := 1097627, hp := Block85504.hp1097627, r := 499828, t := 983017, hrt := by decide, hc1 := Block85504.hc11097627, hpExp := Block85504.hpExp1097627, ht := by decide },
  { original := ⟨85533, by norm_num⟩, p := 1097627, hp := Block85504.hp1097627, r := 884438, t := 31795, hrt := by decide, hc1 := Block85504.hc11097627, hpExp := Block85504.hpExp1097627, ht := by decide },
  { original := ⟨85534, by norm_num⟩, p := 1097633, hp := Block85504.hp1097633, r := 797799, t := 741610, hrt := by decide, hc1 := Block85504.hc11097633, hpExp := Block85504.hpExp1097633, ht := by decide },
  { original := ⟨85535, by norm_num⟩, p := 1097669, hp := Block85504.hp1097669, r := 566139, t := 676615, hrt := by decide, hc1 := Block85504.hc11097669, hpExp := Block85504.hpExp1097669, ht := by decide },
  { original := ⟨85536, by norm_num⟩, p := 1097699, hp := Block85504.hp1097699, r := 422352, t := 493277, hrt := by decide, hc1 := Block85504.hc11097699, hpExp := Block85504.hpExp1097699, ht := by decide },
  { original := ⟨85537, by norm_num⟩, p := 1097699, hp := Block85504.hp1097699, r := 606922, t := 157374, hrt := by decide, hc1 := Block85504.hc11097699, hpExp := Block85504.hpExp1097699, ht := by decide },
  { original := ⟨85538, by norm_num⟩, p := 1097699, hp := Block85504.hp1097699, r := 746097, t := 447048, hrt := by decide, hc1 := Block85504.hc11097699, hpExp := Block85504.hpExp1097699, ht := by decide },
  { original := ⟨85539, by norm_num⟩, p := 1097717, hp := Block85504.hp1097717, r := 80937, t := 505775, hrt := by decide, hc1 := Block85504.hc11097717, hpExp := Block85504.hpExp1097717, ht := by decide },
  { original := ⟨85540, by norm_num⟩, p := 1097729, hp := Block85504.hp1097729, r := 264777, t := 670063, hrt := by decide, hc1 := Block85504.hc11097729, hpExp := Block85504.hpExp1097729, ht := by decide },
  { original := ⟨85541, by norm_num⟩, p := 1097729, hp := Block85504.hp1097729, r := 563147, t := 150309, hrt := by decide, hc1 := Block85504.hc11097729, hpExp := Block85504.hpExp1097729, ht := by decide },
  { original := ⟨85542, by norm_num⟩, p := 1097729, hp := Block85504.hp1097729, r := 627233, t := 277357, hrt := by decide, hc1 := Block85504.hc11097729, hpExp := Block85504.hpExp1097729, ht := by decide },
  { original := ⟨85543, by norm_num⟩, p := 1097791, hp := Block85504.hp1097791, r := 39424, t := 10882, hrt := by decide, hc1 := Block85504.hc11097791, hpExp := Block85504.hpExp1097791, ht := by decide },
  { original := ⟨85544, by norm_num⟩, p := 1097849, hp := Block85504.hp1097849, r := 286258, t := 334515, hrt := by decide, hc1 := Block85504.hc11097849, hpExp := Block85504.hpExp1097849, ht := by decide },
  { original := ⟨85545, by norm_num⟩, p := 1097849, hp := Block85504.hp1097849, r := 576248, t := 946244, hrt := by decide, hc1 := Block85504.hc11097849, hpExp := Block85504.hpExp1097849, ht := by decide },
  { original := ⟨85546, by norm_num⟩, p := 1097849, hp := Block85504.hp1097849, r := 832799, t := 914939, hrt := by decide, hc1 := Block85504.hc11097849, hpExp := Block85504.hpExp1097849, ht := by decide },
  { original := ⟨85547, by norm_num⟩, p := 1097851, hp := Block85504.hp1097851, r := 655618, t := 314479, hrt := by decide, hc1 := Block85504.hc11097851, hpExp := Block85504.hpExp1097851, ht := by decide },
  { original := ⟨85548, by norm_num⟩, p := 1097861, hp := Block85504.hp1097861, r := 982962, t := 133925, hrt := by decide, hc1 := Block85504.hc11097861, hpExp := Block85504.hpExp1097861, ht := by decide },
  { original := ⟨85549, by norm_num⟩, p := 1097869, hp := Block85504.hp1097869, r := 984775, t := 308311, hrt := by decide, hc1 := Block85504.hc11097869, hpExp := Block85504.hpExp1097869, ht := by decide },
  { original := ⟨85550, by norm_num⟩, p := 1097879, hp := Block85504.hp1097879, r := 513059, t := 157452, hrt := by decide, hc1 := Block85504.hc11097879, hpExp := Block85504.hpExp1097879, ht := by decide },
  { original := ⟨85551, by norm_num⟩, p := 1097891, hp := Block85504.hp1097891, r := 745339, t := 291182, hrt := by decide, hc1 := Block85504.hc11097891, hpExp := Block85504.hpExp1097891, ht := by decide },
  { original := ⟨85552, by norm_num⟩, p := 1097893, hp := Block85504.hp1097893, r := 637565, t := 269006, hrt := by decide, hc1 := Block85504.hc11097893, hpExp := Block85504.hpExp1097893, ht := by decide },
  { original := ⟨85553, by norm_num⟩, p := 1097897, hp := Block85504.hp1097897, r := 819219, t := 542873, hrt := by decide, hc1 := Block85504.hc11097897, hpExp := Block85504.hpExp1097897, ht := by decide },
  { original := ⟨85554, by norm_num⟩, p := 1097903, hp := Block85504.hp1097903, r := 361194, t := 12758, hrt := by decide, hc1 := Block85504.hc11097903, hpExp := Block85504.hpExp1097903, ht := by decide },
  { original := ⟨85555, by norm_num⟩, p := 1097909, hp := Block85504.hp1097909, r := 48584, t := 736158, hrt := by decide, hc1 := Block85504.hc11097909, hpExp := Block85504.hpExp1097909, ht := by decide },
  { original := ⟨85556, by norm_num⟩, p := 1097933, hp := Block85504.hp1097933, r := 488100, t := 182864, hrt := by decide, hc1 := Block85504.hc11097933, hpExp := Block85504.hpExp1097933, ht := by decide },
  { original := ⟨85557, by norm_num⟩, p := 1097983, hp := Block85504.hp1097983, r := 1047289, t := 442265, hrt := by decide, hc1 := Block85504.hc11097983, hpExp := Block85504.hpExp1097983, ht := by decide },
  { original := ⟨85558, by norm_num⟩, p := 1098017, hp := Block85504.hp1098017, r := 685554, t := 229531, hrt := by decide, hc1 := Block85504.hc11098017, hpExp := Block85504.hpExp1098017, ht := by decide },
  { original := ⟨85559, by norm_num⟩, p := 1098037, hp := Block85504.hp1098037, r := 919449, t := 68492, hrt := by decide, hc1 := Block85504.hc11098037, hpExp := Block85504.hpExp1098037, ht := by decide },
  { original := ⟨85560, by norm_num⟩, p := 1098073, hp := Block85504.hp1098073, r := 147636, t := 394666, hrt := by decide, hc1 := Block85504.hc11098073, hpExp := Block85504.hpExp1098073, ht := by decide },
  { original := ⟨85561, by norm_num⟩, p := 1098101, hp := Block85504.hp1098101, r := 973356, t := 516479, hrt := by decide, hc1 := Block85504.hc11098101, hpExp := Block85504.hpExp1098101, ht := by decide },
  { original := ⟨85562, by norm_num⟩, p := 1098121, hp := Block85504.hp1098121, r := 36505, t := 999535, hrt := by decide, hc1 := Block85504.hc11098121, hpExp := Block85504.hpExp1098121, ht := by decide },
  { original := ⟨85563, by norm_num⟩, p := 1098121, hp := Block85504.hp1098121, r := 601832, t := 413810, hrt := by decide, hc1 := Block85504.hc11098121, hpExp := Block85504.hpExp1098121, ht := by decide },
  { original := ⟨85564, by norm_num⟩, p := 1098121, hp := Block85504.hp1098121, r := 794390, t := 782897, hrt := by decide, hc1 := Block85504.hc11098121, hpExp := Block85504.hpExp1098121, ht := by decide },
  { original := ⟨85565, by norm_num⟩, p := 1098133, hp := Block85504.hp1098133, r := 106584, t := 1009509, hrt := by decide, hc1 := Block85504.hc11098133, hpExp := Block85504.hpExp1098133, ht := by decide },
  { original := ⟨85566, by norm_num⟩, p := 1098151, hp := Block85504.hp1098151, r := 319291, t := 21601, hrt := by decide, hc1 := Block85504.hc11098151, hpExp := Block85504.hpExp1098151, ht := by decide },
  { original := ⟨85567, by norm_num⟩, p := 1098187, hp := Block85504.hp1098187, r := 67377, t := 936426, hrt := by decide, hc1 := Block85504.hc11098187, hpExp := Block85504.hpExp1098187, ht := by decide },
  { original := ⟨85568, by norm_num⟩, p := 1098187, hp := Block85504.hp1098187, r := 974775, t := 45938, hrt := by decide, hc1 := Block85504.hc11098187, hpExp := Block85504.hpExp1098187, ht := by decide },
  { original := ⟨85569, by norm_num⟩, p := 1098187, hp := Block85504.hp1098187, r := 993079, t := 115823, hrt := by decide, hc1 := Block85504.hc11098187, hpExp := Block85504.hpExp1098187, ht := by decide },
  { original := ⟨85570, by norm_num⟩, p := 1098191, hp := Block85504.hp1098191, r := 17261, t := 175381, hrt := by decide, hc1 := Block85504.hc11098191, hpExp := Block85504.hpExp1098191, ht := by decide },
  { original := ⟨85571, by norm_num⟩, p := 1098191, hp := Block85504.hp1098191, r := 60075, t := 9632, hrt := by decide, hc1 := Block85504.hc11098191, hpExp := Block85504.hpExp1098191, ht := by decide },
  { original := ⟨85572, by norm_num⟩, p := 1098191, hp := Block85504.hp1098191, r := 696933, t := 913178, hrt := by decide, hc1 := Block85504.hc11098191, hpExp := Block85504.hpExp1098191, ht := by decide },
  { original := ⟨85573, by norm_num⟩, p := 1098193, hp := Block85504.hp1098193, r := 234454, t := 85296, hrt := by decide, hc1 := Block85504.hc11098193, hpExp := Block85504.hpExp1098193, ht := by decide },
  { original := ⟨85574, by norm_num⟩, p := 1098211, hp := Block85504.hp1098211, r := 913198, t := 25557, hrt := by decide, hc1 := Block85504.hc11098211, hpExp := Block85504.hpExp1098211, ht := by decide },
  { original := ⟨85575, by norm_num⟩, p := 1098221, hp := Block85504.hp1098221, r := 1003915, t := 975164, hrt := by decide, hc1 := Block85504.hc11098221, hpExp := Block85504.hpExp1098221, ht := by decide },
  { original := ⟨85576, by norm_num⟩, p := 1098233, hp := Block85504.hp1098233, r := 720170, t := 250265, hrt := by decide, hc1 := Block85504.hc11098233, hpExp := Block85504.hpExp1098233, ht := by decide },
  { original := ⟨85577, by norm_num⟩, p := 1098269, hp := Block85504.hp1098269, r := 72114, t := 150296, hrt := by decide, hc1 := Block85504.hc11098269, hpExp := Block85504.hpExp1098269, ht := by decide },
  { original := ⟨85578, by norm_num⟩, p := 1098269, hp := Block85504.hp1098269, r := 175121, t := 2853, hrt := by decide, hc1 := Block85504.hc11098269, hpExp := Block85504.hpExp1098269, ht := by decide },
  { original := ⟨85579, by norm_num⟩, p := 1098269, hp := Block85504.hp1098269, r := 981223, t := 945120, hrt := by decide, hc1 := Block85504.hc11098269, hpExp := Block85504.hpExp1098269, ht := by decide },
  { original := ⟨85580, by norm_num⟩, p := 1098287, hp := Block85504.hp1098287, r := 364209, t := 993178, hrt := by decide, hc1 := Block85504.hc11098287, hpExp := Block85504.hpExp1098287, ht := by decide },
  { original := ⟨85581, by norm_num⟩, p := 1098287, hp := Block85504.hp1098287, r := 383173, t := 1089683, hrt := by decide, hc1 := Block85504.hc11098287, hpExp := Block85504.hpExp1098287, ht := by decide },
  { original := ⟨85582, by norm_num⟩, p := 1098287, hp := Block85504.hp1098287, r := 455759, t := 113713, hrt := by decide, hc1 := Block85504.hc11098287, hpExp := Block85504.hpExp1098287, ht := by decide },
  { original := ⟨85583, by norm_num⟩, p := 1098311, hp := Block85504.hp1098311, r := 21327, t := 929081, hrt := by decide, hc1 := Block85504.hc11098311, hpExp := Block85504.hpExp1098311, ht := by decide },
  { original := ⟨85584, by norm_num⟩, p := 1098311, hp := Block85504.hp1098311, r := 90983, t := 746347, hrt := by decide, hc1 := Block85504.hc11098311, hpExp := Block85504.hpExp1098311, ht := by decide },
  { original := ⟨85585, by norm_num⟩, p := 1098311, hp := Block85504.hp1098311, r := 668306, t := 521194, hrt := by decide, hc1 := Block85504.hc11098311, hpExp := Block85504.hpExp1098311, ht := by decide },
  { original := ⟨85586, by norm_num⟩, p := 1098313, hp := Block85504.hp1098313, r := 265544, t := 5398, hrt := by decide, hc1 := Block85504.hc11098313, hpExp := Block85504.hpExp1098313, ht := by decide },
  { original := ⟨85587, by norm_num⟩, p := 1098313, hp := Block85504.hp1098313, r := 360762, t := 966483, hrt := by decide, hc1 := Block85504.hc11098313, hpExp := Block85504.hpExp1098313, ht := by decide },
  { original := ⟨85588, by norm_num⟩, p := 1098313, hp := Block85504.hp1098313, r := 508396, t := 126432, hrt := by decide, hc1 := Block85504.hc11098313, hpExp := Block85504.hpExp1098313, ht := by decide },
  { original := ⟨85589, by norm_num⟩, p := 1098373, hp := Block85504.hp1098373, r := 1077983, t := 602554, hrt := by decide, hc1 := Block85504.hc11098373, hpExp := Block85504.hpExp1098373, ht := by decide },
  { original := ⟨85590, by norm_num⟩, p := 1098379, hp := Block85504.hp1098379, r := 16109, t := 603254, hrt := by decide, hc1 := Block85504.hc11098379, hpExp := Block85504.hpExp1098379, ht := by decide },
  { original := ⟨85591, by norm_num⟩, p := 1098379, hp := Block85504.hp1098379, r := 193580, t := 1064043, hrt := by decide, hc1 := Block85504.hc11098379, hpExp := Block85504.hpExp1098379, ht := by decide },
  { original := ⟨85592, by norm_num⟩, p := 1098379, hp := Block85504.hp1098379, r := 799571, t := 529461, hrt := by decide, hc1 := Block85504.hc11098379, hpExp := Block85504.hpExp1098379, ht := by decide },
  { original := ⟨85593, by norm_num⟩, p := 1098397, hp := Block85504.hp1098397, r := 399757, t := 1061518, hrt := by decide, hc1 := Block85504.hc11098397, hpExp := Block85504.hpExp1098397, ht := by decide },
  { original := ⟨85594, by norm_num⟩, p := 1098401, hp := Block85504.hp1098401, r := 604543, t := 9673, hrt := by decide, hc1 := Block85504.hc11098401, hpExp := Block85504.hpExp1098401, ht := by decide },
  { original := ⟨85595, by norm_num⟩, p := 1098439, hp := Block85504.hp1098439, r := 573932, t := 861432, hrt := by decide, hc1 := Block85504.hc11098439, hpExp := Block85504.hpExp1098439, ht := by decide },
  { original := ⟨85596, by norm_num⟩, p := 1098451, hp := Block85504.hp1098451, r := 941711, t := 74162, hrt := by decide, hc1 := Block85504.hc11098451, hpExp := Block85504.hpExp1098451, ht := by decide },
  { original := ⟨85597, by norm_num⟩, p := 1098469, hp := Block85504.hp1098469, r := 68370, t := 468074, hrt := by decide, hc1 := Block85504.hc11098469, hpExp := Block85504.hpExp1098469, ht := by decide },
  { original := ⟨85598, by norm_num⟩, p := 1098479, hp := Block85504.hp1098479, r := 243746, t := 155463, hrt := by decide, hc1 := Block85504.hc11098479, hpExp := Block85504.hpExp1098479, ht := by decide },
  { original := ⟨85599, by norm_num⟩, p := 1098479, hp := Block85504.hp1098479, r := 923160, t := 2408, hrt := by decide, hc1 := Block85504.hc11098479, hpExp := Block85504.hpExp1098479, ht := by decide },
  { original := ⟨85600, by norm_num⟩, p := 1098479, hp := Block85504.hp1098479, r := 960834, t := 940608, hrt := by decide, hc1 := Block85504.hc11098479, hpExp := Block85504.hpExp1098479, ht := by decide },
  { original := ⟨85601, by norm_num⟩, p := 1098481, hp := Block85504.hp1098481, r := 450002, t := 134255, hrt := by decide, hc1 := Block85504.hc11098481, hpExp := Block85504.hpExp1098481, ht := by decide },
  { original := ⟨85602, by norm_num⟩, p := 1098509, hp := Block85504.hp1098509, r := 1094442, t := 171432, hrt := by decide, hc1 := Block85504.hc11098509, hpExp := Block85504.hpExp1098509, ht := by decide },
  { original := ⟨85603, by norm_num⟩, p := 1098511, hp := Block85504.hp1098511, r := 296509, t := 237599, hrt := by decide, hc1 := Block85504.hc11098511, hpExp := Block85504.hpExp1098511, ht := by decide },
  { original := ⟨85604, by norm_num⟩, p := 1098533, hp := Block85504.hp1098533, r := 192984, t := 163797, hrt := by decide, hc1 := Block85504.hc11098533, hpExp := Block85504.hpExp1098533, ht := by decide },
  { original := ⟨85605, by norm_num⟩, p := 1098533, hp := Block85504.hp1098533, r := 221650, t := 182438, hrt := by decide, hc1 := Block85504.hc11098533, hpExp := Block85504.hpExp1098533, ht := by decide },
  { original := ⟨85606, by norm_num⟩, p := 1098533, hp := Block85504.hp1098533, r := 316139, t := 752298, hrt := by decide, hc1 := Block85504.hc11098533, hpExp := Block85504.hpExp1098533, ht := by decide },
  { original := ⟨85607, by norm_num⟩, p := 1098541, hp := Block85504.hp1098541, r := 19972, t := 717963, hrt := by decide, hc1 := Block85504.hc11098541, hpExp := Block85504.hpExp1098541, ht := by decide },
  { original := ⟨85608, by norm_num⟩, p := 1098593, hp := Block85504.hp1098593, r := 403583, t := 58531, hrt := by decide, hc1 := Block85504.hc11098593, hpExp := Block85504.hpExp1098593, ht := by decide },
  { original := ⟨85609, by norm_num⟩, p := 1098631, hp := Block85504.hp1098631, r := 536078, t := 745120, hrt := by decide, hc1 := Block85504.hc11098631, hpExp := Block85504.hpExp1098631, ht := by decide },
  { original := ⟨85610, by norm_num⟩, p := 1098649, hp := Block85504.hp1098649, r := 174645, t := 1020876, hrt := by decide, hc1 := Block85504.hc11098649, hpExp := Block85504.hpExp1098649, ht := by decide },
  { original := ⟨85611, by norm_num⟩, p := 1098673, hp := Block85504.hp1098673, r := 544037, t := 719078, hrt := by decide, hc1 := Block85504.hc11098673, hpExp := Block85504.hpExp1098673, ht := by decide },
  { original := ⟨85612, by norm_num⟩, p := 1098673, hp := Block85504.hp1098673, r := 561516, t := 787835, hrt := by decide, hc1 := Block85504.hc11098673, hpExp := Block85504.hpExp1098673, ht := by decide },
  { original := ⟨85613, by norm_num⟩, p := 1098673, hp := Block85504.hp1098673, r := 696354, t := 690433, hrt := by decide, hc1 := Block85504.hc11098673, hpExp := Block85504.hpExp1098673, ht := by decide },
  { original := ⟨85614, by norm_num⟩, p := 1098689, hp := Block85504.hp1098689, r := 710388, t := 498768, hrt := by decide, hc1 := Block85504.hc11098689, hpExp := Block85504.hpExp1098689, ht := by decide },
  { original := ⟨85615, by norm_num⟩, p := 1098709, hp := Block85504.hp1098709, r := 359703, t := 982232, hrt := by decide, hc1 := Block85504.hc11098709, hpExp := Block85504.hpExp1098709, ht := by decide },
  { original := ⟨85616, by norm_num⟩, p := 1098731, hp := Block85504.hp1098731, r := 9424, t := 1037495, hrt := by decide, hc1 := Block85504.hc11098731, hpExp := Block85504.hpExp1098731, ht := by decide },
  { original := ⟨85617, by norm_num⟩, p := 1098737, hp := Block85504.hp1098737, r := 252513, t := 582780, hrt := by decide, hc1 := Block85504.hc11098737, hpExp := Block85504.hpExp1098737, ht := by decide },
  { original := ⟨85618, by norm_num⟩, p := 1098787, hp := Block85504.hp1098787, r := 832656, t := 899753, hrt := by decide, hc1 := Block85504.hc11098787, hpExp := Block85504.hpExp1098787, ht := by decide },
  { original := ⟨85619, by norm_num⟩, p := 1098791, hp := Block85504.hp1098791, r := 583822, t := 809755, hrt := by decide, hc1 := Block85504.hc11098791, hpExp := Block85504.hpExp1098791, ht := by decide },
  { original := ⟨85620, by norm_num⟩, p := 1098803, hp := Block85504.hp1098803, r := 732039, t := 529367, hrt := by decide, hc1 := Block85504.hc11098803, hpExp := Block85504.hpExp1098803, ht := by decide },
  { original := ⟨85621, by norm_num⟩, p := 1098833, hp := Block85504.hp1098833, r := 606813, t := 270612, hrt := by decide, hc1 := Block85504.hc11098833, hpExp := Block85504.hpExp1098833, ht := by decide },
  { original := ⟨85622, by norm_num⟩, p := 1098847, hp := Block85504.hp1098847, r := 493088, t := 430843, hrt := by decide, hc1 := Block85504.hc11098847, hpExp := Block85504.hpExp1098847, ht := by decide },
  { original := ⟨85623, by norm_num⟩, p := 1098953, hp := Block85504.hp1098953, r := 456195, t := 751316, hrt := by decide, hc1 := Block85504.hc11098953, hpExp := Block85504.hpExp1098953, ht := by decide },
  { original := ⟨85624, by norm_num⟩, p := 1098967, hp := Block85504.hp1098967, r := 342889, t := 948181, hrt := by decide, hc1 := Block85504.hc11098967, hpExp := Block85504.hpExp1098967, ht := by decide },
  { original := ⟨85625, by norm_num⟩, p := 1098989, hp := Block85504.hp1098989, r := 528898, t := 469456, hrt := by decide, hc1 := Block85504.hc11098989, hpExp := Block85504.hpExp1098989, ht := by decide },
  { original := ⟨85626, by norm_num⟩, p := 1099057, hp := Block85504.hp1099057, r := 737631, t := 541841, hrt := by decide, hc1 := Block85504.hc11099057, hpExp := Block85504.hpExp1099057, ht := by decide },
  { original := ⟨85627, by norm_num⟩, p := 1099079, hp := Block85504.hp1099079, r := 57187, t := 135257, hrt := by decide, hc1 := Block85504.hc11099079, hpExp := Block85504.hpExp1099079, ht := by decide },
  { original := ⟨85628, by norm_num⟩, p := 1099103, hp := Block85504.hp1099103, r := 383687, t := 418991, hrt := by decide, hc1 := Block85504.hc11099103, hpExp := Block85504.hpExp1099103, ht := by decide },
  { original := ⟨85629, by norm_num⟩, p := 1099117, hp := Block85504.hp1099117, r := 684049, t := 933292, hrt := by decide, hc1 := Block85504.hc11099117, hpExp := Block85504.hpExp1099117, ht := by decide },
  { original := ⟨85630, by norm_num⟩, p := 1099121, hp := Block85504.hp1099121, r := 283819, t := 82811, hrt := by decide, hc1 := Block85504.hc11099121, hpExp := Block85504.hpExp1099121, ht := by decide },
  { original := ⟨85631, by norm_num⟩, p := 1099139, hp := Block85504.hp1099139, r := 263708, t := 830087, hrt := by decide, hc1 := Block85504.hc11099139, hpExp := Block85504.hpExp1099139, ht := by decide },
  { original := ⟨85632, by norm_num⟩, p := 1099171, hp := Block85504.hp1099171, r := 843390, t := 443476, hrt := by decide, hc1 := Block85504.hc11099171, hpExp := Block85504.hpExp1099171, ht := by decide },
  { original := ⟨85633, by norm_num⟩, p := 1099177, hp := Block85504.hp1099177, r := 106505, t := 759406, hrt := by decide, hc1 := Block85504.hc11099177, hpExp := Block85504.hpExp1099177, ht := by decide },
  { original := ⟨85634, by norm_num⟩, p := 1099199, hp := Block85504.hp1099199, r := 226484, t := 268432, hrt := by decide, hc1 := Block85504.hc11099199, hpExp := Block85504.hpExp1099199, ht := by decide },
  { original := ⟨85635, by norm_num⟩, p := 1099223, hp := Block85504.hp1099223, r := 262150, t := 819804, hrt := by decide, hc1 := Block85504.hc11099223, hpExp := Block85504.hpExp1099223, ht := by decide },
  { original := ⟨85636, by norm_num⟩, p := 1099223, hp := Block85504.hp1099223, r := 751704, t := 40808, hrt := by decide, hc1 := Block85504.hc11099223, hpExp := Block85504.hpExp1099223, ht := by decide },
  { original := ⟨85637, by norm_num⟩, p := 1099223, hp := Block85504.hp1099223, r := 786862, t := 238611, hrt := by decide, hc1 := Block85504.hc11099223, hpExp := Block85504.hpExp1099223, ht := by decide },
  { original := ⟨85638, by norm_num⟩, p := 1099247, hp := Block85504.hp1099247, r := 111349, t := 867135, hrt := by decide, hc1 := Block85504.hc11099247, hpExp := Block85504.hpExp1099247, ht := by decide },
  { original := ⟨85639, by norm_num⟩, p := 1099249, hp := Block85504.hp1099249, r := 82307, t := 216841, hrt := by decide, hc1 := Block85504.hc11099249, hpExp := Block85504.hpExp1099249, ht := by decide },
  { original := ⟨85640, by norm_num⟩, p := 1099261, hp := Block85504.hp1099261, r := 283857, t := 869556, hrt := by decide, hc1 := Block85504.hc11099261, hpExp := Block85504.hpExp1099261, ht := by decide },
  { original := ⟨85641, by norm_num⟩, p := 1099261, hp := Block85504.hp1099261, r := 316936, t := 378891, hrt := by decide, hc1 := Block85504.hc11099261, hpExp := Block85504.hpExp1099261, ht := by decide },
  { original := ⟨85642, by norm_num⟩, p := 1099261, hp := Block85504.hp1099261, r := 1006242, t := 950075, hrt := by decide, hc1 := Block85504.hc11099261, hpExp := Block85504.hpExp1099261, ht := by decide },
  { original := ⟨85643, by norm_num⟩, p := 1099279, hp := Block85504.hp1099279, r := 392201, t := 981818, hrt := by decide, hc1 := Block85504.hc11099279, hpExp := Block85504.hpExp1099279, ht := by decide },
  { original := ⟨85644, by norm_num⟩, p := 1099279, hp := Block85504.hp1099279, r := 572882, t := 135988, hrt := by decide, hc1 := Block85504.hc11099279, hpExp := Block85504.hpExp1099279, ht := by decide },
  { original := ⟨85645, by norm_num⟩, p := 1099279, hp := Block85504.hp1099279, r := 591391, t := 1080752, hrt := by decide, hc1 := Block85504.hc11099279, hpExp := Block85504.hpExp1099279, ht := by decide },
  { original := ⟨85646, by norm_num⟩, p := 1099289, hp := Block85504.hp1099289, r := 559869, t := 758540, hrt := by decide, hc1 := Block85504.hc11099289, hpExp := Block85504.hpExp1099289, ht := by decide },
  { original := ⟨85647, by norm_num⟩, p := 1099309, hp := Block85504.hp1099309, r := 526149, t := 420740, hrt := by decide, hc1 := Block85504.hc11099309, hpExp := Block85504.hpExp1099309, ht := by decide },
  { original := ⟨85648, by norm_num⟩, p := 1099313, hp := Block85504.hp1099313, r := 622132, t := 342346, hrt := by decide, hc1 := Block85504.hc11099313, hpExp := Block85504.hpExp1099313, ht := by decide },
  { original := ⟨85649, by norm_num⟩, p := 1099313, hp := Block85504.hp1099313, r := 716994, t := 70095, hrt := by decide, hc1 := Block85504.hc11099313, hpExp := Block85504.hpExp1099313, ht := by decide },
  { original := ⟨85650, by norm_num⟩, p := 1099313, hp := Block85504.hp1099313, r := 1050005, t := 686872, hrt := by decide, hc1 := Block85504.hc11099313, hpExp := Block85504.hpExp1099313, ht := by decide },
  { original := ⟨85651, by norm_num⟩, p := 1099327, hp := Block85504.hp1099327, r := 440996, t := 113596, hrt := by decide, hc1 := Block85504.hc11099327, hpExp := Block85504.hpExp1099327, ht := by decide },
  { original := ⟨85652, by norm_num⟩, p := 1099337, hp := Block85504.hp1099337, r := 241995, t := 23391, hrt := by decide, hc1 := Block85504.hc11099337, hpExp := Block85504.hpExp1099337, ht := by decide },
  { original := ⟨85653, by norm_num⟩, p := 1099363, hp := Block85504.hp1099363, r := 804109, t := 217180, hrt := by decide, hc1 := Block85504.hc11099363, hpExp := Block85504.hpExp1099363, ht := by decide },
  { original := ⟨85654, by norm_num⟩, p := 1099369, hp := Block85504.hp1099369, r := 395641, t := 668675, hrt := by decide, hc1 := Block85504.hc11099369, hpExp := Block85504.hpExp1099369, ht := by decide },
  { original := ⟨85655, by norm_num⟩, p := 1099369, hp := Block85504.hp1099369, r := 569818, t := 982217, hrt := by decide, hc1 := Block85504.hc11099369, hpExp := Block85504.hpExp1099369, ht := by decide },
  { original := ⟨85656, by norm_num⟩, p := 1099369, hp := Block85504.hp1099369, r := 745918, t := 547846, hrt := by decide, hc1 := Block85504.hc11099369, hpExp := Block85504.hpExp1099369, ht := by decide },
  { original := ⟨85657, by norm_num⟩, p := 1099391, hp := Block85504.hp1099391, r := 72647, t := 290878, hrt := by decide, hc1 := Block85504.hc11099391, hpExp := Block85504.hpExp1099391, ht := by decide },
  { original := ⟨85658, by norm_num⟩, p := 1099391, hp := Block85504.hp1099391, r := 221303, t := 518469, hrt := by decide, hc1 := Block85504.hc11099391, hpExp := Block85504.hpExp1099391, ht := by decide },
  { original := ⟨85659, by norm_num⟩, p := 1099391, hp := Block85504.hp1099391, r := 1098605, t := 290044, hrt := by decide, hc1 := Block85504.hc11099391, hpExp := Block85504.hpExp1099391, ht := by decide },
  { original := ⟨85660, by norm_num⟩, p := 1099421, hp := Block85504.hp1099421, r := 586713, t := 294043, hrt := by decide, hc1 := Block85504.hc11099421, hpExp := Block85504.hpExp1099421, ht := by decide },
  { original := ⟨85661, by norm_num⟩, p := 1099487, hp := Block85504.hp1099487, r := 25844, t := 1053520, hrt := by decide, hc1 := Block85504.hc11099487, hpExp := Block85504.hpExp1099487, ht := by decide },
  { original := ⟨85662, by norm_num⟩, p := 1099499, hp := Block85504.hp1099499, r := 690621, t := 904085, hrt := by decide, hc1 := Block85504.hc11099499, hpExp := Block85504.hpExp1099499, ht := by decide },
  { original := ⟨85663, by norm_num⟩, p := 1099513, hp := Block85504.hp1099513, r := 171062, t := 1084647, hrt := by decide, hc1 := Block85504.hc11099513, hpExp := Block85504.hpExp1099513, ht := by decide },
  { original := ⟨85664, by norm_num⟩, p := 1099519, hp := Block85504.hp1099519, r := 11471, t := 732215, hrt := by decide, hc1 := Block85504.hc11099519, hpExp := Block85504.hpExp1099519, ht := by decide },
  { original := ⟨85665, by norm_num⟩, p := 1099541, hp := Block85504.hp1099541, r := 49945, t := 483690, hrt := by decide, hc1 := Block85504.hc11099541, hpExp := Block85504.hpExp1099541, ht := by decide },
  { original := ⟨85666, by norm_num⟩, p := 1099541, hp := Block85504.hp1099541, r := 178709, t := 598504, hrt := by decide, hc1 := Block85504.hc11099541, hpExp := Block85504.hpExp1099541, ht := by decide },
  { original := ⟨85667, by norm_num⟩, p := 1099541, hp := Block85504.hp1099541, r := 1055672, t := 17347, hrt := by decide, hc1 := Block85504.hc11099541, hpExp := Block85504.hpExp1099541, ht := by decide },
  { original := ⟨85668, by norm_num⟩, p := 1099547, hp := Block85504.hp1099547, r := 755930, t := 799324, hrt := by decide, hc1 := Block85504.hc11099547, hpExp := Block85504.hpExp1099547, ht := by decide },
  { original := ⟨85669, by norm_num⟩, p := 1099559, hp := Block85504.hp1099559, r := 22804, t := 964513, hrt := by decide, hc1 := Block85504.hc11099559, hpExp := Block85504.hpExp1099559, ht := by decide },
  { original := ⟨85670, by norm_num⟩, p := 1099573, hp := Block85504.hp1099573, r := 447739, t := 57782, hrt := by decide, hc1 := Block85504.hc11099573, hpExp := Block85504.hpExp1099573, ht := by decide },
  { original := ⟨85671, by norm_num⟩, p := 1099589, hp := Block85504.hp1099589, r := 14148, t := 497496, hrt := by decide, hc1 := Block85504.hc11099589, hpExp := Block85504.hpExp1099589, ht := by decide },
  { original := ⟨85672, by norm_num⟩, p := 1099589, hp := Block85504.hp1099589, r := 30748, t := 981800, hrt := by decide, hc1 := Block85504.hc11099589, hpExp := Block85504.hpExp1099589, ht := by decide },
  { original := ⟨85673, by norm_num⟩, p := 1099589, hp := Block85504.hp1099589, r := 276824, t := 719882, hrt := by decide, hc1 := Block85504.hc11099589, hpExp := Block85504.hpExp1099589, ht := by decide },
  { original := ⟨85674, by norm_num⟩, p := 1099621, hp := Block85504.hp1099621, r := 19496, t := 838750, hrt := by decide, hc1 := Block85504.hc11099621, hpExp := Block85504.hpExp1099621, ht := by decide },
  { original := ⟨85675, by norm_num⟩, p := 1099621, hp := Block85504.hp1099621, r := 460076, t := 300936, hrt := by decide, hc1 := Block85504.hc11099621, hpExp := Block85504.hpExp1099621, ht := by decide },
  { original := ⟨85676, by norm_num⟩, p := 1099621, hp := Block85504.hp1099621, r := 1042470, t := 1059556, hrt := by decide, hc1 := Block85504.hc11099621, hpExp := Block85504.hpExp1099621, ht := by decide },
  { original := ⟨85677, by norm_num⟩, p := 1099627, hp := Block85504.hp1099627, r := 130514, t := 351805, hrt := by decide, hc1 := Block85504.hc11099627, hpExp := Block85504.hpExp1099627, ht := by decide },
  { original := ⟨85678, by norm_num⟩, p := 1099649, hp := Block85504.hp1099649, r := 378342, t := 224423, hrt := by decide, hc1 := Block85504.hc11099649, hpExp := Block85504.hpExp1099649, ht := by decide },
  { original := ⟨85679, by norm_num⟩, p := 1099669, hp := Block85504.hp1099669, r := 898158, t := 91648, hrt := by decide, hc1 := Block85504.hc11099669, hpExp := Block85504.hpExp1099669, ht := by decide },
  { original := ⟨85680, by norm_num⟩, p := 1099687, hp := Block85504.hp1099687, r := 450242, t := 666669, hrt := by decide, hc1 := Block85504.hc11099687, hpExp := Block85504.hpExp1099687, ht := by decide },
  { original := ⟨85681, by norm_num⟩, p := 1099687, hp := Block85504.hp1099687, r := 873094, t := 800328, hrt := by decide, hc1 := Block85504.hc11099687, hpExp := Block85504.hpExp1099687, ht := by decide },
  { original := ⟨85682, by norm_num⟩, p := 1099687, hp := Block85504.hp1099687, r := 971631, t := 732377, hrt := by decide, hc1 := Block85504.hc11099687, hpExp := Block85504.hpExp1099687, ht := by decide },
  { original := ⟨85683, by norm_num⟩, p := 1099711, hp := Block85504.hp1099711, r := 617673, t := 932676, hrt := by decide, hc1 := Block85504.hc11099711, hpExp := Block85504.hpExp1099711, ht := by decide },
  { original := ⟨85684, by norm_num⟩, p := 1099717, hp := Block85504.hp1099717, r := 283046, t := 293665, hrt := by decide, hc1 := Block85504.hc11099717, hpExp := Block85504.hpExp1099717, ht := by decide },
  { original := ⟨85685, by norm_num⟩, p := 1099723, hp := Block85504.hp1099723, r := 394525, t := 290978, hrt := by decide, hc1 := Block85504.hc11099723, hpExp := Block85504.hpExp1099723, ht := by decide },
  { original := ⟨85686, by norm_num⟩, p := 1099729, hp := Block85504.hp1099729, r := 67823, t := 408913, hrt := by decide, hc1 := Block85504.hc11099729, hpExp := Block85504.hpExp1099729, ht := by decide },
  { original := ⟨85687, by norm_num⟩, p := 1099757, hp := Block85504.hp1099757, r := 722650, t := 595302, hrt := by decide, hc1 := Block85504.hc11099757, hpExp := Block85504.hpExp1099757, ht := by decide },
  { original := ⟨85688, by norm_num⟩, p := 1099757, hp := Block85504.hp1099757, r := 763440, t := 352331, hrt := by decide, hc1 := Block85504.hc11099757, hpExp := Block85504.hpExp1099757, ht := by decide },
  { original := ⟨85689, by norm_num⟩, p := 1099757, hp := Block85504.hp1099757, r := 1009121, t := 152124, hrt := by decide, hc1 := Block85504.hc11099757, hpExp := Block85504.hpExp1099757, ht := by decide },
  { original := ⟨85690, by norm_num⟩, p := 1099771, hp := Block85504.hp1099771, r := 926019, t := 910899, hrt := by decide, hc1 := Block85504.hc11099771, hpExp := Block85504.hpExp1099771, ht := by decide },
  { original := ⟨85691, by norm_num⟩, p := 1099783, hp := Block85504.hp1099783, r := 165276, t := 780003, hrt := by decide, hc1 := Block85504.hc11099783, hpExp := Block85504.hpExp1099783, ht := by decide },
  { original := ⟨85692, by norm_num⟩, p := 1099783, hp := Block85504.hp1099783, r := 440665, t := 270042, hrt := by decide, hc1 := Block85504.hc11099783, hpExp := Block85504.hpExp1099783, ht := by decide },
  { original := ⟨85693, by norm_num⟩, p := 1099783, hp := Block85504.hp1099783, r := 1080688, t := 49738, hrt := by decide, hc1 := Block85504.hc11099783, hpExp := Block85504.hpExp1099783, ht := by decide },
  { original := ⟨85694, by norm_num⟩, p := 1099793, hp := Block85504.hp1099793, r := 102235, t := 887442, hrt := by decide, hc1 := Block85504.hc11099793, hpExp := Block85504.hpExp1099793, ht := by decide },
  { original := ⟨85695, by norm_num⟩, p := 1099793, hp := Block85504.hp1099793, r := 847031, t := 634335, hrt := by decide, hc1 := Block85504.hc11099793, hpExp := Block85504.hpExp1099793, ht := by decide },
  { original := ⟨85696, by norm_num⟩, p := 1099793, hp := Block85504.hp1099793, r := 983590, t := 677809, hrt := by decide, hc1 := Block85504.hc11099793, hpExp := Block85504.hpExp1099793, ht := by decide },
  { original := ⟨85697, by norm_num⟩, p := 1099799, hp := Block85504.hp1099799, r := 900131, t := 490940, hrt := by decide, hc1 := Block85504.hc11099799, hpExp := Block85504.hpExp1099799, ht := by decide },
  { original := ⟨85698, by norm_num⟩, p := 1099807, hp := Block85504.hp1099807, r := 217159, t := 949689, hrt := by decide, hc1 := Block85504.hc11099807, hpExp := Block85504.hpExp1099807, ht := by decide },
  { original := ⟨85699, by norm_num⟩, p := 1099823, hp := Block85504.hp1099823, r := 802305, t := 135935, hrt := by decide, hc1 := Block85504.hc11099823, hpExp := Block85504.hpExp1099823, ht := by decide },
  { original := ⟨85700, by norm_num⟩, p := 1099841, hp := Block85504.hp1099841, r := 1840, t := 518229, hrt := by decide, hc1 := Block85504.hc11099841, hpExp := Block85504.hpExp1099841, ht := by decide },
  { original := ⟨85701, by norm_num⟩, p := 1099843, hp := Block85504.hp1099843, r := 453773, t := 113676, hrt := by decide, hc1 := Block85504.hc11099843, hpExp := Block85504.hpExp1099843, ht := by decide },
  { original := ⟨85702, by norm_num⟩, p := 1099867, hp := Block85504.hp1099867, r := 837449, t := 816500, hrt := by decide, hc1 := Block85504.hc11099867, hpExp := Block85504.hpExp1099867, ht := by decide },
  { original := ⟨85703, by norm_num⟩, p := 1099933, hp := Block85504.hp1099933, r := 161971, t := 215345, hrt := by decide, hc1 := Block85504.hc11099933, hpExp := Block85504.hpExp1099933, ht := by decide },
  { original := ⟨85704, by norm_num⟩, p := 1099961, hp := Block85504.hp1099961, r := 112246, t := 328332, hrt := by decide, hc1 := Block85504.hc11099961, hpExp := Block85504.hpExp1099961, ht := by decide },
  { original := ⟨85705, by norm_num⟩, p := 1099961, hp := Block85504.hp1099961, r := 153731, t := 34637, hrt := by decide, hc1 := Block85504.hc11099961, hpExp := Block85504.hpExp1099961, ht := by decide },
  { original := ⟨85706, by norm_num⟩, p := 1099961, hp := Block85504.hp1099961, r := 165063, t := 736992, hrt := by decide, hc1 := Block85504.hc11099961, hpExp := Block85504.hpExp1099961, ht := by decide },
  { original := ⟨85707, by norm_num⟩, p := 1099997, hp := Block85504.hp1099997, r := 730914, t := 772121, hrt := by decide, hc1 := Block85504.hc11099997, hpExp := Block85504.hpExp1099997, ht := by decide },
  { original := ⟨85708, by norm_num⟩, p := 1100009, hp := Block85504.hp1100009, r := 526734, t := 605027, hrt := by decide, hc1 := Block85504.hc11100009, hpExp := Block85504.hpExp1100009, ht := by decide },
  { original := ⟨85709, by norm_num⟩, p := 1100027, hp := Block85504.hp1100027, r := 14943, t := 568273, hrt := by decide, hc1 := Block85504.hc11100027, hpExp := Block85504.hpExp1100027, ht := by decide },
  { original := ⟨85710, by norm_num⟩, p := 1100041, hp := Block85504.hp1100041, r := 186755, t := 14937, hrt := by decide, hc1 := Block85504.hc11100041, hpExp := Block85504.hpExp1100041, ht := by decide },
  { original := ⟨85711, by norm_num⟩, p := 1100089, hp := Block85504.hp1100089, r := 970195, t := 817116, hrt := by decide, hc1 := Block85504.hc11100089, hpExp := Block85504.hpExp1100089, ht := by decide },
  { original := ⟨85712, by norm_num⟩, p := 1100093, hp := Block85504.hp1100093, r := 808437, t := 149160, hrt := by decide, hc1 := Block85504.hc11100093, hpExp := Block85504.hpExp1100093, ht := by decide },
  { original := ⟨85713, by norm_num⟩, p := 1100123, hp := Block85504.hp1100123, r := 878016, t := 139511, hrt := by decide, hc1 := Block85504.hc11100123, hpExp := Block85504.hpExp1100123, ht := by decide },
  { original := ⟨85714, by norm_num⟩, p := 1100161, hp := Block85504.hp1100161, r := 177229, t := 936764, hrt := by decide, hc1 := Block85504.hc11100161, hpExp := Block85504.hpExp1100161, ht := by decide },
  { original := ⟨85715, by norm_num⟩, p := 1100179, hp := Block85504.hp1100179, r := 663409, t := 474687, hrt := by decide, hc1 := Block85504.hc11100179, hpExp := Block85504.hpExp1100179, ht := by decide },
  { original := ⟨85716, by norm_num⟩, p := 1100219, hp := Block85504.hp1100219, r := 1077959, t := 38099, hrt := by decide, hc1 := Block85504.hc11100219, hpExp := Block85504.hpExp1100219, ht := by decide },
  { original := ⟨85717, by norm_num⟩, p := 1100243, hp := Block85504.hp1100243, r := 870882, t := 656124, hrt := by decide, hc1 := Block85504.hc11100243, hpExp := Block85504.hpExp1100243, ht := by decide },
  { original := ⟨85718, by norm_num⟩, p := 1100249, hp := Block85504.hp1100249, r := 296627, t := 774821, hrt := by decide, hc1 := Block85504.hc11100249, hpExp := Block85504.hpExp1100249, ht := by decide },
  { original := ⟨85719, by norm_num⟩, p := 1100273, hp := Block85504.hp1100273, r := 308308, t := 605224, hrt := by decide, hc1 := Block85504.hc11100273, hpExp := Block85504.hpExp1100273, ht := by decide },
  { original := ⟨85720, by norm_num⟩, p := 1100311, hp := Block85504.hp1100311, r := 539863, t := 31351, hrt := by decide, hc1 := Block85504.hc11100311, hpExp := Block85504.hpExp1100311, ht := by decide },
  { original := ⟨85721, by norm_num⟩, p := 1100353, hp := Block85504.hp1100353, r := 900899, t := 706125, hrt := by decide, hc1 := Block85504.hc11100353, hpExp := Block85504.hpExp1100353, ht := by decide },
  { original := ⟨85722, by norm_num⟩, p := 1100357, hp := Block85504.hp1100357, r := 299778, t := 496416, hrt := by decide, hc1 := Block85504.hc11100357, hpExp := Block85504.hpExp1100357, ht := by decide },
  { original := ⟨85723, by norm_num⟩, p := 1100381, hp := Block85504.hp1100381, r := 575594, t := 1086029, hrt := by decide, hc1 := Block85504.hc11100381, hpExp := Block85504.hpExp1100381, ht := by decide },
  { original := ⟨85724, by norm_num⟩, p := 1100387, hp := Block85504.hp1100387, r := 696984, t := 176512, hrt := by decide, hc1 := Block85504.hc11100387, hpExp := Block85504.hpExp1100387, ht := by decide },
  { original := ⟨85725, by norm_num⟩, p := 1100387, hp := Block85504.hp1100387, r := 850421, t := 833442, hrt := by decide, hc1 := Block85504.hc11100387, hpExp := Block85504.hpExp1100387, ht := by decide },
  { original := ⟨85726, by norm_num⟩, p := 1100387, hp := Block85504.hp1100387, r := 897581, t := 90433, hrt := by decide, hc1 := Block85504.hc11100387, hpExp := Block85504.hpExp1100387, ht := by decide },
  { original := ⟨85727, by norm_num⟩, p := 1100441, hp := Block85504.hp1100441, r := 494813, t := 657499, hrt := by decide, hc1 := Block85504.hc11100441, hpExp := Block85504.hpExp1100441, ht := by decide },
  { original := ⟨85728, by norm_num⟩, p := 1100443, hp := Block85504.hp1100443, r := 270393, t := 569555, hrt := by decide, hc1 := Block85504.hc11100443, hpExp := Block85504.hpExp1100443, ht := by decide },
  { original := ⟨85729, by norm_num⟩, p := 1100447, hp := Block85504.hp1100447, r := 500232, t := 407049, hrt := by decide, hc1 := Block85504.hc11100447, hpExp := Block85504.hpExp1100447, ht := by decide },
  { original := ⟨85730, by norm_num⟩, p := 1100467, hp := Block85504.hp1100467, r := 77295, t := 148337, hrt := by decide, hc1 := Block85504.hc11100467, hpExp := Block85504.hpExp1100467, ht := by decide },
  { original := ⟨85731, by norm_num⟩, p := 1100467, hp := Block85504.hp1100467, r := 274986, t := 975641, hrt := by decide, hc1 := Block85504.hc11100467, hpExp := Block85504.hpExp1100467, ht := by decide },
  { original := ⟨85732, by norm_num⟩, p := 1100467, hp := Block85504.hp1100467, r := 899084, t := 1076956, hrt := by decide, hc1 := Block85504.hc11100467, hpExp := Block85504.hpExp1100467, ht := by decide },
  { original := ⟨85733, by norm_num⟩, p := 1100471, hp := Block85504.hp1100471, r := 569890, t := 441663, hrt := by decide, hc1 := Block85504.hc11100471, hpExp := Block85504.hpExp1100471, ht := by decide },
  { original := ⟨85734, by norm_num⟩, p := 1100503, hp := Block85504.hp1100503, r := 267467, t := 653467, hrt := by decide, hc1 := Block85504.hc11100503, hpExp := Block85504.hpExp1100503, ht := by decide },
  { original := ⟨85735, by norm_num⟩, p := 1100509, hp := Block85504.hp1100509, r := 15181, t := 310164, hrt := by decide, hc1 := Block85504.hc11100509, hpExp := Block85504.hpExp1100509, ht := by decide },
  { original := ⟨85736, by norm_num⟩, p := 1100513, hp := Block85504.hp1100513, r := 96258, t := 155712, hrt := by decide, hc1 := Block85504.hc11100513, hpExp := Block85504.hpExp1100513, ht := by decide },
  { original := ⟨85737, by norm_num⟩, p := 1100513, hp := Block85504.hp1100513, r := 421631, t := 681136, hrt := by decide, hc1 := Block85504.hc11100513, hpExp := Block85504.hpExp1100513, ht := by decide },
  { original := ⟨85738, by norm_num⟩, p := 1100513, hp := Block85504.hp1100513, r := 877733, t := 263665, hrt := by decide, hc1 := Block85504.hc11100513, hpExp := Block85504.hpExp1100513, ht := by decide },
  { original := ⟨85739, by norm_num⟩, p := 1100641, hp := Block85504.hp1100641, r := 435952, t := 676704, hrt := by decide, hc1 := Block85504.hc11100641, hpExp := Block85504.hpExp1100641, ht := by decide },
  { original := ⟨85740, by norm_num⟩, p := 1100641, hp := Block85504.hp1100641, r := 505624, t := 544216, hrt := by decide, hc1 := Block85504.hc11100641, hpExp := Block85504.hpExp1100641, ht := by decide },
  { original := ⟨85741, by norm_num⟩, p := 1100641, hp := Block85504.hp1100641, r := 966983, t := 980362, hrt := by decide, hc1 := Block85504.hc11100641, hpExp := Block85504.hpExp1100641, ht := by decide },
  { original := ⟨85742, by norm_num⟩, p := 1100653, hp := Block85504.hp1100653, r := 319266, t := 687462, hrt := by decide, hc1 := Block85504.hc11100653, hpExp := Block85504.hpExp1100653, ht := by decide },
  { original := ⟨85743, by norm_num⟩, p := 1100683, hp := Block85504.hp1100683, r := 253943, t := 372554, hrt := by decide, hc1 := Block85504.hc11100683, hpExp := Block85504.hpExp1100683, ht := by decide },
  { original := ⟨85744, by norm_num⟩, p := 1100747, hp := Block85504.hp1100747, r := 616473, t := 416235, hrt := by decide, hc1 := Block85504.hc11100747, hpExp := Block85504.hpExp1100747, ht := by decide },
  { original := ⟨85745, by norm_num⟩, p := 1100773, hp := Block85504.hp1100773, r := 1048785, t := 124287, hrt := by decide, hc1 := Block85504.hc11100773, hpExp := Block85504.hpExp1100773, ht := by decide },
  { original := ⟨85746, by norm_num⟩, p := 1100777, hp := Block85504.hp1100777, r := 405018, t := 416386, hrt := by decide, hc1 := Block85504.hc11100777, hpExp := Block85504.hpExp1100777, ht := by decide },
  { original := ⟨85747, by norm_num⟩, p := 1100797, hp := Block85504.hp1100797, r := 195363, t := 206523, hrt := by decide, hc1 := Block85504.hc11100797, hpExp := Block85504.hpExp1100797, ht := by decide },
  { original := ⟨85748, by norm_num⟩, p := 1100833, hp := Block85504.hp1100833, r := 916442, t := 677379, hrt := by decide, hc1 := Block85504.hc11100833, hpExp := Block85504.hpExp1100833, ht := by decide },
  { original := ⟨85749, by norm_num⟩, p := 1100837, hp := Block85504.hp1100837, r := 896271, t := 689802, hrt := by decide, hc1 := Block85504.hc11100837, hpExp := Block85504.hpExp1100837, ht := by decide },
  { original := ⟨85750, by norm_num⟩, p := 1100839, hp := Block85504.hp1100839, r := 512531, t := 770353, hrt := by decide, hc1 := Block85504.hc11100839, hpExp := Block85504.hpExp1100839, ht := by decide },
  { original := ⟨85751, by norm_num⟩, p := 1100851, hp := Block85504.hp1100851, r := 947869, t := 175986, hrt := by decide, hc1 := Block85504.hc11100851, hpExp := Block85504.hpExp1100851, ht := by decide },
  { original := ⟨85752, by norm_num⟩, p := 1100857, hp := Block85504.hp1100857, r := 355550, t := 259479, hrt := by decide, hc1 := Block85504.hc11100857, hpExp := Block85504.hpExp1100857, ht := by decide },
  { original := ⟨85753, by norm_num⟩, p := 1100857, hp := Block85504.hp1100857, r := 466325, t := 668306, hrt := by decide, hc1 := Block85504.hc11100857, hpExp := Block85504.hpExp1100857, ht := by decide },
  { original := ⟨85754, by norm_num⟩, p := 1100857, hp := Block85504.hp1100857, r := 677950, t := 173072, hrt := by decide, hc1 := Block85504.hc11100857, hpExp := Block85504.hpExp1100857, ht := by decide },
  { original := ⟨85755, by norm_num⟩, p := 1100887, hp := Block85504.hp1100887, r := 274865, t := 1653, hrt := by decide, hc1 := Block85504.hc11100887, hpExp := Block85504.hpExp1100887, ht := by decide },
  { original := ⟨85756, by norm_num⟩, p := 1100887, hp := Block85504.hp1100887, r := 354520, t := 118009, hrt := by decide, hc1 := Block85504.hc11100887, hpExp := Block85504.hpExp1100887, ht := by decide },
  { original := ⟨85757, by norm_num⟩, p := 1100887, hp := Block85504.hp1100887, r := 372480, t := 981225, hrt := by decide, hc1 := Block85504.hc11100887, hpExp := Block85504.hpExp1100887, ht := by decide },
  { original := ⟨85758, by norm_num⟩, p := 1100893, hp := Block85504.hp1100893, r := 815492, t := 492124, hrt := by decide, hc1 := Block85504.hc11100893, hpExp := Block85504.hpExp1100893, ht := by decide },
  { original := ⟨85759, by norm_num⟩, p := 1100893, hp := Block85504.hp1100893, r := 972761, t := 462735, hrt := by decide, hc1 := Block85504.hc11100893, hpExp := Block85504.hpExp1100893, ht := by decide },
  { original := ⟨85760, by norm_num⟩, p := 1100893, hp := Block85504.hp1100893, r := 1025376, t := 146034, hrt := by decide, hc1 := Block85504.hc11100893, hpExp := Block85504.hpExp1100893, ht := by decide },
  { original := ⟨85761, by norm_num⟩, p := 1100899, hp := Block85504.hp1100899, r := 305442, t := 57000, hrt := by decide, hc1 := Block85504.hc11100899, hpExp := Block85504.hpExp1100899, ht := by decide },
  { original := ⟨85762, by norm_num⟩, p := 1100933, hp := Block85504.hp1100933, r := 498074, t := 71022, hrt := by decide, hc1 := Block85504.hc11100933, hpExp := Block85504.hpExp1100933, ht := by decide },
  { original := ⟨85763, by norm_num⟩, p := 1100947, hp := Block85504.hp1100947, r := 355831, t := 928744, hrt := by decide, hc1 := Block85504.hc11100947, hpExp := Block85504.hpExp1100947, ht := by decide },
  { original := ⟨85764, by norm_num⟩, p := 1100947, hp := Block85504.hp1100947, r := 1080238, t := 1032436, hrt := by decide, hc1 := Block85504.hc11100947, hpExp := Block85504.hpExp1100947, ht := by decide },
  { original := ⟨85765, by norm_num⟩, p := 1100947, hp := Block85504.hp1100947, r := 1087336, t := 240714, hrt := by decide, hc1 := Block85504.hc11100947, hpExp := Block85504.hpExp1100947, ht := by decide },
  { original := ⟨85766, by norm_num⟩, p := 1101071, hp := Block85504.hp1101071, r := 341956, t := 451786, hrt := by decide, hc1 := Block85504.hc11101071, hpExp := Block85504.hpExp1101071, ht := by decide },
  { original := ⟨85767, by norm_num⟩, p := 1101091, hp := Block85504.hp1101091, r := 161080, t := 348846, hrt := by decide, hc1 := Block85504.hc11101091, hpExp := Block85504.hpExp1101091, ht := by decide },
  { original := ⟨85768, by norm_num⟩, p := 1101091, hp := Block85504.hp1101091, r := 430349, t := 551297, hrt := by decide, hc1 := Block85504.hc11101091, hpExp := Block85504.hpExp1101091, ht := by decide },
  { original := ⟨85769, by norm_num⟩, p := 1101091, hp := Block85504.hp1101091, r := 902508, t := 200948, hrt := by decide, hc1 := Block85504.hc11101091, hpExp := Block85504.hpExp1101091, ht := by decide },
  { original := ⟨85770, by norm_num⟩, p := 1101097, hp := Block85504.hp1101097, r := 204259, t := 726288, hrt := by decide, hc1 := Block85504.hc11101097, hpExp := Block85504.hpExp1101097, ht := by decide },
  { original := ⟨85771, by norm_num⟩, p := 1101109, hp := Block85504.hp1101109, r := 726373, t := 668341, hrt := by decide, hc1 := Block85504.hc11101109, hpExp := Block85504.hpExp1101109, ht := by decide },
  { original := ⟨85772, by norm_num⟩, p := 1101127, hp := Block85504.hp1101127, r := 991539, t := 274497, hrt := by decide, hc1 := Block85504.hc11101127, hpExp := Block85504.hpExp1101127, ht := by decide },
  { original := ⟨85773, by norm_num⟩, p := 1101143, hp := Block85504.hp1101143, r := 362851, t := 650641, hrt := by decide, hc1 := Block85504.hc11101143, hpExp := Block85504.hpExp1101143, ht := by decide },
  { original := ⟨85774, by norm_num⟩, p := 1101211, hp := Block85504.hp1101211, r := 581541, t := 657627, hrt := by decide, hc1 := Block85504.hc11101211, hpExp := Block85504.hpExp1101211, ht := by decide },
  { original := ⟨85775, by norm_num⟩, p := 1101229, hp := Block85504.hp1101229, r := 396427, t := 166206, hrt := by decide, hc1 := Block85504.hc11101229, hpExp := Block85504.hpExp1101229, ht := by decide },
  { original := ⟨85776, by norm_num⟩, p := 1101229, hp := Block85504.hp1101229, r := 836474, t := 352308, hrt := by decide, hc1 := Block85504.hc11101229, hpExp := Block85504.hpExp1101229, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime85504 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert85504 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert85504_original : CertSeq 85504 cert85504 := by intro i; fin_cases i <;> rfl

theorem cert85504_rawRoot (i : Fin 256) : rawEval (cert85504 i).p (cert85504 i).r = 0 := by
  exact cert_rawRoot (cert85504 i)

@[simp] theorem prime85504_absNorm (i : Fin 256) :
    (prime85504 i).asIdeal.absNorm = (cert85504 i).p := by
  simp [prime85504]

@[simp] theorem prime85504_inertiaDeg (i : Fin 256) :
    (prime85504 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime85504]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert85504_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert85504_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime85504_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime85504_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
