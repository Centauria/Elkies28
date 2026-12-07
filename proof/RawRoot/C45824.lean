import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block45824
theorem hp558473 : Nat.Prime 558473 := by norm_num
theorem hc1558473 : (K28Cubic.c1 : ZMod 558473) ≠ 0 := by decide
theorem hpExp558473 : ¬ 558473 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 558473 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp558479 : Nat.Prime 558479 := by norm_num
theorem hc1558479 : (K28Cubic.c1 : ZMod 558479) ≠ 0 := by decide
theorem hpExp558479 : ¬ 558479 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 558479 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp558491 : Nat.Prime 558491 := by norm_num
theorem hc1558491 : (K28Cubic.c1 : ZMod 558491) ≠ 0 := by decide
theorem hpExp558491 : ¬ 558491 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 558491 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp558497 : Nat.Prime 558497 := by norm_num
theorem hc1558497 : (K28Cubic.c1 : ZMod 558497) ≠ 0 := by decide
theorem hpExp558497 : ¬ 558497 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 558497 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp558521 : Nat.Prime 558521 := by norm_num
theorem hc1558521 : (K28Cubic.c1 : ZMod 558521) ≠ 0 := by decide
theorem hpExp558521 : ¬ 558521 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 558521 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp558529 : Nat.Prime 558529 := by norm_num
theorem hc1558529 : (K28Cubic.c1 : ZMod 558529) ≠ 0 := by decide
theorem hpExp558529 : ¬ 558529 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 558529 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp558533 : Nat.Prime 558533 := by norm_num
theorem hc1558533 : (K28Cubic.c1 : ZMod 558533) ≠ 0 := by decide
theorem hpExp558533 : ¬ 558533 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 558533 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp558539 : Nat.Prime 558539 := by norm_num
theorem hc1558539 : (K28Cubic.c1 : ZMod 558539) ≠ 0 := by decide
theorem hpExp558539 : ¬ 558539 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 558539 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp558541 : Nat.Prime 558541 := by norm_num
theorem hc1558541 : (K28Cubic.c1 : ZMod 558541) ≠ 0 := by decide
theorem hpExp558541 : ¬ 558541 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 558541 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp558583 : Nat.Prime 558583 := by norm_num
theorem hc1558583 : (K28Cubic.c1 : ZMod 558583) ≠ 0 := by decide
theorem hpExp558583 : ¬ 558583 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 558583 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp558587 : Nat.Prime 558587 := by norm_num
theorem hc1558587 : (K28Cubic.c1 : ZMod 558587) ≠ 0 := by decide
theorem hpExp558587 : ¬ 558587 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 558587 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp558599 : Nat.Prime 558599 := by norm_num
theorem hc1558599 : (K28Cubic.c1 : ZMod 558599) ≠ 0 := by decide
theorem hpExp558599 : ¬ 558599 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 558599 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp558611 : Nat.Prime 558611 := by norm_num
theorem hc1558611 : (K28Cubic.c1 : ZMod 558611) ≠ 0 := by decide
theorem hpExp558611 : ¬ 558611 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 558611 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp558643 : Nat.Prime 558643 := by norm_num
theorem hc1558643 : (K28Cubic.c1 : ZMod 558643) ≠ 0 := by decide
theorem hpExp558643 : ¬ 558643 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 558643 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp558661 : Nat.Prime 558661 := by norm_num
theorem hc1558661 : (K28Cubic.c1 : ZMod 558661) ≠ 0 := by decide
theorem hpExp558661 : ¬ 558661 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 558661 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp558683 : Nat.Prime 558683 := by norm_num
theorem hc1558683 : (K28Cubic.c1 : ZMod 558683) ≠ 0 := by decide
theorem hpExp558683 : ¬ 558683 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 558683 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp558703 : Nat.Prime 558703 := by norm_num
theorem hc1558703 : (K28Cubic.c1 : ZMod 558703) ≠ 0 := by decide
theorem hpExp558703 : ¬ 558703 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 558703 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp558721 : Nat.Prime 558721 := by norm_num
theorem hc1558721 : (K28Cubic.c1 : ZMod 558721) ≠ 0 := by decide
theorem hpExp558721 : ¬ 558721 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 558721 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp558731 : Nat.Prime 558731 := by norm_num
theorem hc1558731 : (K28Cubic.c1 : ZMod 558731) ≠ 0 := by decide
theorem hpExp558731 : ¬ 558731 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 558731 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp558757 : Nat.Prime 558757 := by norm_num
theorem hc1558757 : (K28Cubic.c1 : ZMod 558757) ≠ 0 := by decide
theorem hpExp558757 : ¬ 558757 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 558757 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp558787 : Nat.Prime 558787 := by norm_num
theorem hc1558787 : (K28Cubic.c1 : ZMod 558787) ≠ 0 := by decide
theorem hpExp558787 : ¬ 558787 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 558787 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp558791 : Nat.Prime 558791 := by norm_num
theorem hc1558791 : (K28Cubic.c1 : ZMod 558791) ≠ 0 := by decide
theorem hpExp558791 : ¬ 558791 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 558791 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp558793 : Nat.Prime 558793 := by norm_num
theorem hc1558793 : (K28Cubic.c1 : ZMod 558793) ≠ 0 := by decide
theorem hpExp558793 : ¬ 558793 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 558793 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp558827 : Nat.Prime 558827 := by norm_num
theorem hc1558827 : (K28Cubic.c1 : ZMod 558827) ≠ 0 := by decide
theorem hpExp558827 : ¬ 558827 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 558827 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp558829 : Nat.Prime 558829 := by norm_num
theorem hc1558829 : (K28Cubic.c1 : ZMod 558829) ≠ 0 := by decide
theorem hpExp558829 : ¬ 558829 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 558829 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp558863 : Nat.Prime 558863 := by norm_num
theorem hc1558863 : (K28Cubic.c1 : ZMod 558863) ≠ 0 := by decide
theorem hpExp558863 : ¬ 558863 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 558863 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp558869 : Nat.Prime 558869 := by norm_num
theorem hc1558869 : (K28Cubic.c1 : ZMod 558869) ≠ 0 := by decide
theorem hpExp558869 : ¬ 558869 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 558869 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp558881 : Nat.Prime 558881 := by norm_num
theorem hc1558881 : (K28Cubic.c1 : ZMod 558881) ≠ 0 := by decide
theorem hpExp558881 : ¬ 558881 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 558881 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp558893 : Nat.Prime 558893 := by norm_num
theorem hc1558893 : (K28Cubic.c1 : ZMod 558893) ≠ 0 := by decide
theorem hpExp558893 : ¬ 558893 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 558893 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp558931 : Nat.Prime 558931 := by norm_num
theorem hc1558931 : (K28Cubic.c1 : ZMod 558931) ≠ 0 := by decide
theorem hpExp558931 : ¬ 558931 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 558931 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp558947 : Nat.Prime 558947 := by norm_num
theorem hc1558947 : (K28Cubic.c1 : ZMod 558947) ≠ 0 := by decide
theorem hpExp558947 : ¬ 558947 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 558947 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp559001 : Nat.Prime 559001 := by norm_num
theorem hc1559001 : (K28Cubic.c1 : ZMod 559001) ≠ 0 := by decide
theorem hpExp559001 : ¬ 559001 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 559001 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp559049 : Nat.Prime 559049 := by norm_num
theorem hc1559049 : (K28Cubic.c1 : ZMod 559049) ≠ 0 := by decide
theorem hpExp559049 : ¬ 559049 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 559049 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp559051 : Nat.Prime 559051 := by norm_num
theorem hc1559051 : (K28Cubic.c1 : ZMod 559051) ≠ 0 := by decide
theorem hpExp559051 : ¬ 559051 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 559051 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp559067 : Nat.Prime 559067 := by norm_num
theorem hc1559067 : (K28Cubic.c1 : ZMod 559067) ≠ 0 := by decide
theorem hpExp559067 : ¬ 559067 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 559067 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp559093 : Nat.Prime 559093 := by norm_num
theorem hc1559093 : (K28Cubic.c1 : ZMod 559093) ≠ 0 := by decide
theorem hpExp559093 : ¬ 559093 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 559093 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp559099 : Nat.Prime 559099 := by norm_num
theorem hc1559099 : (K28Cubic.c1 : ZMod 559099) ≠ 0 := by decide
theorem hpExp559099 : ¬ 559099 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 559099 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp559123 : Nat.Prime 559123 := by norm_num
theorem hc1559123 : (K28Cubic.c1 : ZMod 559123) ≠ 0 := by decide
theorem hpExp559123 : ¬ 559123 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 559123 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp559133 : Nat.Prime 559133 := by norm_num
theorem hc1559133 : (K28Cubic.c1 : ZMod 559133) ≠ 0 := by decide
theorem hpExp559133 : ¬ 559133 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 559133 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp559157 : Nat.Prime 559157 := by norm_num
theorem hc1559157 : (K28Cubic.c1 : ZMod 559157) ≠ 0 := by decide
theorem hpExp559157 : ¬ 559157 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 559157 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp559177 : Nat.Prime 559177 := by norm_num
theorem hc1559177 : (K28Cubic.c1 : ZMod 559177) ≠ 0 := by decide
theorem hpExp559177 : ¬ 559177 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 559177 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp559183 : Nat.Prime 559183 := by norm_num
theorem hc1559183 : (K28Cubic.c1 : ZMod 559183) ≠ 0 := by decide
theorem hpExp559183 : ¬ 559183 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 559183 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp559211 : Nat.Prime 559211 := by norm_num
theorem hc1559211 : (K28Cubic.c1 : ZMod 559211) ≠ 0 := by decide
theorem hpExp559211 : ¬ 559211 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 559211 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp559213 : Nat.Prime 559213 := by norm_num
theorem hc1559213 : (K28Cubic.c1 : ZMod 559213) ≠ 0 := by decide
theorem hpExp559213 : ¬ 559213 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 559213 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp559217 : Nat.Prime 559217 := by norm_num
theorem hc1559217 : (K28Cubic.c1 : ZMod 559217) ≠ 0 := by decide
theorem hpExp559217 : ¬ 559217 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 559217 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp559231 : Nat.Prime 559231 := by norm_num
theorem hc1559231 : (K28Cubic.c1 : ZMod 559231) ≠ 0 := by decide
theorem hpExp559231 : ¬ 559231 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 559231 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp559243 : Nat.Prime 559243 := by norm_num
theorem hc1559243 : (K28Cubic.c1 : ZMod 559243) ≠ 0 := by decide
theorem hpExp559243 : ¬ 559243 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 559243 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp559259 : Nat.Prime 559259 := by norm_num
theorem hc1559259 : (K28Cubic.c1 : ZMod 559259) ≠ 0 := by decide
theorem hpExp559259 : ¬ 559259 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 559259 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp559297 : Nat.Prime 559297 := by norm_num
theorem hc1559297 : (K28Cubic.c1 : ZMod 559297) ≠ 0 := by decide
theorem hpExp559297 : ¬ 559297 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 559297 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp559319 : Nat.Prime 559319 := by norm_num
theorem hc1559319 : (K28Cubic.c1 : ZMod 559319) ≠ 0 := by decide
theorem hpExp559319 : ¬ 559319 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 559319 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp559343 : Nat.Prime 559343 := by norm_num
theorem hc1559343 : (K28Cubic.c1 : ZMod 559343) ≠ 0 := by decide
theorem hpExp559343 : ¬ 559343 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 559343 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp559357 : Nat.Prime 559357 := by norm_num
theorem hc1559357 : (K28Cubic.c1 : ZMod 559357) ≠ 0 := by decide
theorem hpExp559357 : ¬ 559357 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 559357 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp559367 : Nat.Prime 559367 := by norm_num
theorem hc1559367 : (K28Cubic.c1 : ZMod 559367) ≠ 0 := by decide
theorem hpExp559367 : ¬ 559367 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 559367 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp559369 : Nat.Prime 559369 := by norm_num
theorem hc1559369 : (K28Cubic.c1 : ZMod 559369) ≠ 0 := by decide
theorem hpExp559369 : ¬ 559369 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 559369 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp559397 : Nat.Prime 559397 := by norm_num
theorem hc1559397 : (K28Cubic.c1 : ZMod 559397) ≠ 0 := by decide
theorem hpExp559397 : ¬ 559397 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 559397 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp559421 : Nat.Prime 559421 := by norm_num
theorem hc1559421 : (K28Cubic.c1 : ZMod 559421) ≠ 0 := by decide
theorem hpExp559421 : ¬ 559421 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 559421 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp559451 : Nat.Prime 559451 := by norm_num
theorem hc1559451 : (K28Cubic.c1 : ZMod 559451) ≠ 0 := by decide
theorem hpExp559451 : ¬ 559451 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 559451 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp559459 : Nat.Prime 559459 := by norm_num
theorem hc1559459 : (K28Cubic.c1 : ZMod 559459) ≠ 0 := by decide
theorem hpExp559459 : ¬ 559459 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 559459 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp559469 : Nat.Prime 559469 := by norm_num
theorem hc1559469 : (K28Cubic.c1 : ZMod 559469) ≠ 0 := by decide
theorem hpExp559469 : ¬ 559469 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 559469 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp559513 : Nat.Prime 559513 := by norm_num
theorem hc1559513 : (K28Cubic.c1 : ZMod 559513) ≠ 0 := by decide
theorem hpExp559513 : ¬ 559513 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 559513 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp559541 : Nat.Prime 559541 := by norm_num
theorem hc1559541 : (K28Cubic.c1 : ZMod 559541) ≠ 0 := by decide
theorem hpExp559541 : ¬ 559541 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 559541 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp559547 : Nat.Prime 559547 := by norm_num
theorem hc1559547 : (K28Cubic.c1 : ZMod 559547) ≠ 0 := by decide
theorem hpExp559547 : ¬ 559547 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 559547 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp559561 : Nat.Prime 559561 := by norm_num
theorem hc1559561 : (K28Cubic.c1 : ZMod 559561) ≠ 0 := by decide
theorem hpExp559561 : ¬ 559561 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 559561 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp559583 : Nat.Prime 559583 := by norm_num
theorem hc1559583 : (K28Cubic.c1 : ZMod 559583) ≠ 0 := by decide
theorem hpExp559583 : ¬ 559583 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 559583 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp559591 : Nat.Prime 559591 := by norm_num
theorem hc1559591 : (K28Cubic.c1 : ZMod 559591) ≠ 0 := by decide
theorem hpExp559591 : ¬ 559591 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 559591 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp559597 : Nat.Prime 559597 := by norm_num
theorem hc1559597 : (K28Cubic.c1 : ZMod 559597) ≠ 0 := by decide
theorem hpExp559597 : ¬ 559597 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 559597 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp559673 : Nat.Prime 559673 := by norm_num
theorem hc1559673 : (K28Cubic.c1 : ZMod 559673) ≠ 0 := by decide
theorem hpExp559673 : ¬ 559673 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 559673 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp559679 : Nat.Prime 559679 := by norm_num
theorem hc1559679 : (K28Cubic.c1 : ZMod 559679) ≠ 0 := by decide
theorem hpExp559679 : ¬ 559679 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 559679 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp559687 : Nat.Prime 559687 := by norm_num
theorem hc1559687 : (K28Cubic.c1 : ZMod 559687) ≠ 0 := by decide
theorem hpExp559687 : ¬ 559687 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 559687 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp559709 : Nat.Prime 559709 := by norm_num
theorem hc1559709 : (K28Cubic.c1 : ZMod 559709) ≠ 0 := by decide
theorem hpExp559709 : ¬ 559709 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 559709 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp559739 : Nat.Prime 559739 := by norm_num
theorem hc1559739 : (K28Cubic.c1 : ZMod 559739) ≠ 0 := by decide
theorem hpExp559739 : ¬ 559739 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 559739 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp559747 : Nat.Prime 559747 := by norm_num
theorem hc1559747 : (K28Cubic.c1 : ZMod 559747) ≠ 0 := by decide
theorem hpExp559747 : ¬ 559747 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 559747 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp559777 : Nat.Prime 559777 := by norm_num
theorem hc1559777 : (K28Cubic.c1 : ZMod 559777) ≠ 0 := by decide
theorem hpExp559777 : ¬ 559777 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 559777 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp559781 : Nat.Prime 559781 := by norm_num
theorem hc1559781 : (K28Cubic.c1 : ZMod 559781) ≠ 0 := by decide
theorem hpExp559781 : ¬ 559781 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 559781 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp559799 : Nat.Prime 559799 := by norm_num
theorem hc1559799 : (K28Cubic.c1 : ZMod 559799) ≠ 0 := by decide
theorem hpExp559799 : ¬ 559799 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 559799 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp559813 : Nat.Prime 559813 := by norm_num
theorem hc1559813 : (K28Cubic.c1 : ZMod 559813) ≠ 0 := by decide
theorem hpExp559813 : ¬ 559813 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 559813 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp559841 : Nat.Prime 559841 := by norm_num
theorem hc1559841 : (K28Cubic.c1 : ZMod 559841) ≠ 0 := by decide
theorem hpExp559841 : ¬ 559841 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 559841 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp559849 : Nat.Prime 559849 := by norm_num
theorem hc1559849 : (K28Cubic.c1 : ZMod 559849) ≠ 0 := by decide
theorem hpExp559849 : ¬ 559849 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 559849 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp559859 : Nat.Prime 559859 := by norm_num
theorem hc1559859 : (K28Cubic.c1 : ZMod 559859) ≠ 0 := by decide
theorem hpExp559859 : ¬ 559859 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 559859 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp559883 : Nat.Prime 559883 := by norm_num
theorem hc1559883 : (K28Cubic.c1 : ZMod 559883) ≠ 0 := by decide
theorem hpExp559883 : ¬ 559883 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 559883 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp559901 : Nat.Prime 559901 := by norm_num
theorem hc1559901 : (K28Cubic.c1 : ZMod 559901) ≠ 0 := by decide
theorem hpExp559901 : ¬ 559901 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 559901 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp559907 : Nat.Prime 559907 := by norm_num
theorem hc1559907 : (K28Cubic.c1 : ZMod 559907) ≠ 0 := by decide
theorem hpExp559907 : ¬ 559907 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 559907 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp559939 : Nat.Prime 559939 := by norm_num
theorem hc1559939 : (K28Cubic.c1 : ZMod 559939) ≠ 0 := by decide
theorem hpExp559939 : ¬ 559939 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 559939 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp560017 : Nat.Prime 560017 := by norm_num
theorem hc1560017 : (K28Cubic.c1 : ZMod 560017) ≠ 0 := by decide
theorem hpExp560017 : ¬ 560017 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 560017 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp560029 : Nat.Prime 560029 := by norm_num
theorem hc1560029 : (K28Cubic.c1 : ZMod 560029) ≠ 0 := by decide
theorem hpExp560029 : ¬ 560029 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 560029 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp560039 : Nat.Prime 560039 := by norm_num
theorem hc1560039 : (K28Cubic.c1 : ZMod 560039) ≠ 0 := by decide
theorem hpExp560039 : ¬ 560039 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 560039 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp560047 : Nat.Prime 560047 := by norm_num
theorem hc1560047 : (K28Cubic.c1 : ZMod 560047) ≠ 0 := by decide
theorem hpExp560047 : ¬ 560047 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 560047 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp560081 : Nat.Prime 560081 := by norm_num
theorem hc1560081 : (K28Cubic.c1 : ZMod 560081) ≠ 0 := by decide
theorem hpExp560081 : ¬ 560081 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 560081 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp560089 : Nat.Prime 560089 := by norm_num
theorem hc1560089 : (K28Cubic.c1 : ZMod 560089) ≠ 0 := by decide
theorem hpExp560089 : ¬ 560089 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 560089 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp560093 : Nat.Prime 560093 := by norm_num
theorem hc1560093 : (K28Cubic.c1 : ZMod 560093) ≠ 0 := by decide
theorem hpExp560093 : ¬ 560093 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 560093 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp560107 : Nat.Prime 560107 := by norm_num
theorem hc1560107 : (K28Cubic.c1 : ZMod 560107) ≠ 0 := by decide
theorem hpExp560107 : ¬ 560107 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 560107 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp560117 : Nat.Prime 560117 := by norm_num
theorem hc1560117 : (K28Cubic.c1 : ZMod 560117) ≠ 0 := by decide
theorem hpExp560117 : ¬ 560117 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 560117 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp560123 : Nat.Prime 560123 := by norm_num
theorem hc1560123 : (K28Cubic.c1 : ZMod 560123) ≠ 0 := by decide
theorem hpExp560123 : ¬ 560123 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 560123 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp560137 : Nat.Prime 560137 := by norm_num
theorem hc1560137 : (K28Cubic.c1 : ZMod 560137) ≠ 0 := by decide
theorem hpExp560137 : ¬ 560137 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 560137 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp560159 : Nat.Prime 560159 := by norm_num
theorem hc1560159 : (K28Cubic.c1 : ZMod 560159) ≠ 0 := by decide
theorem hpExp560159 : ¬ 560159 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 560159 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp560171 : Nat.Prime 560171 := by norm_num
theorem hc1560171 : (K28Cubic.c1 : ZMod 560171) ≠ 0 := by decide
theorem hpExp560171 : ¬ 560171 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 560171 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp560179 : Nat.Prime 560179 := by norm_num
theorem hc1560179 : (K28Cubic.c1 : ZMod 560179) ≠ 0 := by decide
theorem hpExp560179 : ¬ 560179 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 560179 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp560191 : Nat.Prime 560191 := by norm_num
theorem hc1560191 : (K28Cubic.c1 : ZMod 560191) ≠ 0 := by decide
theorem hpExp560191 : ¬ 560191 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 560191 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp560213 : Nat.Prime 560213 := by norm_num
theorem hc1560213 : (K28Cubic.c1 : ZMod 560213) ≠ 0 := by decide
theorem hpExp560213 : ¬ 560213 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 560213 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp560227 : Nat.Prime 560227 := by norm_num
theorem hc1560227 : (K28Cubic.c1 : ZMod 560227) ≠ 0 := by decide
theorem hpExp560227 : ¬ 560227 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 560227 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp560233 : Nat.Prime 560233 := by norm_num
theorem hc1560233 : (K28Cubic.c1 : ZMod 560233) ≠ 0 := by decide
theorem hpExp560233 : ¬ 560233 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 560233 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp560237 : Nat.Prime 560237 := by norm_num
theorem hc1560237 : (K28Cubic.c1 : ZMod 560237) ≠ 0 := by decide
theorem hpExp560237 : ¬ 560237 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 560237 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp560239 : Nat.Prime 560239 := by norm_num
theorem hc1560239 : (K28Cubic.c1 : ZMod 560239) ≠ 0 := by decide
theorem hpExp560239 : ¬ 560239 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 560239 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp560243 : Nat.Prime 560243 := by norm_num
theorem hc1560243 : (K28Cubic.c1 : ZMod 560243) ≠ 0 := by decide
theorem hpExp560243 : ¬ 560243 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 560243 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp560281 : Nat.Prime 560281 := by norm_num
theorem hc1560281 : (K28Cubic.c1 : ZMod 560281) ≠ 0 := by decide
theorem hpExp560281 : ¬ 560281 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 560281 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp560293 : Nat.Prime 560293 := by norm_num
theorem hc1560293 : (K28Cubic.c1 : ZMod 560293) ≠ 0 := by decide
theorem hpExp560293 : ¬ 560293 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 560293 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp560297 : Nat.Prime 560297 := by norm_num
theorem hc1560297 : (K28Cubic.c1 : ZMod 560297) ≠ 0 := by decide
theorem hpExp560297 : ¬ 560297 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 560297 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp560299 : Nat.Prime 560299 := by norm_num
theorem hc1560299 : (K28Cubic.c1 : ZMod 560299) ≠ 0 := by decide
theorem hpExp560299 : ¬ 560299 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 560299 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp560311 : Nat.Prime 560311 := by norm_num
theorem hc1560311 : (K28Cubic.c1 : ZMod 560311) ≠ 0 := by decide
theorem hpExp560311 : ¬ 560311 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 560311 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp560317 : Nat.Prime 560317 := by norm_num
theorem hc1560317 : (K28Cubic.c1 : ZMod 560317) ≠ 0 := by decide
theorem hpExp560317 : ¬ 560317 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 560317 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp560341 : Nat.Prime 560341 := by norm_num
theorem hc1560341 : (K28Cubic.c1 : ZMod 560341) ≠ 0 := by decide
theorem hpExp560341 : ¬ 560341 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 560341 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp560393 : Nat.Prime 560393 := by norm_num
theorem hc1560393 : (K28Cubic.c1 : ZMod 560393) ≠ 0 := by decide
theorem hpExp560393 : ¬ 560393 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 560393 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp560411 : Nat.Prime 560411 := by norm_num
theorem hc1560411 : (K28Cubic.c1 : ZMod 560411) ≠ 0 := by decide
theorem hpExp560411 : ¬ 560411 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 560411 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp560447 : Nat.Prime 560447 := by norm_num
theorem hc1560447 : (K28Cubic.c1 : ZMod 560447) ≠ 0 := by decide
theorem hpExp560447 : ¬ 560447 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 560447 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp560477 : Nat.Prime 560477 := by norm_num
theorem hc1560477 : (K28Cubic.c1 : ZMod 560477) ≠ 0 := by decide
theorem hpExp560477 : ¬ 560477 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 560477 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp560489 : Nat.Prime 560489 := by norm_num
theorem hc1560489 : (K28Cubic.c1 : ZMod 560489) ≠ 0 := by decide
theorem hpExp560489 : ¬ 560489 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 560489 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp560491 : Nat.Prime 560491 := by norm_num
theorem hc1560491 : (K28Cubic.c1 : ZMod 560491) ≠ 0 := by decide
theorem hpExp560491 : ¬ 560491 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 560491 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp560503 : Nat.Prime 560503 := by norm_num
theorem hc1560503 : (K28Cubic.c1 : ZMod 560503) ≠ 0 := by decide
theorem hpExp560503 : ¬ 560503 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 560503 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp560531 : Nat.Prime 560531 := by norm_num
theorem hc1560531 : (K28Cubic.c1 : ZMod 560531) ≠ 0 := by decide
theorem hpExp560531 : ¬ 560531 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 560531 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp560543 : Nat.Prime 560543 := by norm_num
theorem hc1560543 : (K28Cubic.c1 : ZMod 560543) ≠ 0 := by decide
theorem hpExp560543 : ¬ 560543 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 560543 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp560551 : Nat.Prime 560551 := by norm_num
theorem hc1560551 : (K28Cubic.c1 : ZMod 560551) ≠ 0 := by decide
theorem hpExp560551 : ¬ 560551 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 560551 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp560561 : Nat.Prime 560561 := by norm_num
theorem hc1560561 : (K28Cubic.c1 : ZMod 560561) ≠ 0 := by decide
theorem hpExp560561 : ¬ 560561 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 560561 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp560617 : Nat.Prime 560617 := by norm_num
theorem hc1560617 : (K28Cubic.c1 : ZMod 560617) ≠ 0 := by decide
theorem hpExp560617 : ¬ 560617 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 560617 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp560621 : Nat.Prime 560621 := by norm_num
theorem hc1560621 : (K28Cubic.c1 : ZMod 560621) ≠ 0 := by decide
theorem hpExp560621 : ¬ 560621 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 560621 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp560639 : Nat.Prime 560639 := by norm_num
theorem hc1560639 : (K28Cubic.c1 : ZMod 560639) ≠ 0 := by decide
theorem hpExp560639 : ¬ 560639 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 560639 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp560641 : Nat.Prime 560641 := by norm_num
theorem hc1560641 : (K28Cubic.c1 : ZMod 560641) ≠ 0 := by decide
theorem hpExp560641 : ¬ 560641 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 560641 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp560669 : Nat.Prime 560669 := by norm_num
theorem hc1560669 : (K28Cubic.c1 : ZMod 560669) ≠ 0 := by decide
theorem hpExp560669 : ¬ 560669 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 560669 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp560689 : Nat.Prime 560689 := by norm_num
theorem hc1560689 : (K28Cubic.c1 : ZMod 560689) ≠ 0 := by decide
theorem hpExp560689 : ¬ 560689 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 560689 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp560701 : Nat.Prime 560701 := by norm_num
theorem hc1560701 : (K28Cubic.c1 : ZMod 560701) ≠ 0 := by decide
theorem hpExp560701 : ¬ 560701 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 560701 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp560719 : Nat.Prime 560719 := by norm_num
theorem hc1560719 : (K28Cubic.c1 : ZMod 560719) ≠ 0 := by decide
theorem hpExp560719 : ¬ 560719 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 560719 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp560761 : Nat.Prime 560761 := by norm_num
theorem hc1560761 : (K28Cubic.c1 : ZMod 560761) ≠ 0 := by decide
theorem hpExp560761 : ¬ 560761 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 560761 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp560767 : Nat.Prime 560767 := by norm_num
theorem hc1560767 : (K28Cubic.c1 : ZMod 560767) ≠ 0 := by decide
theorem hpExp560767 : ¬ 560767 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 560767 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp560771 : Nat.Prime 560771 := by norm_num
theorem hc1560771 : (K28Cubic.c1 : ZMod 560771) ≠ 0 := by decide
theorem hpExp560771 : ¬ 560771 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 560771 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp560783 : Nat.Prime 560783 := by norm_num
theorem hc1560783 : (K28Cubic.c1 : ZMod 560783) ≠ 0 := by decide
theorem hpExp560783 : ¬ 560783 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 560783 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp560827 : Nat.Prime 560827 := by norm_num
theorem hc1560827 : (K28Cubic.c1 : ZMod 560827) ≠ 0 := by decide
theorem hpExp560827 : ¬ 560827 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 560827 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp560837 : Nat.Prime 560837 := by norm_num
theorem hc1560837 : (K28Cubic.c1 : ZMod 560837) ≠ 0 := by decide
theorem hpExp560837 : ¬ 560837 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 560837 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp560869 : Nat.Prime 560869 := by norm_num
theorem hc1560869 : (K28Cubic.c1 : ZMod 560869) ≠ 0 := by decide
theorem hpExp560869 : ¬ 560869 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 560869 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp560887 : Nat.Prime 560887 := by norm_num
theorem hc1560887 : (K28Cubic.c1 : ZMod 560887) ≠ 0 := by decide
theorem hpExp560887 : ¬ 560887 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 560887 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp560891 : Nat.Prime 560891 := by norm_num
theorem hc1560891 : (K28Cubic.c1 : ZMod 560891) ≠ 0 := by decide
theorem hpExp560891 : ¬ 560891 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 560891 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp560893 : Nat.Prime 560893 := by norm_num
theorem hc1560893 : (K28Cubic.c1 : ZMod 560893) ≠ 0 := by decide
theorem hpExp560893 : ¬ 560893 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 560893 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp560929 : Nat.Prime 560929 := by norm_num
theorem hc1560929 : (K28Cubic.c1 : ZMod 560929) ≠ 0 := by decide
theorem hpExp560929 : ¬ 560929 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 560929 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp560939 : Nat.Prime 560939 := by norm_num
theorem hc1560939 : (K28Cubic.c1 : ZMod 560939) ≠ 0 := by decide
theorem hpExp560939 : ¬ 560939 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 560939 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp560941 : Nat.Prime 560941 := by norm_num
theorem hc1560941 : (K28Cubic.c1 : ZMod 560941) ≠ 0 := by decide
theorem hpExp560941 : ¬ 560941 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 560941 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp560969 : Nat.Prime 560969 := by norm_num
theorem hc1560969 : (K28Cubic.c1 : ZMod 560969) ≠ 0 := by decide
theorem hpExp560969 : ¬ 560969 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 560969 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp561019 : Nat.Prime 561019 := by norm_num
theorem hc1561019 : (K28Cubic.c1 : ZMod 561019) ≠ 0 := by decide
theorem hpExp561019 : ¬ 561019 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 561019 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp561047 : Nat.Prime 561047 := by norm_num
theorem hc1561047 : (K28Cubic.c1 : ZMod 561047) ≠ 0 := by decide
theorem hpExp561047 : ¬ 561047 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 561047 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp561059 : Nat.Prime 561059 := by norm_num
theorem hc1561059 : (K28Cubic.c1 : ZMod 561059) ≠ 0 := by decide
theorem hpExp561059 : ¬ 561059 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 561059 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp561061 : Nat.Prime 561061 := by norm_num
theorem hc1561061 : (K28Cubic.c1 : ZMod 561061) ≠ 0 := by decide
theorem hpExp561061 : ¬ 561061 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 561061 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp561083 : Nat.Prime 561083 := by norm_num
theorem hc1561083 : (K28Cubic.c1 : ZMod 561083) ≠ 0 := by decide
theorem hpExp561083 : ¬ 561083 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 561083 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp561091 : Nat.Prime 561091 := by norm_num
theorem hc1561091 : (K28Cubic.c1 : ZMod 561091) ≠ 0 := by decide
theorem hpExp561091 : ¬ 561091 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 561091 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp561097 : Nat.Prime 561097 := by norm_num
theorem hc1561097 : (K28Cubic.c1 : ZMod 561097) ≠ 0 := by decide
theorem hpExp561097 : ¬ 561097 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 561097 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp561101 : Nat.Prime 561101 := by norm_num
theorem hc1561101 : (K28Cubic.c1 : ZMod 561101) ≠ 0 := by decide
theorem hpExp561101 : ¬ 561101 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 561101 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp561109 : Nat.Prime 561109 := by norm_num
theorem hc1561109 : (K28Cubic.c1 : ZMod 561109) ≠ 0 := by decide
theorem hpExp561109 : ¬ 561109 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 561109 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp561161 : Nat.Prime 561161 := by norm_num
theorem hc1561161 : (K28Cubic.c1 : ZMod 561161) ≠ 0 := by decide
theorem hpExp561161 : ¬ 561161 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 561161 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp561173 : Nat.Prime 561173 := by norm_num
theorem hc1561173 : (K28Cubic.c1 : ZMod 561173) ≠ 0 := by decide
theorem hpExp561173 : ¬ 561173 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 561173 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp561181 : Nat.Prime 561181 := by norm_num
theorem hc1561181 : (K28Cubic.c1 : ZMod 561181) ≠ 0 := by decide
theorem hpExp561181 : ¬ 561181 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 561181 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp561191 : Nat.Prime 561191 := by norm_num
theorem hc1561191 : (K28Cubic.c1 : ZMod 561191) ≠ 0 := by decide
theorem hpExp561191 : ¬ 561191 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 561191 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp561229 : Nat.Prime 561229 := by norm_num
theorem hc1561229 : (K28Cubic.c1 : ZMod 561229) ≠ 0 := by decide
theorem hpExp561229 : ¬ 561229 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 561229 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp561251 : Nat.Prime 561251 := by norm_num
theorem hc1561251 : (K28Cubic.c1 : ZMod 561251) ≠ 0 := by decide
theorem hpExp561251 : ¬ 561251 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 561251 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp561277 : Nat.Prime 561277 := by norm_num
theorem hc1561277 : (K28Cubic.c1 : ZMod 561277) ≠ 0 := by decide
theorem hpExp561277 : ¬ 561277 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 561277 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp561307 : Nat.Prime 561307 := by norm_num
theorem hc1561307 : (K28Cubic.c1 : ZMod 561307) ≠ 0 := by decide
theorem hpExp561307 : ¬ 561307 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 561307 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp561313 : Nat.Prime 561313 := by norm_num
theorem hc1561313 : (K28Cubic.c1 : ZMod 561313) ≠ 0 := by decide
theorem hpExp561313 : ¬ 561313 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 561313 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp561343 : Nat.Prime 561343 := by norm_num
theorem hc1561343 : (K28Cubic.c1 : ZMod 561343) ≠ 0 := by decide
theorem hpExp561343 : ¬ 561343 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 561343 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp561347 : Nat.Prime 561347 := by norm_num
theorem hc1561347 : (K28Cubic.c1 : ZMod 561347) ≠ 0 := by decide
theorem hpExp561347 : ¬ 561347 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 561347 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp561373 : Nat.Prime 561373 := by norm_num
theorem hc1561373 : (K28Cubic.c1 : ZMod 561373) ≠ 0 := by decide
theorem hpExp561373 : ¬ 561373 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 561373 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp561377 : Nat.Prime 561377 := by norm_num
theorem hc1561377 : (K28Cubic.c1 : ZMod 561377) ≠ 0 := by decide
theorem hpExp561377 : ¬ 561377 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 561377 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp561389 : Nat.Prime 561389 := by norm_num
theorem hc1561389 : (K28Cubic.c1 : ZMod 561389) ≠ 0 := by decide
theorem hpExp561389 : ¬ 561389 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 561389 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp561409 : Nat.Prime 561409 := by norm_num
theorem hc1561409 : (K28Cubic.c1 : ZMod 561409) ≠ 0 := by decide
theorem hpExp561409 : ¬ 561409 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 561409 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp561419 : Nat.Prime 561419 := by norm_num
theorem hc1561419 : (K28Cubic.c1 : ZMod 561419) ≠ 0 := by decide
theorem hpExp561419 : ¬ 561419 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 561419 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp561521 : Nat.Prime 561521 := by norm_num
theorem hc1561521 : (K28Cubic.c1 : ZMod 561521) ≠ 0 := by decide
theorem hpExp561521 : ¬ 561521 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 561521 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp561529 : Nat.Prime 561529 := by norm_num
theorem hc1561529 : (K28Cubic.c1 : ZMod 561529) ≠ 0 := by decide
theorem hpExp561529 : ¬ 561529 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 561529 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp561551 : Nat.Prime 561551 := by norm_num
theorem hc1561551 : (K28Cubic.c1 : ZMod 561551) ≠ 0 := by decide
theorem hpExp561551 : ¬ 561551 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 561551 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp561559 : Nat.Prime 561559 := by norm_num
theorem hc1561559 : (K28Cubic.c1 : ZMod 561559) ≠ 0 := by decide
theorem hpExp561559 : ¬ 561559 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 561559 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp561703 : Nat.Prime 561703 := by norm_num
theorem hc1561703 : (K28Cubic.c1 : ZMod 561703) ≠ 0 := by decide
theorem hpExp561703 : ¬ 561703 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 561703 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp561713 : Nat.Prime 561713 := by norm_num
theorem hc1561713 : (K28Cubic.c1 : ZMod 561713) ≠ 0 := by decide
theorem hpExp561713 : ¬ 561713 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 561713 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp561761 : Nat.Prime 561761 := by norm_num
theorem hc1561761 : (K28Cubic.c1 : ZMod 561761) ≠ 0 := by decide
theorem hpExp561761 : ¬ 561761 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 561761 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block45824

/-- Raw-root certificates 45824 through 46079; original columns are stored explicitly. -/
def cert45824 : Fin 256 → RootCert := ![
  { original := ⟨45841, by norm_num⟩, p := 558473, hp := Block45824.hp558473, r := 442604, t := 267495, hrt := by decide, hc1 := Block45824.hc1558473, hpExp := Block45824.hpExp558473, ht := by decide },
  { original := ⟨45842, by norm_num⟩, p := 558479, hp := Block45824.hp558479, r := 239368, t := 491705, hrt := by decide, hc1 := Block45824.hc1558479, hpExp := Block45824.hpExp558479, ht := by decide },
  { original := ⟨45843, by norm_num⟩, p := 558491, hp := Block45824.hp558491, r := 350927, t := 318223, hrt := by decide, hc1 := Block45824.hc1558491, hpExp := Block45824.hpExp558491, ht := by decide },
  { original := ⟨45844, by norm_num⟩, p := 558497, hp := Block45824.hp558497, r := 358059, t := 550501, hrt := by decide, hc1 := Block45824.hc1558497, hpExp := Block45824.hpExp558497, ht := by decide },
  { original := ⟨45845, by norm_num⟩, p := 558521, hp := Block45824.hp558521, r := 253212, t := 264665, hrt := by decide, hc1 := Block45824.hc1558521, hpExp := Block45824.hpExp558521, ht := by decide },
  { original := ⟨45846, by norm_num⟩, p := 558529, hp := Block45824.hp558529, r := 319239, t := 320129, hrt := by decide, hc1 := Block45824.hc1558529, hpExp := Block45824.hpExp558529, ht := by decide },
  { original := ⟨45847, by norm_num⟩, p := 558533, hp := Block45824.hp558533, r := 531502, t := 319819, hrt := by decide, hc1 := Block45824.hc1558533, hpExp := Block45824.hpExp558533, ht := by decide },
  { original := ⟨45848, by norm_num⟩, p := 558539, hp := Block45824.hp558539, r := 526866, t := 317331, hrt := by decide, hc1 := Block45824.hc1558539, hpExp := Block45824.hpExp558539, ht := by decide },
  { original := ⟨45849, by norm_num⟩, p := 558541, hp := Block45824.hp558541, r := 108530, t := 163773, hrt := by decide, hc1 := Block45824.hc1558541, hpExp := Block45824.hpExp558541, ht := by decide },
  { original := ⟨45850, by norm_num⟩, p := 558541, hp := Block45824.hp558541, r := 147541, t := 283908, hrt := by decide, hc1 := Block45824.hc1558541, hpExp := Block45824.hpExp558541, ht := by decide },
  { original := ⟨45851, by norm_num⟩, p := 558541, hp := Block45824.hp558541, r := 211778, t := 110860, hrt := by decide, hc1 := Block45824.hc1558541, hpExp := Block45824.hpExp558541, ht := by decide },
  { original := ⟨45852, by norm_num⟩, p := 558583, hp := Block45824.hp558583, r := 390602, t := 548721, hrt := by decide, hc1 := Block45824.hc1558583, hpExp := Block45824.hpExp558583, ht := by decide },
  { original := ⟨45853, by norm_num⟩, p := 558587, hp := Block45824.hp558587, r := 272644, t := 314809, hrt := by decide, hc1 := Block45824.hc1558587, hpExp := Block45824.hpExp558587, ht := by decide },
  { original := ⟨45854, by norm_num⟩, p := 558599, hp := Block45824.hp558599, r := 291484, t := 407833, hrt := by decide, hc1 := Block45824.hc1558599, hpExp := Block45824.hpExp558599, ht := by decide },
  { original := ⟨45855, by norm_num⟩, p := 558611, hp := Block45824.hp558611, r := 425223, t := 548738, hrt := by decide, hc1 := Block45824.hc1558611, hpExp := Block45824.hpExp558611, ht := by decide },
  { original := ⟨45856, by norm_num⟩, p := 558643, hp := Block45824.hp558643, r := 157928, t := 13245, hrt := by decide, hc1 := Block45824.hc1558643, hpExp := Block45824.hpExp558643, ht := by decide },
  { original := ⟨45857, by norm_num⟩, p := 558661, hp := Block45824.hp558661, r := 410378, t := 84302, hrt := by decide, hc1 := Block45824.hc1558661, hpExp := Block45824.hpExp558661, ht := by decide },
  { original := ⟨45858, by norm_num⟩, p := 558683, hp := Block45824.hp558683, r := 536501, t := 352019, hrt := by decide, hc1 := Block45824.hc1558683, hpExp := Block45824.hpExp558683, ht := by decide },
  { original := ⟨45859, by norm_num⟩, p := 558703, hp := Block45824.hp558703, r := 390617, t := 494763, hrt := by decide, hc1 := Block45824.hc1558703, hpExp := Block45824.hpExp558703, ht := by decide },
  { original := ⟨45860, by norm_num⟩, p := 558721, hp := Block45824.hp558721, r := 483959, t := 6058, hrt := by decide, hc1 := Block45824.hc1558721, hpExp := Block45824.hpExp558721, ht := by decide },
  { original := ⟨45861, by norm_num⟩, p := 558731, hp := Block45824.hp558731, r := 256175, t := 305820, hrt := by decide, hc1 := Block45824.hc1558731, hpExp := Block45824.hpExp558731, ht := by decide },
  { original := ⟨45862, by norm_num⟩, p := 558757, hp := Block45824.hp558757, r := 541472, t := 519801, hrt := by decide, hc1 := Block45824.hc1558757, hpExp := Block45824.hpExp558757, ht := by decide },
  { original := ⟨45863, by norm_num⟩, p := 558787, hp := Block45824.hp558787, r := 213686, t := 282519, hrt := by decide, hc1 := Block45824.hc1558787, hpExp := Block45824.hpExp558787, ht := by decide },
  { original := ⟨45864, by norm_num⟩, p := 558791, hp := Block45824.hp558791, r := 242858, t := 386172, hrt := by decide, hc1 := Block45824.hc1558791, hpExp := Block45824.hpExp558791, ht := by decide },
  { original := ⟨45865, by norm_num⟩, p := 558793, hp := Block45824.hp558793, r := 261079, t := 285115, hrt := by decide, hc1 := Block45824.hc1558793, hpExp := Block45824.hpExp558793, ht := by decide },
  { original := ⟨45866, by norm_num⟩, p := 558827, hp := Block45824.hp558827, r := 542236, t := 15905, hrt := by decide, hc1 := Block45824.hc1558827, hpExp := Block45824.hpExp558827, ht := by decide },
  { original := ⟨45867, by norm_num⟩, p := 558829, hp := Block45824.hp558829, r := 487879, t := 413152, hrt := by decide, hc1 := Block45824.hc1558829, hpExp := Block45824.hpExp558829, ht := by decide },
  { original := ⟨45868, by norm_num⟩, p := 558863, hp := Block45824.hp558863, r := 412963, t := 309271, hrt := by decide, hc1 := Block45824.hc1558863, hpExp := Block45824.hpExp558863, ht := by decide },
  { original := ⟨45869, by norm_num⟩, p := 558869, hp := Block45824.hp558869, r := 296294, t := 514569, hrt := by decide, hc1 := Block45824.hc1558869, hpExp := Block45824.hpExp558869, ht := by decide },
  { original := ⟨45870, by norm_num⟩, p := 558881, hp := Block45824.hp558881, r := 124222, t := 79859, hrt := by decide, hc1 := Block45824.hc1558881, hpExp := Block45824.hpExp558881, ht := by decide },
  { original := ⟨45871, by norm_num⟩, p := 558893, hp := Block45824.hp558893, r := 86937, t := 68407, hrt := by decide, hc1 := Block45824.hc1558893, hpExp := Block45824.hpExp558893, ht := by decide },
  { original := ⟨45872, by norm_num⟩, p := 558931, hp := Block45824.hp558931, r := 120810, t := 385191, hrt := by decide, hc1 := Block45824.hc1558931, hpExp := Block45824.hpExp558931, ht := by decide },
  { original := ⟨45873, by norm_num⟩, p := 558931, hp := Block45824.hp558931, r := 135232, t := 508777, hrt := by decide, hc1 := Block45824.hc1558931, hpExp := Block45824.hpExp558931, ht := by decide },
  { original := ⟨45874, by norm_num⟩, p := 558931, hp := Block45824.hp558931, r := 347990, t := 223894, hrt := by decide, hc1 := Block45824.hc1558931, hpExp := Block45824.hpExp558931, ht := by decide },
  { original := ⟨45875, by norm_num⟩, p := 558947, hp := Block45824.hp558947, r := 186995, t := 64207, hrt := by decide, hc1 := Block45824.hc1558947, hpExp := Block45824.hpExp558947, ht := by decide },
  { original := ⟨45876, by norm_num⟩, p := 558947, hp := Block45824.hp558947, r := 469541, t := 140722, hrt := by decide, hc1 := Block45824.hc1558947, hpExp := Block45824.hpExp558947, ht := by decide },
  { original := ⟨45877, by norm_num⟩, p := 558947, hp := Block45824.hp558947, r := 476645, t := 354018, hrt := by decide, hc1 := Block45824.hc1558947, hpExp := Block45824.hpExp558947, ht := by decide },
  { original := ⟨45878, by norm_num⟩, p := 559001, hp := Block45824.hp559001, r := 275520, t := 544608, hrt := by decide, hc1 := Block45824.hc1559001, hpExp := Block45824.hpExp559001, ht := by decide },
  { original := ⟨45879, by norm_num⟩, p := 559049, hp := Block45824.hp559049, r := 56013, t := 188602, hrt := by decide, hc1 := Block45824.hc1559049, hpExp := Block45824.hpExp559049, ht := by decide },
  { original := ⟨45880, by norm_num⟩, p := 559049, hp := Block45824.hp559049, r := 283585, t := 239202, hrt := by decide, hc1 := Block45824.hc1559049, hpExp := Block45824.hpExp559049, ht := by decide },
  { original := ⟨45881, by norm_num⟩, p := 559049, hp := Block45824.hp559049, r := 346008, t := 131245, hrt := by decide, hc1 := Block45824.hc1559049, hpExp := Block45824.hpExp559049, ht := by decide },
  { original := ⟨45882, by norm_num⟩, p := 559051, hp := Block45824.hp559051, r := 70751, t := 367274, hrt := by decide, hc1 := Block45824.hc1559051, hpExp := Block45824.hpExp559051, ht := by decide },
  { original := ⟨45883, by norm_num⟩, p := 559067, hp := Block45824.hp559067, r := 426573, t := 61359, hrt := by decide, hc1 := Block45824.hc1559067, hpExp := Block45824.hpExp559067, ht := by decide },
  { original := ⟨45884, by norm_num⟩, p := 559093, hp := Block45824.hp559093, r := 449239, t := 390852, hrt := by decide, hc1 := Block45824.hc1559093, hpExp := Block45824.hpExp559093, ht := by decide },
  { original := ⟨45885, by norm_num⟩, p := 559099, hp := Block45824.hp559099, r := 33914, t := 414114, hrt := by decide, hc1 := Block45824.hc1559099, hpExp := Block45824.hpExp559099, ht := by decide },
  { original := ⟨45886, by norm_num⟩, p := 559123, hp := Block45824.hp559123, r := 24201, t := 328031, hrt := by decide, hc1 := Block45824.hc1559123, hpExp := Block45824.hpExp559123, ht := by decide },
  { original := ⟨45887, by norm_num⟩, p := 559123, hp := Block45824.hp559123, r := 269779, t := 200490, hrt := by decide, hc1 := Block45824.hc1559123, hpExp := Block45824.hpExp559123, ht := by decide },
  { original := ⟨45888, by norm_num⟩, p := 559123, hp := Block45824.hp559123, r := 270569, t := 30602, hrt := by decide, hc1 := Block45824.hc1559123, hpExp := Block45824.hpExp559123, ht := by decide },
  { original := ⟨45889, by norm_num⟩, p := 559133, hp := Block45824.hp559133, r := 417274, t := 22099, hrt := by decide, hc1 := Block45824.hc1559133, hpExp := Block45824.hpExp559133, ht := by decide },
  { original := ⟨45890, by norm_num⟩, p := 559157, hp := Block45824.hp559157, r := 31086, t := 465708, hrt := by decide, hc1 := Block45824.hc1559157, hpExp := Block45824.hpExp559157, ht := by decide },
  { original := ⟨45891, by norm_num⟩, p := 559157, hp := Block45824.hp559157, r := 34816, t := 236195, hrt := by decide, hc1 := Block45824.hc1559157, hpExp := Block45824.hpExp559157, ht := by decide },
  { original := ⟨45892, by norm_num⟩, p := 559157, hp := Block45824.hp559157, r := 543605, t := 416411, hrt := by decide, hc1 := Block45824.hc1559157, hpExp := Block45824.hpExp559157, ht := by decide },
  { original := ⟨45893, by norm_num⟩, p := 559177, hp := Block45824.hp559177, r := 293751, t := 50042, hrt := by decide, hc1 := Block45824.hc1559177, hpExp := Block45824.hpExp559177, ht := by decide },
  { original := ⟨45894, by norm_num⟩, p := 559183, hp := Block45824.hp559183, r := 100100, t := 18870, hrt := by decide, hc1 := Block45824.hc1559183, hpExp := Block45824.hpExp559183, ht := by decide },
  { original := ⟨45895, by norm_num⟩, p := 559183, hp := Block45824.hp559183, r := 340173, t := 346752, hrt := by decide, hc1 := Block45824.hc1559183, hpExp := Block45824.hpExp559183, ht := by decide },
  { original := ⟨45896, by norm_num⟩, p := 559183, hp := Block45824.hp559183, r := 368500, t := 193561, hrt := by decide, hc1 := Block45824.hc1559183, hpExp := Block45824.hpExp559183, ht := by decide },
  { original := ⟨45897, by norm_num⟩, p := 559211, hp := Block45824.hp559211, r := 123463, t := 287875, hrt := by decide, hc1 := Block45824.hc1559211, hpExp := Block45824.hpExp559211, ht := by decide },
  { original := ⟨45898, by norm_num⟩, p := 559211, hp := Block45824.hp559211, r := 139304, t := 459270, hrt := by decide, hc1 := Block45824.hc1559211, hpExp := Block45824.hpExp559211, ht := by decide },
  { original := ⟨45899, by norm_num⟩, p := 559211, hp := Block45824.hp559211, r := 438332, t := 371277, hrt := by decide, hc1 := Block45824.hc1559211, hpExp := Block45824.hpExp559211, ht := by decide },
  { original := ⟨45900, by norm_num⟩, p := 559213, hp := Block45824.hp559213, r := 437977, t := 546912, hrt := by decide, hc1 := Block45824.hc1559213, hpExp := Block45824.hpExp559213, ht := by decide },
  { original := ⟨45901, by norm_num⟩, p := 559217, hp := Block45824.hp559217, r := 397014, t := 407946, hrt := by decide, hc1 := Block45824.hc1559217, hpExp := Block45824.hpExp559217, ht := by decide },
  { original := ⟨45902, by norm_num⟩, p := 559231, hp := Block45824.hp559231, r := 246263, t := 465645, hrt := by decide, hc1 := Block45824.hc1559231, hpExp := Block45824.hpExp559231, ht := by decide },
  { original := ⟨45903, by norm_num⟩, p := 559243, hp := Block45824.hp559243, r := 62136, t := 78753, hrt := by decide, hc1 := Block45824.hc1559243, hpExp := Block45824.hpExp559243, ht := by decide },
  { original := ⟨45904, by norm_num⟩, p := 559259, hp := Block45824.hp559259, r := 70691, t := 349836, hrt := by decide, hc1 := Block45824.hc1559259, hpExp := Block45824.hpExp559259, ht := by decide },
  { original := ⟨45905, by norm_num⟩, p := 559297, hp := Block45824.hp559297, r := 207919, t := 162176, hrt := by decide, hc1 := Block45824.hc1559297, hpExp := Block45824.hpExp559297, ht := by decide },
  { original := ⟨45906, by norm_num⟩, p := 559319, hp := Block45824.hp559319, r := 34533, t := 10357, hrt := by decide, hc1 := Block45824.hc1559319, hpExp := Block45824.hpExp559319, ht := by decide },
  { original := ⟨45907, by norm_num⟩, p := 559319, hp := Block45824.hp559319, r := 254567, t := 135873, hrt := by decide, hc1 := Block45824.hc1559319, hpExp := Block45824.hpExp559319, ht := by decide },
  { original := ⟨45908, by norm_num⟩, p := 559319, hp := Block45824.hp559319, r := 315633, t := 413089, hrt := by decide, hc1 := Block45824.hc1559319, hpExp := Block45824.hpExp559319, ht := by decide },
  { original := ⟨45909, by norm_num⟩, p := 559343, hp := Block45824.hp559343, r := 115964, t := 403250, hrt := by decide, hc1 := Block45824.hc1559343, hpExp := Block45824.hpExp559343, ht := by decide },
  { original := ⟨45910, by norm_num⟩, p := 559357, hp := Block45824.hp559357, r := 146310, t := 340950, hrt := by decide, hc1 := Block45824.hc1559357, hpExp := Block45824.hpExp559357, ht := by decide },
  { original := ⟨45911, by norm_num⟩, p := 559367, hp := Block45824.hp559367, r := 452641, t := 6106, hrt := by decide, hc1 := Block45824.hc1559367, hpExp := Block45824.hpExp559367, ht := by decide },
  { original := ⟨45912, by norm_num⟩, p := 559369, hp := Block45824.hp559369, r := 496677, t := 468800, hrt := by decide, hc1 := Block45824.hc1559369, hpExp := Block45824.hpExp559369, ht := by decide },
  { original := ⟨45913, by norm_num⟩, p := 559397, hp := Block45824.hp559397, r := 505506, t := 446820, hrt := by decide, hc1 := Block45824.hc1559397, hpExp := Block45824.hpExp559397, ht := by decide },
  { original := ⟨45914, by norm_num⟩, p := 559421, hp := Block45824.hp559421, r := 285385, t := 265610, hrt := by decide, hc1 := Block45824.hc1559421, hpExp := Block45824.hpExp559421, ht := by decide },
  { original := ⟨45915, by norm_num⟩, p := 559421, hp := Block45824.hp559421, r := 333348, t := 349475, hrt := by decide, hc1 := Block45824.hc1559421, hpExp := Block45824.hpExp559421, ht := by decide },
  { original := ⟨45916, by norm_num⟩, p := 559421, hp := Block45824.hp559421, r := 440187, t := 503757, hrt := by decide, hc1 := Block45824.hc1559421, hpExp := Block45824.hpExp559421, ht := by decide },
  { original := ⟨45917, by norm_num⟩, p := 559451, hp := Block45824.hp559451, r := 303679, t := 216348, hrt := by decide, hc1 := Block45824.hc1559451, hpExp := Block45824.hpExp559451, ht := by decide },
  { original := ⟨45918, by norm_num⟩, p := 559459, hp := Block45824.hp559459, r := 390200, t := 350875, hrt := by decide, hc1 := Block45824.hc1559459, hpExp := Block45824.hpExp559459, ht := by decide },
  { original := ⟨45919, by norm_num⟩, p := 559469, hp := Block45824.hp559469, r := 462809, t := 527234, hrt := by decide, hc1 := Block45824.hc1559469, hpExp := Block45824.hpExp559469, ht := by decide },
  { original := ⟨45920, by norm_num⟩, p := 559513, hp := Block45824.hp559513, r := 379960, t := 345337, hrt := by decide, hc1 := Block45824.hc1559513, hpExp := Block45824.hpExp559513, ht := by decide },
  { original := ⟨45921, by norm_num⟩, p := 559541, hp := Block45824.hp559541, r := 224990, t := 179150, hrt := by decide, hc1 := Block45824.hc1559541, hpExp := Block45824.hpExp559541, ht := by decide },
  { original := ⟨45922, by norm_num⟩, p := 559541, hp := Block45824.hp559541, r := 339754, t := 137931, hrt := by decide, hc1 := Block45824.hc1559541, hpExp := Block45824.hpExp559541, ht := by decide },
  { original := ⟨45923, by norm_num⟩, p := 559541, hp := Block45824.hp559541, r := 489779, t := 242460, hrt := by decide, hc1 := Block45824.hc1559541, hpExp := Block45824.hpExp559541, ht := by decide },
  { original := ⟨45924, by norm_num⟩, p := 559547, hp := Block45824.hp559547, r := 88028, t := 178481, hrt := by decide, hc1 := Block45824.hc1559547, hpExp := Block45824.hpExp559547, ht := by decide },
  { original := ⟨45925, by norm_num⟩, p := 559547, hp := Block45824.hp559547, r := 329497, t := 420595, hrt := by decide, hc1 := Block45824.hc1559547, hpExp := Block45824.hpExp559547, ht := by decide },
  { original := ⟨45926, by norm_num⟩, p := 559547, hp := Block45824.hp559547, r := 554071, t := 520018, hrt := by decide, hc1 := Block45824.hc1559547, hpExp := Block45824.hpExp559547, ht := by decide },
  { original := ⟨45927, by norm_num⟩, p := 559561, hp := Block45824.hp559561, r := 136040, t := 329660, hrt := by decide, hc1 := Block45824.hc1559561, hpExp := Block45824.hpExp559561, ht := by decide },
  { original := ⟨45928, by norm_num⟩, p := 559583, hp := Block45824.hp559583, r := 76744, t := 160657, hrt := by decide, hc1 := Block45824.hc1559583, hpExp := Block45824.hpExp559583, ht := by decide },
  { original := ⟨45929, by norm_num⟩, p := 559591, hp := Block45824.hp559591, r := 316118, t := 519503, hrt := by decide, hc1 := Block45824.hc1559591, hpExp := Block45824.hpExp559591, ht := by decide },
  { original := ⟨45930, by norm_num⟩, p := 559597, hp := Block45824.hp559597, r := 254001, t := 383312, hrt := by decide, hc1 := Block45824.hc1559597, hpExp := Block45824.hpExp559597, ht := by decide },
  { original := ⟨45931, by norm_num⟩, p := 559673, hp := Block45824.hp559673, r := 423225, t := 122944, hrt := by decide, hc1 := Block45824.hc1559673, hpExp := Block45824.hpExp559673, ht := by decide },
  { original := ⟨45932, by norm_num⟩, p := 559679, hp := Block45824.hp559679, r := 15343, t := 56909, hrt := by decide, hc1 := Block45824.hc1559679, hpExp := Block45824.hpExp559679, ht := by decide },
  { original := ⟨45933, by norm_num⟩, p := 559687, hp := Block45824.hp559687, r := 393573, t := 31801, hrt := by decide, hc1 := Block45824.hc1559687, hpExp := Block45824.hpExp559687, ht := by decide },
  { original := ⟨45934, by norm_num⟩, p := 559709, hp := Block45824.hp559709, r := 251932, t := 483510, hrt := by decide, hc1 := Block45824.hc1559709, hpExp := Block45824.hpExp559709, ht := by decide },
  { original := ⟨45935, by norm_num⟩, p := 559709, hp := Block45824.hp559709, r := 334078, t := 101384, hrt := by decide, hc1 := Block45824.hc1559709, hpExp := Block45824.hpExp559709, ht := by decide },
  { original := ⟨45936, by norm_num⟩, p := 559709, hp := Block45824.hp559709, r := 464661, t := 534524, hrt := by decide, hc1 := Block45824.hc1559709, hpExp := Block45824.hpExp559709, ht := by decide },
  { original := ⟨45937, by norm_num⟩, p := 559739, hp := Block45824.hp559739, r := 121145, t := 464879, hrt := by decide, hc1 := Block45824.hc1559739, hpExp := Block45824.hpExp559739, ht := by decide },
  { original := ⟨45938, by norm_num⟩, p := 559739, hp := Block45824.hp559739, r := 209595, t := 528974, hrt := by decide, hc1 := Block45824.hc1559739, hpExp := Block45824.hpExp559739, ht := by decide },
  { original := ⟨45939, by norm_num⟩, p := 559739, hp := Block45824.hp559739, r := 507413, t := 125625, hrt := by decide, hc1 := Block45824.hc1559739, hpExp := Block45824.hpExp559739, ht := by decide },
  { original := ⟨45940, by norm_num⟩, p := 559747, hp := Block45824.hp559747, r := 23256, t := 210464, hrt := by decide, hc1 := Block45824.hc1559747, hpExp := Block45824.hpExp559747, ht := by decide },
  { original := ⟨45941, by norm_num⟩, p := 559747, hp := Block45824.hp559747, r := 409073, t := 248158, hrt := by decide, hc1 := Block45824.hc1559747, hpExp := Block45824.hpExp559747, ht := by decide },
  { original := ⟨45942, by norm_num⟩, p := 559747, hp := Block45824.hp559747, r := 421896, t := 101125, hrt := by decide, hc1 := Block45824.hc1559747, hpExp := Block45824.hpExp559747, ht := by decide },
  { original := ⟨45943, by norm_num⟩, p := 559777, hp := Block45824.hp559777, r := 365136, t := 362867, hrt := by decide, hc1 := Block45824.hc1559777, hpExp := Block45824.hpExp559777, ht := by decide },
  { original := ⟨45944, by norm_num⟩, p := 559781, hp := Block45824.hp559781, r := 392938, t := 102200, hrt := by decide, hc1 := Block45824.hc1559781, hpExp := Block45824.hpExp559781, ht := by decide },
  { original := ⟨45945, by norm_num⟩, p := 559799, hp := Block45824.hp559799, r := 328273, t := 254882, hrt := by decide, hc1 := Block45824.hc1559799, hpExp := Block45824.hpExp559799, ht := by decide },
  { original := ⟨45946, by norm_num⟩, p := 559813, hp := Block45824.hp559813, r := 159562, t := 127668, hrt := by decide, hc1 := Block45824.hc1559813, hpExp := Block45824.hpExp559813, ht := by decide },
  { original := ⟨45947, by norm_num⟩, p := 559813, hp := Block45824.hp559813, r := 400850, t := 224383, hrt := by decide, hc1 := Block45824.hc1559813, hpExp := Block45824.hpExp559813, ht := by decide },
  { original := ⟨45948, by norm_num⟩, p := 559813, hp := Block45824.hp559813, r := 547045, t := 207762, hrt := by decide, hc1 := Block45824.hc1559813, hpExp := Block45824.hpExp559813, ht := by decide },
  { original := ⟨45949, by norm_num⟩, p := 559841, hp := Block45824.hp559841, r := 182144, t := 227769, hrt := by decide, hc1 := Block45824.hc1559841, hpExp := Block45824.hpExp559841, ht := by decide },
  { original := ⟨45950, by norm_num⟩, p := 559849, hp := Block45824.hp559849, r := 159203, t := 396617, hrt := by decide, hc1 := Block45824.hc1559849, hpExp := Block45824.hpExp559849, ht := by decide },
  { original := ⟨45951, by norm_num⟩, p := 559859, hp := Block45824.hp559859, r := 25646, t := 514741, hrt := by decide, hc1 := Block45824.hc1559859, hpExp := Block45824.hpExp559859, ht := by decide },
  { original := ⟨45952, by norm_num⟩, p := 559859, hp := Block45824.hp559859, r := 68347, t := 85157, hrt := by decide, hc1 := Block45824.hc1559859, hpExp := Block45824.hpExp559859, ht := by decide },
  { original := ⟨45953, by norm_num⟩, p := 559859, hp := Block45824.hp559859, r := 510111, t := 519820, hrt := by decide, hc1 := Block45824.hc1559859, hpExp := Block45824.hpExp559859, ht := by decide },
  { original := ⟨45954, by norm_num⟩, p := 559883, hp := Block45824.hp559883, r := 58405, t := 223749, hrt := by decide, hc1 := Block45824.hc1559883, hpExp := Block45824.hpExp559883, ht := by decide },
  { original := ⟨45955, by norm_num⟩, p := 559901, hp := Block45824.hp559901, r := 236255, t := 482387, hrt := by decide, hc1 := Block45824.hc1559901, hpExp := Block45824.hpExp559901, ht := by decide },
  { original := ⟨45956, by norm_num⟩, p := 559907, hp := Block45824.hp559907, r := 218427, t := 316776, hrt := by decide, hc1 := Block45824.hc1559907, hpExp := Block45824.hpExp559907, ht := by decide },
  { original := ⟨45957, by norm_num⟩, p := 559939, hp := Block45824.hp559939, r := 393051, t := 92139, hrt := by decide, hc1 := Block45824.hc1559939, hpExp := Block45824.hpExp559939, ht := by decide },
  { original := ⟨45958, by norm_num⟩, p := 560017, hp := Block45824.hp560017, r := 403333, t := 527547, hrt := by decide, hc1 := Block45824.hc1560017, hpExp := Block45824.hpExp560017, ht := by decide },
  { original := ⟨45959, by norm_num⟩, p := 560029, hp := Block45824.hp560029, r := 430817, t := 196172, hrt := by decide, hc1 := Block45824.hc1560029, hpExp := Block45824.hpExp560029, ht := by decide },
  { original := ⟨45960, by norm_num⟩, p := 560039, hp := Block45824.hp560039, r := 412137, t := 416068, hrt := by decide, hc1 := Block45824.hc1560039, hpExp := Block45824.hpExp560039, ht := by decide },
  { original := ⟨45961, by norm_num⟩, p := 560047, hp := Block45824.hp560047, r := 24148, t := 99986, hrt := by decide, hc1 := Block45824.hc1560047, hpExp := Block45824.hpExp560047, ht := by decide },
  { original := ⟨45962, by norm_num⟩, p := 560081, hp := Block45824.hp560081, r := 58733, t := 350683, hrt := by decide, hc1 := Block45824.hc1560081, hpExp := Block45824.hpExp560081, ht := by decide },
  { original := ⟨45963, by norm_num⟩, p := 560089, hp := Block45824.hp560089, r := 348493, t := 171003, hrt := by decide, hc1 := Block45824.hc1560089, hpExp := Block45824.hpExp560089, ht := by decide },
  { original := ⟨45964, by norm_num⟩, p := 560093, hp := Block45824.hp560093, r := 96865, t := 459302, hrt := by decide, hc1 := Block45824.hc1560093, hpExp := Block45824.hpExp560093, ht := by decide },
  { original := ⟨45965, by norm_num⟩, p := 560093, hp := Block45824.hp560093, r := 98591, t := 530955, hrt := by decide, hc1 := Block45824.hc1560093, hpExp := Block45824.hpExp560093, ht := by decide },
  { original := ⟨45966, by norm_num⟩, p := 560093, hp := Block45824.hp560093, r := 346305, t := 129929, hrt := by decide, hc1 := Block45824.hc1560093, hpExp := Block45824.hpExp560093, ht := by decide },
  { original := ⟨45967, by norm_num⟩, p := 560107, hp := Block45824.hp560107, r := 180048, t := 54379, hrt := by decide, hc1 := Block45824.hc1560107, hpExp := Block45824.hpExp560107, ht := by decide },
  { original := ⟨45968, by norm_num⟩, p := 560117, hp := Block45824.hp560117, r := 369541, t := 38465, hrt := by decide, hc1 := Block45824.hc1560117, hpExp := Block45824.hpExp560117, ht := by decide },
  { original := ⟨45969, by norm_num⟩, p := 560123, hp := Block45824.hp560123, r := 430939, t := 68524, hrt := by decide, hc1 := Block45824.hc1560123, hpExp := Block45824.hpExp560123, ht := by decide },
  { original := ⟨45970, by norm_num⟩, p := 560137, hp := Block45824.hp560137, r := 202055, t := 102428, hrt := by decide, hc1 := Block45824.hc1560137, hpExp := Block45824.hpExp560137, ht := by decide },
  { original := ⟨45971, by norm_num⟩, p := 560159, hp := Block45824.hp560159, r := 108810, t := 35316, hrt := by decide, hc1 := Block45824.hc1560159, hpExp := Block45824.hpExp560159, ht := by decide },
  { original := ⟨45972, by norm_num⟩, p := 560171, hp := Block45824.hp560171, r := 156210, t := 430461, hrt := by decide, hc1 := Block45824.hc1560171, hpExp := Block45824.hpExp560171, ht := by decide },
  { original := ⟨45973, by norm_num⟩, p := 560171, hp := Block45824.hp560171, r := 172320, t := 492600, hrt := by decide, hc1 := Block45824.hc1560171, hpExp := Block45824.hpExp560171, ht := by decide },
  { original := ⟨45974, by norm_num⟩, p := 560171, hp := Block45824.hp560171, r := 298914, t := 197281, hrt := by decide, hc1 := Block45824.hc1560171, hpExp := Block45824.hpExp560171, ht := by decide },
  { original := ⟨45975, by norm_num⟩, p := 560179, hp := Block45824.hp560179, r := 118564, t := 84865, hrt := by decide, hc1 := Block45824.hc1560179, hpExp := Block45824.hpExp560179, ht := by decide },
  { original := ⟨45976, by norm_num⟩, p := 560191, hp := Block45824.hp560191, r := 530486, t := 405531, hrt := by decide, hc1 := Block45824.hc1560191, hpExp := Block45824.hpExp560191, ht := by decide },
  { original := ⟨45977, by norm_num⟩, p := 560213, hp := Block45824.hp560213, r := 25204, t := 261243, hrt := by decide, hc1 := Block45824.hc1560213, hpExp := Block45824.hpExp560213, ht := by decide },
  { original := ⟨45978, by norm_num⟩, p := 560227, hp := Block45824.hp560227, r := 315211, t := 7099, hrt := by decide, hc1 := Block45824.hc1560227, hpExp := Block45824.hpExp560227, ht := by decide },
  { original := ⟨45979, by norm_num⟩, p := 560233, hp := Block45824.hp560233, r := 465185, t := 140148, hrt := by decide, hc1 := Block45824.hc1560233, hpExp := Block45824.hpExp560233, ht := by decide },
  { original := ⟨45980, by norm_num⟩, p := 560237, hp := Block45824.hp560237, r := 271299, t := 55957, hrt := by decide, hc1 := Block45824.hc1560237, hpExp := Block45824.hpExp560237, ht := by decide },
  { original := ⟨45981, by norm_num⟩, p := 560239, hp := Block45824.hp560239, r := 64205, t := 45418, hrt := by decide, hc1 := Block45824.hc1560239, hpExp := Block45824.hpExp560239, ht := by decide },
  { original := ⟨45982, by norm_num⟩, p := 560239, hp := Block45824.hp560239, r := 152904, t := 31206, hrt := by decide, hc1 := Block45824.hc1560239, hpExp := Block45824.hpExp560239, ht := by decide },
  { original := ⟨45983, by norm_num⟩, p := 560239, hp := Block45824.hp560239, r := 246646, t := 483615, hrt := by decide, hc1 := Block45824.hc1560239, hpExp := Block45824.hpExp560239, ht := by decide },
  { original := ⟨45984, by norm_num⟩, p := 560243, hp := Block45824.hp560243, r := 307573, t := 203069, hrt := by decide, hc1 := Block45824.hc1560243, hpExp := Block45824.hpExp560243, ht := by decide },
  { original := ⟨45985, by norm_num⟩, p := 560281, hp := Block45824.hp560281, r := 97484, t := 158246, hrt := by decide, hc1 := Block45824.hc1560281, hpExp := Block45824.hpExp560281, ht := by decide },
  { original := ⟨45986, by norm_num⟩, p := 560293, hp := Block45824.hp560293, r := 69323, t := 459685, hrt := by decide, hc1 := Block45824.hc1560293, hpExp := Block45824.hpExp560293, ht := by decide },
  { original := ⟨45987, by norm_num⟩, p := 560297, hp := Block45824.hp560297, r := 85823, t := 192983, hrt := by decide, hc1 := Block45824.hc1560297, hpExp := Block45824.hpExp560297, ht := by decide },
  { original := ⟨45988, by norm_num⟩, p := 560297, hp := Block45824.hp560297, r := 236988, t := 320780, hrt := by decide, hc1 := Block45824.hc1560297, hpExp := Block45824.hpExp560297, ht := by decide },
  { original := ⟨45989, by norm_num⟩, p := 560297, hp := Block45824.hp560297, r := 337414, t := 46534, hrt := by decide, hc1 := Block45824.hc1560297, hpExp := Block45824.hpExp560297, ht := by decide },
  { original := ⟨45990, by norm_num⟩, p := 560299, hp := Block45824.hp560299, r := 248711, t := 89478, hrt := by decide, hc1 := Block45824.hc1560299, hpExp := Block45824.hpExp560299, ht := by decide },
  { original := ⟨45991, by norm_num⟩, p := 560299, hp := Block45824.hp560299, r := 323967, t := 46709, hrt := by decide, hc1 := Block45824.hc1560299, hpExp := Block45824.hpExp560299, ht := by decide },
  { original := ⟨45992, by norm_num⟩, p := 560299, hp := Block45824.hp560299, r := 505600, t := 424112, hrt := by decide, hc1 := Block45824.hc1560299, hpExp := Block45824.hpExp560299, ht := by decide },
  { original := ⟨45993, by norm_num⟩, p := 560311, hp := Block45824.hp560311, r := 153184, t := 532894, hrt := by decide, hc1 := Block45824.hc1560311, hpExp := Block45824.hpExp560311, ht := by decide },
  { original := ⟨45994, by norm_num⟩, p := 560317, hp := Block45824.hp560317, r := 242041, t := 311224, hrt := by decide, hc1 := Block45824.hc1560317, hpExp := Block45824.hpExp560317, ht := by decide },
  { original := ⟨45995, by norm_num⟩, p := 560341, hp := Block45824.hp560341, r := 154003, t := 515986, hrt := by decide, hc1 := Block45824.hc1560341, hpExp := Block45824.hpExp560341, ht := by decide },
  { original := ⟨45996, by norm_num⟩, p := 560341, hp := Block45824.hp560341, r := 305067, t := 532980, hrt := by decide, hc1 := Block45824.hc1560341, hpExp := Block45824.hpExp560341, ht := by decide },
  { original := ⟨45997, by norm_num⟩, p := 560341, hp := Block45824.hp560341, r := 346760, t := 71716, hrt := by decide, hc1 := Block45824.hc1560341, hpExp := Block45824.hpExp560341, ht := by decide },
  { original := ⟨45998, by norm_num⟩, p := 560393, hp := Block45824.hp560393, r := 300792, t := 251072, hrt := by decide, hc1 := Block45824.hc1560393, hpExp := Block45824.hpExp560393, ht := by decide },
  { original := ⟨45999, by norm_num⟩, p := 560411, hp := Block45824.hp560411, r := 490124, t := 481611, hrt := by decide, hc1 := Block45824.hc1560411, hpExp := Block45824.hpExp560411, ht := by decide },
  { original := ⟨46000, by norm_num⟩, p := 560447, hp := Block45824.hp560447, r := 488186, t := 158504, hrt := by decide, hc1 := Block45824.hc1560447, hpExp := Block45824.hpExp560447, ht := by decide },
  { original := ⟨46001, by norm_num⟩, p := 560477, hp := Block45824.hp560477, r := 101032, t := 154703, hrt := by decide, hc1 := Block45824.hc1560477, hpExp := Block45824.hpExp560477, ht := by decide },
  { original := ⟨46002, by norm_num⟩, p := 560489, hp := Block45824.hp560489, r := 291090, t := 492601, hrt := by decide, hc1 := Block45824.hc1560489, hpExp := Block45824.hpExp560489, ht := by decide },
  { original := ⟨46003, by norm_num⟩, p := 560491, hp := Block45824.hp560491, r := 298786, t := 27015, hrt := by decide, hc1 := Block45824.hc1560491, hpExp := Block45824.hpExp560491, ht := by decide },
  { original := ⟨46004, by norm_num⟩, p := 560491, hp := Block45824.hp560491, r := 329330, t := 57800, hrt := by decide, hc1 := Block45824.hc1560491, hpExp := Block45824.hpExp560491, ht := by decide },
  { original := ⟨46005, by norm_num⟩, p := 560491, hp := Block45824.hp560491, r := 381641, t := 475676, hrt := by decide, hc1 := Block45824.hc1560491, hpExp := Block45824.hpExp560491, ht := by decide },
  { original := ⟨46006, by norm_num⟩, p := 560503, hp := Block45824.hp560503, r := 62199, t := 46389, hrt := by decide, hc1 := Block45824.hc1560503, hpExp := Block45824.hpExp560503, ht := by decide },
  { original := ⟨46007, by norm_num⟩, p := 560503, hp := Block45824.hp560503, r := 159085, t := 375995, hrt := by decide, hc1 := Block45824.hc1560503, hpExp := Block45824.hpExp560503, ht := by decide },
  { original := ⟨46008, by norm_num⟩, p := 560503, hp := Block45824.hp560503, r := 364338, t := 138119, hrt := by decide, hc1 := Block45824.hc1560503, hpExp := Block45824.hpExp560503, ht := by decide },
  { original := ⟨46009, by norm_num⟩, p := 560531, hp := Block45824.hp560531, r := 441867, t := 182026, hrt := by decide, hc1 := Block45824.hc1560531, hpExp := Block45824.hpExp560531, ht := by decide },
  { original := ⟨46010, by norm_num⟩, p := 560543, hp := Block45824.hp560543, r := 390441, t := 380382, hrt := by decide, hc1 := Block45824.hc1560543, hpExp := Block45824.hpExp560543, ht := by decide },
  { original := ⟨46011, by norm_num⟩, p := 560551, hp := Block45824.hp560551, r := 449122, t := 252222, hrt := by decide, hc1 := Block45824.hc1560551, hpExp := Block45824.hpExp560551, ht := by decide },
  { original := ⟨46012, by norm_num⟩, p := 560561, hp := Block45824.hp560561, r := 38438, t := 186367, hrt := by decide, hc1 := Block45824.hc1560561, hpExp := Block45824.hpExp560561, ht := by decide },
  { original := ⟨46013, by norm_num⟩, p := 560617, hp := Block45824.hp560617, r := 69689, t := 512181, hrt := by decide, hc1 := Block45824.hc1560617, hpExp := Block45824.hpExp560617, ht := by decide },
  { original := ⟨46014, by norm_num⟩, p := 560621, hp := Block45824.hp560621, r := 457143, t := 539835, hrt := by decide, hc1 := Block45824.hc1560621, hpExp := Block45824.hpExp560621, ht := by decide },
  { original := ⟨46015, by norm_num⟩, p := 560639, hp := Block45824.hp560639, r := 218439, t := 307024, hrt := by decide, hc1 := Block45824.hc1560639, hpExp := Block45824.hpExp560639, ht := by decide },
  { original := ⟨46016, by norm_num⟩, p := 560641, hp := Block45824.hp560641, r := 108914, t := 500664, hrt := by decide, hc1 := Block45824.hc1560641, hpExp := Block45824.hpExp560641, ht := by decide },
  { original := ⟨46017, by norm_num⟩, p := 560669, hp := Block45824.hp560669, r := 162125, t := 289443, hrt := by decide, hc1 := Block45824.hc1560669, hpExp := Block45824.hpExp560669, ht := by decide },
  { original := ⟨46018, by norm_num⟩, p := 560689, hp := Block45824.hp560689, r := 54492, t := 365396, hrt := by decide, hc1 := Block45824.hc1560689, hpExp := Block45824.hpExp560689, ht := by decide },
  { original := ⟨46019, by norm_num⟩, p := 560701, hp := Block45824.hp560701, r := 96291, t := 34226, hrt := by decide, hc1 := Block45824.hc1560701, hpExp := Block45824.hpExp560701, ht := by decide },
  { original := ⟨46020, by norm_num⟩, p := 560701, hp := Block45824.hp560701, r := 225805, t := 19405, hrt := by decide, hc1 := Block45824.hc1560701, hpExp := Block45824.hpExp560701, ht := by decide },
  { original := ⟨46021, by norm_num⟩, p := 560701, hp := Block45824.hp560701, r := 522604, t := 507070, hrt := by decide, hc1 := Block45824.hc1560701, hpExp := Block45824.hpExp560701, ht := by decide },
  { original := ⟨46022, by norm_num⟩, p := 560719, hp := Block45824.hp560719, r := 35214, t := 505808, hrt := by decide, hc1 := Block45824.hc1560719, hpExp := Block45824.hpExp560719, ht := by decide },
  { original := ⟨46023, by norm_num⟩, p := 560761, hp := Block45824.hp560761, r := 323011, t := 99485, hrt := by decide, hc1 := Block45824.hc1560761, hpExp := Block45824.hpExp560761, ht := by decide },
  { original := ⟨46024, by norm_num⟩, p := 560767, hp := Block45824.hp560767, r := 131814, t := 345860, hrt := by decide, hc1 := Block45824.hc1560767, hpExp := Block45824.hpExp560767, ht := by decide },
  { original := ⟨46025, by norm_num⟩, p := 560767, hp := Block45824.hp560767, r := 387951, t := 504667, hrt := by decide, hc1 := Block45824.hc1560767, hpExp := Block45824.hpExp560767, ht := by decide },
  { original := ⟨46026, by norm_num⟩, p := 560767, hp := Block45824.hp560767, r := 541057, t := 271007, hrt := by decide, hc1 := Block45824.hc1560767, hpExp := Block45824.hpExp560767, ht := by decide },
  { original := ⟨46027, by norm_num⟩, p := 560771, hp := Block45824.hp560771, r := 236357, t := 540901, hrt := by decide, hc1 := Block45824.hc1560771, hpExp := Block45824.hpExp560771, ht := by decide },
  { original := ⟨46028, by norm_num⟩, p := 560783, hp := Block45824.hp560783, r := 259642, t := 80934, hrt := by decide, hc1 := Block45824.hc1560783, hpExp := Block45824.hpExp560783, ht := by decide },
  { original := ⟨46029, by norm_num⟩, p := 560827, hp := Block45824.hp560827, r := 401922, t := 361467, hrt := by decide, hc1 := Block45824.hc1560827, hpExp := Block45824.hpExp560827, ht := by decide },
  { original := ⟨46030, by norm_num⟩, p := 560837, hp := Block45824.hp560837, r := 12850, t := 300564, hrt := by decide, hc1 := Block45824.hc1560837, hpExp := Block45824.hpExp560837, ht := by decide },
  { original := ⟨46031, by norm_num⟩, p := 560869, hp := Block45824.hp560869, r := 17595, t := 15443, hrt := by decide, hc1 := Block45824.hc1560869, hpExp := Block45824.hpExp560869, ht := by decide },
  { original := ⟨46032, by norm_num⟩, p := 560869, hp := Block45824.hp560869, r := 261699, t := 5453, hrt := by decide, hc1 := Block45824.hc1560869, hpExp := Block45824.hpExp560869, ht := by decide },
  { original := ⟨46033, by norm_num⟩, p := 560869, hp := Block45824.hp560869, r := 291103, t := 539973, hrt := by decide, hc1 := Block45824.hc1560869, hpExp := Block45824.hpExp560869, ht := by decide },
  { original := ⟨46034, by norm_num⟩, p := 560887, hp := Block45824.hp560887, r := 73200, t := 466143, hrt := by decide, hc1 := Block45824.hc1560887, hpExp := Block45824.hpExp560887, ht := by decide },
  { original := ⟨46035, by norm_num⟩, p := 560887, hp := Block45824.hp560887, r := 310513, t := 188606, hrt := by decide, hc1 := Block45824.hc1560887, hpExp := Block45824.hpExp560887, ht := by decide },
  { original := ⟨46036, by norm_num⟩, p := 560887, hp := Block45824.hp560887, r := 377655, t := 467025, hrt := by decide, hc1 := Block45824.hc1560887, hpExp := Block45824.hpExp560887, ht := by decide },
  { original := ⟨46037, by norm_num⟩, p := 560891, hp := Block45824.hp560891, r := 442414, t := 396990, hrt := by decide, hc1 := Block45824.hc1560891, hpExp := Block45824.hpExp560891, ht := by decide },
  { original := ⟨46038, by norm_num⟩, p := 560893, hp := Block45824.hp560893, r := 103699, t := 206861, hrt := by decide, hc1 := Block45824.hc1560893, hpExp := Block45824.hpExp560893, ht := by decide },
  { original := ⟨46039, by norm_num⟩, p := 560893, hp := Block45824.hp560893, r := 258860, t := 44508, hrt := by decide, hc1 := Block45824.hc1560893, hpExp := Block45824.hpExp560893, ht := by decide },
  { original := ⟨46040, by norm_num⟩, p := 560893, hp := Block45824.hp560893, r := 342908, t := 309524, hrt := by decide, hc1 := Block45824.hc1560893, hpExp := Block45824.hpExp560893, ht := by decide },
  { original := ⟨46041, by norm_num⟩, p := 560929, hp := Block45824.hp560929, r := 232486, t := 117476, hrt := by decide, hc1 := Block45824.hc1560929, hpExp := Block45824.hpExp560929, ht := by decide },
  { original := ⟨46042, by norm_num⟩, p := 560939, hp := Block45824.hp560939, r := 461785, t := 94189, hrt := by decide, hc1 := Block45824.hc1560939, hpExp := Block45824.hpExp560939, ht := by decide },
  { original := ⟨46043, by norm_num⟩, p := 560941, hp := Block45824.hp560941, r := 42580, t := 287339, hrt := by decide, hc1 := Block45824.hc1560941, hpExp := Block45824.hpExp560941, ht := by decide },
  { original := ⟨46044, by norm_num⟩, p := 560941, hp := Block45824.hp560941, r := 381076, t := 321793, hrt := by decide, hc1 := Block45824.hc1560941, hpExp := Block45824.hpExp560941, ht := by decide },
  { original := ⟨46045, by norm_num⟩, p := 560941, hp := Block45824.hp560941, r := 537465, t := 512750, hrt := by decide, hc1 := Block45824.hc1560941, hpExp := Block45824.hpExp560941, ht := by decide },
  { original := ⟨46046, by norm_num⟩, p := 560969, hp := Block45824.hp560969, r := 41240, t := 520742, hrt := by decide, hc1 := Block45824.hc1560969, hpExp := Block45824.hpExp560969, ht := by decide },
  { original := ⟨46047, by norm_num⟩, p := 561019, hp := Block45824.hp561019, r := 168363, t := 422538, hrt := by decide, hc1 := Block45824.hc1561019, hpExp := Block45824.hpExp561019, ht := by decide },
  { original := ⟨46048, by norm_num⟩, p := 561047, hp := Block45824.hp561047, r := 225461, t := 243174, hrt := by decide, hc1 := Block45824.hc1561047, hpExp := Block45824.hpExp561047, ht := by decide },
  { original := ⟨46049, by norm_num⟩, p := 561047, hp := Block45824.hp561047, r := 277312, t := 299623, hrt := by decide, hc1 := Block45824.hc1561047, hpExp := Block45824.hpExp561047, ht := by decide },
  { original := ⟨46050, by norm_num⟩, p := 561047, hp := Block45824.hp561047, r := 390875, t := 18250, hrt := by decide, hc1 := Block45824.hc1561047, hpExp := Block45824.hpExp561047, ht := by decide },
  { original := ⟨46051, by norm_num⟩, p := 561059, hp := Block45824.hp561059, r := 170516, t := 267434, hrt := by decide, hc1 := Block45824.hc1561059, hpExp := Block45824.hpExp561059, ht := by decide },
  { original := ⟨46052, by norm_num⟩, p := 561061, hp := Block45824.hp561061, r := 544900, t := 362746, hrt := by decide, hc1 := Block45824.hc1561061, hpExp := Block45824.hpExp561061, ht := by decide },
  { original := ⟨46053, by norm_num⟩, p := 561083, hp := Block45824.hp561083, r := 454307, t := 295309, hrt := by decide, hc1 := Block45824.hc1561083, hpExp := Block45824.hpExp561083, ht := by decide },
  { original := ⟨46054, by norm_num⟩, p := 561091, hp := Block45824.hp561091, r := 527484, t := 299233, hrt := by decide, hc1 := Block45824.hc1561091, hpExp := Block45824.hpExp561091, ht := by decide },
  { original := ⟨46055, by norm_num⟩, p := 561097, hp := Block45824.hp561097, r := 325230, t := 50034, hrt := by decide, hc1 := Block45824.hc1561097, hpExp := Block45824.hpExp561097, ht := by decide },
  { original := ⟨46056, by norm_num⟩, p := 561101, hp := Block45824.hp561101, r := 2490, t := 129339, hrt := by decide, hc1 := Block45824.hc1561101, hpExp := Block45824.hpExp561101, ht := by decide },
  { original := ⟨46057, by norm_num⟩, p := 561109, hp := Block45824.hp561109, r := 357867, t := 193419, hrt := by decide, hc1 := Block45824.hc1561109, hpExp := Block45824.hpExp561109, ht := by decide },
  { original := ⟨46058, by norm_num⟩, p := 561161, hp := Block45824.hp561161, r := 75938, t := 472408, hrt := by decide, hc1 := Block45824.hc1561161, hpExp := Block45824.hpExp561161, ht := by decide },
  { original := ⟨46059, by norm_num⟩, p := 561173, hp := Block45824.hp561173, r := 263359, t := 505913, hrt := by decide, hc1 := Block45824.hc1561173, hpExp := Block45824.hpExp561173, ht := by decide },
  { original := ⟨46060, by norm_num⟩, p := 561181, hp := Block45824.hp561181, r := 113298, t := 274677, hrt := by decide, hc1 := Block45824.hc1561181, hpExp := Block45824.hpExp561181, ht := by decide },
  { original := ⟨46061, by norm_num⟩, p := 561191, hp := Block45824.hp561191, r := 325832, t := 162060, hrt := by decide, hc1 := Block45824.hc1561191, hpExp := Block45824.hpExp561191, ht := by decide },
  { original := ⟨46062, by norm_num⟩, p := 561229, hp := Block45824.hp561229, r := 71473, t := 37858, hrt := by decide, hc1 := Block45824.hc1561229, hpExp := Block45824.hpExp561229, ht := by decide },
  { original := ⟨46063, by norm_num⟩, p := 561229, hp := Block45824.hp561229, r := 243717, t := 355838, hrt := by decide, hc1 := Block45824.hc1561229, hpExp := Block45824.hpExp561229, ht := by decide },
  { original := ⟨46064, by norm_num⟩, p := 561229, hp := Block45824.hp561229, r := 289021, t := 167533, hrt := by decide, hc1 := Block45824.hc1561229, hpExp := Block45824.hpExp561229, ht := by decide },
  { original := ⟨46065, by norm_num⟩, p := 561251, hp := Block45824.hp561251, r := 339713, t := 161334, hrt := by decide, hc1 := Block45824.hc1561251, hpExp := Block45824.hpExp561251, ht := by decide },
  { original := ⟨46066, by norm_num⟩, p := 561277, hp := Block45824.hp561277, r := 413369, t := 49924, hrt := by decide, hc1 := Block45824.hc1561277, hpExp := Block45824.hpExp561277, ht := by decide },
  { original := ⟨46067, by norm_num⟩, p := 561307, hp := Block45824.hp561307, r := 99126, t := 5929, hrt := by decide, hc1 := Block45824.hc1561307, hpExp := Block45824.hpExp561307, ht := by decide },
  { original := ⟨46068, by norm_num⟩, p := 561307, hp := Block45824.hp561307, r := 124506, t := 261561, hrt := by decide, hc1 := Block45824.hc1561307, hpExp := Block45824.hpExp561307, ht := by decide },
  { original := ⟨46069, by norm_num⟩, p := 561307, hp := Block45824.hp561307, r := 552281, t := 293817, hrt := by decide, hc1 := Block45824.hc1561307, hpExp := Block45824.hpExp561307, ht := by decide },
  { original := ⟨46070, by norm_num⟩, p := 561313, hp := Block45824.hp561313, r := 363751, t := 178576, hrt := by decide, hc1 := Block45824.hc1561313, hpExp := Block45824.hpExp561313, ht := by decide },
  { original := ⟨46071, by norm_num⟩, p := 561343, hp := Block45824.hp561343, r := 109653, t := 465190, hrt := by decide, hc1 := Block45824.hc1561343, hpExp := Block45824.hpExp561343, ht := by decide },
  { original := ⟨46072, by norm_num⟩, p := 561343, hp := Block45824.hp561343, r := 215012, t := 331655, hrt := by decide, hc1 := Block45824.hc1561343, hpExp := Block45824.hpExp561343, ht := by decide },
  { original := ⟨46073, by norm_num⟩, p := 561343, hp := Block45824.hp561343, r := 438205, t := 325841, hrt := by decide, hc1 := Block45824.hc1561343, hpExp := Block45824.hpExp561343, ht := by decide },
  { original := ⟨46074, by norm_num⟩, p := 561347, hp := Block45824.hp561347, r := 18079, t := 131509, hrt := by decide, hc1 := Block45824.hc1561347, hpExp := Block45824.hpExp561347, ht := by decide },
  { original := ⟨46075, by norm_num⟩, p := 561347, hp := Block45824.hp561347, r := 71329, t := 246537, hrt := by decide, hc1 := Block45824.hc1561347, hpExp := Block45824.hpExp561347, ht := by decide },
  { original := ⟨46076, by norm_num⟩, p := 561347, hp := Block45824.hp561347, r := 161793, t := 183301, hrt := by decide, hc1 := Block45824.hc1561347, hpExp := Block45824.hpExp561347, ht := by decide },
  { original := ⟨46077, by norm_num⟩, p := 561373, hp := Block45824.hp561373, r := 70961, t := 270668, hrt := by decide, hc1 := Block45824.hc1561373, hpExp := Block45824.hpExp561373, ht := by decide },
  { original := ⟨46078, by norm_num⟩, p := 561373, hp := Block45824.hp561373, r := 126996, t := 311557, hrt := by decide, hc1 := Block45824.hc1561373, hpExp := Block45824.hpExp561373, ht := by decide },
  { original := ⟨46079, by norm_num⟩, p := 561373, hp := Block45824.hp561373, r := 347908, t := 540521, hrt := by decide, hc1 := Block45824.hc1561373, hpExp := Block45824.hpExp561373, ht := by decide },
  { original := ⟨46080, by norm_num⟩, p := 561377, hp := Block45824.hp561377, r := 170289, t := 327167, hrt := by decide, hc1 := Block45824.hc1561377, hpExp := Block45824.hpExp561377, ht := by decide },
  { original := ⟨46081, by norm_num⟩, p := 561389, hp := Block45824.hp561389, r := 232273, t := 345598, hrt := by decide, hc1 := Block45824.hc1561389, hpExp := Block45824.hpExp561389, ht := by decide },
  { original := ⟨46082, by norm_num⟩, p := 561389, hp := Block45824.hp561389, r := 315348, t := 80730, hrt := by decide, hc1 := Block45824.hc1561389, hpExp := Block45824.hpExp561389, ht := by decide },
  { original := ⟨46083, by norm_num⟩, p := 561389, hp := Block45824.hp561389, r := 320632, t := 135061, hrt := by decide, hc1 := Block45824.hc1561389, hpExp := Block45824.hpExp561389, ht := by decide },
  { original := ⟨46084, by norm_num⟩, p := 561409, hp := Block45824.hp561409, r := 72326, t := 120386, hrt := by decide, hc1 := Block45824.hc1561409, hpExp := Block45824.hpExp561409, ht := by decide },
  { original := ⟨46085, by norm_num⟩, p := 561409, hp := Block45824.hp561409, r := 383562, t := 154811, hrt := by decide, hc1 := Block45824.hc1561409, hpExp := Block45824.hpExp561409, ht := by decide },
  { original := ⟨46086, by norm_num⟩, p := 561409, hp := Block45824.hp561409, r := 431550, t := 286212, hrt := by decide, hc1 := Block45824.hc1561409, hpExp := Block45824.hpExp561409, ht := by decide },
  { original := ⟨46087, by norm_num⟩, p := 561419, hp := Block45824.hp561419, r := 344437, t := 67315, hrt := by decide, hc1 := Block45824.hc1561419, hpExp := Block45824.hpExp561419, ht := by decide },
  { original := ⟨46088, by norm_num⟩, p := 561521, hp := Block45824.hp561521, r := 223661, t := 192286, hrt := by decide, hc1 := Block45824.hc1561521, hpExp := Block45824.hpExp561521, ht := by decide },
  { original := ⟨46089, by norm_num⟩, p := 561529, hp := Block45824.hp561529, r := 160523, t := 378152, hrt := by decide, hc1 := Block45824.hc1561529, hpExp := Block45824.hpExp561529, ht := by decide },
  { original := ⟨46090, by norm_num⟩, p := 561529, hp := Block45824.hp561529, r := 256046, t := 453483, hrt := by decide, hc1 := Block45824.hc1561529, hpExp := Block45824.hpExp561529, ht := by decide },
  { original := ⟨46091, by norm_num⟩, p := 561529, hp := Block45824.hp561529, r := 522052, t := 291423, hrt := by decide, hc1 := Block45824.hc1561529, hpExp := Block45824.hpExp561529, ht := by decide },
  { original := ⟨46092, by norm_num⟩, p := 561551, hp := Block45824.hp561551, r := 146250, t := 525721, hrt := by decide, hc1 := Block45824.hc1561551, hpExp := Block45824.hpExp561551, ht := by decide },
  { original := ⟨46093, by norm_num⟩, p := 561559, hp := Block45824.hp561559, r := 478090, t := 399829, hrt := by decide, hc1 := Block45824.hc1561559, hpExp := Block45824.hpExp561559, ht := by decide },
  { original := ⟨46094, by norm_num⟩, p := 561703, hp := Block45824.hp561703, r := 332878, t := 520937, hrt := by decide, hc1 := Block45824.hc1561703, hpExp := Block45824.hpExp561703, ht := by decide },
  { original := ⟨46095, by norm_num⟩, p := 561713, hp := Block45824.hp561713, r := 215200, t := 473021, hrt := by decide, hc1 := Block45824.hc1561713, hpExp := Block45824.hpExp561713, ht := by decide },
  { original := ⟨46096, by norm_num⟩, p := 561761, hp := Block45824.hp561761, r := 552550, t := 504328, hrt := by decide, hc1 := Block45824.hc1561761, hpExp := Block45824.hpExp561761, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime45824 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert45824 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert45824_original : CertSeq 45824 cert45824 := by intro i; fin_cases i <;> rfl

theorem cert45824_rawRoot (i : Fin 256) : rawEval (cert45824 i).p (cert45824 i).r = 0 := by
  exact cert_rawRoot (cert45824 i)

@[simp] theorem prime45824_absNorm (i : Fin 256) :
    (prime45824 i).asIdeal.absNorm = (cert45824 i).p := by
  simp [prime45824]

@[simp] theorem prime45824_inertiaDeg (i : Fin 256) :
    (prime45824 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime45824]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert45824_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert45824_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime45824_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime45824_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
