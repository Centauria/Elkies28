import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block72448
theorem hp917519 : Nat.Prime 917519 := by norm_num
theorem hc1917519 : (K28Cubic.c1 : ZMod 917519) ≠ 0 := by decide
theorem hpExp917519 : ¬ 917519 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 917519 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp917549 : Nat.Prime 917549 := by norm_num
theorem hc1917549 : (K28Cubic.c1 : ZMod 917549) ≠ 0 := by decide
theorem hpExp917549 : ¬ 917549 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 917549 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp917591 : Nat.Prime 917591 := by norm_num
theorem hc1917591 : (K28Cubic.c1 : ZMod 917591) ≠ 0 := by decide
theorem hpExp917591 : ¬ 917591 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 917591 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp917593 : Nat.Prime 917593 := by norm_num
theorem hc1917593 : (K28Cubic.c1 : ZMod 917593) ≠ 0 := by decide
theorem hpExp917593 : ¬ 917593 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 917593 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp917611 : Nat.Prime 917611 := by norm_num
theorem hc1917611 : (K28Cubic.c1 : ZMod 917611) ≠ 0 := by decide
theorem hpExp917611 : ¬ 917611 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 917611 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp917659 : Nat.Prime 917659 := by norm_num
theorem hc1917659 : (K28Cubic.c1 : ZMod 917659) ≠ 0 := by decide
theorem hpExp917659 : ¬ 917659 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 917659 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp917669 : Nat.Prime 917669 := by norm_num
theorem hc1917669 : (K28Cubic.c1 : ZMod 917669) ≠ 0 := by decide
theorem hpExp917669 : ¬ 917669 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 917669 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp917687 : Nat.Prime 917687 := by norm_num
theorem hc1917687 : (K28Cubic.c1 : ZMod 917687) ≠ 0 := by decide
theorem hpExp917687 : ¬ 917687 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 917687 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp917689 : Nat.Prime 917689 := by norm_num
theorem hc1917689 : (K28Cubic.c1 : ZMod 917689) ≠ 0 := by decide
theorem hpExp917689 : ¬ 917689 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 917689 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp917713 : Nat.Prime 917713 := by norm_num
theorem hc1917713 : (K28Cubic.c1 : ZMod 917713) ≠ 0 := by decide
theorem hpExp917713 : ¬ 917713 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 917713 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp917729 : Nat.Prime 917729 := by norm_num
theorem hc1917729 : (K28Cubic.c1 : ZMod 917729) ≠ 0 := by decide
theorem hpExp917729 : ¬ 917729 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 917729 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp917737 : Nat.Prime 917737 := by norm_num
theorem hc1917737 : (K28Cubic.c1 : ZMod 917737) ≠ 0 := by decide
theorem hpExp917737 : ¬ 917737 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 917737 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp917759 : Nat.Prime 917759 := by norm_num
theorem hc1917759 : (K28Cubic.c1 : ZMod 917759) ≠ 0 := by decide
theorem hpExp917759 : ¬ 917759 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 917759 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp917767 : Nat.Prime 917767 := by norm_num
theorem hc1917767 : (K28Cubic.c1 : ZMod 917767) ≠ 0 := by decide
theorem hpExp917767 : ¬ 917767 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 917767 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp917771 : Nat.Prime 917771 := by norm_num
theorem hc1917771 : (K28Cubic.c1 : ZMod 917771) ≠ 0 := by decide
theorem hpExp917771 : ¬ 917771 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 917771 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp917773 : Nat.Prime 917773 := by norm_num
theorem hc1917773 : (K28Cubic.c1 : ZMod 917773) ≠ 0 := by decide
theorem hpExp917773 : ¬ 917773 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 917773 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp917783 : Nat.Prime 917783 := by norm_num
theorem hc1917783 : (K28Cubic.c1 : ZMod 917783) ≠ 0 := by decide
theorem hpExp917783 : ¬ 917783 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 917783 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp917803 : Nat.Prime 917803 := by norm_num
theorem hc1917803 : (K28Cubic.c1 : ZMod 917803) ≠ 0 := by decide
theorem hpExp917803 : ¬ 917803 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 917803 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp917809 : Nat.Prime 917809 := by norm_num
theorem hc1917809 : (K28Cubic.c1 : ZMod 917809) ≠ 0 := by decide
theorem hpExp917809 : ¬ 917809 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 917809 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp917827 : Nat.Prime 917827 := by norm_num
theorem hc1917827 : (K28Cubic.c1 : ZMod 917827) ≠ 0 := by decide
theorem hpExp917827 : ¬ 917827 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 917827 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp917837 : Nat.Prime 917837 := by norm_num
theorem hc1917837 : (K28Cubic.c1 : ZMod 917837) ≠ 0 := by decide
theorem hpExp917837 : ¬ 917837 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 917837 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp917869 : Nat.Prime 917869 := by norm_num
theorem hc1917869 : (K28Cubic.c1 : ZMod 917869) ≠ 0 := by decide
theorem hpExp917869 : ¬ 917869 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 917869 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp917887 : Nat.Prime 917887 := by norm_num
theorem hc1917887 : (K28Cubic.c1 : ZMod 917887) ≠ 0 := by decide
theorem hpExp917887 : ¬ 917887 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 917887 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp917893 : Nat.Prime 917893 := by norm_num
theorem hc1917893 : (K28Cubic.c1 : ZMod 917893) ≠ 0 := by decide
theorem hpExp917893 : ¬ 917893 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 917893 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp917923 : Nat.Prime 917923 := by norm_num
theorem hc1917923 : (K28Cubic.c1 : ZMod 917923) ≠ 0 := by decide
theorem hpExp917923 : ¬ 917923 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 917923 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp917927 : Nat.Prime 917927 := by norm_num
theorem hc1917927 : (K28Cubic.c1 : ZMod 917927) ≠ 0 := by decide
theorem hpExp917927 : ¬ 917927 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 917927 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp917951 : Nat.Prime 917951 := by norm_num
theorem hc1917951 : (K28Cubic.c1 : ZMod 917951) ≠ 0 := by decide
theorem hpExp917951 : ¬ 917951 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 917951 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp918019 : Nat.Prime 918019 := by norm_num
theorem hc1918019 : (K28Cubic.c1 : ZMod 918019) ≠ 0 := by decide
theorem hpExp918019 : ¬ 918019 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 918019 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp918041 : Nat.Prime 918041 := by norm_num
theorem hc1918041 : (K28Cubic.c1 : ZMod 918041) ≠ 0 := by decide
theorem hpExp918041 : ¬ 918041 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 918041 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp918067 : Nat.Prime 918067 := by norm_num
theorem hc1918067 : (K28Cubic.c1 : ZMod 918067) ≠ 0 := by decide
theorem hpExp918067 : ¬ 918067 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 918067 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp918079 : Nat.Prime 918079 := by norm_num
theorem hc1918079 : (K28Cubic.c1 : ZMod 918079) ≠ 0 := by decide
theorem hpExp918079 : ¬ 918079 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 918079 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp918103 : Nat.Prime 918103 := by norm_num
theorem hc1918103 : (K28Cubic.c1 : ZMod 918103) ≠ 0 := by decide
theorem hpExp918103 : ¬ 918103 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 918103 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp918109 : Nat.Prime 918109 := by norm_num
theorem hc1918109 : (K28Cubic.c1 : ZMod 918109) ≠ 0 := by decide
theorem hpExp918109 : ¬ 918109 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 918109 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp918131 : Nat.Prime 918131 := by norm_num
theorem hc1918131 : (K28Cubic.c1 : ZMod 918131) ≠ 0 := by decide
theorem hpExp918131 : ¬ 918131 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 918131 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp918139 : Nat.Prime 918139 := by norm_num
theorem hc1918139 : (K28Cubic.c1 : ZMod 918139) ≠ 0 := by decide
theorem hpExp918139 : ¬ 918139 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 918139 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp918143 : Nat.Prime 918143 := by norm_num
theorem hc1918143 : (K28Cubic.c1 : ZMod 918143) ≠ 0 := by decide
theorem hpExp918143 : ¬ 918143 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 918143 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp918161 : Nat.Prime 918161 := by norm_num
theorem hc1918161 : (K28Cubic.c1 : ZMod 918161) ≠ 0 := by decide
theorem hpExp918161 : ¬ 918161 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 918161 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp918193 : Nat.Prime 918193 := by norm_num
theorem hc1918193 : (K28Cubic.c1 : ZMod 918193) ≠ 0 := by decide
theorem hpExp918193 : ¬ 918193 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 918193 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp918199 : Nat.Prime 918199 := by norm_num
theorem hc1918199 : (K28Cubic.c1 : ZMod 918199) ≠ 0 := by decide
theorem hpExp918199 : ¬ 918199 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 918199 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp918209 : Nat.Prime 918209 := by norm_num
theorem hc1918209 : (K28Cubic.c1 : ZMod 918209) ≠ 0 := by decide
theorem hpExp918209 : ¬ 918209 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 918209 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp918257 : Nat.Prime 918257 := by norm_num
theorem hc1918257 : (K28Cubic.c1 : ZMod 918257) ≠ 0 := by decide
theorem hpExp918257 : ¬ 918257 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 918257 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp918263 : Nat.Prime 918263 := by norm_num
theorem hc1918263 : (K28Cubic.c1 : ZMod 918263) ≠ 0 := by decide
theorem hpExp918263 : ¬ 918263 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 918263 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp918301 : Nat.Prime 918301 := by norm_num
theorem hc1918301 : (K28Cubic.c1 : ZMod 918301) ≠ 0 := by decide
theorem hpExp918301 : ¬ 918301 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 918301 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp918319 : Nat.Prime 918319 := by norm_num
theorem hc1918319 : (K28Cubic.c1 : ZMod 918319) ≠ 0 := by decide
theorem hpExp918319 : ¬ 918319 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 918319 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp918347 : Nat.Prime 918347 := by norm_num
theorem hc1918347 : (K28Cubic.c1 : ZMod 918347) ≠ 0 := by decide
theorem hpExp918347 : ¬ 918347 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 918347 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp918353 : Nat.Prime 918353 := by norm_num
theorem hc1918353 : (K28Cubic.c1 : ZMod 918353) ≠ 0 := by decide
theorem hpExp918353 : ¬ 918353 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 918353 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp918361 : Nat.Prime 918361 := by norm_num
theorem hc1918361 : (K28Cubic.c1 : ZMod 918361) ≠ 0 := by decide
theorem hpExp918361 : ¬ 918361 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 918361 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp918371 : Nat.Prime 918371 := by norm_num
theorem hc1918371 : (K28Cubic.c1 : ZMod 918371) ≠ 0 := by decide
theorem hpExp918371 : ¬ 918371 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 918371 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp918389 : Nat.Prime 918389 := by norm_num
theorem hc1918389 : (K28Cubic.c1 : ZMod 918389) ≠ 0 := by decide
theorem hpExp918389 : ¬ 918389 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 918389 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp918433 : Nat.Prime 918433 := by norm_num
theorem hc1918433 : (K28Cubic.c1 : ZMod 918433) ≠ 0 := by decide
theorem hpExp918433 : ¬ 918433 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 918433 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp918443 : Nat.Prime 918443 := by norm_num
theorem hc1918443 : (K28Cubic.c1 : ZMod 918443) ≠ 0 := by decide
theorem hpExp918443 : ¬ 918443 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 918443 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp918469 : Nat.Prime 918469 := by norm_num
theorem hc1918469 : (K28Cubic.c1 : ZMod 918469) ≠ 0 := by decide
theorem hpExp918469 : ¬ 918469 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 918469 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp918529 : Nat.Prime 918529 := by norm_num
theorem hc1918529 : (K28Cubic.c1 : ZMod 918529) ≠ 0 := by decide
theorem hpExp918529 : ¬ 918529 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 918529 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp918539 : Nat.Prime 918539 := by norm_num
theorem hc1918539 : (K28Cubic.c1 : ZMod 918539) ≠ 0 := by decide
theorem hpExp918539 : ¬ 918539 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 918539 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp918581 : Nat.Prime 918581 := by norm_num
theorem hc1918581 : (K28Cubic.c1 : ZMod 918581) ≠ 0 := by decide
theorem hpExp918581 : ¬ 918581 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 918581 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp918587 : Nat.Prime 918587 := by norm_num
theorem hc1918587 : (K28Cubic.c1 : ZMod 918587) ≠ 0 := by decide
theorem hpExp918587 : ¬ 918587 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 918587 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp918641 : Nat.Prime 918641 := by norm_num
theorem hc1918641 : (K28Cubic.c1 : ZMod 918641) ≠ 0 := by decide
theorem hpExp918641 : ¬ 918641 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 918641 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp918647 : Nat.Prime 918647 := by norm_num
theorem hc1918647 : (K28Cubic.c1 : ZMod 918647) ≠ 0 := by decide
theorem hpExp918647 : ¬ 918647 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 918647 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp918653 : Nat.Prime 918653 := by norm_num
theorem hc1918653 : (K28Cubic.c1 : ZMod 918653) ≠ 0 := by decide
theorem hpExp918653 : ¬ 918653 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 918653 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp918679 : Nat.Prime 918679 := by norm_num
theorem hc1918679 : (K28Cubic.c1 : ZMod 918679) ≠ 0 := by decide
theorem hpExp918679 : ¬ 918679 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 918679 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp918683 : Nat.Prime 918683 := by norm_num
theorem hc1918683 : (K28Cubic.c1 : ZMod 918683) ≠ 0 := by decide
theorem hpExp918683 : ¬ 918683 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 918683 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp918751 : Nat.Prime 918751 := by norm_num
theorem hc1918751 : (K28Cubic.c1 : ZMod 918751) ≠ 0 := by decide
theorem hpExp918751 : ¬ 918751 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 918751 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp918763 : Nat.Prime 918763 := by norm_num
theorem hc1918763 : (K28Cubic.c1 : ZMod 918763) ≠ 0 := by decide
theorem hpExp918763 : ¬ 918763 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 918763 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp918779 : Nat.Prime 918779 := by norm_num
theorem hc1918779 : (K28Cubic.c1 : ZMod 918779) ≠ 0 := by decide
theorem hpExp918779 : ¬ 918779 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 918779 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp918787 : Nat.Prime 918787 := by norm_num
theorem hc1918787 : (K28Cubic.c1 : ZMod 918787) ≠ 0 := by decide
theorem hpExp918787 : ¬ 918787 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 918787 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp918823 : Nat.Prime 918823 := by norm_num
theorem hc1918823 : (K28Cubic.c1 : ZMod 918823) ≠ 0 := by decide
theorem hpExp918823 : ¬ 918823 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 918823 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp918829 : Nat.Prime 918829 := by norm_num
theorem hc1918829 : (K28Cubic.c1 : ZMod 918829) ≠ 0 := by decide
theorem hpExp918829 : ¬ 918829 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 918829 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp918839 : Nat.Prime 918839 := by norm_num
theorem hc1918839 : (K28Cubic.c1 : ZMod 918839) ≠ 0 := by decide
theorem hpExp918839 : ¬ 918839 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 918839 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp918877 : Nat.Prime 918877 := by norm_num
theorem hc1918877 : (K28Cubic.c1 : ZMod 918877) ≠ 0 := by decide
theorem hpExp918877 : ¬ 918877 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 918877 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp918889 : Nat.Prime 918889 := by norm_num
theorem hc1918889 : (K28Cubic.c1 : ZMod 918889) ≠ 0 := by decide
theorem hpExp918889 : ¬ 918889 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 918889 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp918899 : Nat.Prime 918899 := by norm_num
theorem hc1918899 : (K28Cubic.c1 : ZMod 918899) ≠ 0 := by decide
theorem hpExp918899 : ¬ 918899 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 918899 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp918913 : Nat.Prime 918913 := by norm_num
theorem hc1918913 : (K28Cubic.c1 : ZMod 918913) ≠ 0 := by decide
theorem hpExp918913 : ¬ 918913 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 918913 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp918943 : Nat.Prime 918943 := by norm_num
theorem hc1918943 : (K28Cubic.c1 : ZMod 918943) ≠ 0 := by decide
theorem hpExp918943 : ¬ 918943 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 918943 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp918947 : Nat.Prime 918947 := by norm_num
theorem hc1918947 : (K28Cubic.c1 : ZMod 918947) ≠ 0 := by decide
theorem hpExp918947 : ¬ 918947 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 918947 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp918949 : Nat.Prime 918949 := by norm_num
theorem hc1918949 : (K28Cubic.c1 : ZMod 918949) ≠ 0 := by decide
theorem hpExp918949 : ¬ 918949 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 918949 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp918959 : Nat.Prime 918959 := by norm_num
theorem hc1918959 : (K28Cubic.c1 : ZMod 918959) ≠ 0 := by decide
theorem hpExp918959 : ¬ 918959 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 918959 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp919013 : Nat.Prime 919013 := by norm_num
theorem hc1919013 : (K28Cubic.c1 : ZMod 919013) ≠ 0 := by decide
theorem hpExp919013 : ¬ 919013 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 919013 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp919019 : Nat.Prime 919019 := by norm_num
theorem hc1919019 : (K28Cubic.c1 : ZMod 919019) ≠ 0 := by decide
theorem hpExp919019 : ¬ 919019 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 919019 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp919021 : Nat.Prime 919021 := by norm_num
theorem hc1919021 : (K28Cubic.c1 : ZMod 919021) ≠ 0 := by decide
theorem hpExp919021 : ¬ 919021 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 919021 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp919031 : Nat.Prime 919031 := by norm_num
theorem hc1919031 : (K28Cubic.c1 : ZMod 919031) ≠ 0 := by decide
theorem hpExp919031 : ¬ 919031 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 919031 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp919033 : Nat.Prime 919033 := by norm_num
theorem hc1919033 : (K28Cubic.c1 : ZMod 919033) ≠ 0 := by decide
theorem hpExp919033 : ¬ 919033 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 919033 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp919067 : Nat.Prime 919067 := by norm_num
theorem hc1919067 : (K28Cubic.c1 : ZMod 919067) ≠ 0 := by decide
theorem hpExp919067 : ¬ 919067 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 919067 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp919109 : Nat.Prime 919109 := by norm_num
theorem hc1919109 : (K28Cubic.c1 : ZMod 919109) ≠ 0 := by decide
theorem hpExp919109 : ¬ 919109 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 919109 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp919111 : Nat.Prime 919111 := by norm_num
theorem hc1919111 : (K28Cubic.c1 : ZMod 919111) ≠ 0 := by decide
theorem hpExp919111 : ¬ 919111 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 919111 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp919129 : Nat.Prime 919129 := by norm_num
theorem hc1919129 : (K28Cubic.c1 : ZMod 919129) ≠ 0 := by decide
theorem hpExp919129 : ¬ 919129 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 919129 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp919147 : Nat.Prime 919147 := by norm_num
theorem hc1919147 : (K28Cubic.c1 : ZMod 919147) ≠ 0 := by decide
theorem hpExp919147 : ¬ 919147 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 919147 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp919153 : Nat.Prime 919153 := by norm_num
theorem hc1919153 : (K28Cubic.c1 : ZMod 919153) ≠ 0 := by decide
theorem hpExp919153 : ¬ 919153 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 919153 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp919169 : Nat.Prime 919169 := by norm_num
theorem hc1919169 : (K28Cubic.c1 : ZMod 919169) ≠ 0 := by decide
theorem hpExp919169 : ¬ 919169 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 919169 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp919183 : Nat.Prime 919183 := by norm_num
theorem hc1919183 : (K28Cubic.c1 : ZMod 919183) ≠ 0 := by decide
theorem hpExp919183 : ¬ 919183 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 919183 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp919223 : Nat.Prime 919223 := by norm_num
theorem hc1919223 : (K28Cubic.c1 : ZMod 919223) ≠ 0 := by decide
theorem hpExp919223 : ¬ 919223 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 919223 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp919229 : Nat.Prime 919229 := by norm_num
theorem hc1919229 : (K28Cubic.c1 : ZMod 919229) ≠ 0 := by decide
theorem hpExp919229 : ¬ 919229 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 919229 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp919231 : Nat.Prime 919231 := by norm_num
theorem hc1919231 : (K28Cubic.c1 : ZMod 919231) ≠ 0 := by decide
theorem hpExp919231 : ¬ 919231 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 919231 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp919267 : Nat.Prime 919267 := by norm_num
theorem hc1919267 : (K28Cubic.c1 : ZMod 919267) ≠ 0 := by decide
theorem hpExp919267 : ¬ 919267 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 919267 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp919319 : Nat.Prime 919319 := by norm_num
theorem hc1919319 : (K28Cubic.c1 : ZMod 919319) ≠ 0 := by decide
theorem hpExp919319 : ¬ 919319 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 919319 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp919349 : Nat.Prime 919349 := by norm_num
theorem hc1919349 : (K28Cubic.c1 : ZMod 919349) ≠ 0 := by decide
theorem hpExp919349 : ¬ 919349 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 919349 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp919351 : Nat.Prime 919351 := by norm_num
theorem hc1919351 : (K28Cubic.c1 : ZMod 919351) ≠ 0 := by decide
theorem hpExp919351 : ¬ 919351 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 919351 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp919381 : Nat.Prime 919381 := by norm_num
theorem hc1919381 : (K28Cubic.c1 : ZMod 919381) ≠ 0 := by decide
theorem hpExp919381 : ¬ 919381 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 919381 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp919393 : Nat.Prime 919393 := by norm_num
theorem hc1919393 : (K28Cubic.c1 : ZMod 919393) ≠ 0 := by decide
theorem hpExp919393 : ¬ 919393 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 919393 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp919417 : Nat.Prime 919417 := by norm_num
theorem hc1919417 : (K28Cubic.c1 : ZMod 919417) ≠ 0 := by decide
theorem hpExp919417 : ¬ 919417 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 919417 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp919421 : Nat.Prime 919421 := by norm_num
theorem hc1919421 : (K28Cubic.c1 : ZMod 919421) ≠ 0 := by decide
theorem hpExp919421 : ¬ 919421 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 919421 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp919427 : Nat.Prime 919427 := by norm_num
theorem hc1919427 : (K28Cubic.c1 : ZMod 919427) ≠ 0 := by decide
theorem hpExp919427 : ¬ 919427 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 919427 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp919447 : Nat.Prime 919447 := by norm_num
theorem hc1919447 : (K28Cubic.c1 : ZMod 919447) ≠ 0 := by decide
theorem hpExp919447 : ¬ 919447 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 919447 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp919511 : Nat.Prime 919511 := by norm_num
theorem hc1919511 : (K28Cubic.c1 : ZMod 919511) ≠ 0 := by decide
theorem hpExp919511 : ¬ 919511 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 919511 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp919531 : Nat.Prime 919531 := by norm_num
theorem hc1919531 : (K28Cubic.c1 : ZMod 919531) ≠ 0 := by decide
theorem hpExp919531 : ¬ 919531 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 919531 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp919559 : Nat.Prime 919559 := by norm_num
theorem hc1919559 : (K28Cubic.c1 : ZMod 919559) ≠ 0 := by decide
theorem hpExp919559 : ¬ 919559 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 919559 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp919613 : Nat.Prime 919613 := by norm_num
theorem hc1919613 : (K28Cubic.c1 : ZMod 919613) ≠ 0 := by decide
theorem hpExp919613 : ¬ 919613 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 919613 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp919621 : Nat.Prime 919621 := by norm_num
theorem hc1919621 : (K28Cubic.c1 : ZMod 919621) ≠ 0 := by decide
theorem hpExp919621 : ¬ 919621 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 919621 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp919631 : Nat.Prime 919631 := by norm_num
theorem hc1919631 : (K28Cubic.c1 : ZMod 919631) ≠ 0 := by decide
theorem hpExp919631 : ¬ 919631 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 919631 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp919691 : Nat.Prime 919691 := by norm_num
theorem hc1919691 : (K28Cubic.c1 : ZMod 919691) ≠ 0 := by decide
theorem hpExp919691 : ¬ 919691 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 919691 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp919693 : Nat.Prime 919693 := by norm_num
theorem hc1919693 : (K28Cubic.c1 : ZMod 919693) ≠ 0 := by decide
theorem hpExp919693 : ¬ 919693 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 919693 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp919769 : Nat.Prime 919769 := by norm_num
theorem hc1919769 : (K28Cubic.c1 : ZMod 919769) ≠ 0 := by decide
theorem hpExp919769 : ¬ 919769 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 919769 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp919781 : Nat.Prime 919781 := by norm_num
theorem hc1919781 : (K28Cubic.c1 : ZMod 919781) ≠ 0 := by decide
theorem hpExp919781 : ¬ 919781 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 919781 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp919799 : Nat.Prime 919799 := by norm_num
theorem hc1919799 : (K28Cubic.c1 : ZMod 919799) ≠ 0 := by decide
theorem hpExp919799 : ¬ 919799 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 919799 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp919811 : Nat.Prime 919811 := by norm_num
theorem hc1919811 : (K28Cubic.c1 : ZMod 919811) ≠ 0 := by decide
theorem hpExp919811 : ¬ 919811 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 919811 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp919817 : Nat.Prime 919817 := by norm_num
theorem hc1919817 : (K28Cubic.c1 : ZMod 919817) ≠ 0 := by decide
theorem hpExp919817 : ¬ 919817 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 919817 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp919823 : Nat.Prime 919823 := by norm_num
theorem hc1919823 : (K28Cubic.c1 : ZMod 919823) ≠ 0 := by decide
theorem hpExp919823 : ¬ 919823 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 919823 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp919859 : Nat.Prime 919859 := by norm_num
theorem hc1919859 : (K28Cubic.c1 : ZMod 919859) ≠ 0 := by decide
theorem hpExp919859 : ¬ 919859 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 919859 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp919871 : Nat.Prime 919871 := by norm_num
theorem hc1919871 : (K28Cubic.c1 : ZMod 919871) ≠ 0 := by decide
theorem hpExp919871 : ¬ 919871 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 919871 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp919883 : Nat.Prime 919883 := by norm_num
theorem hc1919883 : (K28Cubic.c1 : ZMod 919883) ≠ 0 := by decide
theorem hpExp919883 : ¬ 919883 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 919883 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp919901 : Nat.Prime 919901 := by norm_num
theorem hc1919901 : (K28Cubic.c1 : ZMod 919901) ≠ 0 := by decide
theorem hpExp919901 : ¬ 919901 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 919901 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp919903 : Nat.Prime 919903 := by norm_num
theorem hc1919903 : (K28Cubic.c1 : ZMod 919903) ≠ 0 := by decide
theorem hpExp919903 : ¬ 919903 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 919903 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp919913 : Nat.Prime 919913 := by norm_num
theorem hc1919913 : (K28Cubic.c1 : ZMod 919913) ≠ 0 := by decide
theorem hpExp919913 : ¬ 919913 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 919913 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp919927 : Nat.Prime 919927 := by norm_num
theorem hc1919927 : (K28Cubic.c1 : ZMod 919927) ≠ 0 := by decide
theorem hpExp919927 : ¬ 919927 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 919927 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp919939 : Nat.Prime 919939 := by norm_num
theorem hc1919939 : (K28Cubic.c1 : ZMod 919939) ≠ 0 := by decide
theorem hpExp919939 : ¬ 919939 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 919939 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp919949 : Nat.Prime 919949 := by norm_num
theorem hc1919949 : (K28Cubic.c1 : ZMod 919949) ≠ 0 := by decide
theorem hpExp919949 : ¬ 919949 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 919949 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp919951 : Nat.Prime 919951 := by norm_num
theorem hc1919951 : (K28Cubic.c1 : ZMod 919951) ≠ 0 := by decide
theorem hpExp919951 : ¬ 919951 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 919951 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp919969 : Nat.Prime 919969 := by norm_num
theorem hc1919969 : (K28Cubic.c1 : ZMod 919969) ≠ 0 := by decide
theorem hpExp919969 : ¬ 919969 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 919969 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp919979 : Nat.Prime 919979 := by norm_num
theorem hc1919979 : (K28Cubic.c1 : ZMod 919979) ≠ 0 := by decide
theorem hpExp919979 : ¬ 919979 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 919979 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp920053 : Nat.Prime 920053 := by norm_num
theorem hc1920053 : (K28Cubic.c1 : ZMod 920053) ≠ 0 := by decide
theorem hpExp920053 : ¬ 920053 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 920053 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp920123 : Nat.Prime 920123 := by norm_num
theorem hc1920123 : (K28Cubic.c1 : ZMod 920123) ≠ 0 := by decide
theorem hpExp920123 : ¬ 920123 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 920123 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp920147 : Nat.Prime 920147 := by norm_num
theorem hc1920147 : (K28Cubic.c1 : ZMod 920147) ≠ 0 := by decide
theorem hpExp920147 : ¬ 920147 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 920147 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp920167 : Nat.Prime 920167 := by norm_num
theorem hc1920167 : (K28Cubic.c1 : ZMod 920167) ≠ 0 := by decide
theorem hpExp920167 : ¬ 920167 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 920167 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp920197 : Nat.Prime 920197 := by norm_num
theorem hc1920197 : (K28Cubic.c1 : ZMod 920197) ≠ 0 := by decide
theorem hpExp920197 : ¬ 920197 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 920197 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp920201 : Nat.Prime 920201 := by norm_num
theorem hc1920201 : (K28Cubic.c1 : ZMod 920201) ≠ 0 := by decide
theorem hpExp920201 : ¬ 920201 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 920201 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp920203 : Nat.Prime 920203 := by norm_num
theorem hc1920203 : (K28Cubic.c1 : ZMod 920203) ≠ 0 := by decide
theorem hpExp920203 : ¬ 920203 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 920203 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp920219 : Nat.Prime 920219 := by norm_num
theorem hc1920219 : (K28Cubic.c1 : ZMod 920219) ≠ 0 := by decide
theorem hpExp920219 : ¬ 920219 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 920219 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp920233 : Nat.Prime 920233 := by norm_num
theorem hc1920233 : (K28Cubic.c1 : ZMod 920233) ≠ 0 := by decide
theorem hpExp920233 : ¬ 920233 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 920233 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp920273 : Nat.Prime 920273 := by norm_num
theorem hc1920273 : (K28Cubic.c1 : ZMod 920273) ≠ 0 := by decide
theorem hpExp920273 : ¬ 920273 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 920273 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp920279 : Nat.Prime 920279 := by norm_num
theorem hc1920279 : (K28Cubic.c1 : ZMod 920279) ≠ 0 := by decide
theorem hpExp920279 : ¬ 920279 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 920279 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp920291 : Nat.Prime 920291 := by norm_num
theorem hc1920291 : (K28Cubic.c1 : ZMod 920291) ≠ 0 := by decide
theorem hpExp920291 : ¬ 920291 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 920291 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp920323 : Nat.Prime 920323 := by norm_num
theorem hc1920323 : (K28Cubic.c1 : ZMod 920323) ≠ 0 := by decide
theorem hpExp920323 : ¬ 920323 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 920323 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp920371 : Nat.Prime 920371 := by norm_num
theorem hc1920371 : (K28Cubic.c1 : ZMod 920371) ≠ 0 := by decide
theorem hpExp920371 : ¬ 920371 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 920371 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp920377 : Nat.Prime 920377 := by norm_num
theorem hc1920377 : (K28Cubic.c1 : ZMod 920377) ≠ 0 := by decide
theorem hpExp920377 : ¬ 920377 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 920377 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp920393 : Nat.Prime 920393 := by norm_num
theorem hc1920393 : (K28Cubic.c1 : ZMod 920393) ≠ 0 := by decide
theorem hpExp920393 : ¬ 920393 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 920393 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp920407 : Nat.Prime 920407 := by norm_num
theorem hc1920407 : (K28Cubic.c1 : ZMod 920407) ≠ 0 := by decide
theorem hpExp920407 : ¬ 920407 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 920407 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp920411 : Nat.Prime 920411 := by norm_num
theorem hc1920411 : (K28Cubic.c1 : ZMod 920411) ≠ 0 := by decide
theorem hpExp920411 : ¬ 920411 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 920411 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp920441 : Nat.Prime 920441 := by norm_num
theorem hc1920441 : (K28Cubic.c1 : ZMod 920441) ≠ 0 := by decide
theorem hpExp920441 : ¬ 920441 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 920441 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp920467 : Nat.Prime 920467 := by norm_num
theorem hc1920467 : (K28Cubic.c1 : ZMod 920467) ≠ 0 := by decide
theorem hpExp920467 : ¬ 920467 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 920467 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp920477 : Nat.Prime 920477 := by norm_num
theorem hc1920477 : (K28Cubic.c1 : ZMod 920477) ≠ 0 := by decide
theorem hpExp920477 : ¬ 920477 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 920477 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp920519 : Nat.Prime 920519 := by norm_num
theorem hc1920519 : (K28Cubic.c1 : ZMod 920519) ≠ 0 := by decide
theorem hpExp920519 : ¬ 920519 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 920519 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp920609 : Nat.Prime 920609 := by norm_num
theorem hc1920609 : (K28Cubic.c1 : ZMod 920609) ≠ 0 := by decide
theorem hpExp920609 : ¬ 920609 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 920609 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp920651 : Nat.Prime 920651 := by norm_num
theorem hc1920651 : (K28Cubic.c1 : ZMod 920651) ≠ 0 := by decide
theorem hpExp920651 : ¬ 920651 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 920651 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp920653 : Nat.Prime 920653 := by norm_num
theorem hc1920653 : (K28Cubic.c1 : ZMod 920653) ≠ 0 := by decide
theorem hpExp920653 : ¬ 920653 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 920653 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp920687 : Nat.Prime 920687 := by norm_num
theorem hc1920687 : (K28Cubic.c1 : ZMod 920687) ≠ 0 := by decide
theorem hpExp920687 : ¬ 920687 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 920687 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp920701 : Nat.Prime 920701 := by norm_num
theorem hc1920701 : (K28Cubic.c1 : ZMod 920701) ≠ 0 := by decide
theorem hpExp920701 : ¬ 920701 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 920701 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp920707 : Nat.Prime 920707 := by norm_num
theorem hc1920707 : (K28Cubic.c1 : ZMod 920707) ≠ 0 := by decide
theorem hpExp920707 : ¬ 920707 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 920707 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp920741 : Nat.Prime 920741 := by norm_num
theorem hc1920741 : (K28Cubic.c1 : ZMod 920741) ≠ 0 := by decide
theorem hpExp920741 : ¬ 920741 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 920741 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp920761 : Nat.Prime 920761 := by norm_num
theorem hc1920761 : (K28Cubic.c1 : ZMod 920761) ≠ 0 := by decide
theorem hpExp920761 : ¬ 920761 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 920761 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp920783 : Nat.Prime 920783 := by norm_num
theorem hc1920783 : (K28Cubic.c1 : ZMod 920783) ≠ 0 := by decide
theorem hpExp920783 : ¬ 920783 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 920783 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp920791 : Nat.Prime 920791 := by norm_num
theorem hc1920791 : (K28Cubic.c1 : ZMod 920791) ≠ 0 := by decide
theorem hpExp920791 : ¬ 920791 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 920791 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp920807 : Nat.Prime 920807 := by norm_num
theorem hc1920807 : (K28Cubic.c1 : ZMod 920807) ≠ 0 := by decide
theorem hpExp920807 : ¬ 920807 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 920807 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp920827 : Nat.Prime 920827 := by norm_num
theorem hc1920827 : (K28Cubic.c1 : ZMod 920827) ≠ 0 := by decide
theorem hpExp920827 : ¬ 920827 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 920827 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp920833 : Nat.Prime 920833 := by norm_num
theorem hc1920833 : (K28Cubic.c1 : ZMod 920833) ≠ 0 := by decide
theorem hpExp920833 : ¬ 920833 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 920833 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp920849 : Nat.Prime 920849 := by norm_num
theorem hc1920849 : (K28Cubic.c1 : ZMod 920849) ≠ 0 := by decide
theorem hpExp920849 : ¬ 920849 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 920849 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block72448

/-- Raw-root certificates 72448 through 72703; original columns are stored explicitly. -/
def cert72448 : Fin 256 → RootCert := ![
  { original := ⟨72465, by norm_num⟩, p := 917519, hp := Block72448.hp917519, r := 181617, t := 382514, hrt := by decide, hc1 := Block72448.hc1917519, hpExp := Block72448.hpExp917519, ht := by decide },
  { original := ⟨72466, by norm_num⟩, p := 917519, hp := Block72448.hp917519, r := 239144, t := 242636, hrt := by decide, hc1 := Block72448.hc1917519, hpExp := Block72448.hpExp917519, ht := by decide },
  { original := ⟨72467, by norm_num⟩, p := 917519, hp := Block72448.hp917519, r := 594106, t := 292369, hrt := by decide, hc1 := Block72448.hc1917519, hpExp := Block72448.hpExp917519, ht := by decide },
  { original := ⟨72468, by norm_num⟩, p := 917549, hp := Block72448.hp917549, r := 267956, t := 740740, hrt := by decide, hc1 := Block72448.hc1917549, hpExp := Block72448.hpExp917549, ht := by decide },
  { original := ⟨72469, by norm_num⟩, p := 917549, hp := Block72448.hp917549, r := 586676, t := 339796, hrt := by decide, hc1 := Block72448.hc1917549, hpExp := Block72448.hpExp917549, ht := by decide },
  { original := ⟨72470, by norm_num⟩, p := 917549, hp := Block72448.hp917549, r := 615508, t := 754562, hrt := by decide, hc1 := Block72448.hc1917549, hpExp := Block72448.hpExp917549, ht := by decide },
  { original := ⟨72471, by norm_num⟩, p := 917591, hp := Block72448.hp917591, r := 158134, t := 495760, hrt := by decide, hc1 := Block72448.hc1917591, hpExp := Block72448.hpExp917591, ht := by decide },
  { original := ⟨72472, by norm_num⟩, p := 917593, hp := Block72448.hp917593, r := 827638, t := 279819, hrt := by decide, hc1 := Block72448.hc1917593, hpExp := Block72448.hpExp917593, ht := by decide },
  { original := ⟨72473, by norm_num⟩, p := 917611, hp := Block72448.hp917611, r := 782496, t := 896700, hrt := by decide, hc1 := Block72448.hc1917611, hpExp := Block72448.hpExp917611, ht := by decide },
  { original := ⟨72474, by norm_num⟩, p := 917659, hp := Block72448.hp917659, r := 521038, t := 713390, hrt := by decide, hc1 := Block72448.hc1917659, hpExp := Block72448.hpExp917659, ht := by decide },
  { original := ⟨72475, by norm_num⟩, p := 917659, hp := Block72448.hp917659, r := 580385, t := 264879, hrt := by decide, hc1 := Block72448.hc1917659, hpExp := Block72448.hpExp917659, ht := by decide },
  { original := ⟨72476, by norm_num⟩, p := 917659, hp := Block72448.hp917659, r := 761713, t := 857049, hrt := by decide, hc1 := Block72448.hc1917659, hpExp := Block72448.hpExp917659, ht := by decide },
  { original := ⟨72477, by norm_num⟩, p := 917669, hp := Block72448.hp917669, r := 424521, t := 789503, hrt := by decide, hc1 := Block72448.hc1917669, hpExp := Block72448.hpExp917669, ht := by decide },
  { original := ⟨72478, by norm_num⟩, p := 917669, hp := Block72448.hp917669, r := 627213, t := 345983, hrt := by decide, hc1 := Block72448.hc1917669, hpExp := Block72448.hpExp917669, ht := by decide },
  { original := ⟨72479, by norm_num⟩, p := 917669, hp := Block72448.hp917669, r := 724977, t := 699852, hrt := by decide, hc1 := Block72448.hc1917669, hpExp := Block72448.hpExp917669, ht := by decide },
  { original := ⟨72480, by norm_num⟩, p := 917687, hp := Block72448.hp917687, r := 7284, t := 78507, hrt := by decide, hc1 := Block72448.hc1917687, hpExp := Block72448.hpExp917687, ht := by decide },
  { original := ⟨72481, by norm_num⟩, p := 917689, hp := Block72448.hp917689, r := 353269, t := 899249, hrt := by decide, hc1 := Block72448.hc1917689, hpExp := Block72448.hpExp917689, ht := by decide },
  { original := ⟨72482, by norm_num⟩, p := 917713, hp := Block72448.hp917713, r := 304458, t := 858006, hrt := by decide, hc1 := Block72448.hc1917713, hpExp := Block72448.hpExp917713, ht := by decide },
  { original := ⟨72483, by norm_num⟩, p := 917729, hp := Block72448.hp917729, r := 913010, t := 828636, hrt := by decide, hc1 := Block72448.hc1917729, hpExp := Block72448.hpExp917729, ht := by decide },
  { original := ⟨72484, by norm_num⟩, p := 917737, hp := Block72448.hp917737, r := 307346, t := 149733, hrt := by decide, hc1 := Block72448.hc1917737, hpExp := Block72448.hpExp917737, ht := by decide },
  { original := ⟨72485, by norm_num⟩, p := 917759, hp := Block72448.hp917759, r := 889056, t := 66981, hrt := by decide, hc1 := Block72448.hc1917759, hpExp := Block72448.hpExp917759, ht := by decide },
  { original := ⟨72486, by norm_num⟩, p := 917767, hp := Block72448.hp917767, r := 318530, t := 265221, hrt := by decide, hc1 := Block72448.hc1917767, hpExp := Block72448.hpExp917767, ht := by decide },
  { original := ⟨72487, by norm_num⟩, p := 917767, hp := Block72448.hp917767, r := 451028, t := 400048, hrt := by decide, hc1 := Block72448.hc1917767, hpExp := Block72448.hpExp917767, ht := by decide },
  { original := ⟨72488, by norm_num⟩, p := 917767, hp := Block72448.hp917767, r := 506452, t := 252498, hrt := by decide, hc1 := Block72448.hc1917767, hpExp := Block72448.hpExp917767, ht := by decide },
  { original := ⟨72489, by norm_num⟩, p := 917771, hp := Block72448.hp917771, r := 357415, t := 839518, hrt := by decide, hc1 := Block72448.hc1917771, hpExp := Block72448.hpExp917771, ht := by decide },
  { original := ⟨72490, by norm_num⟩, p := 917773, hp := Block72448.hp917773, r := 295174, t := 388630, hrt := by decide, hc1 := Block72448.hc1917773, hpExp := Block72448.hpExp917773, ht := by decide },
  { original := ⟨72491, by norm_num⟩, p := 917783, hp := Block72448.hp917783, r := 35577, t := 505401, hrt := by decide, hc1 := Block72448.hc1917783, hpExp := Block72448.hpExp917783, ht := by decide },
  { original := ⟨72492, by norm_num⟩, p := 917783, hp := Block72448.hp917783, r := 504917, t := 317506, hrt := by decide, hc1 := Block72448.hc1917783, hpExp := Block72448.hpExp917783, ht := by decide },
  { original := ⟨72493, by norm_num⟩, p := 917783, hp := Block72448.hp917783, r := 542135, t := 94876, hrt := by decide, hc1 := Block72448.hc1917783, hpExp := Block72448.hpExp917783, ht := by decide },
  { original := ⟨72494, by norm_num⟩, p := 917803, hp := Block72448.hp917803, r := 328714, t := 38341, hrt := by decide, hc1 := Block72448.hc1917803, hpExp := Block72448.hpExp917803, ht := by decide },
  { original := ⟨72495, by norm_num⟩, p := 917809, hp := Block72448.hp917809, r := 92095, t := 485853, hrt := by decide, hc1 := Block72448.hc1917809, hpExp := Block72448.hpExp917809, ht := by decide },
  { original := ⟨72496, by norm_num⟩, p := 917809, hp := Block72448.hp917809, r := 121977, t := 69527, hrt := by decide, hc1 := Block72448.hc1917809, hpExp := Block72448.hpExp917809, ht := by decide },
  { original := ⟨72497, by norm_num⟩, p := 917809, hp := Block72448.hp917809, r := 805579, t := 362429, hrt := by decide, hc1 := Block72448.hc1917809, hpExp := Block72448.hpExp917809, ht := by decide },
  { original := ⟨72498, by norm_num⟩, p := 917827, hp := Block72448.hp917827, r := 759023, t := 126787, hrt := by decide, hc1 := Block72448.hc1917827, hpExp := Block72448.hpExp917827, ht := by decide },
  { original := ⟨72499, by norm_num⟩, p := 917837, hp := Block72448.hp917837, r := 695228, t := 879029, hrt := by decide, hc1 := Block72448.hc1917837, hpExp := Block72448.hpExp917837, ht := by decide },
  { original := ⟨72500, by norm_num⟩, p := 917869, hp := Block72448.hp917869, r := 127641, t := 637797, hrt := by decide, hc1 := Block72448.hc1917869, hpExp := Block72448.hpExp917869, ht := by decide },
  { original := ⟨72501, by norm_num⟩, p := 917887, hp := Block72448.hp917887, r := 774303, t := 443904, hrt := by decide, hc1 := Block72448.hc1917887, hpExp := Block72448.hpExp917887, ht := by decide },
  { original := ⟨72502, by norm_num⟩, p := 917893, hp := Block72448.hp917893, r := 564995, t := 614984, hrt := by decide, hc1 := Block72448.hc1917893, hpExp := Block72448.hpExp917893, ht := by decide },
  { original := ⟨72503, by norm_num⟩, p := 917923, hp := Block72448.hp917923, r := 708497, t := 744859, hrt := by decide, hc1 := Block72448.hc1917923, hpExp := Block72448.hpExp917923, ht := by decide },
  { original := ⟨72504, by norm_num⟩, p := 917927, hp := Block72448.hp917927, r := 257140, t := 355384, hrt := by decide, hc1 := Block72448.hc1917927, hpExp := Block72448.hpExp917927, ht := by decide },
  { original := ⟨72505, by norm_num⟩, p := 917951, hp := Block72448.hp917951, r := 243103, t := 262899, hrt := by decide, hc1 := Block72448.hc1917951, hpExp := Block72448.hpExp917951, ht := by decide },
  { original := ⟨72506, by norm_num⟩, p := 918019, hp := Block72448.hp918019, r := 660656, t := 513409, hrt := by decide, hc1 := Block72448.hc1918019, hpExp := Block72448.hpExp918019, ht := by decide },
  { original := ⟨72507, by norm_num⟩, p := 918041, hp := Block72448.hp918041, r := 337939, t := 350820, hrt := by decide, hc1 := Block72448.hc1918041, hpExp := Block72448.hpExp918041, ht := by decide },
  { original := ⟨72508, by norm_num⟩, p := 918067, hp := Block72448.hp918067, r := 467767, t := 401855, hrt := by decide, hc1 := Block72448.hc1918067, hpExp := Block72448.hpExp918067, ht := by decide },
  { original := ⟨72509, by norm_num⟩, p := 918079, hp := Block72448.hp918079, r := 749677, t := 738532, hrt := by decide, hc1 := Block72448.hc1918079, hpExp := Block72448.hpExp918079, ht := by decide },
  { original := ⟨72510, by norm_num⟩, p := 918103, hp := Block72448.hp918103, r := 162987, t := 678873, hrt := by decide, hc1 := Block72448.hc1918103, hpExp := Block72448.hpExp918103, ht := by decide },
  { original := ⟨72511, by norm_num⟩, p := 918109, hp := Block72448.hp918109, r := 631619, t := 823633, hrt := by decide, hc1 := Block72448.hc1918109, hpExp := Block72448.hpExp918109, ht := by decide },
  { original := ⟨72512, by norm_num⟩, p := 918131, hp := Block72448.hp918131, r := 34795, t := 877862, hrt := by decide, hc1 := Block72448.hc1918131, hpExp := Block72448.hpExp918131, ht := by decide },
  { original := ⟨72513, by norm_num⟩, p := 918139, hp := Block72448.hp918139, r := 383361, t := 310455, hrt := by decide, hc1 := Block72448.hc1918139, hpExp := Block72448.hpExp918139, ht := by decide },
  { original := ⟨72514, by norm_num⟩, p := 918143, hp := Block72448.hp918143, r := 832685, t := 295365, hrt := by decide, hc1 := Block72448.hc1918143, hpExp := Block72448.hpExp918143, ht := by decide },
  { original := ⟨72515, by norm_num⟩, p := 918161, hp := Block72448.hp918161, r := 17495, t := 620831, hrt := by decide, hc1 := Block72448.hc1918161, hpExp := Block72448.hpExp918161, ht := by decide },
  { original := ⟨72516, by norm_num⟩, p := 918161, hp := Block72448.hp918161, r := 36178, t := 391265, hrt := by decide, hc1 := Block72448.hc1918161, hpExp := Block72448.hpExp918161, ht := by decide },
  { original := ⟨72517, by norm_num⟩, p := 918161, hp := Block72448.hp918161, r := 383367, t := 824226, hrt := by decide, hc1 := Block72448.hc1918161, hpExp := Block72448.hpExp918161, ht := by decide },
  { original := ⟨72518, by norm_num⟩, p := 918193, hp := Block72448.hp918193, r := 648326, t := 798745, hrt := by decide, hc1 := Block72448.hc1918193, hpExp := Block72448.hpExp918193, ht := by decide },
  { original := ⟨72519, by norm_num⟩, p := 918199, hp := Block72448.hp918199, r := 578461, t := 440938, hrt := by decide, hc1 := Block72448.hc1918199, hpExp := Block72448.hpExp918199, ht := by decide },
  { original := ⟨72520, by norm_num⟩, p := 918209, hp := Block72448.hp918209, r := 907346, t := 637029, hrt := by decide, hc1 := Block72448.hc1918209, hpExp := Block72448.hpExp918209, ht := by decide },
  { original := ⟨72521, by norm_num⟩, p := 918257, hp := Block72448.hp918257, r := 59600, t := 563271, hrt := by decide, hc1 := Block72448.hc1918257, hpExp := Block72448.hpExp918257, ht := by decide },
  { original := ⟨72522, by norm_num⟩, p := 918257, hp := Block72448.hp918257, r := 213339, t := 686754, hrt := by decide, hc1 := Block72448.hc1918257, hpExp := Block72448.hpExp918257, ht := by decide },
  { original := ⟨72523, by norm_num⟩, p := 918257, hp := Block72448.hp918257, r := 904485, t := 586489, hrt := by decide, hc1 := Block72448.hc1918257, hpExp := Block72448.hpExp918257, ht := by decide },
  { original := ⟨72524, by norm_num⟩, p := 918263, hp := Block72448.hp918263, r := 783423, t := 706409, hrt := by decide, hc1 := Block72448.hc1918263, hpExp := Block72448.hpExp918263, ht := by decide },
  { original := ⟨72525, by norm_num⟩, p := 918263, hp := Block72448.hp918263, r := 795608, t := 413021, hrt := by decide, hc1 := Block72448.hc1918263, hpExp := Block72448.hpExp918263, ht := by decide },
  { original := ⟨72526, by norm_num⟩, p := 918263, hp := Block72448.hp918263, r := 852052, t := 717096, hrt := by decide, hc1 := Block72448.hc1918263, hpExp := Block72448.hpExp918263, ht := by decide },
  { original := ⟨72527, by norm_num⟩, p := 918301, hp := Block72448.hp918301, r := 842150, t := 264896, hrt := by decide, hc1 := Block72448.hc1918301, hpExp := Block72448.hpExp918301, ht := by decide },
  { original := ⟨72528, by norm_num⟩, p := 918319, hp := Block72448.hp918319, r := 65959, t := 884238, hrt := by decide, hc1 := Block72448.hc1918319, hpExp := Block72448.hpExp918319, ht := by decide },
  { original := ⟨72529, by norm_num⟩, p := 918319, hp := Block72448.hp918319, r := 435912, t := 583762, hrt := by decide, hc1 := Block72448.hc1918319, hpExp := Block72448.hpExp918319, ht := by decide },
  { original := ⟨72530, by norm_num⟩, p := 918319, hp := Block72448.hp918319, r := 623541, t := 368638, hrt := by decide, hc1 := Block72448.hc1918319, hpExp := Block72448.hpExp918319, ht := by decide },
  { original := ⟨72531, by norm_num⟩, p := 918347, hp := Block72448.hp918347, r := 569503, t := 824303, hrt := by decide, hc1 := Block72448.hc1918347, hpExp := Block72448.hpExp918347, ht := by decide },
  { original := ⟨72532, by norm_num⟩, p := 918353, hp := Block72448.hp918353, r := 69248, t := 324220, hrt := by decide, hc1 := Block72448.hc1918353, hpExp := Block72448.hpExp918353, ht := by decide },
  { original := ⟨72533, by norm_num⟩, p := 918361, hp := Block72448.hp918361, r := 7280, t := 57065, hrt := by decide, hc1 := Block72448.hc1918361, hpExp := Block72448.hpExp918361, ht := by decide },
  { original := ⟨72534, by norm_num⟩, p := 918361, hp := Block72448.hp918361, r := 417374, t := 222319, hrt := by decide, hc1 := Block72448.hc1918361, hpExp := Block72448.hpExp918361, ht := by decide },
  { original := ⟨72535, by norm_num⟩, p := 918361, hp := Block72448.hp918361, r := 778333, t := 638977, hrt := by decide, hc1 := Block72448.hc1918361, hpExp := Block72448.hpExp918361, ht := by decide },
  { original := ⟨72536, by norm_num⟩, p := 918371, hp := Block72448.hp918371, r := 492560, t := 238408, hrt := by decide, hc1 := Block72448.hc1918371, hpExp := Block72448.hpExp918371, ht := by decide },
  { original := ⟨72537, by norm_num⟩, p := 918371, hp := Block72448.hp918371, r := 822475, t := 552753, hrt := by decide, hc1 := Block72448.hc1918371, hpExp := Block72448.hpExp918371, ht := by decide },
  { original := ⟨72538, by norm_num⟩, p := 918371, hp := Block72448.hp918371, r := 895070, t := 127210, hrt := by decide, hc1 := Block72448.hc1918371, hpExp := Block72448.hpExp918371, ht := by decide },
  { original := ⟨72539, by norm_num⟩, p := 918389, hp := Block72448.hp918389, r := 699246, t := 209044, hrt := by decide, hc1 := Block72448.hc1918389, hpExp := Block72448.hpExp918389, ht := by decide },
  { original := ⟨72540, by norm_num⟩, p := 918389, hp := Block72448.hp918389, r := 724115, t := 264815, hrt := by decide, hc1 := Block72448.hc1918389, hpExp := Block72448.hpExp918389, ht := by decide },
  { original := ⟨72541, by norm_num⟩, p := 918389, hp := Block72448.hp918389, r := 801601, t := 444530, hrt := by decide, hc1 := Block72448.hc1918389, hpExp := Block72448.hpExp918389, ht := by decide },
  { original := ⟨72542, by norm_num⟩, p := 918433, hp := Block72448.hp918433, r := 150540, t := 408608, hrt := by decide, hc1 := Block72448.hc1918433, hpExp := Block72448.hpExp918433, ht := by decide },
  { original := ⟨72543, by norm_num⟩, p := 918433, hp := Block72448.hp918433, r := 259588, t := 84625, hrt := by decide, hc1 := Block72448.hc1918433, hpExp := Block72448.hpExp918433, ht := by decide },
  { original := ⟨72544, by norm_num⟩, p := 918433, hp := Block72448.hp918433, r := 763320, t := 425200, hrt := by decide, hc1 := Block72448.hc1918433, hpExp := Block72448.hpExp918433, ht := by decide },
  { original := ⟨72545, by norm_num⟩, p := 918443, hp := Block72448.hp918443, r := 810635, t := 199572, hrt := by decide, hc1 := Block72448.hc1918443, hpExp := Block72448.hpExp918443, ht := by decide },
  { original := ⟨72546, by norm_num⟩, p := 918469, hp := Block72448.hp918469, r := 66072, t := 533853, hrt := by decide, hc1 := Block72448.hc1918469, hpExp := Block72448.hpExp918469, ht := by decide },
  { original := ⟨72547, by norm_num⟩, p := 918469, hp := Block72448.hp918469, r := 586051, t := 369014, hrt := by decide, hc1 := Block72448.hc1918469, hpExp := Block72448.hpExp918469, ht := by decide },
  { original := ⟨72548, by norm_num⟩, p := 918469, hp := Block72448.hp918469, r := 696361, t := 15602, hrt := by decide, hc1 := Block72448.hc1918469, hpExp := Block72448.hpExp918469, ht := by decide },
  { original := ⟨72549, by norm_num⟩, p := 918529, hp := Block72448.hp918529, r := 546518, t := 217393, hrt := by decide, hc1 := Block72448.hc1918529, hpExp := Block72448.hpExp918529, ht := by decide },
  { original := ⟨72550, by norm_num⟩, p := 918539, hp := Block72448.hp918539, r := 319607, t := 720215, hrt := by decide, hc1 := Block72448.hc1918539, hpExp := Block72448.hpExp918539, ht := by decide },
  { original := ⟨72551, by norm_num⟩, p := 918539, hp := Block72448.hp918539, r := 481531, t := 416106, hrt := by decide, hc1 := Block72448.hc1918539, hpExp := Block72448.hpExp918539, ht := by decide },
  { original := ⟨72552, by norm_num⟩, p := 918539, hp := Block72448.hp918539, r := 801290, t := 700757, hrt := by decide, hc1 := Block72448.hc1918539, hpExp := Block72448.hpExp918539, ht := by decide },
  { original := ⟨72553, by norm_num⟩, p := 918581, hp := Block72448.hp918581, r := 44262, t := 514445, hrt := by decide, hc1 := Block72448.hc1918581, hpExp := Block72448.hpExp918581, ht := by decide },
  { original := ⟨72554, by norm_num⟩, p := 918581, hp := Block72448.hp918581, r := 244407, t := 900476, hrt := by decide, hc1 := Block72448.hc1918581, hpExp := Block72448.hpExp918581, ht := by decide },
  { original := ⟨72555, by norm_num⟩, p := 918581, hp := Block72448.hp918581, r := 729226, t := 422241, hrt := by decide, hc1 := Block72448.hc1918581, hpExp := Block72448.hpExp918581, ht := by decide },
  { original := ⟨72556, by norm_num⟩, p := 918587, hp := Block72448.hp918587, r := 813329, t := 564391, hrt := by decide, hc1 := Block72448.hc1918587, hpExp := Block72448.hpExp918587, ht := by decide },
  { original := ⟨72557, by norm_num⟩, p := 918641, hp := Block72448.hp918641, r := 461184, t := 918460, hrt := by decide, hc1 := Block72448.hc1918641, hpExp := Block72448.hpExp918641, ht := by decide },
  { original := ⟨72558, by norm_num⟩, p := 918647, hp := Block72448.hp918647, r := 392583, t := 291204, hrt := by decide, hc1 := Block72448.hc1918647, hpExp := Block72448.hpExp918647, ht := by decide },
  { original := ⟨72559, by norm_num⟩, p := 918647, hp := Block72448.hp918647, r := 487089, t := 465890, hrt := by decide, hc1 := Block72448.hc1918647, hpExp := Block72448.hpExp918647, ht := by decide },
  { original := ⟨72560, by norm_num⟩, p := 918647, hp := Block72448.hp918647, r := 799650, t := 161553, hrt := by decide, hc1 := Block72448.hc1918647, hpExp := Block72448.hpExp918647, ht := by decide },
  { original := ⟨72561, by norm_num⟩, p := 918653, hp := Block72448.hp918653, r := 506721, t := 626388, hrt := by decide, hc1 := Block72448.hc1918653, hpExp := Block72448.hpExp918653, ht := by decide },
  { original := ⟨72562, by norm_num⟩, p := 918679, hp := Block72448.hp918679, r := 685328, t := 176028, hrt := by decide, hc1 := Block72448.hc1918679, hpExp := Block72448.hpExp918679, ht := by decide },
  { original := ⟨72563, by norm_num⟩, p := 918683, hp := Block72448.hp918683, r := 787754, t := 215588, hrt := by decide, hc1 := Block72448.hc1918683, hpExp := Block72448.hpExp918683, ht := by decide },
  { original := ⟨72564, by norm_num⟩, p := 918751, hp := Block72448.hp918751, r := 792507, t := 12608, hrt := by decide, hc1 := Block72448.hc1918751, hpExp := Block72448.hpExp918751, ht := by decide },
  { original := ⟨72565, by norm_num⟩, p := 918763, hp := Block72448.hp918763, r := 274911, t := 486621, hrt := by decide, hc1 := Block72448.hc1918763, hpExp := Block72448.hpExp918763, ht := by decide },
  { original := ⟨72566, by norm_num⟩, p := 918763, hp := Block72448.hp918763, r := 571122, t := 22520, hrt := by decide, hc1 := Block72448.hc1918763, hpExp := Block72448.hpExp918763, ht := by decide },
  { original := ⟨72567, by norm_num⟩, p := 918763, hp := Block72448.hp918763, r := 871222, t := 409622, hrt := by decide, hc1 := Block72448.hc1918763, hpExp := Block72448.hpExp918763, ht := by decide },
  { original := ⟨72568, by norm_num⟩, p := 918779, hp := Block72448.hp918779, r := 42488, t := 648787, hrt := by decide, hc1 := Block72448.hc1918779, hpExp := Block72448.hpExp918779, ht := by decide },
  { original := ⟨72569, by norm_num⟩, p := 918787, hp := Block72448.hp918787, r := 323417, t := 775799, hrt := by decide, hc1 := Block72448.hc1918787, hpExp := Block72448.hpExp918787, ht := by decide },
  { original := ⟨72570, by norm_num⟩, p := 918823, hp := Block72448.hp918823, r := 756360, t := 536703, hrt := by decide, hc1 := Block72448.hc1918823, hpExp := Block72448.hpExp918823, ht := by decide },
  { original := ⟨72571, by norm_num⟩, p := 918829, hp := Block72448.hp918829, r := 904562, t := 825148, hrt := by decide, hc1 := Block72448.hc1918829, hpExp := Block72448.hpExp918829, ht := by decide },
  { original := ⟨72572, by norm_num⟩, p := 918839, hp := Block72448.hp918839, r := 577984, t := 107277, hrt := by decide, hc1 := Block72448.hc1918839, hpExp := Block72448.hpExp918839, ht := by decide },
  { original := ⟨72573, by norm_num⟩, p := 918877, hp := Block72448.hp918877, r := 682988, t := 377509, hrt := by decide, hc1 := Block72448.hc1918877, hpExp := Block72448.hpExp918877, ht := by decide },
  { original := ⟨72574, by norm_num⟩, p := 918889, hp := Block72448.hp918889, r := 101249, t := 148399, hrt := by decide, hc1 := Block72448.hc1918889, hpExp := Block72448.hpExp918889, ht := by decide },
  { original := ⟨72575, by norm_num⟩, p := 918899, hp := Block72448.hp918899, r := 260494, t := 875304, hrt := by decide, hc1 := Block72448.hc1918899, hpExp := Block72448.hpExp918899, ht := by decide },
  { original := ⟨72576, by norm_num⟩, p := 918899, hp := Block72448.hp918899, r := 617532, t := 493021, hrt := by decide, hc1 := Block72448.hc1918899, hpExp := Block72448.hpExp918899, ht := by decide },
  { original := ⟨72577, by norm_num⟩, p := 918899, hp := Block72448.hp918899, r := 654702, t := 469473, hrt := by decide, hc1 := Block72448.hc1918899, hpExp := Block72448.hpExp918899, ht := by decide },
  { original := ⟨72578, by norm_num⟩, p := 918913, hp := Block72448.hp918913, r := 613543, t := 234812, hrt := by decide, hc1 := Block72448.hc1918913, hpExp := Block72448.hpExp918913, ht := by decide },
  { original := ⟨72579, by norm_num⟩, p := 918943, hp := Block72448.hp918943, r := 590966, t := 872134, hrt := by decide, hc1 := Block72448.hc1918943, hpExp := Block72448.hpExp918943, ht := by decide },
  { original := ⟨72580, by norm_num⟩, p := 918943, hp := Block72448.hp918943, r := 643321, t := 348546, hrt := by decide, hc1 := Block72448.hc1918943, hpExp := Block72448.hpExp918943, ht := by decide },
  { original := ⟨72581, by norm_num⟩, p := 918943, hp := Block72448.hp918943, r := 859663, t := 617206, hrt := by decide, hc1 := Block72448.hc1918943, hpExp := Block72448.hpExp918943, ht := by decide },
  { original := ⟨72582, by norm_num⟩, p := 918947, hp := Block72448.hp918947, r := 640665, t := 479121, hrt := by decide, hc1 := Block72448.hc1918947, hpExp := Block72448.hpExp918947, ht := by decide },
  { original := ⟨72583, by norm_num⟩, p := 918949, hp := Block72448.hp918949, r := 78650, t := 250852, hrt := by decide, hc1 := Block72448.hc1918949, hpExp := Block72448.hpExp918949, ht := by decide },
  { original := ⟨72584, by norm_num⟩, p := 918959, hp := Block72448.hp918959, r := 422269, t := 634148, hrt := by decide, hc1 := Block72448.hc1918959, hpExp := Block72448.hpExp918959, ht := by decide },
  { original := ⟨72585, by norm_num⟩, p := 918959, hp := Block72448.hp918959, r := 579072, t := 836969, hrt := by decide, hc1 := Block72448.hc1918959, hpExp := Block72448.hpExp918959, ht := by decide },
  { original := ⟨72586, by norm_num⟩, p := 918959, hp := Block72448.hp918959, r := 761090, t := 366801, hrt := by decide, hc1 := Block72448.hc1918959, hpExp := Block72448.hpExp918959, ht := by decide },
  { original := ⟨72587, by norm_num⟩, p := 919013, hp := Block72448.hp919013, r := 824981, t := 608247, hrt := by decide, hc1 := Block72448.hc1919013, hpExp := Block72448.hpExp919013, ht := by decide },
  { original := ⟨72588, by norm_num⟩, p := 919019, hp := Block72448.hp919019, r := 205336, t := 455347, hrt := by decide, hc1 := Block72448.hc1919019, hpExp := Block72448.hpExp919019, ht := by decide },
  { original := ⟨72589, by norm_num⟩, p := 919021, hp := Block72448.hp919021, r := 129176, t := 7399, hrt := by decide, hc1 := Block72448.hc1919021, hpExp := Block72448.hpExp919021, ht := by decide },
  { original := ⟨72590, by norm_num⟩, p := 919021, hp := Block72448.hp919021, r := 541077, t := 531202, hrt := by decide, hc1 := Block72448.hc1919021, hpExp := Block72448.hpExp919021, ht := by decide },
  { original := ⟨72591, by norm_num⟩, p := 919021, hp := Block72448.hp919021, r := 767031, t := 380420, hrt := by decide, hc1 := Block72448.hc1919021, hpExp := Block72448.hpExp919021, ht := by decide },
  { original := ⟨72592, by norm_num⟩, p := 919031, hp := Block72448.hp919031, r := 390829, t := 783944, hrt := by decide, hc1 := Block72448.hc1919031, hpExp := Block72448.hpExp919031, ht := by decide },
  { original := ⟨72593, by norm_num⟩, p := 919033, hp := Block72448.hp919033, r := 135218, t := 179585, hrt := by decide, hc1 := Block72448.hc1919033, hpExp := Block72448.hpExp919033, ht := by decide },
  { original := ⟨72594, by norm_num⟩, p := 919033, hp := Block72448.hp919033, r := 347090, t := 840056, hrt := by decide, hc1 := Block72448.hc1919033, hpExp := Block72448.hpExp919033, ht := by decide },
  { original := ⟨72595, by norm_num⟩, p := 919033, hp := Block72448.hp919033, r := 758735, t := 818425, hrt := by decide, hc1 := Block72448.hc1919033, hpExp := Block72448.hpExp919033, ht := by decide },
  { original := ⟨72596, by norm_num⟩, p := 919067, hp := Block72448.hp919067, r := 367327, t := 65543, hrt := by decide, hc1 := Block72448.hc1919067, hpExp := Block72448.hpExp919067, ht := by decide },
  { original := ⟨72597, by norm_num⟩, p := 919109, hp := Block72448.hp919109, r := 183479, t := 500371, hrt := by decide, hc1 := Block72448.hc1919109, hpExp := Block72448.hpExp919109, ht := by decide },
  { original := ⟨72598, by norm_num⟩, p := 919111, hp := Block72448.hp919111, r := 173795, t := 723602, hrt := by decide, hc1 := Block72448.hc1919111, hpExp := Block72448.hpExp919111, ht := by decide },
  { original := ⟨72599, by norm_num⟩, p := 919129, hp := Block72448.hp919129, r := 558800, t := 172889, hrt := by decide, hc1 := Block72448.hc1919129, hpExp := Block72448.hpExp919129, ht := by decide },
  { original := ⟨72600, by norm_num⟩, p := 919147, hp := Block72448.hp919147, r := 501703, t := 803075, hrt := by decide, hc1 := Block72448.hc1919147, hpExp := Block72448.hpExp919147, ht := by decide },
  { original := ⟨72601, by norm_num⟩, p := 919153, hp := Block72448.hp919153, r := 107885, t := 44460, hrt := by decide, hc1 := Block72448.hc1919153, hpExp := Block72448.hpExp919153, ht := by decide },
  { original := ⟨72602, by norm_num⟩, p := 919153, hp := Block72448.hp919153, r := 353536, t := 58865, hrt := by decide, hc1 := Block72448.hc1919153, hpExp := Block72448.hpExp919153, ht := by decide },
  { original := ⟨72603, by norm_num⟩, p := 919153, hp := Block72448.hp919153, r := 543583, t := 815828, hrt := by decide, hc1 := Block72448.hc1919153, hpExp := Block72448.hpExp919153, ht := by decide },
  { original := ⟨72604, by norm_num⟩, p := 919169, hp := Block72448.hp919169, r := 64802, t := 84766, hrt := by decide, hc1 := Block72448.hc1919169, hpExp := Block72448.hpExp919169, ht := by decide },
  { original := ⟨72605, by norm_num⟩, p := 919169, hp := Block72448.hp919169, r := 285893, t := 256028, hrt := by decide, hc1 := Block72448.hc1919169, hpExp := Block72448.hpExp919169, ht := by decide },
  { original := ⟨72606, by norm_num⟩, p := 919169, hp := Block72448.hp919169, r := 670421, t := 578375, hrt := by decide, hc1 := Block72448.hc1919169, hpExp := Block72448.hpExp919169, ht := by decide },
  { original := ⟨72607, by norm_num⟩, p := 919183, hp := Block72448.hp919183, r := 620586, t := 374652, hrt := by decide, hc1 := Block72448.hc1919183, hpExp := Block72448.hpExp919183, ht := by decide },
  { original := ⟨72608, by norm_num⟩, p := 919223, hp := Block72448.hp919223, r := 7062, t := 438215, hrt := by decide, hc1 := Block72448.hc1919223, hpExp := Block72448.hpExp919223, ht := by decide },
  { original := ⟨72609, by norm_num⟩, p := 919229, hp := Block72448.hp919229, r := 589991, t := 568392, hrt := by decide, hc1 := Block72448.hc1919229, hpExp := Block72448.hpExp919229, ht := by decide },
  { original := ⟨72610, by norm_num⟩, p := 919229, hp := Block72448.hp919229, r := 603930, t := 846631, hrt := by decide, hc1 := Block72448.hc1919229, hpExp := Block72448.hpExp919229, ht := by decide },
  { original := ⟨72611, by norm_num⟩, p := 919229, hp := Block72448.hp919229, r := 880723, t := 423435, hrt := by decide, hc1 := Block72448.hc1919229, hpExp := Block72448.hpExp919229, ht := by decide },
  { original := ⟨72612, by norm_num⟩, p := 919231, hp := Block72448.hp919231, r := 576429, t := 751390, hrt := by decide, hc1 := Block72448.hc1919231, hpExp := Block72448.hpExp919231, ht := by decide },
  { original := ⟨72613, by norm_num⟩, p := 919267, hp := Block72448.hp919267, r := 258794, t := 808627, hrt := by decide, hc1 := Block72448.hc1919267, hpExp := Block72448.hpExp919267, ht := by decide },
  { original := ⟨72614, by norm_num⟩, p := 919267, hp := Block72448.hp919267, r := 506503, t := 364079, hrt := by decide, hc1 := Block72448.hc1919267, hpExp := Block72448.hpExp919267, ht := by decide },
  { original := ⟨72615, by norm_num⟩, p := 919267, hp := Block72448.hp919267, r := 685102, t := 665828, hrt := by decide, hc1 := Block72448.hc1919267, hpExp := Block72448.hpExp919267, ht := by decide },
  { original := ⟨72616, by norm_num⟩, p := 919319, hp := Block72448.hp919319, r := 424863, t := 150801, hrt := by decide, hc1 := Block72448.hc1919319, hpExp := Block72448.hpExp919319, ht := by decide },
  { original := ⟨72617, by norm_num⟩, p := 919349, hp := Block72448.hp919349, r := 867486, t := 535546, hrt := by decide, hc1 := Block72448.hc1919349, hpExp := Block72448.hpExp919349, ht := by decide },
  { original := ⟨72618, by norm_num⟩, p := 919351, hp := Block72448.hp919351, r := 526284, t := 30286, hrt := by decide, hc1 := Block72448.hc1919351, hpExp := Block72448.hpExp919351, ht := by decide },
  { original := ⟨72619, by norm_num⟩, p := 919381, hp := Block72448.hp919381, r := 434791, t := 899337, hrt := by decide, hc1 := Block72448.hc1919381, hpExp := Block72448.hpExp919381, ht := by decide },
  { original := ⟨72620, by norm_num⟩, p := 919393, hp := Block72448.hp919393, r := 112574, t := 788966, hrt := by decide, hc1 := Block72448.hc1919393, hpExp := Block72448.hpExp919393, ht := by decide },
  { original := ⟨72621, by norm_num⟩, p := 919393, hp := Block72448.hp919393, r := 328475, t := 680891, hrt := by decide, hc1 := Block72448.hc1919393, hpExp := Block72448.hpExp919393, ht := by decide },
  { original := ⟨72622, by norm_num⟩, p := 919393, hp := Block72448.hp919393, r := 539440, t := 368929, hrt := by decide, hc1 := Block72448.hc1919393, hpExp := Block72448.hpExp919393, ht := by decide },
  { original := ⟨72623, by norm_num⟩, p := 919417, hp := Block72448.hp919417, r := 583413, t := 459693, hrt := by decide, hc1 := Block72448.hc1919417, hpExp := Block72448.hpExp919417, ht := by decide },
  { original := ⟨72624, by norm_num⟩, p := 919417, hp := Block72448.hp919417, r := 831590, t := 822990, hrt := by decide, hc1 := Block72448.hc1919417, hpExp := Block72448.hpExp919417, ht := by decide },
  { original := ⟨72625, by norm_num⟩, p := 919417, hp := Block72448.hp919417, r := 892742, t := 556151, hrt := by decide, hc1 := Block72448.hc1919417, hpExp := Block72448.hpExp919417, ht := by decide },
  { original := ⟨72626, by norm_num⟩, p := 919421, hp := Block72448.hp919421, r := 591133, t := 614763, hrt := by decide, hc1 := Block72448.hc1919421, hpExp := Block72448.hpExp919421, ht := by decide },
  { original := ⟨72627, by norm_num⟩, p := 919427, hp := Block72448.hp919427, r := 96161, t := 634775, hrt := by decide, hc1 := Block72448.hc1919427, hpExp := Block72448.hpExp919427, ht := by decide },
  { original := ⟨72628, by norm_num⟩, p := 919447, hp := Block72448.hp919447, r := 733957, t := 817303, hrt := by decide, hc1 := Block72448.hc1919447, hpExp := Block72448.hpExp919447, ht := by decide },
  { original := ⟨72629, by norm_num⟩, p := 919511, hp := Block72448.hp919511, r := 562937, t := 57450, hrt := by decide, hc1 := Block72448.hc1919511, hpExp := Block72448.hpExp919511, ht := by decide },
  { original := ⟨72630, by norm_num⟩, p := 919531, hp := Block72448.hp919531, r := 176533, t := 7491, hrt := by decide, hc1 := Block72448.hc1919531, hpExp := Block72448.hpExp919531, ht := by decide },
  { original := ⟨72631, by norm_num⟩, p := 919559, hp := Block72448.hp919559, r := 26455, t := 87939, hrt := by decide, hc1 := Block72448.hc1919559, hpExp := Block72448.hpExp919559, ht := by decide },
  { original := ⟨72632, by norm_num⟩, p := 919613, hp := Block72448.hp919613, r := 521112, t := 463286, hrt := by decide, hc1 := Block72448.hc1919613, hpExp := Block72448.hpExp919613, ht := by decide },
  { original := ⟨72633, by norm_num⟩, p := 919621, hp := Block72448.hp919621, r := 42737, t := 15566, hrt := by decide, hc1 := Block72448.hc1919621, hpExp := Block72448.hpExp919621, ht := by decide },
  { original := ⟨72634, by norm_num⟩, p := 919631, hp := Block72448.hp919631, r := 235557, t := 109314, hrt := by decide, hc1 := Block72448.hc1919631, hpExp := Block72448.hpExp919631, ht := by decide },
  { original := ⟨72635, by norm_num⟩, p := 919691, hp := Block72448.hp919691, r := 362888, t := 785714, hrt := by decide, hc1 := Block72448.hc1919691, hpExp := Block72448.hpExp919691, ht := by decide },
  { original := ⟨72636, by norm_num⟩, p := 919693, hp := Block72448.hp919693, r := 733203, t := 329990, hrt := by decide, hc1 := Block72448.hc1919693, hpExp := Block72448.hpExp919693, ht := by decide },
  { original := ⟨72637, by norm_num⟩, p := 919769, hp := Block72448.hp919769, r := 613442, t := 13401, hrt := by decide, hc1 := Block72448.hc1919769, hpExp := Block72448.hpExp919769, ht := by decide },
  { original := ⟨72638, by norm_num⟩, p := 919769, hp := Block72448.hp919769, r := 617018, t := 633327, hrt := by decide, hc1 := Block72448.hc1919769, hpExp := Block72448.hpExp919769, ht := by decide },
  { original := ⟨72639, by norm_num⟩, p := 919769, hp := Block72448.hp919769, r := 674717, t := 273041, hrt := by decide, hc1 := Block72448.hc1919769, hpExp := Block72448.hpExp919769, ht := by decide },
  { original := ⟨72640, by norm_num⟩, p := 919781, hp := Block72448.hp919781, r := 530857, t := 51753, hrt := by decide, hc1 := Block72448.hc1919781, hpExp := Block72448.hpExp919781, ht := by decide },
  { original := ⟨72641, by norm_num⟩, p := 919799, hp := Block72448.hp919799, r := 130273, t := 892576, hrt := by decide, hc1 := Block72448.hc1919799, hpExp := Block72448.hpExp919799, ht := by decide },
  { original := ⟨72642, by norm_num⟩, p := 919811, hp := Block72448.hp919811, r := 419157, t := 829188, hrt := by decide, hc1 := Block72448.hc1919811, hpExp := Block72448.hpExp919811, ht := by decide },
  { original := ⟨72643, by norm_num⟩, p := 919811, hp := Block72448.hp919811, r := 787004, t := 86253, hrt := by decide, hc1 := Block72448.hc1919811, hpExp := Block72448.hpExp919811, ht := by decide },
  { original := ⟨72644, by norm_num⟩, p := 919811, hp := Block72448.hp919811, r := 872896, t := 4370, hrt := by decide, hc1 := Block72448.hc1919811, hpExp := Block72448.hpExp919811, ht := by decide },
  { original := ⟨72645, by norm_num⟩, p := 919817, hp := Block72448.hp919817, r := 175975, t := 7477, hrt := by decide, hc1 := Block72448.hc1919817, hpExp := Block72448.hpExp919817, ht := by decide },
  { original := ⟨72646, by norm_num⟩, p := 919823, hp := Block72448.hp919823, r := 185771, t := 287242, hrt := by decide, hc1 := Block72448.hc1919823, hpExp := Block72448.hpExp919823, ht := by decide },
  { original := ⟨72647, by norm_num⟩, p := 919859, hp := Block72448.hp919859, r := 588766, t := 182190, hrt := by decide, hc1 := Block72448.hc1919859, hpExp := Block72448.hpExp919859, ht := by decide },
  { original := ⟨72648, by norm_num⟩, p := 919871, hp := Block72448.hp919871, r := 735640, t := 608481, hrt := by decide, hc1 := Block72448.hc1919871, hpExp := Block72448.hpExp919871, ht := by decide },
  { original := ⟨72649, by norm_num⟩, p := 919883, hp := Block72448.hp919883, r := 833824, t := 884320, hrt := by decide, hc1 := Block72448.hc1919883, hpExp := Block72448.hpExp919883, ht := by decide },
  { original := ⟨72650, by norm_num⟩, p := 919901, hp := Block72448.hp919901, r := 618761, t := 451286, hrt := by decide, hc1 := Block72448.hc1919901, hpExp := Block72448.hpExp919901, ht := by decide },
  { original := ⟨72651, by norm_num⟩, p := 919903, hp := Block72448.hp919903, r := 231896, t := 233906, hrt := by decide, hc1 := Block72448.hc1919903, hpExp := Block72448.hpExp919903, ht := by decide },
  { original := ⟨72652, by norm_num⟩, p := 919913, hp := Block72448.hp919913, r := 320108, t := 911966, hrt := by decide, hc1 := Block72448.hc1919913, hpExp := Block72448.hpExp919913, ht := by decide },
  { original := ⟨72653, by norm_num⟩, p := 919927, hp := Block72448.hp919927, r := 690487, t := 89768, hrt := by decide, hc1 := Block72448.hc1919927, hpExp := Block72448.hpExp919927, ht := by decide },
  { original := ⟨72654, by norm_num⟩, p := 919939, hp := Block72448.hp919939, r := 320334, t := 65373, hrt := by decide, hc1 := Block72448.hc1919939, hpExp := Block72448.hpExp919939, ht := by decide },
  { original := ⟨72655, by norm_num⟩, p := 919939, hp := Block72448.hp919939, r := 347306, t := 558699, hrt := by decide, hc1 := Block72448.hc1919939, hpExp := Block72448.hpExp919939, ht := by decide },
  { original := ⟨72656, by norm_num⟩, p := 919939, hp := Block72448.hp919939, r := 378772, t := 295867, hrt := by decide, hc1 := Block72448.hc1919939, hpExp := Block72448.hpExp919939, ht := by decide },
  { original := ⟨72657, by norm_num⟩, p := 919949, hp := Block72448.hp919949, r := 44676, t := 168119, hrt := by decide, hc1 := Block72448.hc1919949, hpExp := Block72448.hpExp919949, ht := by decide },
  { original := ⟨72658, by norm_num⟩, p := 919949, hp := Block72448.hp919949, r := 218722, t := 145942, hrt := by decide, hc1 := Block72448.hc1919949, hpExp := Block72448.hpExp919949, ht := by decide },
  { original := ⟨72659, by norm_num⟩, p := 919949, hp := Block72448.hp919949, r := 643930, t := 605888, hrt := by decide, hc1 := Block72448.hc1919949, hpExp := Block72448.hpExp919949, ht := by decide },
  { original := ⟨72660, by norm_num⟩, p := 919951, hp := Block72448.hp919951, r := 506093, t := 278845, hrt := by decide, hc1 := Block72448.hc1919951, hpExp := Block72448.hpExp919951, ht := by decide },
  { original := ⟨72661, by norm_num⟩, p := 919951, hp := Block72448.hp919951, r := 646058, t := 368039, hrt := by decide, hc1 := Block72448.hc1919951, hpExp := Block72448.hpExp919951, ht := by decide },
  { original := ⟨72662, by norm_num⟩, p := 919951, hp := Block72448.hp919951, r := 782787, t := 273067, hrt := by decide, hc1 := Block72448.hc1919951, hpExp := Block72448.hpExp919951, ht := by decide },
  { original := ⟨72663, by norm_num⟩, p := 919969, hp := Block72448.hp919969, r := 829539, t := 638900, hrt := by decide, hc1 := Block72448.hc1919969, hpExp := Block72448.hpExp919969, ht := by decide },
  { original := ⟨72664, by norm_num⟩, p := 919979, hp := Block72448.hp919979, r := 505311, t := 16224, hrt := by decide, hc1 := Block72448.hc1919979, hpExp := Block72448.hpExp919979, ht := by decide },
  { original := ⟨72665, by norm_num⟩, p := 920053, hp := Block72448.hp920053, r := 638361, t := 916330, hrt := by decide, hc1 := Block72448.hc1920053, hpExp := Block72448.hpExp920053, ht := by decide },
  { original := ⟨72666, by norm_num⟩, p := 920123, hp := Block72448.hp920123, r := 673150, t := 168682, hrt := by decide, hc1 := Block72448.hc1920123, hpExp := Block72448.hpExp920123, ht := by decide },
  { original := ⟨72667, by norm_num⟩, p := 920147, hp := Block72448.hp920147, r := 722093, t := 270690, hrt := by decide, hc1 := Block72448.hc1920147, hpExp := Block72448.hpExp920147, ht := by decide },
  { original := ⟨72668, by norm_num⟩, p := 920167, hp := Block72448.hp920167, r := 115179, t := 39322, hrt := by decide, hc1 := Block72448.hc1920167, hpExp := Block72448.hpExp920167, ht := by decide },
  { original := ⟨72669, by norm_num⟩, p := 920167, hp := Block72448.hp920167, r := 386763, t := 403635, hrt := by decide, hc1 := Block72448.hc1920167, hpExp := Block72448.hpExp920167, ht := by decide },
  { original := ⟨72670, by norm_num⟩, p := 920167, hp := Block72448.hp920167, r := 444614, t := 477210, hrt := by decide, hc1 := Block72448.hc1920167, hpExp := Block72448.hpExp920167, ht := by decide },
  { original := ⟨72671, by norm_num⟩, p := 920197, hp := Block72448.hp920197, r := 204502, t := 484267, hrt := by decide, hc1 := Block72448.hc1920197, hpExp := Block72448.hpExp920197, ht := by decide },
  { original := ⟨72672, by norm_num⟩, p := 920201, hp := Block72448.hp920201, r := 684677, t := 335660, hrt := by decide, hc1 := Block72448.hc1920201, hpExp := Block72448.hpExp920201, ht := by decide },
  { original := ⟨72673, by norm_num⟩, p := 920203, hp := Block72448.hp920203, r := 758475, t := 330737, hrt := by decide, hc1 := Block72448.hc1920203, hpExp := Block72448.hpExp920203, ht := by decide },
  { original := ⟨72674, by norm_num⟩, p := 920219, hp := Block72448.hp920219, r := 130619, t := 363758, hrt := by decide, hc1 := Block72448.hc1920219, hpExp := Block72448.hpExp920219, ht := by decide },
  { original := ⟨72675, by norm_num⟩, p := 920219, hp := Block72448.hp920219, r := 770600, t := 488607, hrt := by decide, hc1 := Block72448.hc1920219, hpExp := Block72448.hpExp920219, ht := by decide },
  { original := ⟨72676, by norm_num⟩, p := 920219, hp := Block72448.hp920219, r := 805335, t := 67854, hrt := by decide, hc1 := Block72448.hc1920219, hpExp := Block72448.hpExp920219, ht := by decide },
  { original := ⟨72677, by norm_num⟩, p := 920233, hp := Block72448.hp920233, r := 644550, t := 916163, hrt := by decide, hc1 := Block72448.hc1920233, hpExp := Block72448.hpExp920233, ht := by decide },
  { original := ⟨72678, by norm_num⟩, p := 920273, hp := Block72448.hp920273, r := 362277, t := 426516, hrt := by decide, hc1 := Block72448.hc1920273, hpExp := Block72448.hpExp920273, ht := by decide },
  { original := ⟨72679, by norm_num⟩, p := 920273, hp := Block72448.hp920273, r := 753941, t := 416905, hrt := by decide, hc1 := Block72448.hc1920273, hpExp := Block72448.hpExp920273, ht := by decide },
  { original := ⟨72680, by norm_num⟩, p := 920273, hp := Block72448.hp920273, r := 830352, t := 76852, hrt := by decide, hc1 := Block72448.hc1920273, hpExp := Block72448.hpExp920273, ht := by decide },
  { original := ⟨72681, by norm_num⟩, p := 920279, hp := Block72448.hp920279, r := 759342, t := 64977, hrt := by decide, hc1 := Block72448.hc1920279, hpExp := Block72448.hpExp920279, ht := by decide },
  { original := ⟨72682, by norm_num⟩, p := 920291, hp := Block72448.hp920291, r := 247090, t := 11639, hrt := by decide, hc1 := Block72448.hc1920291, hpExp := Block72448.hpExp920291, ht := by decide },
  { original := ⟨72683, by norm_num⟩, p := 920323, hp := Block72448.hp920323, r := 528259, t := 241050, hrt := by decide, hc1 := Block72448.hc1920323, hpExp := Block72448.hpExp920323, ht := by decide },
  { original := ⟨72684, by norm_num⟩, p := 920323, hp := Block72448.hp920323, r := 726452, t := 847725, hrt := by decide, hc1 := Block72448.hc1920323, hpExp := Block72448.hpExp920323, ht := by decide },
  { original := ⟨72685, by norm_num⟩, p := 920323, hp := Block72448.hp920323, r := 820842, t := 751871, hrt := by decide, hc1 := Block72448.hc1920323, hpExp := Block72448.hpExp920323, ht := by decide },
  { original := ⟨72686, by norm_num⟩, p := 920371, hp := Block72448.hp920371, r := 723970, t := 452090, hrt := by decide, hc1 := Block72448.hc1920371, hpExp := Block72448.hpExp920371, ht := by decide },
  { original := ⟨72687, by norm_num⟩, p := 920377, hp := Block72448.hp920377, r := 774043, t := 138958, hrt := by decide, hc1 := Block72448.hc1920377, hpExp := Block72448.hpExp920377, ht := by decide },
  { original := ⟨72688, by norm_num⟩, p := 920377, hp := Block72448.hp920377, r := 830607, t := 230846, hrt := by decide, hc1 := Block72448.hc1920377, hpExp := Block72448.hpExp920377, ht := by decide },
  { original := ⟨72689, by norm_num⟩, p := 920377, hp := Block72448.hp920377, r := 852138, t := 550573, hrt := by decide, hc1 := Block72448.hc1920377, hpExp := Block72448.hpExp920377, ht := by decide },
  { original := ⟨72690, by norm_num⟩, p := 920393, hp := Block72448.hp920393, r := 752951, t := 168001, hrt := by decide, hc1 := Block72448.hc1920393, hpExp := Block72448.hpExp920393, ht := by decide },
  { original := ⟨72691, by norm_num⟩, p := 920407, hp := Block72448.hp920407, r := 435723, t := 270016, hrt := by decide, hc1 := Block72448.hc1920407, hpExp := Block72448.hpExp920407, ht := by decide },
  { original := ⟨72692, by norm_num⟩, p := 920411, hp := Block72448.hp920411, r := 543512, t := 92104, hrt := by decide, hc1 := Block72448.hc1920411, hpExp := Block72448.hpExp920411, ht := by decide },
  { original := ⟨72693, by norm_num⟩, p := 920441, hp := Block72448.hp920441, r := 21037, t := 653558, hrt := by decide, hc1 := Block72448.hc1920441, hpExp := Block72448.hpExp920441, ht := by decide },
  { original := ⟨72694, by norm_num⟩, p := 920467, hp := Block72448.hp920467, r := 564063, t := 82358, hrt := by decide, hc1 := Block72448.hc1920467, hpExp := Block72448.hpExp920467, ht := by decide },
  { original := ⟨72695, by norm_num⟩, p := 920467, hp := Block72448.hp920467, r := 619084, t := 98379, hrt := by decide, hc1 := Block72448.hc1920467, hpExp := Block72448.hpExp920467, ht := by decide },
  { original := ⟨72696, by norm_num⟩, p := 920467, hp := Block72448.hp920467, r := 900482, t := 739730, hrt := by decide, hc1 := Block72448.hc1920467, hpExp := Block72448.hpExp920467, ht := by decide },
  { original := ⟨72697, by norm_num⟩, p := 920477, hp := Block72448.hp920477, r := 114886, t := 624553, hrt := by decide, hc1 := Block72448.hc1920477, hpExp := Block72448.hpExp920477, ht := by decide },
  { original := ⟨72698, by norm_num⟩, p := 920519, hp := Block72448.hp920519, r := 13804, t := 788542, hrt := by decide, hc1 := Block72448.hc1920519, hpExp := Block72448.hpExp920519, ht := by decide },
  { original := ⟨72699, by norm_num⟩, p := 920519, hp := Block72448.hp920519, r := 279858, t := 592357, hrt := by decide, hc1 := Block72448.hc1920519, hpExp := Block72448.hpExp920519, ht := by decide },
  { original := ⟨72700, by norm_num⟩, p := 920519, hp := Block72448.hp920519, r := 723831, t := 460139, hrt := by decide, hc1 := Block72448.hc1920519, hpExp := Block72448.hpExp920519, ht := by decide },
  { original := ⟨72701, by norm_num⟩, p := 920609, hp := Block72448.hp920609, r := 349514, t := 160408, hrt := by decide, hc1 := Block72448.hc1920609, hpExp := Block72448.hpExp920609, ht := by decide },
  { original := ⟨72702, by norm_num⟩, p := 920651, hp := Block72448.hp920651, r := 179754, t := 537020, hrt := by decide, hc1 := Block72448.hc1920651, hpExp := Block72448.hpExp920651, ht := by decide },
  { original := ⟨72703, by norm_num⟩, p := 920653, hp := Block72448.hp920653, r := 47937, t := 407198, hrt := by decide, hc1 := Block72448.hc1920653, hpExp := Block72448.hpExp920653, ht := by decide },
  { original := ⟨72704, by norm_num⟩, p := 920687, hp := Block72448.hp920687, r := 603090, t := 292603, hrt := by decide, hc1 := Block72448.hc1920687, hpExp := Block72448.hpExp920687, ht := by decide },
  { original := ⟨72705, by norm_num⟩, p := 920701, hp := Block72448.hp920701, r := 918790, t := 557143, hrt := by decide, hc1 := Block72448.hc1920701, hpExp := Block72448.hpExp920701, ht := by decide },
  { original := ⟨72706, by norm_num⟩, p := 920707, hp := Block72448.hp920707, r := 347589, t := 773872, hrt := by decide, hc1 := Block72448.hc1920707, hpExp := Block72448.hpExp920707, ht := by decide },
  { original := ⟨72707, by norm_num⟩, p := 920741, hp := Block72448.hp920741, r := 224696, t := 572666, hrt := by decide, hc1 := Block72448.hc1920741, hpExp := Block72448.hpExp920741, ht := by decide },
  { original := ⟨72708, by norm_num⟩, p := 920741, hp := Block72448.hp920741, r := 515329, t := 84930, hrt := by decide, hc1 := Block72448.hc1920741, hpExp := Block72448.hpExp920741, ht := by decide },
  { original := ⟨72709, by norm_num⟩, p := 920741, hp := Block72448.hp920741, r := 579735, t := 263145, hrt := by decide, hc1 := Block72448.hc1920741, hpExp := Block72448.hpExp920741, ht := by decide },
  { original := ⟨72710, by norm_num⟩, p := 920761, hp := Block72448.hp920761, r := 147409, t := 453838, hrt := by decide, hc1 := Block72448.hc1920761, hpExp := Block72448.hpExp920761, ht := by decide },
  { original := ⟨72711, by norm_num⟩, p := 920761, hp := Block72448.hp920761, r := 589711, t := 701118, hrt := by decide, hc1 := Block72448.hc1920761, hpExp := Block72448.hpExp920761, ht := by decide },
  { original := ⟨72712, by norm_num⟩, p := 920761, hp := Block72448.hp920761, r := 831123, t := 686566, hrt := by decide, hc1 := Block72448.hc1920761, hpExp := Block72448.hpExp920761, ht := by decide },
  { original := ⟨72713, by norm_num⟩, p := 920783, hp := Block72448.hp920783, r := 596816, t := 863823, hrt := by decide, hc1 := Block72448.hc1920783, hpExp := Block72448.hpExp920783, ht := by decide },
  { original := ⟨72714, by norm_num⟩, p := 920791, hp := Block72448.hp920791, r := 859980, t := 475325, hrt := by decide, hc1 := Block72448.hc1920791, hpExp := Block72448.hpExp920791, ht := by decide },
  { original := ⟨72715, by norm_num⟩, p := 920807, hp := Block72448.hp920807, r := 371651, t := 848299, hrt := by decide, hc1 := Block72448.hc1920807, hpExp := Block72448.hpExp920807, ht := by decide },
  { original := ⟨72716, by norm_num⟩, p := 920827, hp := Block72448.hp920827, r := 432693, t := 826113, hrt := by decide, hc1 := Block72448.hc1920827, hpExp := Block72448.hpExp920827, ht := by decide },
  { original := ⟨72717, by norm_num⟩, p := 920833, hp := Block72448.hp920833, r := 227797, t := 431913, hrt := by decide, hc1 := Block72448.hc1920833, hpExp := Block72448.hpExp920833, ht := by decide },
  { original := ⟨72718, by norm_num⟩, p := 920833, hp := Block72448.hp920833, r := 643287, t := 517195, hrt := by decide, hc1 := Block72448.hc1920833, hpExp := Block72448.hpExp920833, ht := by decide },
  { original := ⟨72719, by norm_num⟩, p := 920833, hp := Block72448.hp920833, r := 884848, t := 892558, hrt := by decide, hc1 := Block72448.hc1920833, hpExp := Block72448.hpExp920833, ht := by decide },
  { original := ⟨72720, by norm_num⟩, p := 920849, hp := Block72448.hp920849, r := 382846, t := 492455, hrt := by decide, hc1 := Block72448.hc1920849, hpExp := Block72448.hpExp920849, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime72448 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert72448 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert72448_original : CertSeq 72448 cert72448 := by intro i; fin_cases i <;> rfl

theorem cert72448_rawRoot (i : Fin 256) : rawEval (cert72448 i).p (cert72448 i).r = 0 := by
  exact cert_rawRoot (cert72448 i)

@[simp] theorem prime72448_absNorm (i : Fin 256) :
    (prime72448 i).asIdeal.absNorm = (cert72448 i).p := by
  simp [prime72448]

@[simp] theorem prime72448_inertiaDeg (i : Fin 256) :
    (prime72448 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime72448]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert72448_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert72448_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime72448_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime72448_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
