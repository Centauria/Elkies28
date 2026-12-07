import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block18944
theorem hp211979 : Nat.Prime 211979 := by norm_num
theorem hc1211979 : (K28Cubic.c1 : ZMod 211979) ≠ 0 := by decide
theorem hpExp211979 : ¬ 211979 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 211979 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp211997 : Nat.Prime 211997 := by norm_num
theorem hc1211997 : (K28Cubic.c1 : ZMod 211997) ≠ 0 := by decide
theorem hpExp211997 : ¬ 211997 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 211997 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp212029 : Nat.Prime 212029 := by norm_num
theorem hc1212029 : (K28Cubic.c1 : ZMod 212029) ≠ 0 := by decide
theorem hpExp212029 : ¬ 212029 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 212029 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp212039 : Nat.Prime 212039 := by norm_num
theorem hc1212039 : (K28Cubic.c1 : ZMod 212039) ≠ 0 := by decide
theorem hpExp212039 : ¬ 212039 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 212039 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp212057 : Nat.Prime 212057 := by norm_num
theorem hc1212057 : (K28Cubic.c1 : ZMod 212057) ≠ 0 := by decide
theorem hpExp212057 : ¬ 212057 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 212057 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp212081 : Nat.Prime 212081 := by norm_num
theorem hc1212081 : (K28Cubic.c1 : ZMod 212081) ≠ 0 := by decide
theorem hpExp212081 : ¬ 212081 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 212081 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp212099 : Nat.Prime 212099 := by norm_num
theorem hc1212099 : (K28Cubic.c1 : ZMod 212099) ≠ 0 := by decide
theorem hpExp212099 : ¬ 212099 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 212099 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp212117 : Nat.Prime 212117 := by norm_num
theorem hc1212117 : (K28Cubic.c1 : ZMod 212117) ≠ 0 := by decide
theorem hpExp212117 : ¬ 212117 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 212117 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp212123 : Nat.Prime 212123 := by norm_num
theorem hc1212123 : (K28Cubic.c1 : ZMod 212123) ≠ 0 := by decide
theorem hpExp212123 : ¬ 212123 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 212123 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp212131 : Nat.Prime 212131 := by norm_num
theorem hc1212131 : (K28Cubic.c1 : ZMod 212131) ≠ 0 := by decide
theorem hpExp212131 : ¬ 212131 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 212131 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp212167 : Nat.Prime 212167 := by norm_num
theorem hc1212167 : (K28Cubic.c1 : ZMod 212167) ≠ 0 := by decide
theorem hpExp212167 : ¬ 212167 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 212167 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp212183 : Nat.Prime 212183 := by norm_num
theorem hc1212183 : (K28Cubic.c1 : ZMod 212183) ≠ 0 := by decide
theorem hpExp212183 : ¬ 212183 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 212183 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp212207 : Nat.Prime 212207 := by norm_num
theorem hc1212207 : (K28Cubic.c1 : ZMod 212207) ≠ 0 := by decide
theorem hpExp212207 : ¬ 212207 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 212207 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp212209 : Nat.Prime 212209 := by norm_num
theorem hc1212209 : (K28Cubic.c1 : ZMod 212209) ≠ 0 := by decide
theorem hpExp212209 : ¬ 212209 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 212209 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp212227 : Nat.Prime 212227 := by norm_num
theorem hc1212227 : (K28Cubic.c1 : ZMod 212227) ≠ 0 := by decide
theorem hpExp212227 : ¬ 212227 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 212227 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp212281 : Nat.Prime 212281 := by norm_num
theorem hc1212281 : (K28Cubic.c1 : ZMod 212281) ≠ 0 := by decide
theorem hpExp212281 : ¬ 212281 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 212281 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp212293 : Nat.Prime 212293 := by norm_num
theorem hc1212293 : (K28Cubic.c1 : ZMod 212293) ≠ 0 := by decide
theorem hpExp212293 : ¬ 212293 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 212293 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp212353 : Nat.Prime 212353 := by norm_num
theorem hc1212353 : (K28Cubic.c1 : ZMod 212353) ≠ 0 := by decide
theorem hpExp212353 : ¬ 212353 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 212353 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp212369 : Nat.Prime 212369 := by norm_num
theorem hc1212369 : (K28Cubic.c1 : ZMod 212369) ≠ 0 := by decide
theorem hpExp212369 : ¬ 212369 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 212369 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp212383 : Nat.Prime 212383 := by norm_num
theorem hc1212383 : (K28Cubic.c1 : ZMod 212383) ≠ 0 := by decide
theorem hpExp212383 : ¬ 212383 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 212383 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp212411 : Nat.Prime 212411 := by norm_num
theorem hc1212411 : (K28Cubic.c1 : ZMod 212411) ≠ 0 := by decide
theorem hpExp212411 : ¬ 212411 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 212411 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp212419 : Nat.Prime 212419 := by norm_num
theorem hc1212419 : (K28Cubic.c1 : ZMod 212419) ≠ 0 := by decide
theorem hpExp212419 : ¬ 212419 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 212419 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp212423 : Nat.Prime 212423 := by norm_num
theorem hc1212423 : (K28Cubic.c1 : ZMod 212423) ≠ 0 := by decide
theorem hpExp212423 : ¬ 212423 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 212423 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp212437 : Nat.Prime 212437 := by norm_num
theorem hc1212437 : (K28Cubic.c1 : ZMod 212437) ≠ 0 := by decide
theorem hpExp212437 : ¬ 212437 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 212437 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp212447 : Nat.Prime 212447 := by norm_num
theorem hc1212447 : (K28Cubic.c1 : ZMod 212447) ≠ 0 := by decide
theorem hpExp212447 : ¬ 212447 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 212447 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp212453 : Nat.Prime 212453 := by norm_num
theorem hc1212453 : (K28Cubic.c1 : ZMod 212453) ≠ 0 := by decide
theorem hpExp212453 : ¬ 212453 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 212453 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp212507 : Nat.Prime 212507 := by norm_num
theorem hc1212507 : (K28Cubic.c1 : ZMod 212507) ≠ 0 := by decide
theorem hpExp212507 : ¬ 212507 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 212507 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp212557 : Nat.Prime 212557 := by norm_num
theorem hc1212557 : (K28Cubic.c1 : ZMod 212557) ≠ 0 := by decide
theorem hpExp212557 : ¬ 212557 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 212557 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp212561 : Nat.Prime 212561 := by norm_num
theorem hc1212561 : (K28Cubic.c1 : ZMod 212561) ≠ 0 := by decide
theorem hpExp212561 : ¬ 212561 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 212561 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp212587 : Nat.Prime 212587 := by norm_num
theorem hc1212587 : (K28Cubic.c1 : ZMod 212587) ≠ 0 := by decide
theorem hpExp212587 : ¬ 212587 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 212587 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp212593 : Nat.Prime 212593 := by norm_num
theorem hc1212593 : (K28Cubic.c1 : ZMod 212593) ≠ 0 := by decide
theorem hpExp212593 : ¬ 212593 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 212593 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp212627 : Nat.Prime 212627 := by norm_num
theorem hc1212627 : (K28Cubic.c1 : ZMod 212627) ≠ 0 := by decide
theorem hpExp212627 : ¬ 212627 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 212627 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp212633 : Nat.Prime 212633 := by norm_num
theorem hc1212633 : (K28Cubic.c1 : ZMod 212633) ≠ 0 := by decide
theorem hpExp212633 : ¬ 212633 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 212633 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp212651 : Nat.Prime 212651 := by norm_num
theorem hc1212651 : (K28Cubic.c1 : ZMod 212651) ≠ 0 := by decide
theorem hpExp212651 : ¬ 212651 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 212651 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp212669 : Nat.Prime 212669 := by norm_num
theorem hc1212669 : (K28Cubic.c1 : ZMod 212669) ≠ 0 := by decide
theorem hpExp212669 : ¬ 212669 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 212669 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp212671 : Nat.Prime 212671 := by norm_num
theorem hc1212671 : (K28Cubic.c1 : ZMod 212671) ≠ 0 := by decide
theorem hpExp212671 : ¬ 212671 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 212671 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp212677 : Nat.Prime 212677 := by norm_num
theorem hc1212677 : (K28Cubic.c1 : ZMod 212677) ≠ 0 := by decide
theorem hpExp212677 : ¬ 212677 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 212677 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp212683 : Nat.Prime 212683 := by norm_num
theorem hc1212683 : (K28Cubic.c1 : ZMod 212683) ≠ 0 := by decide
theorem hpExp212683 : ¬ 212683 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 212683 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp212791 : Nat.Prime 212791 := by norm_num
theorem hc1212791 : (K28Cubic.c1 : ZMod 212791) ≠ 0 := by decide
theorem hpExp212791 : ¬ 212791 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 212791 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp212801 : Nat.Prime 212801 := by norm_num
theorem hc1212801 : (K28Cubic.c1 : ZMod 212801) ≠ 0 := by decide
theorem hpExp212801 : ¬ 212801 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 212801 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp212827 : Nat.Prime 212827 := by norm_num
theorem hc1212827 : (K28Cubic.c1 : ZMod 212827) ≠ 0 := by decide
theorem hpExp212827 : ¬ 212827 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 212827 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp212843 : Nat.Prime 212843 := by norm_num
theorem hc1212843 : (K28Cubic.c1 : ZMod 212843) ≠ 0 := by decide
theorem hpExp212843 : ¬ 212843 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 212843 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp212851 : Nat.Prime 212851 := by norm_num
theorem hc1212851 : (K28Cubic.c1 : ZMod 212851) ≠ 0 := by decide
theorem hpExp212851 : ¬ 212851 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 212851 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp212869 : Nat.Prime 212869 := by norm_num
theorem hc1212869 : (K28Cubic.c1 : ZMod 212869) ≠ 0 := by decide
theorem hpExp212869 : ¬ 212869 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 212869 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp212881 : Nat.Prime 212881 := by norm_num
theorem hc1212881 : (K28Cubic.c1 : ZMod 212881) ≠ 0 := by decide
theorem hpExp212881 : ¬ 212881 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 212881 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp212923 : Nat.Prime 212923 := by norm_num
theorem hc1212923 : (K28Cubic.c1 : ZMod 212923) ≠ 0 := by decide
theorem hpExp212923 : ¬ 212923 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 212923 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp212969 : Nat.Prime 212969 := by norm_num
theorem hc1212969 : (K28Cubic.c1 : ZMod 212969) ≠ 0 := by decide
theorem hpExp212969 : ¬ 212969 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 212969 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp212987 : Nat.Prime 212987 := by norm_num
theorem hc1212987 : (K28Cubic.c1 : ZMod 212987) ≠ 0 := by decide
theorem hpExp212987 : ¬ 212987 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 212987 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp212999 : Nat.Prime 212999 := by norm_num
theorem hc1212999 : (K28Cubic.c1 : ZMod 212999) ≠ 0 := by decide
theorem hpExp212999 : ¬ 212999 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 212999 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp213029 : Nat.Prime 213029 := by norm_num
theorem hc1213029 : (K28Cubic.c1 : ZMod 213029) ≠ 0 := by decide
theorem hpExp213029 : ¬ 213029 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 213029 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp213043 : Nat.Prime 213043 := by norm_num
theorem hc1213043 : (K28Cubic.c1 : ZMod 213043) ≠ 0 := by decide
theorem hpExp213043 : ¬ 213043 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 213043 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp213067 : Nat.Prime 213067 := by norm_num
theorem hc1213067 : (K28Cubic.c1 : ZMod 213067) ≠ 0 := by decide
theorem hpExp213067 : ¬ 213067 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 213067 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp213091 : Nat.Prime 213091 := by norm_num
theorem hc1213091 : (K28Cubic.c1 : ZMod 213091) ≠ 0 := by decide
theorem hpExp213091 : ¬ 213091 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 213091 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp213097 : Nat.Prime 213097 := by norm_num
theorem hc1213097 : (K28Cubic.c1 : ZMod 213097) ≠ 0 := by decide
theorem hpExp213097 : ¬ 213097 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 213097 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp213119 : Nat.Prime 213119 := by norm_num
theorem hc1213119 : (K28Cubic.c1 : ZMod 213119) ≠ 0 := by decide
theorem hpExp213119 : ¬ 213119 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 213119 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp213131 : Nat.Prime 213131 := by norm_num
theorem hc1213131 : (K28Cubic.c1 : ZMod 213131) ≠ 0 := by decide
theorem hpExp213131 : ¬ 213131 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 213131 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp213133 : Nat.Prime 213133 := by norm_num
theorem hc1213133 : (K28Cubic.c1 : ZMod 213133) ≠ 0 := by decide
theorem hpExp213133 : ¬ 213133 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 213133 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp213149 : Nat.Prime 213149 := by norm_num
theorem hc1213149 : (K28Cubic.c1 : ZMod 213149) ≠ 0 := by decide
theorem hpExp213149 : ¬ 213149 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 213149 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp213181 : Nat.Prime 213181 := by norm_num
theorem hc1213181 : (K28Cubic.c1 : ZMod 213181) ≠ 0 := by decide
theorem hpExp213181 : ¬ 213181 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 213181 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp213193 : Nat.Prime 213193 := by norm_num
theorem hc1213193 : (K28Cubic.c1 : ZMod 213193) ≠ 0 := by decide
theorem hpExp213193 : ¬ 213193 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 213193 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp213209 : Nat.Prime 213209 := by norm_num
theorem hc1213209 : (K28Cubic.c1 : ZMod 213209) ≠ 0 := by decide
theorem hpExp213209 : ¬ 213209 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 213209 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp213223 : Nat.Prime 213223 := by norm_num
theorem hc1213223 : (K28Cubic.c1 : ZMod 213223) ≠ 0 := by decide
theorem hpExp213223 : ¬ 213223 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 213223 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp213229 : Nat.Prime 213229 := by norm_num
theorem hc1213229 : (K28Cubic.c1 : ZMod 213229) ≠ 0 := by decide
theorem hpExp213229 : ¬ 213229 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 213229 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp213247 : Nat.Prime 213247 := by norm_num
theorem hc1213247 : (K28Cubic.c1 : ZMod 213247) ≠ 0 := by decide
theorem hpExp213247 : ¬ 213247 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 213247 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp213253 : Nat.Prime 213253 := by norm_num
theorem hc1213253 : (K28Cubic.c1 : ZMod 213253) ≠ 0 := by decide
theorem hpExp213253 : ¬ 213253 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 213253 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp213281 : Nat.Prime 213281 := by norm_num
theorem hc1213281 : (K28Cubic.c1 : ZMod 213281) ≠ 0 := by decide
theorem hpExp213281 : ¬ 213281 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 213281 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp213287 : Nat.Prime 213287 := by norm_num
theorem hc1213287 : (K28Cubic.c1 : ZMod 213287) ≠ 0 := by decide
theorem hpExp213287 : ¬ 213287 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 213287 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp213289 : Nat.Prime 213289 := by norm_num
theorem hc1213289 : (K28Cubic.c1 : ZMod 213289) ≠ 0 := by decide
theorem hpExp213289 : ¬ 213289 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 213289 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp213329 : Nat.Prime 213329 := by norm_num
theorem hc1213329 : (K28Cubic.c1 : ZMod 213329) ≠ 0 := by decide
theorem hpExp213329 : ¬ 213329 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 213329 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp213337 : Nat.Prime 213337 := by norm_num
theorem hc1213337 : (K28Cubic.c1 : ZMod 213337) ≠ 0 := by decide
theorem hpExp213337 : ¬ 213337 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 213337 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp213359 : Nat.Prime 213359 := by norm_num
theorem hc1213359 : (K28Cubic.c1 : ZMod 213359) ≠ 0 := by decide
theorem hpExp213359 : ¬ 213359 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 213359 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp213361 : Nat.Prime 213361 := by norm_num
theorem hc1213361 : (K28Cubic.c1 : ZMod 213361) ≠ 0 := by decide
theorem hpExp213361 : ¬ 213361 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 213361 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp213383 : Nat.Prime 213383 := by norm_num
theorem hc1213383 : (K28Cubic.c1 : ZMod 213383) ≠ 0 := by decide
theorem hpExp213383 : ¬ 213383 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 213383 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp213397 : Nat.Prime 213397 := by norm_num
theorem hc1213397 : (K28Cubic.c1 : ZMod 213397) ≠ 0 := by decide
theorem hpExp213397 : ¬ 213397 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 213397 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp213407 : Nat.Prime 213407 := by norm_num
theorem hc1213407 : (K28Cubic.c1 : ZMod 213407) ≠ 0 := by decide
theorem hpExp213407 : ¬ 213407 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 213407 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp213449 : Nat.Prime 213449 := by norm_num
theorem hc1213449 : (K28Cubic.c1 : ZMod 213449) ≠ 0 := by decide
theorem hpExp213449 : ¬ 213449 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 213449 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp213461 : Nat.Prime 213461 := by norm_num
theorem hc1213461 : (K28Cubic.c1 : ZMod 213461) ≠ 0 := by decide
theorem hpExp213461 : ¬ 213461 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 213461 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp213467 : Nat.Prime 213467 := by norm_num
theorem hc1213467 : (K28Cubic.c1 : ZMod 213467) ≠ 0 := by decide
theorem hpExp213467 : ¬ 213467 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 213467 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp213481 : Nat.Prime 213481 := by norm_num
theorem hc1213481 : (K28Cubic.c1 : ZMod 213481) ≠ 0 := by decide
theorem hpExp213481 : ¬ 213481 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 213481 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp213523 : Nat.Prime 213523 := by norm_num
theorem hc1213523 : (K28Cubic.c1 : ZMod 213523) ≠ 0 := by decide
theorem hpExp213523 : ¬ 213523 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 213523 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp213533 : Nat.Prime 213533 := by norm_num
theorem hc1213533 : (K28Cubic.c1 : ZMod 213533) ≠ 0 := by decide
theorem hpExp213533 : ¬ 213533 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 213533 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp213539 : Nat.Prime 213539 := by norm_num
theorem hc1213539 : (K28Cubic.c1 : ZMod 213539) ≠ 0 := by decide
theorem hpExp213539 : ¬ 213539 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 213539 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp213557 : Nat.Prime 213557 := by norm_num
theorem hc1213557 : (K28Cubic.c1 : ZMod 213557) ≠ 0 := by decide
theorem hpExp213557 : ¬ 213557 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 213557 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp213589 : Nat.Prime 213589 := by norm_num
theorem hc1213589 : (K28Cubic.c1 : ZMod 213589) ≠ 0 := by decide
theorem hpExp213589 : ¬ 213589 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 213589 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp213599 : Nat.Prime 213599 := by norm_num
theorem hc1213599 : (K28Cubic.c1 : ZMod 213599) ≠ 0 := by decide
theorem hpExp213599 : ¬ 213599 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 213599 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp213611 : Nat.Prime 213611 := by norm_num
theorem hc1213611 : (K28Cubic.c1 : ZMod 213611) ≠ 0 := by decide
theorem hpExp213611 : ¬ 213611 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 213611 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp213613 : Nat.Prime 213613 := by norm_num
theorem hc1213613 : (K28Cubic.c1 : ZMod 213613) ≠ 0 := by decide
theorem hpExp213613 : ¬ 213613 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 213613 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp213623 : Nat.Prime 213623 := by norm_num
theorem hc1213623 : (K28Cubic.c1 : ZMod 213623) ≠ 0 := by decide
theorem hpExp213623 : ¬ 213623 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 213623 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp213641 : Nat.Prime 213641 := by norm_num
theorem hc1213641 : (K28Cubic.c1 : ZMod 213641) ≠ 0 := by decide
theorem hpExp213641 : ¬ 213641 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 213641 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp213649 : Nat.Prime 213649 := by norm_num
theorem hc1213649 : (K28Cubic.c1 : ZMod 213649) ≠ 0 := by decide
theorem hpExp213649 : ¬ 213649 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 213649 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp213721 : Nat.Prime 213721 := by norm_num
theorem hc1213721 : (K28Cubic.c1 : ZMod 213721) ≠ 0 := by decide
theorem hpExp213721 : ¬ 213721 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 213721 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp213727 : Nat.Prime 213727 := by norm_num
theorem hc1213727 : (K28Cubic.c1 : ZMod 213727) ≠ 0 := by decide
theorem hpExp213727 : ¬ 213727 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 213727 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp213737 : Nat.Prime 213737 := by norm_num
theorem hc1213737 : (K28Cubic.c1 : ZMod 213737) ≠ 0 := by decide
theorem hpExp213737 : ¬ 213737 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 213737 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp213751 : Nat.Prime 213751 := by norm_num
theorem hc1213751 : (K28Cubic.c1 : ZMod 213751) ≠ 0 := by decide
theorem hpExp213751 : ¬ 213751 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 213751 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp213821 : Nat.Prime 213821 := by norm_num
theorem hc1213821 : (K28Cubic.c1 : ZMod 213821) ≠ 0 := by decide
theorem hpExp213821 : ¬ 213821 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 213821 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp213827 : Nat.Prime 213827 := by norm_num
theorem hc1213827 : (K28Cubic.c1 : ZMod 213827) ≠ 0 := by decide
theorem hpExp213827 : ¬ 213827 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 213827 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp213833 : Nat.Prime 213833 := by norm_num
theorem hc1213833 : (K28Cubic.c1 : ZMod 213833) ≠ 0 := by decide
theorem hpExp213833 : ¬ 213833 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 213833 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp213847 : Nat.Prime 213847 := by norm_num
theorem hc1213847 : (K28Cubic.c1 : ZMod 213847) ≠ 0 := by decide
theorem hpExp213847 : ¬ 213847 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 213847 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp213859 : Nat.Prime 213859 := by norm_num
theorem hc1213859 : (K28Cubic.c1 : ZMod 213859) ≠ 0 := by decide
theorem hpExp213859 : ¬ 213859 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 213859 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp213881 : Nat.Prime 213881 := by norm_num
theorem hc1213881 : (K28Cubic.c1 : ZMod 213881) ≠ 0 := by decide
theorem hpExp213881 : ¬ 213881 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 213881 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp213887 : Nat.Prime 213887 := by norm_num
theorem hc1213887 : (K28Cubic.c1 : ZMod 213887) ≠ 0 := by decide
theorem hpExp213887 : ¬ 213887 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 213887 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp213901 : Nat.Prime 213901 := by norm_num
theorem hc1213901 : (K28Cubic.c1 : ZMod 213901) ≠ 0 := by decide
theorem hpExp213901 : ¬ 213901 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 213901 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp213919 : Nat.Prime 213919 := by norm_num
theorem hc1213919 : (K28Cubic.c1 : ZMod 213919) ≠ 0 := by decide
theorem hpExp213919 : ¬ 213919 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 213919 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp213929 : Nat.Prime 213929 := by norm_num
theorem hc1213929 : (K28Cubic.c1 : ZMod 213929) ≠ 0 := by decide
theorem hpExp213929 : ¬ 213929 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 213929 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp213943 : Nat.Prime 213943 := by norm_num
theorem hc1213943 : (K28Cubic.c1 : ZMod 213943) ≠ 0 := by decide
theorem hpExp213943 : ¬ 213943 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 213943 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp213953 : Nat.Prime 213953 := by norm_num
theorem hc1213953 : (K28Cubic.c1 : ZMod 213953) ≠ 0 := by decide
theorem hpExp213953 : ¬ 213953 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 213953 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp213973 : Nat.Prime 213973 := by norm_num
theorem hc1213973 : (K28Cubic.c1 : ZMod 213973) ≠ 0 := by decide
theorem hpExp213973 : ¬ 213973 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 213973 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp213977 : Nat.Prime 213977 := by norm_num
theorem hc1213977 : (K28Cubic.c1 : ZMod 213977) ≠ 0 := by decide
theorem hpExp213977 : ¬ 213977 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 213977 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp214003 : Nat.Prime 214003 := by norm_num
theorem hc1214003 : (K28Cubic.c1 : ZMod 214003) ≠ 0 := by decide
theorem hpExp214003 : ¬ 214003 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 214003 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp214007 : Nat.Prime 214007 := by norm_num
theorem hc1214007 : (K28Cubic.c1 : ZMod 214007) ≠ 0 := by decide
theorem hpExp214007 : ¬ 214007 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 214007 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp214009 : Nat.Prime 214009 := by norm_num
theorem hc1214009 : (K28Cubic.c1 : ZMod 214009) ≠ 0 := by decide
theorem hpExp214009 : ¬ 214009 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 214009 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp214031 : Nat.Prime 214031 := by norm_num
theorem hc1214031 : (K28Cubic.c1 : ZMod 214031) ≠ 0 := by decide
theorem hpExp214031 : ¬ 214031 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 214031 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp214043 : Nat.Prime 214043 := by norm_num
theorem hc1214043 : (K28Cubic.c1 : ZMod 214043) ≠ 0 := by decide
theorem hpExp214043 : ¬ 214043 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 214043 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp214051 : Nat.Prime 214051 := by norm_num
theorem hc1214051 : (K28Cubic.c1 : ZMod 214051) ≠ 0 := by decide
theorem hpExp214051 : ¬ 214051 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 214051 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp214063 : Nat.Prime 214063 := by norm_num
theorem hc1214063 : (K28Cubic.c1 : ZMod 214063) ≠ 0 := by decide
theorem hpExp214063 : ¬ 214063 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 214063 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp214087 : Nat.Prime 214087 := by norm_num
theorem hc1214087 : (K28Cubic.c1 : ZMod 214087) ≠ 0 := by decide
theorem hpExp214087 : ¬ 214087 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 214087 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp214133 : Nat.Prime 214133 := by norm_num
theorem hc1214133 : (K28Cubic.c1 : ZMod 214133) ≠ 0 := by decide
theorem hpExp214133 : ¬ 214133 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 214133 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp214163 : Nat.Prime 214163 := by norm_num
theorem hc1214163 : (K28Cubic.c1 : ZMod 214163) ≠ 0 := by decide
theorem hpExp214163 : ¬ 214163 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 214163 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp214177 : Nat.Prime 214177 := by norm_num
theorem hc1214177 : (K28Cubic.c1 : ZMod 214177) ≠ 0 := by decide
theorem hpExp214177 : ¬ 214177 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 214177 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp214189 : Nat.Prime 214189 := by norm_num
theorem hc1214189 : (K28Cubic.c1 : ZMod 214189) ≠ 0 := by decide
theorem hpExp214189 : ¬ 214189 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 214189 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp214211 : Nat.Prime 214211 := by norm_num
theorem hc1214211 : (K28Cubic.c1 : ZMod 214211) ≠ 0 := by decide
theorem hpExp214211 : ¬ 214211 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 214211 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp214213 : Nat.Prime 214213 := by norm_num
theorem hc1214213 : (K28Cubic.c1 : ZMod 214213) ≠ 0 := by decide
theorem hpExp214213 : ¬ 214213 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 214213 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp214219 : Nat.Prime 214219 := by norm_num
theorem hc1214219 : (K28Cubic.c1 : ZMod 214219) ≠ 0 := by decide
theorem hpExp214219 : ¬ 214219 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 214219 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp214243 : Nat.Prime 214243 := by norm_num
theorem hc1214243 : (K28Cubic.c1 : ZMod 214243) ≠ 0 := by decide
theorem hpExp214243 : ¬ 214243 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 214243 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp214283 : Nat.Prime 214283 := by norm_num
theorem hc1214283 : (K28Cubic.c1 : ZMod 214283) ≠ 0 := by decide
theorem hpExp214283 : ¬ 214283 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 214283 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp214297 : Nat.Prime 214297 := by norm_num
theorem hc1214297 : (K28Cubic.c1 : ZMod 214297) ≠ 0 := by decide
theorem hpExp214297 : ¬ 214297 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 214297 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp214309 : Nat.Prime 214309 := by norm_num
theorem hc1214309 : (K28Cubic.c1 : ZMod 214309) ≠ 0 := by decide
theorem hpExp214309 : ¬ 214309 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 214309 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp214351 : Nat.Prime 214351 := by norm_num
theorem hc1214351 : (K28Cubic.c1 : ZMod 214351) ≠ 0 := by decide
theorem hpExp214351 : ¬ 214351 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 214351 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp214373 : Nat.Prime 214373 := by norm_num
theorem hc1214373 : (K28Cubic.c1 : ZMod 214373) ≠ 0 := by decide
theorem hpExp214373 : ¬ 214373 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 214373 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp214381 : Nat.Prime 214381 := by norm_num
theorem hc1214381 : (K28Cubic.c1 : ZMod 214381) ≠ 0 := by decide
theorem hpExp214381 : ¬ 214381 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 214381 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp214433 : Nat.Prime 214433 := by norm_num
theorem hc1214433 : (K28Cubic.c1 : ZMod 214433) ≠ 0 := by decide
theorem hpExp214433 : ¬ 214433 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 214433 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp214439 : Nat.Prime 214439 := by norm_num
theorem hc1214439 : (K28Cubic.c1 : ZMod 214439) ≠ 0 := by decide
theorem hpExp214439 : ¬ 214439 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 214439 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp214451 : Nat.Prime 214451 := by norm_num
theorem hc1214451 : (K28Cubic.c1 : ZMod 214451) ≠ 0 := by decide
theorem hpExp214451 : ¬ 214451 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 214451 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp214457 : Nat.Prime 214457 := by norm_num
theorem hc1214457 : (K28Cubic.c1 : ZMod 214457) ≠ 0 := by decide
theorem hpExp214457 : ¬ 214457 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 214457 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp214469 : Nat.Prime 214469 := by norm_num
theorem hc1214469 : (K28Cubic.c1 : ZMod 214469) ≠ 0 := by decide
theorem hpExp214469 : ¬ 214469 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 214469 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp214481 : Nat.Prime 214481 := by norm_num
theorem hc1214481 : (K28Cubic.c1 : ZMod 214481) ≠ 0 := by decide
theorem hpExp214481 : ¬ 214481 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 214481 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp214499 : Nat.Prime 214499 := by norm_num
theorem hc1214499 : (K28Cubic.c1 : ZMod 214499) ≠ 0 := by decide
theorem hpExp214499 : ¬ 214499 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 214499 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp214507 : Nat.Prime 214507 := by norm_num
theorem hc1214507 : (K28Cubic.c1 : ZMod 214507) ≠ 0 := by decide
theorem hpExp214507 : ¬ 214507 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 214507 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp214517 : Nat.Prime 214517 := by norm_num
theorem hc1214517 : (K28Cubic.c1 : ZMod 214517) ≠ 0 := by decide
theorem hpExp214517 : ¬ 214517 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 214517 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp214519 : Nat.Prime 214519 := by norm_num
theorem hc1214519 : (K28Cubic.c1 : ZMod 214519) ≠ 0 := by decide
theorem hpExp214519 : ¬ 214519 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 214519 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp214559 : Nat.Prime 214559 := by norm_num
theorem hc1214559 : (K28Cubic.c1 : ZMod 214559) ≠ 0 := by decide
theorem hpExp214559 : ¬ 214559 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 214559 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp214561 : Nat.Prime 214561 := by norm_num
theorem hc1214561 : (K28Cubic.c1 : ZMod 214561) ≠ 0 := by decide
theorem hpExp214561 : ¬ 214561 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 214561 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp214589 : Nat.Prime 214589 := by norm_num
theorem hc1214589 : (K28Cubic.c1 : ZMod 214589) ≠ 0 := by decide
theorem hpExp214589 : ¬ 214589 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 214589 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp214607 : Nat.Prime 214607 := by norm_num
theorem hc1214607 : (K28Cubic.c1 : ZMod 214607) ≠ 0 := by decide
theorem hpExp214607 : ¬ 214607 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 214607 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp214639 : Nat.Prime 214639 := by norm_num
theorem hc1214639 : (K28Cubic.c1 : ZMod 214639) ≠ 0 := by decide
theorem hpExp214639 : ¬ 214639 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 214639 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp214667 : Nat.Prime 214667 := by norm_num
theorem hc1214667 : (K28Cubic.c1 : ZMod 214667) ≠ 0 := by decide
theorem hpExp214667 : ¬ 214667 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 214667 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp214691 : Nat.Prime 214691 := by norm_num
theorem hc1214691 : (K28Cubic.c1 : ZMod 214691) ≠ 0 := by decide
theorem hpExp214691 : ¬ 214691 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 214691 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp214729 : Nat.Prime 214729 := by norm_num
theorem hc1214729 : (K28Cubic.c1 : ZMod 214729) ≠ 0 := by decide
theorem hpExp214729 : ¬ 214729 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 214729 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp214733 : Nat.Prime 214733 := by norm_num
theorem hc1214733 : (K28Cubic.c1 : ZMod 214733) ≠ 0 := by decide
theorem hpExp214733 : ¬ 214733 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 214733 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp214759 : Nat.Prime 214759 := by norm_num
theorem hc1214759 : (K28Cubic.c1 : ZMod 214759) ≠ 0 := by decide
theorem hpExp214759 : ¬ 214759 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 214759 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp214771 : Nat.Prime 214771 := by norm_num
theorem hc1214771 : (K28Cubic.c1 : ZMod 214771) ≠ 0 := by decide
theorem hpExp214771 : ¬ 214771 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 214771 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp214783 : Nat.Prime 214783 := by norm_num
theorem hc1214783 : (K28Cubic.c1 : ZMod 214783) ≠ 0 := by decide
theorem hpExp214783 : ¬ 214783 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 214783 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp214787 : Nat.Prime 214787 := by norm_num
theorem hc1214787 : (K28Cubic.c1 : ZMod 214787) ≠ 0 := by decide
theorem hpExp214787 : ¬ 214787 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 214787 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp214789 : Nat.Prime 214789 := by norm_num
theorem hc1214789 : (K28Cubic.c1 : ZMod 214789) ≠ 0 := by decide
theorem hpExp214789 : ¬ 214789 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 214789 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp214807 : Nat.Prime 214807 := by norm_num
theorem hc1214807 : (K28Cubic.c1 : ZMod 214807) ≠ 0 := by decide
theorem hpExp214807 : ¬ 214807 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 214807 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp214817 : Nat.Prime 214817 := by norm_num
theorem hc1214817 : (K28Cubic.c1 : ZMod 214817) ≠ 0 := by decide
theorem hpExp214817 : ¬ 214817 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 214817 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp214831 : Nat.Prime 214831 := by norm_num
theorem hc1214831 : (K28Cubic.c1 : ZMod 214831) ≠ 0 := by decide
theorem hpExp214831 : ¬ 214831 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 214831 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp214849 : Nat.Prime 214849 := by norm_num
theorem hc1214849 : (K28Cubic.c1 : ZMod 214849) ≠ 0 := by decide
theorem hpExp214849 : ¬ 214849 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 214849 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp214883 : Nat.Prime 214883 := by norm_num
theorem hc1214883 : (K28Cubic.c1 : ZMod 214883) ≠ 0 := by decide
theorem hpExp214883 : ¬ 214883 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 214883 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp214891 : Nat.Prime 214891 := by norm_num
theorem hc1214891 : (K28Cubic.c1 : ZMod 214891) ≠ 0 := by decide
theorem hpExp214891 : ¬ 214891 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 214891 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp214913 : Nat.Prime 214913 := by norm_num
theorem hc1214913 : (K28Cubic.c1 : ZMod 214913) ≠ 0 := by decide
theorem hpExp214913 : ¬ 214913 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 214913 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp214987 : Nat.Prime 214987 := by norm_num
theorem hc1214987 : (K28Cubic.c1 : ZMod 214987) ≠ 0 := by decide
theorem hpExp214987 : ¬ 214987 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 214987 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp214993 : Nat.Prime 214993 := by norm_num
theorem hc1214993 : (K28Cubic.c1 : ZMod 214993) ≠ 0 := by decide
theorem hpExp214993 : ¬ 214993 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 214993 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp215077 : Nat.Prime 215077 := by norm_num
theorem hc1215077 : (K28Cubic.c1 : ZMod 215077) ≠ 0 := by decide
theorem hpExp215077 : ¬ 215077 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 215077 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp215087 : Nat.Prime 215087 := by norm_num
theorem hc1215087 : (K28Cubic.c1 : ZMod 215087) ≠ 0 := by decide
theorem hpExp215087 : ¬ 215087 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 215087 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp215123 : Nat.Prime 215123 := by norm_num
theorem hc1215123 : (K28Cubic.c1 : ZMod 215123) ≠ 0 := by decide
theorem hpExp215123 : ¬ 215123 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 215123 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp215141 : Nat.Prime 215141 := by norm_num
theorem hc1215141 : (K28Cubic.c1 : ZMod 215141) ≠ 0 := by decide
theorem hpExp215141 : ¬ 215141 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 215141 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp215179 : Nat.Prime 215179 := by norm_num
theorem hc1215179 : (K28Cubic.c1 : ZMod 215179) ≠ 0 := by decide
theorem hpExp215179 : ¬ 215179 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 215179 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp215183 : Nat.Prime 215183 := by norm_num
theorem hc1215183 : (K28Cubic.c1 : ZMod 215183) ≠ 0 := by decide
theorem hpExp215183 : ¬ 215183 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 215183 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block18944

/-- Raw-root certificates 18944 through 19199; original columns are stored explicitly. -/
def cert18944 : Fin 256 → RootCert := ![
  { original := ⟨18961, by norm_num⟩, p := 211979, hp := Block18944.hp211979, r := 71777, t := 86983, hrt := by decide, hc1 := Block18944.hc1211979, hpExp := Block18944.hpExp211979, ht := by decide },
  { original := ⟨18962, by norm_num⟩, p := 211979, hp := Block18944.hp211979, r := 110829, t := 88595, hrt := by decide, hc1 := Block18944.hc1211979, hpExp := Block18944.hpExp211979, ht := by decide },
  { original := ⟨18963, by norm_num⟩, p := 211997, hp := Block18944.hp211997, r := 52722, t := 89382, hrt := by decide, hc1 := Block18944.hc1211997, hpExp := Block18944.hpExp211997, ht := by decide },
  { original := ⟨18964, by norm_num⟩, p := 212029, hp := Block18944.hp212029, r := 202019, t := 124927, hrt := by decide, hc1 := Block18944.hc1212029, hpExp := Block18944.hpExp212029, ht := by decide },
  { original := ⟨18965, by norm_num⟩, p := 212039, hp := Block18944.hp212039, r := 9730, t := 78346, hrt := by decide, hc1 := Block18944.hc1212039, hpExp := Block18944.hpExp212039, ht := by decide },
  { original := ⟨18966, by norm_num⟩, p := 212039, hp := Block18944.hp212039, r := 79701, t := 1697, hrt := by decide, hc1 := Block18944.hc1212039, hpExp := Block18944.hpExp212039, ht := by decide },
  { original := ⟨18967, by norm_num⟩, p := 212039, hp := Block18944.hp212039, r := 200100, t := 131996, hrt := by decide, hc1 := Block18944.hc1212039, hpExp := Block18944.hpExp212039, ht := by decide },
  { original := ⟨18968, by norm_num⟩, p := 212057, hp := Block18944.hp212057, r := 122355, t := 211492, hrt := by decide, hc1 := Block18944.hc1212057, hpExp := Block18944.hpExp212057, ht := by decide },
  { original := ⟨18969, by norm_num⟩, p := 212081, hp := Block18944.hp212081, r := 135388, t := 69010, hrt := by decide, hc1 := Block18944.hc1212081, hpExp := Block18944.hpExp212081, ht := by decide },
  { original := ⟨18970, by norm_num⟩, p := 212099, hp := Block18944.hp212099, r := 148762, t := 137143, hrt := by decide, hc1 := Block18944.hc1212099, hpExp := Block18944.hpExp212099, ht := by decide },
  { original := ⟨18971, by norm_num⟩, p := 212117, hp := Block18944.hp212117, r := 22471, t := 193640, hrt := by decide, hc1 := Block18944.hc1212117, hpExp := Block18944.hpExp212117, ht := by decide },
  { original := ⟨18972, by norm_num⟩, p := 212117, hp := Block18944.hp212117, r := 184790, t := 20234, hrt := by decide, hc1 := Block18944.hc1212117, hpExp := Block18944.hpExp212117, ht := by decide },
  { original := ⟨18973, by norm_num⟩, p := 212117, hp := Block18944.hp212117, r := 187101, t := 210360, hrt := by decide, hc1 := Block18944.hc1212117, hpExp := Block18944.hpExp212117, ht := by decide },
  { original := ⟨18974, by norm_num⟩, p := 212123, hp := Block18944.hp212123, r := 41489, t := 184388, hrt := by decide, hc1 := Block18944.hc1212123, hpExp := Block18944.hpExp212123, ht := by decide },
  { original := ⟨18975, by norm_num⟩, p := 212131, hp := Block18944.hp212131, r := 18336, t := 157819, hrt := by decide, hc1 := Block18944.hc1212131, hpExp := Block18944.hpExp212131, ht := by decide },
  { original := ⟨18976, by norm_num⟩, p := 212167, hp := Block18944.hp212167, r := 127198, t := 145042, hrt := by decide, hc1 := Block18944.hc1212167, hpExp := Block18944.hpExp212167, ht := by decide },
  { original := ⟨18977, by norm_num⟩, p := 212183, hp := Block18944.hp212183, r := 28884, t := 17429, hrt := by decide, hc1 := Block18944.hc1212183, hpExp := Block18944.hpExp212183, ht := by decide },
  { original := ⟨18978, by norm_num⟩, p := 212183, hp := Block18944.hp212183, r := 128109, t := 177580, hrt := by decide, hc1 := Block18944.hc1212183, hpExp := Block18944.hpExp212183, ht := by decide },
  { original := ⟨18979, by norm_num⟩, p := 212183, hp := Block18944.hp212183, r := 187590, t := 17174, hrt := by decide, hc1 := Block18944.hc1212183, hpExp := Block18944.hpExp212183, ht := by decide },
  { original := ⟨18980, by norm_num⟩, p := 212207, hp := Block18944.hp212207, r := 2305, t := 14167, hrt := by decide, hc1 := Block18944.hc1212207, hpExp := Block18944.hpExp212207, ht := by decide },
  { original := ⟨18981, by norm_num⟩, p := 212207, hp := Block18944.hp212207, r := 11728, t := 162430, hrt := by decide, hc1 := Block18944.hc1212207, hpExp := Block18944.hpExp212207, ht := by decide },
  { original := ⟨18982, by norm_num⟩, p := 212207, hp := Block18944.hp212207, r := 64280, t := 35610, hrt := by decide, hc1 := Block18944.hc1212207, hpExp := Block18944.hpExp212207, ht := by decide },
  { original := ⟨18983, by norm_num⟩, p := 212209, hp := Block18944.hp212209, r := 71881, t := 138877, hrt := by decide, hc1 := Block18944.hc1212209, hpExp := Block18944.hpExp212209, ht := by decide },
  { original := ⟨18984, by norm_num⟩, p := 212227, hp := Block18944.hp212227, r := 32956, t := 202234, hrt := by decide, hc1 := Block18944.hc1212227, hpExp := Block18944.hpExp212227, ht := by decide },
  { original := ⟨18985, by norm_num⟩, p := 212227, hp := Block18944.hp212227, r := 113490, t := 11737, hrt := by decide, hc1 := Block18944.hc1212227, hpExp := Block18944.hpExp212227, ht := by decide },
  { original := ⟨18986, by norm_num⟩, p := 212227, hp := Block18944.hp212227, r := 168733, t := 210483, hrt := by decide, hc1 := Block18944.hc1212227, hpExp := Block18944.hpExp212227, ht := by decide },
  { original := ⟨18987, by norm_num⟩, p := 212281, hp := Block18944.hp212281, r := 156952, t := 60947, hrt := by decide, hc1 := Block18944.hc1212281, hpExp := Block18944.hpExp212281, ht := by decide },
  { original := ⟨18988, by norm_num⟩, p := 212293, hp := Block18944.hp212293, r := 120028, t := 114129, hrt := by decide, hc1 := Block18944.hc1212293, hpExp := Block18944.hpExp212293, ht := by decide },
  { original := ⟨18989, by norm_num⟩, p := 212353, hp := Block18944.hp212353, r := 40385, t := 9816, hrt := by decide, hc1 := Block18944.hc1212353, hpExp := Block18944.hpExp212353, ht := by decide },
  { original := ⟨18990, by norm_num⟩, p := 212369, hp := Block18944.hp212369, r := 7923, t := 25267, hrt := by decide, hc1 := Block18944.hc1212369, hpExp := Block18944.hpExp212369, ht := by decide },
  { original := ⟨18991, by norm_num⟩, p := 212383, hp := Block18944.hp212383, r := 1103, t := 30113, hrt := by decide, hc1 := Block18944.hc1212383, hpExp := Block18944.hpExp212383, ht := by decide },
  { original := ⟨18992, by norm_num⟩, p := 212383, hp := Block18944.hp212383, r := 104185, t := 24609, hrt := by decide, hc1 := Block18944.hc1212383, hpExp := Block18944.hpExp212383, ht := by decide },
  { original := ⟨18993, by norm_num⟩, p := 212383, hp := Block18944.hp212383, r := 127878, t := 157661, hrt := by decide, hc1 := Block18944.hc1212383, hpExp := Block18944.hpExp212383, ht := by decide },
  { original := ⟨18994, by norm_num⟩, p := 212411, hp := Block18944.hp212411, r := 3202, t := 133002, hrt := by decide, hc1 := Block18944.hc1212411, hpExp := Block18944.hpExp212411, ht := by decide },
  { original := ⟨18995, by norm_num⟩, p := 212419, hp := Block18944.hp212419, r := 147768, t := 35397, hrt := by decide, hc1 := Block18944.hc1212419, hpExp := Block18944.hpExp212419, ht := by decide },
  { original := ⟨18996, by norm_num⟩, p := 212423, hp := Block18944.hp212423, r := 52049, t := 137703, hrt := by decide, hc1 := Block18944.hc1212423, hpExp := Block18944.hpExp212423, ht := by decide },
  { original := ⟨18997, by norm_num⟩, p := 212423, hp := Block18944.hp212423, r := 137457, t := 49618, hrt := by decide, hc1 := Block18944.hc1212423, hpExp := Block18944.hpExp212423, ht := by decide },
  { original := ⟨18998, by norm_num⟩, p := 212423, hp := Block18944.hp212423, r := 139437, t := 25102, hrt := by decide, hc1 := Block18944.hc1212423, hpExp := Block18944.hpExp212423, ht := by decide },
  { original := ⟨18999, by norm_num⟩, p := 212437, hp := Block18944.hp212437, r := 63906, t := 90834, hrt := by decide, hc1 := Block18944.hc1212437, hpExp := Block18944.hpExp212437, ht := by decide },
  { original := ⟨19000, by norm_num⟩, p := 212447, hp := Block18944.hp212447, r := 107278, t := 73051, hrt := by decide, hc1 := Block18944.hc1212447, hpExp := Block18944.hpExp212447, ht := by decide },
  { original := ⟨19001, by norm_num⟩, p := 212453, hp := Block18944.hp212453, r := 35055, t := 91694, hrt := by decide, hc1 := Block18944.hc1212453, hpExp := Block18944.hpExp212453, ht := by decide },
  { original := ⟨19002, by norm_num⟩, p := 212507, hp := Block18944.hp212507, r := 37153, t := 55918, hrt := by decide, hc1 := Block18944.hc1212507, hpExp := Block18944.hpExp212507, ht := by decide },
  { original := ⟨19003, by norm_num⟩, p := 212507, hp := Block18944.hp212507, r := 108380, t := 11072, hrt := by decide, hc1 := Block18944.hc1212507, hpExp := Block18944.hpExp212507, ht := by decide },
  { original := ⟨19004, by norm_num⟩, p := 212507, hp := Block18944.hp212507, r := 139742, t := 145517, hrt := by decide, hc1 := Block18944.hc1212507, hpExp := Block18944.hpExp212507, ht := by decide },
  { original := ⟨19005, by norm_num⟩, p := 212557, hp := Block18944.hp212557, r := 62345, t := 166228, hrt := by decide, hc1 := Block18944.hc1212557, hpExp := Block18944.hpExp212557, ht := by decide },
  { original := ⟨19006, by norm_num⟩, p := 212561, hp := Block18944.hp212561, r := 80677, t := 4505, hrt := by decide, hc1 := Block18944.hc1212561, hpExp := Block18944.hpExp212561, ht := by decide },
  { original := ⟨19007, by norm_num⟩, p := 212561, hp := Block18944.hp212561, r := 87672, t := 84835, hrt := by decide, hc1 := Block18944.hc1212561, hpExp := Block18944.hpExp212561, ht := by decide },
  { original := ⟨19008, by norm_num⟩, p := 212561, hp := Block18944.hp212561, r := 89718, t := 123221, hrt := by decide, hc1 := Block18944.hc1212561, hpExp := Block18944.hpExp212561, ht := by decide },
  { original := ⟨19009, by norm_num⟩, p := 212587, hp := Block18944.hp212587, r := 13774, t := 173906, hrt := by decide, hc1 := Block18944.hc1212587, hpExp := Block18944.hpExp212587, ht := by decide },
  { original := ⟨19010, by norm_num⟩, p := 212587, hp := Block18944.hp212587, r := 167417, t := 172350, hrt := by decide, hc1 := Block18944.hc1212587, hpExp := Block18944.hpExp212587, ht := by decide },
  { original := ⟨19011, by norm_num⟩, p := 212587, hp := Block18944.hp212587, r := 173170, t := 78918, hrt := by decide, hc1 := Block18944.hc1212587, hpExp := Block18944.hpExp212587, ht := by decide },
  { original := ⟨19012, by norm_num⟩, p := 212593, hp := Block18944.hp212593, r := 128249, t := 87643, hrt := by decide, hc1 := Block18944.hc1212593, hpExp := Block18944.hpExp212593, ht := by decide },
  { original := ⟨19013, by norm_num⟩, p := 212627, hp := Block18944.hp212627, r := 151376, t := 47104, hrt := by decide, hc1 := Block18944.hc1212627, hpExp := Block18944.hpExp212627, ht := by decide },
  { original := ⟨19014, by norm_num⟩, p := 212633, hp := Block18944.hp212633, r := 99749, t := 56790, hrt := by decide, hc1 := Block18944.hc1212633, hpExp := Block18944.hpExp212633, ht := by decide },
  { original := ⟨19015, by norm_num⟩, p := 212651, hp := Block18944.hp212651, r := 57710, t := 206280, hrt := by decide, hc1 := Block18944.hc1212651, hpExp := Block18944.hpExp212651, ht := by decide },
  { original := ⟨19016, by norm_num⟩, p := 212669, hp := Block18944.hp212669, r := 174146, t := 118198, hrt := by decide, hc1 := Block18944.hc1212669, hpExp := Block18944.hpExp212669, ht := by decide },
  { original := ⟨19017, by norm_num⟩, p := 212671, hp := Block18944.hp212671, r := 42207, t := 122668, hrt := by decide, hc1 := Block18944.hc1212671, hpExp := Block18944.hpExp212671, ht := by decide },
  { original := ⟨19018, by norm_num⟩, p := 212671, hp := Block18944.hp212671, r := 42741, t := 108449, hrt := by decide, hc1 := Block18944.hc1212671, hpExp := Block18944.hpExp212671, ht := by decide },
  { original := ⟨19019, by norm_num⟩, p := 212671, hp := Block18944.hp212671, r := 94471, t := 194225, hrt := by decide, hc1 := Block18944.hc1212671, hpExp := Block18944.hpExp212671, ht := by decide },
  { original := ⟨19020, by norm_num⟩, p := 212677, hp := Block18944.hp212677, r := 15839, t := 85270, hrt := by decide, hc1 := Block18944.hc1212677, hpExp := Block18944.hpExp212677, ht := by decide },
  { original := ⟨19021, by norm_num⟩, p := 212677, hp := Block18944.hp212677, r := 192953, t := 74794, hrt := by decide, hc1 := Block18944.hc1212677, hpExp := Block18944.hpExp212677, ht := by decide },
  { original := ⟨19022, by norm_num⟩, p := 212677, hp := Block18944.hp212677, r := 207529, t := 52613, hrt := by decide, hc1 := Block18944.hc1212677, hpExp := Block18944.hpExp212677, ht := by decide },
  { original := ⟨19023, by norm_num⟩, p := 212683, hp := Block18944.hp212683, r := 24512, t := 126772, hrt := by decide, hc1 := Block18944.hc1212683, hpExp := Block18944.hpExp212683, ht := by decide },
  { original := ⟨19024, by norm_num⟩, p := 212791, hp := Block18944.hp212791, r := 105979, t := 210105, hrt := by decide, hc1 := Block18944.hc1212791, hpExp := Block18944.hpExp212791, ht := by decide },
  { original := ⟨19025, by norm_num⟩, p := 212801, hp := Block18944.hp212801, r := 8446, t := 112431, hrt := by decide, hc1 := Block18944.hc1212801, hpExp := Block18944.hpExp212801, ht := by decide },
  { original := ⟨19026, by norm_num⟩, p := 212827, hp := Block18944.hp212827, r := 148020, t := 201806, hrt := by decide, hc1 := Block18944.hc1212827, hpExp := Block18944.hpExp212827, ht := by decide },
  { original := ⟨19027, by norm_num⟩, p := 212843, hp := Block18944.hp212843, r := 126086, t := 183016, hrt := by decide, hc1 := Block18944.hc1212843, hpExp := Block18944.hpExp212843, ht := by decide },
  { original := ⟨19028, by norm_num⟩, p := 212851, hp := Block18944.hp212851, r := 86504, t := 66778, hrt := by decide, hc1 := Block18944.hc1212851, hpExp := Block18944.hpExp212851, ht := by decide },
  { original := ⟨19029, by norm_num⟩, p := 212869, hp := Block18944.hp212869, r := 74035, t := 162376, hrt := by decide, hc1 := Block18944.hc1212869, hpExp := Block18944.hpExp212869, ht := by decide },
  { original := ⟨19030, by norm_num⟩, p := 212881, hp := Block18944.hp212881, r := 39356, t := 32615, hrt := by decide, hc1 := Block18944.hc1212881, hpExp := Block18944.hpExp212881, ht := by decide },
  { original := ⟨19031, by norm_num⟩, p := 212881, hp := Block18944.hp212881, r := 75101, t := 38789, hrt := by decide, hc1 := Block18944.hc1212881, hpExp := Block18944.hpExp212881, ht := by decide },
  { original := ⟨19032, by norm_num⟩, p := 212881, hp := Block18944.hp212881, r := 87873, t := 141477, hrt := by decide, hc1 := Block18944.hc1212881, hpExp := Block18944.hpExp212881, ht := by decide },
  { original := ⟨19033, by norm_num⟩, p := 212923, hp := Block18944.hp212923, r := 80965, t := 27925, hrt := by decide, hc1 := Block18944.hc1212923, hpExp := Block18944.hpExp212923, ht := by decide },
  { original := ⟨19034, by norm_num⟩, p := 212969, hp := Block18944.hp212969, r := 139445, t := 157957, hrt := by decide, hc1 := Block18944.hc1212969, hpExp := Block18944.hpExp212969, ht := by decide },
  { original := ⟨19035, by norm_num⟩, p := 212987, hp := Block18944.hp212987, r := 169249, t := 65229, hrt := by decide, hc1 := Block18944.hc1212987, hpExp := Block18944.hpExp212987, ht := by decide },
  { original := ⟨19036, by norm_num⟩, p := 212999, hp := Block18944.hp212999, r := 205560, t := 36500, hrt := by decide, hc1 := Block18944.hc1212999, hpExp := Block18944.hpExp212999, ht := by decide },
  { original := ⟨19037, by norm_num⟩, p := 213029, hp := Block18944.hp213029, r := 17865, t := 67886, hrt := by decide, hc1 := Block18944.hc1213029, hpExp := Block18944.hpExp213029, ht := by decide },
  { original := ⟨19038, by norm_num⟩, p := 213043, hp := Block18944.hp213043, r := 29400, t := 13822, hrt := by decide, hc1 := Block18944.hc1213043, hpExp := Block18944.hpExp213043, ht := by decide },
  { original := ⟨19039, by norm_num⟩, p := 213043, hp := Block18944.hp213043, r := 53154, t := 126802, hrt := by decide, hc1 := Block18944.hc1213043, hpExp := Block18944.hpExp213043, ht := by decide },
  { original := ⟨19040, by norm_num⟩, p := 213043, hp := Block18944.hp213043, r := 186415, t := 72419, hrt := by decide, hc1 := Block18944.hc1213043, hpExp := Block18944.hpExp213043, ht := by decide },
  { original := ⟨19041, by norm_num⟩, p := 213067, hp := Block18944.hp213067, r := 42585, t := 93382, hrt := by decide, hc1 := Block18944.hc1213067, hpExp := Block18944.hpExp213067, ht := by decide },
  { original := ⟨19042, by norm_num⟩, p := 213067, hp := Block18944.hp213067, r := 94503, t := 54406, hrt := by decide, hc1 := Block18944.hc1213067, hpExp := Block18944.hpExp213067, ht := by decide },
  { original := ⟨19043, by norm_num⟩, p := 213067, hp := Block18944.hp213067, r := 200165, t := 65279, hrt := by decide, hc1 := Block18944.hc1213067, hpExp := Block18944.hpExp213067, ht := by decide },
  { original := ⟨19044, by norm_num⟩, p := 213091, hp := Block18944.hp213091, r := 35661, t := 102635, hrt := by decide, hc1 := Block18944.hc1213091, hpExp := Block18944.hpExp213091, ht := by decide },
  { original := ⟨19045, by norm_num⟩, p := 213097, hp := Block18944.hp213097, r := 148790, t := 10777, hrt := by decide, hc1 := Block18944.hc1213097, hpExp := Block18944.hpExp213097, ht := by decide },
  { original := ⟨19046, by norm_num⟩, p := 213119, hp := Block18944.hp213119, r := 5334, t := 177199, hrt := by decide, hc1 := Block18944.hc1213119, hpExp := Block18944.hpExp213119, ht := by decide },
  { original := ⟨19047, by norm_num⟩, p := 213131, hp := Block18944.hp213131, r := 63178, t := 163650, hrt := by decide, hc1 := Block18944.hc1213131, hpExp := Block18944.hpExp213131, ht := by decide },
  { original := ⟨19048, by norm_num⟩, p := 213133, hp := Block18944.hp213133, r := 157276, t := 190194, hrt := by decide, hc1 := Block18944.hc1213133, hpExp := Block18944.hpExp213133, ht := by decide },
  { original := ⟨19049, by norm_num⟩, p := 213149, hp := Block18944.hp213149, r := 140055, t := 159049, hrt := by decide, hc1 := Block18944.hc1213149, hpExp := Block18944.hpExp213149, ht := by decide },
  { original := ⟨19050, by norm_num⟩, p := 213181, hp := Block18944.hp213181, r := 175189, t := 147237, hrt := by decide, hc1 := Block18944.hc1213181, hpExp := Block18944.hpExp213181, ht := by decide },
  { original := ⟨19051, by norm_num⟩, p := 213193, hp := Block18944.hp213193, r := 44820, t := 158095, hrt := by decide, hc1 := Block18944.hc1213193, hpExp := Block18944.hpExp213193, ht := by decide },
  { original := ⟨19052, by norm_num⟩, p := 213209, hp := Block18944.hp213209, r := 155257, t := 90439, hrt := by decide, hc1 := Block18944.hc1213209, hpExp := Block18944.hpExp213209, ht := by decide },
  { original := ⟨19053, by norm_num⟩, p := 213223, hp := Block18944.hp213223, r := 9169, t := 186313, hrt := by decide, hc1 := Block18944.hc1213223, hpExp := Block18944.hpExp213223, ht := by decide },
  { original := ⟨19054, by norm_num⟩, p := 213229, hp := Block18944.hp213229, r := 212249, t := 209164, hrt := by decide, hc1 := Block18944.hc1213229, hpExp := Block18944.hpExp213229, ht := by decide },
  { original := ⟨19055, by norm_num⟩, p := 213247, hp := Block18944.hp213247, r := 208304, t := 181378, hrt := by decide, hc1 := Block18944.hc1213247, hpExp := Block18944.hpExp213247, ht := by decide },
  { original := ⟨19056, by norm_num⟩, p := 213253, hp := Block18944.hp213253, r := 32093, t := 151817, hrt := by decide, hc1 := Block18944.hc1213253, hpExp := Block18944.hpExp213253, ht := by decide },
  { original := ⟨19057, by norm_num⟩, p := 213253, hp := Block18944.hp213253, r := 196801, t := 7140, hrt := by decide, hc1 := Block18944.hc1213253, hpExp := Block18944.hpExp213253, ht := by decide },
  { original := ⟨19058, by norm_num⟩, p := 213253, hp := Block18944.hp213253, r := 209804, t := 54296, hrt := by decide, hc1 := Block18944.hc1213253, hpExp := Block18944.hpExp213253, ht := by decide },
  { original := ⟨19059, by norm_num⟩, p := 213281, hp := Block18944.hp213281, r := 52038, t := 32297, hrt := by decide, hc1 := Block18944.hc1213281, hpExp := Block18944.hpExp213281, ht := by decide },
  { original := ⟨19060, by norm_num⟩, p := 213287, hp := Block18944.hp213287, r := 46188, t := 120991, hrt := by decide, hc1 := Block18944.hc1213287, hpExp := Block18944.hpExp213287, ht := by decide },
  { original := ⟨19061, by norm_num⟩, p := 213289, hp := Block18944.hp213289, r := 155112, t := 72972, hrt := by decide, hc1 := Block18944.hc1213289, hpExp := Block18944.hpExp213289, ht := by decide },
  { original := ⟨19062, by norm_num⟩, p := 213329, hp := Block18944.hp213329, r := 103501, t := 112533, hrt := by decide, hc1 := Block18944.hc1213329, hpExp := Block18944.hpExp213329, ht := by decide },
  { original := ⟨19063, by norm_num⟩, p := 213337, hp := Block18944.hp213337, r := 112858, t := 171375, hrt := by decide, hc1 := Block18944.hc1213337, hpExp := Block18944.hpExp213337, ht := by decide },
  { original := ⟨19064, by norm_num⟩, p := 213359, hp := Block18944.hp213359, r := 123705, t := 70000, hrt := by decide, hc1 := Block18944.hc1213359, hpExp := Block18944.hpExp213359, ht := by decide },
  { original := ⟨19065, by norm_num⟩, p := 213361, hp := Block18944.hp213361, r := 52706, t := 80509, hrt := by decide, hc1 := Block18944.hc1213361, hpExp := Block18944.hpExp213361, ht := by decide },
  { original := ⟨19066, by norm_num⟩, p := 213361, hp := Block18944.hp213361, r := 58084, t := 182879, hrt := by decide, hc1 := Block18944.hc1213361, hpExp := Block18944.hpExp213361, ht := by decide },
  { original := ⟨19067, by norm_num⟩, p := 213361, hp := Block18944.hp213361, r := 121251, t := 163334, hrt := by decide, hc1 := Block18944.hc1213361, hpExp := Block18944.hpExp213361, ht := by decide },
  { original := ⟨19068, by norm_num⟩, p := 213383, hp := Block18944.hp213383, r := 27674, t := 17743, hrt := by decide, hc1 := Block18944.hc1213383, hpExp := Block18944.hpExp213383, ht := by decide },
  { original := ⟨19069, by norm_num⟩, p := 213397, hp := Block18944.hp213397, r := 107862, t := 211065, hrt := by decide, hc1 := Block18944.hc1213397, hpExp := Block18944.hpExp213397, ht := by decide },
  { original := ⟨19070, by norm_num⟩, p := 213407, hp := Block18944.hp213407, r := 198674, t := 46179, hrt := by decide, hc1 := Block18944.hc1213407, hpExp := Block18944.hpExp213407, ht := by decide },
  { original := ⟨19071, by norm_num⟩, p := 213449, hp := Block18944.hp213449, r := 16285, t := 180915, hrt := by decide, hc1 := Block18944.hc1213449, hpExp := Block18944.hpExp213449, ht := by decide },
  { original := ⟨19072, by norm_num⟩, p := 213461, hp := Block18944.hp213461, r := 152681, t := 62073, hrt := by decide, hc1 := Block18944.hc1213461, hpExp := Block18944.hpExp213461, ht := by decide },
  { original := ⟨19073, by norm_num⟩, p := 213467, hp := Block18944.hp213467, r := 154372, t := 73604, hrt := by decide, hc1 := Block18944.hc1213467, hpExp := Block18944.hpExp213467, ht := by decide },
  { original := ⟨19074, by norm_num⟩, p := 213481, hp := Block18944.hp213481, r := 164603, t := 2460, hrt := by decide, hc1 := Block18944.hc1213481, hpExp := Block18944.hpExp213481, ht := by decide },
  { original := ⟨19075, by norm_num⟩, p := 213523, hp := Block18944.hp213523, r := 167373, t := 149410, hrt := by decide, hc1 := Block18944.hc1213523, hpExp := Block18944.hpExp213523, ht := by decide },
  { original := ⟨19076, by norm_num⟩, p := 213533, hp := Block18944.hp213533, r := 75526, t := 145168, hrt := by decide, hc1 := Block18944.hc1213533, hpExp := Block18944.hpExp213533, ht := by decide },
  { original := ⟨19077, by norm_num⟩, p := 213539, hp := Block18944.hp213539, r := 87562, t := 5225, hrt := by decide, hc1 := Block18944.hc1213539, hpExp := Block18944.hpExp213539, ht := by decide },
  { original := ⟨19078, by norm_num⟩, p := 213557, hp := Block18944.hp213557, r := 169842, t := 86607, hrt := by decide, hc1 := Block18944.hc1213557, hpExp := Block18944.hpExp213557, ht := by decide },
  { original := ⟨19079, by norm_num⟩, p := 213589, hp := Block18944.hp213589, r := 98413, t := 128677, hrt := by decide, hc1 := Block18944.hc1213589, hpExp := Block18944.hpExp213589, ht := by decide },
  { original := ⟨19080, by norm_num⟩, p := 213599, hp := Block18944.hp213599, r := 172965, t := 76269, hrt := by decide, hc1 := Block18944.hc1213599, hpExp := Block18944.hpExp213599, ht := by decide },
  { original := ⟨19081, by norm_num⟩, p := 213611, hp := Block18944.hp213611, r := 38675, t := 8129, hrt := by decide, hc1 := Block18944.hc1213611, hpExp := Block18944.hpExp213611, ht := by decide },
  { original := ⟨19082, by norm_num⟩, p := 213613, hp := Block18944.hp213613, r := 40405, t := 207270, hrt := by decide, hc1 := Block18944.hc1213613, hpExp := Block18944.hpExp213613, ht := by decide },
  { original := ⟨19083, by norm_num⟩, p := 213623, hp := Block18944.hp213623, r := 58419, t := 179432, hrt := by decide, hc1 := Block18944.hc1213623, hpExp := Block18944.hpExp213623, ht := by decide },
  { original := ⟨19084, by norm_num⟩, p := 213641, hp := Block18944.hp213641, r := 92243, t := 156443, hrt := by decide, hc1 := Block18944.hc1213641, hpExp := Block18944.hpExp213641, ht := by decide },
  { original := ⟨19085, by norm_num⟩, p := 213649, hp := Block18944.hp213649, r := 76420, t := 200526, hrt := by decide, hc1 := Block18944.hc1213649, hpExp := Block18944.hpExp213649, ht := by decide },
  { original := ⟨19086, by norm_num⟩, p := 213649, hp := Block18944.hp213649, r := 130890, t := 97091, hrt := by decide, hc1 := Block18944.hc1213649, hpExp := Block18944.hpExp213649, ht := by decide },
  { original := ⟨19087, by norm_num⟩, p := 213649, hp := Block18944.hp213649, r := 207276, t := 129681, hrt := by decide, hc1 := Block18944.hc1213649, hpExp := Block18944.hpExp213649, ht := by decide },
  { original := ⟨19088, by norm_num⟩, p := 213721, hp := Block18944.hp213721, r := 157852, t := 111355, hrt := by decide, hc1 := Block18944.hc1213721, hpExp := Block18944.hpExp213721, ht := by decide },
  { original := ⟨19089, by norm_num⟩, p := 213727, hp := Block18944.hp213727, r := 17386, t := 888, hrt := by decide, hc1 := Block18944.hc1213727, hpExp := Block18944.hpExp213727, ht := by decide },
  { original := ⟨19090, by norm_num⟩, p := 213737, hp := Block18944.hp213737, r := 72554, t := 43875, hrt := by decide, hc1 := Block18944.hc1213737, hpExp := Block18944.hpExp213737, ht := by decide },
  { original := ⟨19091, by norm_num⟩, p := 213737, hp := Block18944.hp213737, r := 91248, t := 104956, hrt := by decide, hc1 := Block18944.hc1213737, hpExp := Block18944.hpExp213737, ht := by decide },
  { original := ⟨19092, by norm_num⟩, p := 213737, hp := Block18944.hp213737, r := 150662, t := 64906, hrt := by decide, hc1 := Block18944.hc1213737, hpExp := Block18944.hpExp213737, ht := by decide },
  { original := ⟨19093, by norm_num⟩, p := 213751, hp := Block18944.hp213751, r := 26268, t := 152916, hrt := by decide, hc1 := Block18944.hc1213751, hpExp := Block18944.hpExp213751, ht := by decide },
  { original := ⟨19094, by norm_num⟩, p := 213751, hp := Block18944.hp213751, r := 43920, t := 156723, hrt := by decide, hc1 := Block18944.hc1213751, hpExp := Block18944.hpExp213751, ht := by decide },
  { original := ⟨19095, by norm_num⟩, p := 213751, hp := Block18944.hp213751, r := 67550, t := 117863, hrt := by decide, hc1 := Block18944.hc1213751, hpExp := Block18944.hpExp213751, ht := by decide },
  { original := ⟨19096, by norm_num⟩, p := 213821, hp := Block18944.hp213821, r := 151148, t := 56713, hrt := by decide, hc1 := Block18944.hc1213821, hpExp := Block18944.hpExp213821, ht := by decide },
  { original := ⟨19097, by norm_num⟩, p := 213827, hp := Block18944.hp213827, r := 96657, t := 57673, hrt := by decide, hc1 := Block18944.hc1213827, hpExp := Block18944.hpExp213827, ht := by decide },
  { original := ⟨19098, by norm_num⟩, p := 213833, hp := Block18944.hp213833, r := 131984, t := 6380, hrt := by decide, hc1 := Block18944.hc1213833, hpExp := Block18944.hpExp213833, ht := by decide },
  { original := ⟨19099, by norm_num⟩, p := 213847, hp := Block18944.hp213847, r := 85927, t := 8259, hrt := by decide, hc1 := Block18944.hc1213847, hpExp := Block18944.hpExp213847, ht := by decide },
  { original := ⟨19100, by norm_num⟩, p := 213859, hp := Block18944.hp213859, r := 183438, t := 134764, hrt := by decide, hc1 := Block18944.hc1213859, hpExp := Block18944.hpExp213859, ht := by decide },
  { original := ⟨19101, by norm_num⟩, p := 213881, hp := Block18944.hp213881, r := 96593, t := 200712, hrt := by decide, hc1 := Block18944.hc1213881, hpExp := Block18944.hpExp213881, ht := by decide },
  { original := ⟨19102, by norm_num⟩, p := 213881, hp := Block18944.hp213881, r := 160634, t := 23067, hrt := by decide, hc1 := Block18944.hc1213881, hpExp := Block18944.hpExp213881, ht := by decide },
  { original := ⟨19103, by norm_num⟩, p := 213881, hp := Block18944.hp213881, r := 161664, t := 203983, hrt := by decide, hc1 := Block18944.hc1213881, hpExp := Block18944.hpExp213881, ht := by decide },
  { original := ⟨19104, by norm_num⟩, p := 213887, hp := Block18944.hp213887, r := 94880, t := 39000, hrt := by decide, hc1 := Block18944.hc1213887, hpExp := Block18944.hpExp213887, ht := by decide },
  { original := ⟨19105, by norm_num⟩, p := 213901, hp := Block18944.hp213901, r := 204628, t := 201690, hrt := by decide, hc1 := Block18944.hc1213901, hpExp := Block18944.hpExp213901, ht := by decide },
  { original := ⟨19106, by norm_num⟩, p := 213919, hp := Block18944.hp213919, r := 187063, t := 74370, hrt := by decide, hc1 := Block18944.hc1213919, hpExp := Block18944.hpExp213919, ht := by decide },
  { original := ⟨19107, by norm_num⟩, p := 213929, hp := Block18944.hp213929, r := 80736, t := 59919, hrt := by decide, hc1 := Block18944.hc1213929, hpExp := Block18944.hpExp213929, ht := by decide },
  { original := ⟨19108, by norm_num⟩, p := 213943, hp := Block18944.hp213943, r := 116101, t := 138954, hrt := by decide, hc1 := Block18944.hc1213943, hpExp := Block18944.hpExp213943, ht := by decide },
  { original := ⟨19109, by norm_num⟩, p := 213953, hp := Block18944.hp213953, r := 104971, t := 133319, hrt := by decide, hc1 := Block18944.hc1213953, hpExp := Block18944.hpExp213953, ht := by decide },
  { original := ⟨19110, by norm_num⟩, p := 213953, hp := Block18944.hp213953, r := 130454, t := 79208, hrt := by decide, hc1 := Block18944.hc1213953, hpExp := Block18944.hpExp213953, ht := by decide },
  { original := ⟨19111, by norm_num⟩, p := 213953, hp := Block18944.hp213953, r := 181738, t := 1426, hrt := by decide, hc1 := Block18944.hc1213953, hpExp := Block18944.hpExp213953, ht := by decide },
  { original := ⟨19112, by norm_num⟩, p := 213973, hp := Block18944.hp213973, r := 47825, t := 3906, hrt := by decide, hc1 := Block18944.hc1213973, hpExp := Block18944.hpExp213973, ht := by decide },
  { original := ⟨19113, by norm_num⟩, p := 213977, hp := Block18944.hp213977, r := 3866, t := 183453, hrt := by decide, hc1 := Block18944.hc1213977, hpExp := Block18944.hpExp213977, ht := by decide },
  { original := ⟨19114, by norm_num⟩, p := 214003, hp := Block18944.hp214003, r := 1198, t := 125859, hrt := by decide, hc1 := Block18944.hc1214003, hpExp := Block18944.hpExp214003, ht := by decide },
  { original := ⟨19115, by norm_num⟩, p := 214003, hp := Block18944.hp214003, r := 28413, t := 58379, hrt := by decide, hc1 := Block18944.hc1214003, hpExp := Block18944.hpExp214003, ht := by decide },
  { original := ⟨19116, by norm_num⟩, p := 214003, hp := Block18944.hp214003, r := 52924, t := 29765, hrt := by decide, hc1 := Block18944.hc1214003, hpExp := Block18944.hpExp214003, ht := by decide },
  { original := ⟨19117, by norm_num⟩, p := 214007, hp := Block18944.hp214007, r := 191382, t := 111533, hrt := by decide, hc1 := Block18944.hc1214007, hpExp := Block18944.hpExp214007, ht := by decide },
  { original := ⟨19118, by norm_num⟩, p := 214009, hp := Block18944.hp214009, r := 55241, t := 25212, hrt := by decide, hc1 := Block18944.hc1214009, hpExp := Block18944.hpExp214009, ht := by decide },
  { original := ⟨19119, by norm_num⟩, p := 214031, hp := Block18944.hp214031, r := 35087, t := 131624, hrt := by decide, hc1 := Block18944.hc1214031, hpExp := Block18944.hpExp214031, ht := by decide },
  { original := ⟨19120, by norm_num⟩, p := 214031, hp := Block18944.hp214031, r := 194257, t := 72960, hrt := by decide, hc1 := Block18944.hc1214031, hpExp := Block18944.hpExp214031, ht := by decide },
  { original := ⟨19121, by norm_num⟩, p := 214031, hp := Block18944.hp214031, r := 201186, t := 9447, hrt := by decide, hc1 := Block18944.hc1214031, hpExp := Block18944.hpExp214031, ht := by decide },
  { original := ⟨19122, by norm_num⟩, p := 214043, hp := Block18944.hp214043, r := 443, t := 115951, hrt := by decide, hc1 := Block18944.hc1214043, hpExp := Block18944.hpExp214043, ht := by decide },
  { original := ⟨19123, by norm_num⟩, p := 214043, hp := Block18944.hp214043, r := 16581, t := 158304, hrt := by decide, hc1 := Block18944.hc1214043, hpExp := Block18944.hpExp214043, ht := by decide },
  { original := ⟨19124, by norm_num⟩, p := 214043, hp := Block18944.hp214043, r := 47610, t := 153831, hrt := by decide, hc1 := Block18944.hc1214043, hpExp := Block18944.hpExp214043, ht := by decide },
  { original := ⟨19125, by norm_num⟩, p := 214051, hp := Block18944.hp214051, r := 54825, t := 82798, hrt := by decide, hc1 := Block18944.hc1214051, hpExp := Block18944.hpExp214051, ht := by decide },
  { original := ⟨19126, by norm_num⟩, p := 214051, hp := Block18944.hp214051, r := 62495, t := 108446, hrt := by decide, hc1 := Block18944.hc1214051, hpExp := Block18944.hpExp214051, ht := by decide },
  { original := ⟨19127, by norm_num⟩, p := 214051, hp := Block18944.hp214051, r := 76794, t := 22807, hrt := by decide, hc1 := Block18944.hc1214051, hpExp := Block18944.hpExp214051, ht := by decide },
  { original := ⟨19128, by norm_num⟩, p := 214063, hp := Block18944.hp214063, r := 62417, t := 28158, hrt := by decide, hc1 := Block18944.hc1214063, hpExp := Block18944.hpExp214063, ht := by decide },
  { original := ⟨19129, by norm_num⟩, p := 214063, hp := Block18944.hp214063, r := 144858, t := 44771, hrt := by decide, hc1 := Block18944.hc1214063, hpExp := Block18944.hpExp214063, ht := by decide },
  { original := ⟨19130, by norm_num⟩, p := 214063, hp := Block18944.hp214063, r := 191616, t := 141134, hrt := by decide, hc1 := Block18944.hc1214063, hpExp := Block18944.hpExp214063, ht := by decide },
  { original := ⟨19131, by norm_num⟩, p := 214087, hp := Block18944.hp214087, r := 100322, t := 75988, hrt := by decide, hc1 := Block18944.hc1214087, hpExp := Block18944.hpExp214087, ht := by decide },
  { original := ⟨19132, by norm_num⟩, p := 214133, hp := Block18944.hp214133, r := 158062, t := 58809, hrt := by decide, hc1 := Block18944.hc1214133, hpExp := Block18944.hpExp214133, ht := by decide },
  { original := ⟨19133, by norm_num⟩, p := 214163, hp := Block18944.hp214163, r := 64474, t := 14134, hrt := by decide, hc1 := Block18944.hc1214163, hpExp := Block18944.hpExp214163, ht := by decide },
  { original := ⟨19134, by norm_num⟩, p := 214163, hp := Block18944.hp214163, r := 66544, t := 24177, hrt := by decide, hc1 := Block18944.hc1214163, hpExp := Block18944.hpExp214163, ht := by decide },
  { original := ⟨19135, by norm_num⟩, p := 214163, hp := Block18944.hp214163, r := 124590, t := 175852, hrt := by decide, hc1 := Block18944.hc1214163, hpExp := Block18944.hpExp214163, ht := by decide },
  { original := ⟨19136, by norm_num⟩, p := 214177, hp := Block18944.hp214177, r := 176454, t := 25273, hrt := by decide, hc1 := Block18944.hc1214177, hpExp := Block18944.hpExp214177, ht := by decide },
  { original := ⟨19137, by norm_num⟩, p := 214189, hp := Block18944.hp214189, r := 39776, t := 20054, hrt := by decide, hc1 := Block18944.hc1214189, hpExp := Block18944.hpExp214189, ht := by decide },
  { original := ⟨19138, by norm_num⟩, p := 214211, hp := Block18944.hp214211, r := 49372, t := 113398, hrt := by decide, hc1 := Block18944.hc1214211, hpExp := Block18944.hpExp214211, ht := by decide },
  { original := ⟨19139, by norm_num⟩, p := 214211, hp := Block18944.hp214211, r := 97319, t := 74905, hrt := by decide, hc1 := Block18944.hc1214211, hpExp := Block18944.hpExp214211, ht := by decide },
  { original := ⟨19140, by norm_num⟩, p := 214211, hp := Block18944.hp214211, r := 204216, t := 25908, hrt := by decide, hc1 := Block18944.hc1214211, hpExp := Block18944.hpExp214211, ht := by decide },
  { original := ⟨19141, by norm_num⟩, p := 214213, hp := Block18944.hp214213, r := 13875, t := 4076, hrt := by decide, hc1 := Block18944.hc1214213, hpExp := Block18944.hpExp214213, ht := by decide },
  { original := ⟨19142, by norm_num⟩, p := 214213, hp := Block18944.hp214213, r := 111171, t := 114422, hrt := by decide, hc1 := Block18944.hc1214213, hpExp := Block18944.hpExp214213, ht := by decide },
  { original := ⟨19143, by norm_num⟩, p := 214213, hp := Block18944.hp214213, r := 189314, t := 95715, hrt := by decide, hc1 := Block18944.hc1214213, hpExp := Block18944.hpExp214213, ht := by decide },
  { original := ⟨19144, by norm_num⟩, p := 214219, hp := Block18944.hp214219, r := 106825, t := 74940, hrt := by decide, hc1 := Block18944.hc1214219, hpExp := Block18944.hpExp214219, ht := by decide },
  { original := ⟨19145, by norm_num⟩, p := 214243, hp := Block18944.hp214243, r := 14887, t := 175295, hrt := by decide, hc1 := Block18944.hc1214243, hpExp := Block18944.hpExp214243, ht := by decide },
  { original := ⟨19146, by norm_num⟩, p := 214243, hp := Block18944.hp214243, r := 157888, t := 170003, hrt := by decide, hc1 := Block18944.hc1214243, hpExp := Block18944.hpExp214243, ht := by decide },
  { original := ⟨19147, by norm_num⟩, p := 214243, hp := Block18944.hp214243, r := 203615, t := 83188, hrt := by decide, hc1 := Block18944.hc1214243, hpExp := Block18944.hpExp214243, ht := by decide },
  { original := ⟨19148, by norm_num⟩, p := 214283, hp := Block18944.hp214283, r := 94565, t := 140355, hrt := by decide, hc1 := Block18944.hc1214283, hpExp := Block18944.hpExp214283, ht := by decide },
  { original := ⟨19149, by norm_num⟩, p := 214283, hp := Block18944.hp214283, r := 135574, t := 121705, hrt := by decide, hc1 := Block18944.hc1214283, hpExp := Block18944.hpExp214283, ht := by decide },
  { original := ⟨19150, by norm_num⟩, p := 214283, hp := Block18944.hp214283, r := 174054, t := 166506, hrt := by decide, hc1 := Block18944.hc1214283, hpExp := Block18944.hpExp214283, ht := by decide },
  { original := ⟨19151, by norm_num⟩, p := 214297, hp := Block18944.hp214297, r := 60301, t := 53408, hrt := by decide, hc1 := Block18944.hc1214297, hpExp := Block18944.hpExp214297, ht := by decide },
  { original := ⟨19152, by norm_num⟩, p := 214309, hp := Block18944.hp214309, r := 63634, t := 55416, hrt := by decide, hc1 := Block18944.hc1214309, hpExp := Block18944.hpExp214309, ht := by decide },
  { original := ⟨19153, by norm_num⟩, p := 214309, hp := Block18944.hp214309, r := 113239, t := 141911, hrt := by decide, hc1 := Block18944.hc1214309, hpExp := Block18944.hpExp214309, ht := by decide },
  { original := ⟨19154, by norm_num⟩, p := 214309, hp := Block18944.hp214309, r := 121498, t := 16982, hrt := by decide, hc1 := Block18944.hc1214309, hpExp := Block18944.hpExp214309, ht := by decide },
  { original := ⟨19155, by norm_num⟩, p := 214351, hp := Block18944.hp214351, r := 104980, t := 56035, hrt := by decide, hc1 := Block18944.hc1214351, hpExp := Block18944.hpExp214351, ht := by decide },
  { original := ⟨19156, by norm_num⟩, p := 214351, hp := Block18944.hp214351, r := 121126, t := 83883, hrt := by decide, hc1 := Block18944.hc1214351, hpExp := Block18944.hpExp214351, ht := by decide },
  { original := ⟨19157, by norm_num⟩, p := 214351, hp := Block18944.hp214351, r := 148868, t := 74433, hrt := by decide, hc1 := Block18944.hc1214351, hpExp := Block18944.hpExp214351, ht := by decide },
  { original := ⟨19158, by norm_num⟩, p := 214373, hp := Block18944.hp214373, r := 150326, t := 111743, hrt := by decide, hc1 := Block18944.hc1214373, hpExp := Block18944.hpExp214373, ht := by decide },
  { original := ⟨19159, by norm_num⟩, p := 214381, hp := Block18944.hp214381, r := 16438, t := 55342, hrt := by decide, hc1 := Block18944.hc1214381, hpExp := Block18944.hpExp214381, ht := by decide },
  { original := ⟨19160, by norm_num⟩, p := 214433, hp := Block18944.hp214433, r := 10661, t := 56549, hrt := by decide, hc1 := Block18944.hc1214433, hpExp := Block18944.hpExp214433, ht := by decide },
  { original := ⟨19161, by norm_num⟩, p := 214433, hp := Block18944.hp214433, r := 58719, t := 22947, hrt := by decide, hc1 := Block18944.hc1214433, hpExp := Block18944.hpExp214433, ht := by decide },
  { original := ⟨19162, by norm_num⟩, p := 214433, hp := Block18944.hp214433, r := 100079, t := 134937, hrt := by decide, hc1 := Block18944.hc1214433, hpExp := Block18944.hpExp214433, ht := by decide },
  { original := ⟨19163, by norm_num⟩, p := 214439, hp := Block18944.hp214439, r := 30947, t := 91979, hrt := by decide, hc1 := Block18944.hc1214439, hpExp := Block18944.hpExp214439, ht := by decide },
  { original := ⟨19164, by norm_num⟩, p := 214451, hp := Block18944.hp214451, r := 11246, t := 163756, hrt := by decide, hc1 := Block18944.hc1214451, hpExp := Block18944.hpExp214451, ht := by decide },
  { original := ⟨19165, by norm_num⟩, p := 214451, hp := Block18944.hp214451, r := 89819, t := 25935, hrt := by decide, hc1 := Block18944.hc1214451, hpExp := Block18944.hpExp214451, ht := by decide },
  { original := ⟨19166, by norm_num⟩, p := 214451, hp := Block18944.hp214451, r := 176306, t := 24760, hrt := by decide, hc1 := Block18944.hc1214451, hpExp := Block18944.hpExp214451, ht := by decide },
  { original := ⟨19167, by norm_num⟩, p := 214457, hp := Block18944.hp214457, r := 8001, t := 165296, hrt := by decide, hc1 := Block18944.hc1214457, hpExp := Block18944.hpExp214457, ht := by decide },
  { original := ⟨19168, by norm_num⟩, p := 214469, hp := Block18944.hp214469, r := 35979, t := 177324, hrt := by decide, hc1 := Block18944.hc1214469, hpExp := Block18944.hpExp214469, ht := by decide },
  { original := ⟨19169, by norm_num⟩, p := 214481, hp := Block18944.hp214481, r := 63722, t := 131118, hrt := by decide, hc1 := Block18944.hc1214481, hpExp := Block18944.hpExp214481, ht := by decide },
  { original := ⟨19170, by norm_num⟩, p := 214499, hp := Block18944.hp214499, r := 159179, t := 46125, hrt := by decide, hc1 := Block18944.hc1214499, hpExp := Block18944.hpExp214499, ht := by decide },
  { original := ⟨19171, by norm_num⟩, p := 214507, hp := Block18944.hp214507, r := 94371, t := 39435, hrt := by decide, hc1 := Block18944.hc1214507, hpExp := Block18944.hpExp214507, ht := by decide },
  { original := ⟨19172, by norm_num⟩, p := 214507, hp := Block18944.hp214507, r := 137255, t := 208901, hrt := by decide, hc1 := Block18944.hc1214507, hpExp := Block18944.hpExp214507, ht := by decide },
  { original := ⟨19173, by norm_num⟩, p := 214507, hp := Block18944.hp214507, r := 170170, t := 180678, hrt := by decide, hc1 := Block18944.hc1214507, hpExp := Block18944.hpExp214507, ht := by decide },
  { original := ⟨19174, by norm_num⟩, p := 214517, hp := Block18944.hp214517, r := 159475, t := 165236, hrt := by decide, hc1 := Block18944.hc1214517, hpExp := Block18944.hpExp214517, ht := by decide },
  { original := ⟨19175, by norm_num⟩, p := 214519, hp := Block18944.hp214519, r := 18677, t := 205969, hrt := by decide, hc1 := Block18944.hc1214519, hpExp := Block18944.hpExp214519, ht := by decide },
  { original := ⟨19176, by norm_num⟩, p := 214559, hp := Block18944.hp214559, r := 179927, t := 50948, hrt := by decide, hc1 := Block18944.hc1214559, hpExp := Block18944.hpExp214559, ht := by decide },
  { original := ⟨19177, by norm_num⟩, p := 214561, hp := Block18944.hp214561, r := 11695, t := 171323, hrt := by decide, hc1 := Block18944.hc1214561, hpExp := Block18944.hpExp214561, ht := by decide },
  { original := ⟨19178, by norm_num⟩, p := 214589, hp := Block18944.hp214589, r := 162130, t := 44960, hrt := by decide, hc1 := Block18944.hc1214589, hpExp := Block18944.hpExp214589, ht := by decide },
  { original := ⟨19179, by norm_num⟩, p := 214589, hp := Block18944.hp214589, r := 178196, t := 5830, hrt := by decide, hc1 := Block18944.hc1214589, hpExp := Block18944.hpExp214589, ht := by decide },
  { original := ⟨19180, by norm_num⟩, p := 214589, hp := Block18944.hp214589, r := 184662, t := 163799, hrt := by decide, hc1 := Block18944.hc1214589, hpExp := Block18944.hpExp214589, ht := by decide },
  { original := ⟨19181, by norm_num⟩, p := 214607, hp := Block18944.hp214607, r := 113306, t := 160090, hrt := by decide, hc1 := Block18944.hc1214607, hpExp := Block18944.hpExp214607, ht := by decide },
  { original := ⟨19182, by norm_num⟩, p := 214639, hp := Block18944.hp214639, r := 38913, t := 127661, hrt := by decide, hc1 := Block18944.hc1214639, hpExp := Block18944.hpExp214639, ht := by decide },
  { original := ⟨19183, by norm_num⟩, p := 214667, hp := Block18944.hp214667, r := 26408, t := 172883, hrt := by decide, hc1 := Block18944.hc1214667, hpExp := Block18944.hpExp214667, ht := by decide },
  { original := ⟨19184, by norm_num⟩, p := 214667, hp := Block18944.hp214667, r := 91721, t := 20629, hrt := by decide, hc1 := Block18944.hc1214667, hpExp := Block18944.hpExp214667, ht := by decide },
  { original := ⟨19185, by norm_num⟩, p := 214667, hp := Block18944.hp214667, r := 93802, t := 21155, hrt := by decide, hc1 := Block18944.hc1214667, hpExp := Block18944.hpExp214667, ht := by decide },
  { original := ⟨19186, by norm_num⟩, p := 214691, hp := Block18944.hp214691, r := 206233, t := 64193, hrt := by decide, hc1 := Block18944.hc1214691, hpExp := Block18944.hpExp214691, ht := by decide },
  { original := ⟨19187, by norm_num⟩, p := 214729, hp := Block18944.hp214729, r := 36894, t := 63022, hrt := by decide, hc1 := Block18944.hc1214729, hpExp := Block18944.hpExp214729, ht := by decide },
  { original := ⟨19188, by norm_num⟩, p := 214729, hp := Block18944.hp214729, r := 61022, t := 148380, hrt := by decide, hc1 := Block18944.hc1214729, hpExp := Block18944.hpExp214729, ht := by decide },
  { original := ⟨19189, by norm_num⟩, p := 214729, hp := Block18944.hp214729, r := 122054, t := 3327, hrt := by decide, hc1 := Block18944.hc1214729, hpExp := Block18944.hpExp214729, ht := by decide },
  { original := ⟨19190, by norm_num⟩, p := 214733, hp := Block18944.hp214733, r := 47196, t := 92516, hrt := by decide, hc1 := Block18944.hc1214733, hpExp := Block18944.hpExp214733, ht := by decide },
  { original := ⟨19191, by norm_num⟩, p := 214759, hp := Block18944.hp214759, r := 78797, t := 71817, hrt := by decide, hc1 := Block18944.hc1214759, hpExp := Block18944.hpExp214759, ht := by decide },
  { original := ⟨19192, by norm_num⟩, p := 214771, hp := Block18944.hp214771, r := 13943, t := 203985, hrt := by decide, hc1 := Block18944.hc1214771, hpExp := Block18944.hpExp214771, ht := by decide },
  { original := ⟨19193, by norm_num⟩, p := 214783, hp := Block18944.hp214783, r := 116827, t := 44191, hrt := by decide, hc1 := Block18944.hc1214783, hpExp := Block18944.hpExp214783, ht := by decide },
  { original := ⟨19194, by norm_num⟩, p := 214787, hp := Block18944.hp214787, r := 41536, t := 63331, hrt := by decide, hc1 := Block18944.hc1214787, hpExp := Block18944.hpExp214787, ht := by decide },
  { original := ⟨19195, by norm_num⟩, p := 214789, hp := Block18944.hp214789, r := 164905, t := 77818, hrt := by decide, hc1 := Block18944.hc1214789, hpExp := Block18944.hpExp214789, ht := by decide },
  { original := ⟨19196, by norm_num⟩, p := 214807, hp := Block18944.hp214807, r := 93490, t := 67018, hrt := by decide, hc1 := Block18944.hc1214807, hpExp := Block18944.hpExp214807, ht := by decide },
  { original := ⟨19197, by norm_num⟩, p := 214817, hp := Block18944.hp214817, r := 67341, t := 142683, hrt := by decide, hc1 := Block18944.hc1214817, hpExp := Block18944.hpExp214817, ht := by decide },
  { original := ⟨19198, by norm_num⟩, p := 214831, hp := Block18944.hp214831, r := 64179, t := 106457, hrt := by decide, hc1 := Block18944.hc1214831, hpExp := Block18944.hpExp214831, ht := by decide },
  { original := ⟨19199, by norm_num⟩, p := 214849, hp := Block18944.hp214849, r := 33001, t := 103421, hrt := by decide, hc1 := Block18944.hc1214849, hpExp := Block18944.hpExp214849, ht := by decide },
  { original := ⟨19200, by norm_num⟩, p := 214849, hp := Block18944.hp214849, r := 46118, t := 167303, hrt := by decide, hc1 := Block18944.hc1214849, hpExp := Block18944.hpExp214849, ht := by decide },
  { original := ⟨19201, by norm_num⟩, p := 214849, hp := Block18944.hp214849, r := 63864, t := 158974, hrt := by decide, hc1 := Block18944.hc1214849, hpExp := Block18944.hpExp214849, ht := by decide },
  { original := ⟨19202, by norm_num⟩, p := 214883, hp := Block18944.hp214883, r := 70334, t := 199807, hrt := by decide, hc1 := Block18944.hc1214883, hpExp := Block18944.hpExp214883, ht := by decide },
  { original := ⟨19203, by norm_num⟩, p := 214891, hp := Block18944.hp214891, r := 200753, t := 68211, hrt := by decide, hc1 := Block18944.hc1214891, hpExp := Block18944.hpExp214891, ht := by decide },
  { original := ⟨19204, by norm_num⟩, p := 214913, hp := Block18944.hp214913, r := 179813, t := 105817, hrt := by decide, hc1 := Block18944.hc1214913, hpExp := Block18944.hpExp214913, ht := by decide },
  { original := ⟨19205, by norm_num⟩, p := 214987, hp := Block18944.hp214987, r := 107278, t := 206586, hrt := by decide, hc1 := Block18944.hc1214987, hpExp := Block18944.hpExp214987, ht := by decide },
  { original := ⟨19206, by norm_num⟩, p := 214993, hp := Block18944.hp214993, r := 116990, t := 22264, hrt := by decide, hc1 := Block18944.hc1214993, hpExp := Block18944.hpExp214993, ht := by decide },
  { original := ⟨19207, by norm_num⟩, p := 215077, hp := Block18944.hp215077, r := 16803, t := 105781, hrt := by decide, hc1 := Block18944.hc1215077, hpExp := Block18944.hpExp215077, ht := by decide },
  { original := ⟨19208, by norm_num⟩, p := 215077, hp := Block18944.hp215077, r := 49319, t := 198320, hrt := by decide, hc1 := Block18944.hc1215077, hpExp := Block18944.hpExp215077, ht := by decide },
  { original := ⟨19209, by norm_num⟩, p := 215077, hp := Block18944.hp215077, r := 114906, t := 126053, hrt := by decide, hc1 := Block18944.hc1215077, hpExp := Block18944.hpExp215077, ht := by decide },
  { original := ⟨19210, by norm_num⟩, p := 215087, hp := Block18944.hp215087, r := 1908, t := 156534, hrt := by decide, hc1 := Block18944.hc1215087, hpExp := Block18944.hpExp215087, ht := by decide },
  { original := ⟨19211, by norm_num⟩, p := 215123, hp := Block18944.hp215123, r := 40883, t := 90128, hrt := by decide, hc1 := Block18944.hc1215123, hpExp := Block18944.hpExp215123, ht := by decide },
  { original := ⟨19212, by norm_num⟩, p := 215141, hp := Block18944.hp215141, r := 18240, t := 180036, hrt := by decide, hc1 := Block18944.hc1215141, hpExp := Block18944.hpExp215141, ht := by decide },
  { original := ⟨19213, by norm_num⟩, p := 215141, hp := Block18944.hp215141, r := 100266, t := 36606, hrt := by decide, hc1 := Block18944.hc1215141, hpExp := Block18944.hpExp215141, ht := by decide },
  { original := ⟨19214, by norm_num⟩, p := 215141, hp := Block18944.hp215141, r := 120106, t := 213640, hrt := by decide, hc1 := Block18944.hc1215141, hpExp := Block18944.hpExp215141, ht := by decide },
  { original := ⟨19215, by norm_num⟩, p := 215179, hp := Block18944.hp215179, r := 122963, t := 98599, hrt := by decide, hc1 := Block18944.hc1215179, hpExp := Block18944.hpExp215179, ht := by decide },
  { original := ⟨19216, by norm_num⟩, p := 215183, hp := Block18944.hp215183, r := 161064, t := 143021, hrt := by decide, hc1 := Block18944.hc1215183, hpExp := Block18944.hpExp215183, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime18944 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert18944 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert18944_original : CertSeq 18944 cert18944 := by intro i; fin_cases i <;> rfl

theorem cert18944_rawRoot (i : Fin 256) : rawEval (cert18944 i).p (cert18944 i).r = 0 := by
  exact cert_rawRoot (cert18944 i)

@[simp] theorem prime18944_absNorm (i : Fin 256) :
    (prime18944 i).asIdeal.absNorm = (cert18944 i).p := by
  simp [prime18944]

@[simp] theorem prime18944_inertiaDeg (i : Fin 256) :
    (prime18944 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime18944]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert18944_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert18944_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime18944_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime18944_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
