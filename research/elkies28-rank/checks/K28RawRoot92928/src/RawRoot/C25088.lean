import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block25088
theorem hp288307 : Nat.Prime 288307 := by norm_num
theorem hc1288307 : (K28Cubic.c1 : ZMod 288307) ≠ 0 := by decide
theorem hpExp288307 : ¬ 288307 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 288307 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp288313 : Nat.Prime 288313 := by norm_num
theorem hc1288313 : (K28Cubic.c1 : ZMod 288313) ≠ 0 := by decide
theorem hpExp288313 : ¬ 288313 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 288313 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp288349 : Nat.Prime 288349 := by norm_num
theorem hc1288349 : (K28Cubic.c1 : ZMod 288349) ≠ 0 := by decide
theorem hpExp288349 : ¬ 288349 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 288349 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp288359 : Nat.Prime 288359 := by norm_num
theorem hc1288359 : (K28Cubic.c1 : ZMod 288359) ≠ 0 := by decide
theorem hpExp288359 : ¬ 288359 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 288359 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp288361 : Nat.Prime 288361 := by norm_num
theorem hc1288361 : (K28Cubic.c1 : ZMod 288361) ≠ 0 := by decide
theorem hpExp288361 : ¬ 288361 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 288361 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp288383 : Nat.Prime 288383 := by norm_num
theorem hc1288383 : (K28Cubic.c1 : ZMod 288383) ≠ 0 := by decide
theorem hpExp288383 : ¬ 288383 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 288383 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp288389 : Nat.Prime 288389 := by norm_num
theorem hc1288389 : (K28Cubic.c1 : ZMod 288389) ≠ 0 := by decide
theorem hpExp288389 : ¬ 288389 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 288389 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp288403 : Nat.Prime 288403 := by norm_num
theorem hc1288403 : (K28Cubic.c1 : ZMod 288403) ≠ 0 := by decide
theorem hpExp288403 : ¬ 288403 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 288403 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp288413 : Nat.Prime 288413 := by norm_num
theorem hc1288413 : (K28Cubic.c1 : ZMod 288413) ≠ 0 := by decide
theorem hpExp288413 : ¬ 288413 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 288413 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp288427 : Nat.Prime 288427 := by norm_num
theorem hc1288427 : (K28Cubic.c1 : ZMod 288427) ≠ 0 := by decide
theorem hpExp288427 : ¬ 288427 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 288427 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp288433 : Nat.Prime 288433 := by norm_num
theorem hc1288433 : (K28Cubic.c1 : ZMod 288433) ≠ 0 := by decide
theorem hpExp288433 : ¬ 288433 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 288433 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp288467 : Nat.Prime 288467 := by norm_num
theorem hc1288467 : (K28Cubic.c1 : ZMod 288467) ≠ 0 := by decide
theorem hpExp288467 : ¬ 288467 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 288467 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp288481 : Nat.Prime 288481 := by norm_num
theorem hc1288481 : (K28Cubic.c1 : ZMod 288481) ≠ 0 := by decide
theorem hpExp288481 : ¬ 288481 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 288481 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp288493 : Nat.Prime 288493 := by norm_num
theorem hc1288493 : (K28Cubic.c1 : ZMod 288493) ≠ 0 := by decide
theorem hpExp288493 : ¬ 288493 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 288493 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp288499 : Nat.Prime 288499 := by norm_num
theorem hc1288499 : (K28Cubic.c1 : ZMod 288499) ≠ 0 := by decide
theorem hpExp288499 : ¬ 288499 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 288499 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp288527 : Nat.Prime 288527 := by norm_num
theorem hc1288527 : (K28Cubic.c1 : ZMod 288527) ≠ 0 := by decide
theorem hpExp288527 : ¬ 288527 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 288527 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp288539 : Nat.Prime 288539 := by norm_num
theorem hc1288539 : (K28Cubic.c1 : ZMod 288539) ≠ 0 := by decide
theorem hpExp288539 : ¬ 288539 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 288539 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp288551 : Nat.Prime 288551 := by norm_num
theorem hc1288551 : (K28Cubic.c1 : ZMod 288551) ≠ 0 := by decide
theorem hpExp288551 : ¬ 288551 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 288551 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp288559 : Nat.Prime 288559 := by norm_num
theorem hc1288559 : (K28Cubic.c1 : ZMod 288559) ≠ 0 := by decide
theorem hpExp288559 : ¬ 288559 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 288559 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp288571 : Nat.Prime 288571 := by norm_num
theorem hc1288571 : (K28Cubic.c1 : ZMod 288571) ≠ 0 := by decide
theorem hpExp288571 : ¬ 288571 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 288571 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp288583 : Nat.Prime 288583 := by norm_num
theorem hc1288583 : (K28Cubic.c1 : ZMod 288583) ≠ 0 := by decide
theorem hpExp288583 : ¬ 288583 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 288583 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp288649 : Nat.Prime 288649 := by norm_num
theorem hc1288649 : (K28Cubic.c1 : ZMod 288649) ≠ 0 := by decide
theorem hpExp288649 : ¬ 288649 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 288649 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp288653 : Nat.Prime 288653 := by norm_num
theorem hc1288653 : (K28Cubic.c1 : ZMod 288653) ≠ 0 := by decide
theorem hpExp288653 : ¬ 288653 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 288653 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp288679 : Nat.Prime 288679 := by norm_num
theorem hc1288679 : (K28Cubic.c1 : ZMod 288679) ≠ 0 := by decide
theorem hpExp288679 : ¬ 288679 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 288679 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp288683 : Nat.Prime 288683 := by norm_num
theorem hc1288683 : (K28Cubic.c1 : ZMod 288683) ≠ 0 := by decide
theorem hpExp288683 : ¬ 288683 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 288683 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp288689 : Nat.Prime 288689 := by norm_num
theorem hc1288689 : (K28Cubic.c1 : ZMod 288689) ≠ 0 := by decide
theorem hpExp288689 : ¬ 288689 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 288689 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp288697 : Nat.Prime 288697 := by norm_num
theorem hc1288697 : (K28Cubic.c1 : ZMod 288697) ≠ 0 := by decide
theorem hpExp288697 : ¬ 288697 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 288697 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp288731 : Nat.Prime 288731 := by norm_num
theorem hc1288731 : (K28Cubic.c1 : ZMod 288731) ≠ 0 := by decide
theorem hpExp288731 : ¬ 288731 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 288731 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp288733 : Nat.Prime 288733 := by norm_num
theorem hc1288733 : (K28Cubic.c1 : ZMod 288733) ≠ 0 := by decide
theorem hpExp288733 : ¬ 288733 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 288733 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp288751 : Nat.Prime 288751 := by norm_num
theorem hc1288751 : (K28Cubic.c1 : ZMod 288751) ≠ 0 := by decide
theorem hpExp288751 : ¬ 288751 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 288751 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp288803 : Nat.Prime 288803 := by norm_num
theorem hc1288803 : (K28Cubic.c1 : ZMod 288803) ≠ 0 := by decide
theorem hpExp288803 : ¬ 288803 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 288803 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp288817 : Nat.Prime 288817 := by norm_num
theorem hc1288817 : (K28Cubic.c1 : ZMod 288817) ≠ 0 := by decide
theorem hpExp288817 : ¬ 288817 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 288817 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp288833 : Nat.Prime 288833 := by norm_num
theorem hc1288833 : (K28Cubic.c1 : ZMod 288833) ≠ 0 := by decide
theorem hpExp288833 : ¬ 288833 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 288833 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp288839 : Nat.Prime 288839 := by norm_num
theorem hc1288839 : (K28Cubic.c1 : ZMod 288839) ≠ 0 := by decide
theorem hpExp288839 : ¬ 288839 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 288839 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp288853 : Nat.Prime 288853 := by norm_num
theorem hc1288853 : (K28Cubic.c1 : ZMod 288853) ≠ 0 := by decide
theorem hpExp288853 : ¬ 288853 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 288853 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp288877 : Nat.Prime 288877 := by norm_num
theorem hc1288877 : (K28Cubic.c1 : ZMod 288877) ≠ 0 := by decide
theorem hpExp288877 : ¬ 288877 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 288877 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp288907 : Nat.Prime 288907 := by norm_num
theorem hc1288907 : (K28Cubic.c1 : ZMod 288907) ≠ 0 := by decide
theorem hpExp288907 : ¬ 288907 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 288907 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp288913 : Nat.Prime 288913 := by norm_num
theorem hc1288913 : (K28Cubic.c1 : ZMod 288913) ≠ 0 := by decide
theorem hpExp288913 : ¬ 288913 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 288913 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp288929 : Nat.Prime 288929 := by norm_num
theorem hc1288929 : (K28Cubic.c1 : ZMod 288929) ≠ 0 := by decide
theorem hpExp288929 : ¬ 288929 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 288929 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp288931 : Nat.Prime 288931 := by norm_num
theorem hc1288931 : (K28Cubic.c1 : ZMod 288931) ≠ 0 := by decide
theorem hpExp288931 : ¬ 288931 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 288931 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp288973 : Nat.Prime 288973 := by norm_num
theorem hc1288973 : (K28Cubic.c1 : ZMod 288973) ≠ 0 := by decide
theorem hpExp288973 : ¬ 288973 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 288973 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp288979 : Nat.Prime 288979 := by norm_num
theorem hc1288979 : (K28Cubic.c1 : ZMod 288979) ≠ 0 := by decide
theorem hpExp288979 : ¬ 288979 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 288979 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp288989 : Nat.Prime 288989 := by norm_num
theorem hc1288989 : (K28Cubic.c1 : ZMod 288989) ≠ 0 := by decide
theorem hpExp288989 : ¬ 288989 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 288989 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp289001 : Nat.Prime 289001 := by norm_num
theorem hc1289001 : (K28Cubic.c1 : ZMod 289001) ≠ 0 := by decide
theorem hpExp289001 : ¬ 289001 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 289001 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp289019 : Nat.Prime 289019 := by norm_num
theorem hc1289019 : (K28Cubic.c1 : ZMod 289019) ≠ 0 := by decide
theorem hpExp289019 : ¬ 289019 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 289019 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp289021 : Nat.Prime 289021 := by norm_num
theorem hc1289021 : (K28Cubic.c1 : ZMod 289021) ≠ 0 := by decide
theorem hpExp289021 : ¬ 289021 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 289021 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp289033 : Nat.Prime 289033 := by norm_num
theorem hc1289033 : (K28Cubic.c1 : ZMod 289033) ≠ 0 := by decide
theorem hpExp289033 : ¬ 289033 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 289033 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp289039 : Nat.Prime 289039 := by norm_num
theorem hc1289039 : (K28Cubic.c1 : ZMod 289039) ≠ 0 := by decide
theorem hpExp289039 : ¬ 289039 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 289039 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp289049 : Nat.Prime 289049 := by norm_num
theorem hc1289049 : (K28Cubic.c1 : ZMod 289049) ≠ 0 := by decide
theorem hpExp289049 : ¬ 289049 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 289049 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp289063 : Nat.Prime 289063 := by norm_num
theorem hc1289063 : (K28Cubic.c1 : ZMod 289063) ≠ 0 := by decide
theorem hpExp289063 : ¬ 289063 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 289063 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp289067 : Nat.Prime 289067 := by norm_num
theorem hc1289067 : (K28Cubic.c1 : ZMod 289067) ≠ 0 := by decide
theorem hpExp289067 : ¬ 289067 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 289067 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp289099 : Nat.Prime 289099 := by norm_num
theorem hc1289099 : (K28Cubic.c1 : ZMod 289099) ≠ 0 := by decide
theorem hpExp289099 : ¬ 289099 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 289099 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp289103 : Nat.Prime 289103 := by norm_num
theorem hc1289103 : (K28Cubic.c1 : ZMod 289103) ≠ 0 := by decide
theorem hpExp289103 : ¬ 289103 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 289103 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp289111 : Nat.Prime 289111 := by norm_num
theorem hc1289111 : (K28Cubic.c1 : ZMod 289111) ≠ 0 := by decide
theorem hpExp289111 : ¬ 289111 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 289111 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp289129 : Nat.Prime 289129 := by norm_num
theorem hc1289129 : (K28Cubic.c1 : ZMod 289129) ≠ 0 := by decide
theorem hpExp289129 : ¬ 289129 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 289129 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp289169 : Nat.Prime 289169 := by norm_num
theorem hc1289169 : (K28Cubic.c1 : ZMod 289169) ≠ 0 := by decide
theorem hpExp289169 : ¬ 289169 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 289169 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp289171 : Nat.Prime 289171 := by norm_num
theorem hc1289171 : (K28Cubic.c1 : ZMod 289171) ≠ 0 := by decide
theorem hpExp289171 : ¬ 289171 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 289171 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp289189 : Nat.Prime 289189 := by norm_num
theorem hc1289189 : (K28Cubic.c1 : ZMod 289189) ≠ 0 := by decide
theorem hpExp289189 : ¬ 289189 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 289189 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp289193 : Nat.Prime 289193 := by norm_num
theorem hc1289193 : (K28Cubic.c1 : ZMod 289193) ≠ 0 := by decide
theorem hpExp289193 : ¬ 289193 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 289193 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp289213 : Nat.Prime 289213 := by norm_num
theorem hc1289213 : (K28Cubic.c1 : ZMod 289213) ≠ 0 := by decide
theorem hpExp289213 : ¬ 289213 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 289213 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp289241 : Nat.Prime 289241 := by norm_num
theorem hc1289241 : (K28Cubic.c1 : ZMod 289241) ≠ 0 := by decide
theorem hpExp289241 : ¬ 289241 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 289241 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp289243 : Nat.Prime 289243 := by norm_num
theorem hc1289243 : (K28Cubic.c1 : ZMod 289243) ≠ 0 := by decide
theorem hpExp289243 : ¬ 289243 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 289243 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp289253 : Nat.Prime 289253 := by norm_num
theorem hc1289253 : (K28Cubic.c1 : ZMod 289253) ≠ 0 := by decide
theorem hpExp289253 : ¬ 289253 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 289253 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp289273 : Nat.Prime 289273 := by norm_num
theorem hc1289273 : (K28Cubic.c1 : ZMod 289273) ≠ 0 := by decide
theorem hpExp289273 : ¬ 289273 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 289273 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp289291 : Nat.Prime 289291 := by norm_num
theorem hc1289291 : (K28Cubic.c1 : ZMod 289291) ≠ 0 := by decide
theorem hpExp289291 : ¬ 289291 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 289291 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp289319 : Nat.Prime 289319 := by norm_num
theorem hc1289319 : (K28Cubic.c1 : ZMod 289319) ≠ 0 := by decide
theorem hpExp289319 : ¬ 289319 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 289319 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp289369 : Nat.Prime 289369 := by norm_num
theorem hc1289369 : (K28Cubic.c1 : ZMod 289369) ≠ 0 := by decide
theorem hpExp289369 : ¬ 289369 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 289369 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp289381 : Nat.Prime 289381 := by norm_num
theorem hc1289381 : (K28Cubic.c1 : ZMod 289381) ≠ 0 := by decide
theorem hpExp289381 : ¬ 289381 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 289381 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp289397 : Nat.Prime 289397 := by norm_num
theorem hc1289397 : (K28Cubic.c1 : ZMod 289397) ≠ 0 := by decide
theorem hpExp289397 : ¬ 289397 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 289397 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp289423 : Nat.Prime 289423 := by norm_num
theorem hc1289423 : (K28Cubic.c1 : ZMod 289423) ≠ 0 := by decide
theorem hpExp289423 : ¬ 289423 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 289423 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp289439 : Nat.Prime 289439 := by norm_num
theorem hc1289439 : (K28Cubic.c1 : ZMod 289439) ≠ 0 := by decide
theorem hpExp289439 : ¬ 289439 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 289439 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp289453 : Nat.Prime 289453 := by norm_num
theorem hc1289453 : (K28Cubic.c1 : ZMod 289453) ≠ 0 := by decide
theorem hpExp289453 : ¬ 289453 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 289453 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp289463 : Nat.Prime 289463 := by norm_num
theorem hc1289463 : (K28Cubic.c1 : ZMod 289463) ≠ 0 := by decide
theorem hpExp289463 : ¬ 289463 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 289463 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp289469 : Nat.Prime 289469 := by norm_num
theorem hc1289469 : (K28Cubic.c1 : ZMod 289469) ≠ 0 := by decide
theorem hpExp289469 : ¬ 289469 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 289469 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp289477 : Nat.Prime 289477 := by norm_num
theorem hc1289477 : (K28Cubic.c1 : ZMod 289477) ≠ 0 := by decide
theorem hpExp289477 : ¬ 289477 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 289477 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp289511 : Nat.Prime 289511 := by norm_num
theorem hc1289511 : (K28Cubic.c1 : ZMod 289511) ≠ 0 := by decide
theorem hpExp289511 : ¬ 289511 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 289511 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp289559 : Nat.Prime 289559 := by norm_num
theorem hc1289559 : (K28Cubic.c1 : ZMod 289559) ≠ 0 := by decide
theorem hpExp289559 : ¬ 289559 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 289559 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp289573 : Nat.Prime 289573 := by norm_num
theorem hc1289573 : (K28Cubic.c1 : ZMod 289573) ≠ 0 := by decide
theorem hpExp289573 : ¬ 289573 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 289573 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp289577 : Nat.Prime 289577 := by norm_num
theorem hc1289577 : (K28Cubic.c1 : ZMod 289577) ≠ 0 := by decide
theorem hpExp289577 : ¬ 289577 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 289577 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp289603 : Nat.Prime 289603 := by norm_num
theorem hc1289603 : (K28Cubic.c1 : ZMod 289603) ≠ 0 := by decide
theorem hpExp289603 : ¬ 289603 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 289603 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp289607 : Nat.Prime 289607 := by norm_num
theorem hc1289607 : (K28Cubic.c1 : ZMod 289607) ≠ 0 := by decide
theorem hpExp289607 : ¬ 289607 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 289607 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp289637 : Nat.Prime 289637 := by norm_num
theorem hc1289637 : (K28Cubic.c1 : ZMod 289637) ≠ 0 := by decide
theorem hpExp289637 : ¬ 289637 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 289637 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp289643 : Nat.Prime 289643 := by norm_num
theorem hc1289643 : (K28Cubic.c1 : ZMod 289643) ≠ 0 := by decide
theorem hpExp289643 : ¬ 289643 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 289643 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp289657 : Nat.Prime 289657 := by norm_num
theorem hc1289657 : (K28Cubic.c1 : ZMod 289657) ≠ 0 := by decide
theorem hpExp289657 : ¬ 289657 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 289657 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp289669 : Nat.Prime 289669 := by norm_num
theorem hc1289669 : (K28Cubic.c1 : ZMod 289669) ≠ 0 := by decide
theorem hpExp289669 : ¬ 289669 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 289669 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp289717 : Nat.Prime 289717 := by norm_num
theorem hc1289717 : (K28Cubic.c1 : ZMod 289717) ≠ 0 := by decide
theorem hpExp289717 : ¬ 289717 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 289717 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp289721 : Nat.Prime 289721 := by norm_num
theorem hc1289721 : (K28Cubic.c1 : ZMod 289721) ≠ 0 := by decide
theorem hpExp289721 : ¬ 289721 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 289721 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp289727 : Nat.Prime 289727 := by norm_num
theorem hc1289727 : (K28Cubic.c1 : ZMod 289727) ≠ 0 := by decide
theorem hpExp289727 : ¬ 289727 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 289727 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp289741 : Nat.Prime 289741 := by norm_num
theorem hc1289741 : (K28Cubic.c1 : ZMod 289741) ≠ 0 := by decide
theorem hpExp289741 : ¬ 289741 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 289741 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp289763 : Nat.Prime 289763 := by norm_num
theorem hc1289763 : (K28Cubic.c1 : ZMod 289763) ≠ 0 := by decide
theorem hpExp289763 : ¬ 289763 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 289763 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp289771 : Nat.Prime 289771 := by norm_num
theorem hc1289771 : (K28Cubic.c1 : ZMod 289771) ≠ 0 := by decide
theorem hpExp289771 : ¬ 289771 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 289771 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp289789 : Nat.Prime 289789 := by norm_num
theorem hc1289789 : (K28Cubic.c1 : ZMod 289789) ≠ 0 := by decide
theorem hpExp289789 : ¬ 289789 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 289789 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp289843 : Nat.Prime 289843 := by norm_num
theorem hc1289843 : (K28Cubic.c1 : ZMod 289843) ≠ 0 := by decide
theorem hpExp289843 : ¬ 289843 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 289843 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp289847 : Nat.Prime 289847 := by norm_num
theorem hc1289847 : (K28Cubic.c1 : ZMod 289847) ≠ 0 := by decide
theorem hpExp289847 : ¬ 289847 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 289847 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp289853 : Nat.Prime 289853 := by norm_num
theorem hc1289853 : (K28Cubic.c1 : ZMod 289853) ≠ 0 := by decide
theorem hpExp289853 : ¬ 289853 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 289853 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp289889 : Nat.Prime 289889 := by norm_num
theorem hc1289889 : (K28Cubic.c1 : ZMod 289889) ≠ 0 := by decide
theorem hpExp289889 : ¬ 289889 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 289889 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp289897 : Nat.Prime 289897 := by norm_num
theorem hc1289897 : (K28Cubic.c1 : ZMod 289897) ≠ 0 := by decide
theorem hpExp289897 : ¬ 289897 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 289897 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp289937 : Nat.Prime 289937 := by norm_num
theorem hc1289937 : (K28Cubic.c1 : ZMod 289937) ≠ 0 := by decide
theorem hpExp289937 : ¬ 289937 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 289937 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp289951 : Nat.Prime 289951 := by norm_num
theorem hc1289951 : (K28Cubic.c1 : ZMod 289951) ≠ 0 := by decide
theorem hpExp289951 : ¬ 289951 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 289951 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp289957 : Nat.Prime 289957 := by norm_num
theorem hc1289957 : (K28Cubic.c1 : ZMod 289957) ≠ 0 := by decide
theorem hpExp289957 : ¬ 289957 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 289957 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp289973 : Nat.Prime 289973 := by norm_num
theorem hc1289973 : (K28Cubic.c1 : ZMod 289973) ≠ 0 := by decide
theorem hpExp289973 : ¬ 289973 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 289973 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp290021 : Nat.Prime 290021 := by norm_num
theorem hc1290021 : (K28Cubic.c1 : ZMod 290021) ≠ 0 := by decide
theorem hpExp290021 : ¬ 290021 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 290021 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp290023 : Nat.Prime 290023 := by norm_num
theorem hc1290023 : (K28Cubic.c1 : ZMod 290023) ≠ 0 := by decide
theorem hpExp290023 : ¬ 290023 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 290023 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp290027 : Nat.Prime 290027 := by norm_num
theorem hc1290027 : (K28Cubic.c1 : ZMod 290027) ≠ 0 := by decide
theorem hpExp290027 : ¬ 290027 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 290027 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp290033 : Nat.Prime 290033 := by norm_num
theorem hc1290033 : (K28Cubic.c1 : ZMod 290033) ≠ 0 := by decide
theorem hpExp290033 : ¬ 290033 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 290033 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp290039 : Nat.Prime 290039 := by norm_num
theorem hc1290039 : (K28Cubic.c1 : ZMod 290039) ≠ 0 := by decide
theorem hpExp290039 : ¬ 290039 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 290039 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp290041 : Nat.Prime 290041 := by norm_num
theorem hc1290041 : (K28Cubic.c1 : ZMod 290041) ≠ 0 := by decide
theorem hpExp290041 : ¬ 290041 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 290041 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp290057 : Nat.Prime 290057 := by norm_num
theorem hc1290057 : (K28Cubic.c1 : ZMod 290057) ≠ 0 := by decide
theorem hpExp290057 : ¬ 290057 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 290057 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp290083 : Nat.Prime 290083 := by norm_num
theorem hc1290083 : (K28Cubic.c1 : ZMod 290083) ≠ 0 := by decide
theorem hpExp290083 : ¬ 290083 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 290083 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp290113 : Nat.Prime 290113 := by norm_num
theorem hc1290113 : (K28Cubic.c1 : ZMod 290113) ≠ 0 := by decide
theorem hpExp290113 : ¬ 290113 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 290113 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp290119 : Nat.Prime 290119 := by norm_num
theorem hc1290119 : (K28Cubic.c1 : ZMod 290119) ≠ 0 := by decide
theorem hpExp290119 : ¬ 290119 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 290119 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp290161 : Nat.Prime 290161 := by norm_num
theorem hc1290161 : (K28Cubic.c1 : ZMod 290161) ≠ 0 := by decide
theorem hpExp290161 : ¬ 290161 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 290161 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp290183 : Nat.Prime 290183 := by norm_num
theorem hc1290183 : (K28Cubic.c1 : ZMod 290183) ≠ 0 := by decide
theorem hpExp290183 : ¬ 290183 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 290183 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp290189 : Nat.Prime 290189 := by norm_num
theorem hc1290189 : (K28Cubic.c1 : ZMod 290189) ≠ 0 := by decide
theorem hpExp290189 : ¬ 290189 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 290189 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp290201 : Nat.Prime 290201 := by norm_num
theorem hc1290201 : (K28Cubic.c1 : ZMod 290201) ≠ 0 := by decide
theorem hpExp290201 : ¬ 290201 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 290201 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp290209 : Nat.Prime 290209 := by norm_num
theorem hc1290209 : (K28Cubic.c1 : ZMod 290209) ≠ 0 := by decide
theorem hpExp290209 : ¬ 290209 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 290209 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp290219 : Nat.Prime 290219 := by norm_num
theorem hc1290219 : (K28Cubic.c1 : ZMod 290219) ≠ 0 := by decide
theorem hpExp290219 : ¬ 290219 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 290219 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp290233 : Nat.Prime 290233 := by norm_num
theorem hc1290233 : (K28Cubic.c1 : ZMod 290233) ≠ 0 := by decide
theorem hpExp290233 : ¬ 290233 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 290233 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp290243 : Nat.Prime 290243 := by norm_num
theorem hc1290243 : (K28Cubic.c1 : ZMod 290243) ≠ 0 := by decide
theorem hpExp290243 : ¬ 290243 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 290243 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp290249 : Nat.Prime 290249 := by norm_num
theorem hc1290249 : (K28Cubic.c1 : ZMod 290249) ≠ 0 := by decide
theorem hpExp290249 : ¬ 290249 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 290249 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp290317 : Nat.Prime 290317 := by norm_num
theorem hc1290317 : (K28Cubic.c1 : ZMod 290317) ≠ 0 := by decide
theorem hpExp290317 : ¬ 290317 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 290317 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp290347 : Nat.Prime 290347 := by norm_num
theorem hc1290347 : (K28Cubic.c1 : ZMod 290347) ≠ 0 := by decide
theorem hpExp290347 : ¬ 290347 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 290347 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp290351 : Nat.Prime 290351 := by norm_num
theorem hc1290351 : (K28Cubic.c1 : ZMod 290351) ≠ 0 := by decide
theorem hpExp290351 : ¬ 290351 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 290351 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp290359 : Nat.Prime 290359 := by norm_num
theorem hc1290359 : (K28Cubic.c1 : ZMod 290359) ≠ 0 := by decide
theorem hpExp290359 : ¬ 290359 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 290359 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp290369 : Nat.Prime 290369 := by norm_num
theorem hc1290369 : (K28Cubic.c1 : ZMod 290369) ≠ 0 := by decide
theorem hpExp290369 : ¬ 290369 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 290369 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp290383 : Nat.Prime 290383 := by norm_num
theorem hc1290383 : (K28Cubic.c1 : ZMod 290383) ≠ 0 := by decide
theorem hpExp290383 : ¬ 290383 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 290383 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp290399 : Nat.Prime 290399 := by norm_num
theorem hc1290399 : (K28Cubic.c1 : ZMod 290399) ≠ 0 := by decide
theorem hpExp290399 : ¬ 290399 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 290399 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp290419 : Nat.Prime 290419 := by norm_num
theorem hc1290419 : (K28Cubic.c1 : ZMod 290419) ≠ 0 := by decide
theorem hpExp290419 : ¬ 290419 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 290419 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp290429 : Nat.Prime 290429 := by norm_num
theorem hc1290429 : (K28Cubic.c1 : ZMod 290429) ≠ 0 := by decide
theorem hpExp290429 : ¬ 290429 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 290429 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp290447 : Nat.Prime 290447 := by norm_num
theorem hc1290447 : (K28Cubic.c1 : ZMod 290447) ≠ 0 := by decide
theorem hpExp290447 : ¬ 290447 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 290447 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp290471 : Nat.Prime 290471 := by norm_num
theorem hc1290471 : (K28Cubic.c1 : ZMod 290471) ≠ 0 := by decide
theorem hpExp290471 : ¬ 290471 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 290471 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp290473 : Nat.Prime 290473 := by norm_num
theorem hc1290473 : (K28Cubic.c1 : ZMod 290473) ≠ 0 := by decide
theorem hpExp290473 : ¬ 290473 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 290473 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp290489 : Nat.Prime 290489 := by norm_num
theorem hc1290489 : (K28Cubic.c1 : ZMod 290489) ≠ 0 := by decide
theorem hpExp290489 : ¬ 290489 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 290489 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp290497 : Nat.Prime 290497 := by norm_num
theorem hc1290497 : (K28Cubic.c1 : ZMod 290497) ≠ 0 := by decide
theorem hpExp290497 : ¬ 290497 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 290497 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp290531 : Nat.Prime 290531 := by norm_num
theorem hc1290531 : (K28Cubic.c1 : ZMod 290531) ≠ 0 := by decide
theorem hpExp290531 : ¬ 290531 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 290531 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp290533 : Nat.Prime 290533 := by norm_num
theorem hc1290533 : (K28Cubic.c1 : ZMod 290533) ≠ 0 := by decide
theorem hpExp290533 : ¬ 290533 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 290533 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp290539 : Nat.Prime 290539 := by norm_num
theorem hc1290539 : (K28Cubic.c1 : ZMod 290539) ≠ 0 := by decide
theorem hpExp290539 : ¬ 290539 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 290539 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp290557 : Nat.Prime 290557 := by norm_num
theorem hc1290557 : (K28Cubic.c1 : ZMod 290557) ≠ 0 := by decide
theorem hpExp290557 : ¬ 290557 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 290557 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp290593 : Nat.Prime 290593 := by norm_num
theorem hc1290593 : (K28Cubic.c1 : ZMod 290593) ≠ 0 := by decide
theorem hpExp290593 : ¬ 290593 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 290593 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp290597 : Nat.Prime 290597 := by norm_num
theorem hc1290597 : (K28Cubic.c1 : ZMod 290597) ≠ 0 := by decide
theorem hpExp290597 : ¬ 290597 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 290597 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp290611 : Nat.Prime 290611 := by norm_num
theorem hc1290611 : (K28Cubic.c1 : ZMod 290611) ≠ 0 := by decide
theorem hpExp290611 : ¬ 290611 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 290611 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp290617 : Nat.Prime 290617 := by norm_num
theorem hc1290617 : (K28Cubic.c1 : ZMod 290617) ≠ 0 := by decide
theorem hpExp290617 : ¬ 290617 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 290617 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp290621 : Nat.Prime 290621 := by norm_num
theorem hc1290621 : (K28Cubic.c1 : ZMod 290621) ≠ 0 := by decide
theorem hpExp290621 : ¬ 290621 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 290621 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp290623 : Nat.Prime 290623 := by norm_num
theorem hc1290623 : (K28Cubic.c1 : ZMod 290623) ≠ 0 := by decide
theorem hpExp290623 : ¬ 290623 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 290623 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp290627 : Nat.Prime 290627 := by norm_num
theorem hc1290627 : (K28Cubic.c1 : ZMod 290627) ≠ 0 := by decide
theorem hpExp290627 : ¬ 290627 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 290627 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp290657 : Nat.Prime 290657 := by norm_num
theorem hc1290657 : (K28Cubic.c1 : ZMod 290657) ≠ 0 := by decide
theorem hpExp290657 : ¬ 290657 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 290657 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp290669 : Nat.Prime 290669 := by norm_num
theorem hc1290669 : (K28Cubic.c1 : ZMod 290669) ≠ 0 := by decide
theorem hpExp290669 : ¬ 290669 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 290669 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp290671 : Nat.Prime 290671 := by norm_num
theorem hc1290671 : (K28Cubic.c1 : ZMod 290671) ≠ 0 := by decide
theorem hpExp290671 : ¬ 290671 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 290671 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp290701 : Nat.Prime 290701 := by norm_num
theorem hc1290701 : (K28Cubic.c1 : ZMod 290701) ≠ 0 := by decide
theorem hpExp290701 : ¬ 290701 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 290701 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp290711 : Nat.Prime 290711 := by norm_num
theorem hc1290711 : (K28Cubic.c1 : ZMod 290711) ≠ 0 := by decide
theorem hpExp290711 : ¬ 290711 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 290711 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp290791 : Nat.Prime 290791 := by norm_num
theorem hc1290791 : (K28Cubic.c1 : ZMod 290791) ≠ 0 := by decide
theorem hpExp290791 : ¬ 290791 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 290791 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp290821 : Nat.Prime 290821 := by norm_num
theorem hc1290821 : (K28Cubic.c1 : ZMod 290821) ≠ 0 := by decide
theorem hpExp290821 : ¬ 290821 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 290821 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp290837 : Nat.Prime 290837 := by norm_num
theorem hc1290837 : (K28Cubic.c1 : ZMod 290837) ≠ 0 := by decide
theorem hpExp290837 : ¬ 290837 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 290837 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp290839 : Nat.Prime 290839 := by norm_num
theorem hc1290839 : (K28Cubic.c1 : ZMod 290839) ≠ 0 := by decide
theorem hpExp290839 : ¬ 290839 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 290839 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp290861 : Nat.Prime 290861 := by norm_num
theorem hc1290861 : (K28Cubic.c1 : ZMod 290861) ≠ 0 := by decide
theorem hpExp290861 : ¬ 290861 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 290861 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp290869 : Nat.Prime 290869 := by norm_num
theorem hc1290869 : (K28Cubic.c1 : ZMod 290869) ≠ 0 := by decide
theorem hpExp290869 : ¬ 290869 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 290869 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp290879 : Nat.Prime 290879 := by norm_num
theorem hc1290879 : (K28Cubic.c1 : ZMod 290879) ≠ 0 := by decide
theorem hpExp290879 : ¬ 290879 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 290879 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp290923 : Nat.Prime 290923 := by norm_num
theorem hc1290923 : (K28Cubic.c1 : ZMod 290923) ≠ 0 := by decide
theorem hpExp290923 : ¬ 290923 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 290923 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp290959 : Nat.Prime 290959 := by norm_num
theorem hc1290959 : (K28Cubic.c1 : ZMod 290959) ≠ 0 := by decide
theorem hpExp290959 : ¬ 290959 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 290959 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp290971 : Nat.Prime 290971 := by norm_num
theorem hc1290971 : (K28Cubic.c1 : ZMod 290971) ≠ 0 := by decide
theorem hpExp290971 : ¬ 290971 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 290971 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp290999 : Nat.Prime 290999 := by norm_num
theorem hc1290999 : (K28Cubic.c1 : ZMod 290999) ≠ 0 := by decide
theorem hpExp290999 : ¬ 290999 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 290999 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp291007 : Nat.Prime 291007 := by norm_num
theorem hc1291007 : (K28Cubic.c1 : ZMod 291007) ≠ 0 := by decide
theorem hpExp291007 : ¬ 291007 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 291007 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp291013 : Nat.Prime 291013 := by norm_num
theorem hc1291013 : (K28Cubic.c1 : ZMod 291013) ≠ 0 := by decide
theorem hpExp291013 : ¬ 291013 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 291013 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp291037 : Nat.Prime 291037 := by norm_num
theorem hc1291037 : (K28Cubic.c1 : ZMod 291037) ≠ 0 := by decide
theorem hpExp291037 : ¬ 291037 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 291037 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp291043 : Nat.Prime 291043 := by norm_num
theorem hc1291043 : (K28Cubic.c1 : ZMod 291043) ≠ 0 := by decide
theorem hpExp291043 : ¬ 291043 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 291043 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp291101 : Nat.Prime 291101 := by norm_num
theorem hc1291101 : (K28Cubic.c1 : ZMod 291101) ≠ 0 := by decide
theorem hpExp291101 : ¬ 291101 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 291101 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp291107 : Nat.Prime 291107 := by norm_num
theorem hc1291107 : (K28Cubic.c1 : ZMod 291107) ≠ 0 := by decide
theorem hpExp291107 : ¬ 291107 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 291107 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp291113 : Nat.Prime 291113 := by norm_num
theorem hc1291113 : (K28Cubic.c1 : ZMod 291113) ≠ 0 := by decide
theorem hpExp291113 : ¬ 291113 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 291113 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp291143 : Nat.Prime 291143 := by norm_num
theorem hc1291143 : (K28Cubic.c1 : ZMod 291143) ≠ 0 := by decide
theorem hpExp291143 : ¬ 291143 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 291143 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp291167 : Nat.Prime 291167 := by norm_num
theorem hc1291167 : (K28Cubic.c1 : ZMod 291167) ≠ 0 := by decide
theorem hpExp291167 : ¬ 291167 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 291167 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp291169 : Nat.Prime 291169 := by norm_num
theorem hc1291169 : (K28Cubic.c1 : ZMod 291169) ≠ 0 := by decide
theorem hpExp291169 : ¬ 291169 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 291169 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp291199 : Nat.Prime 291199 := by norm_num
theorem hc1291199 : (K28Cubic.c1 : ZMod 291199) ≠ 0 := by decide
theorem hpExp291199 : ¬ 291199 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 291199 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp291217 : Nat.Prime 291217 := by norm_num
theorem hc1291217 : (K28Cubic.c1 : ZMod 291217) ≠ 0 := by decide
theorem hpExp291217 : ¬ 291217 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 291217 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp291253 : Nat.Prime 291253 := by norm_num
theorem hc1291253 : (K28Cubic.c1 : ZMod 291253) ≠ 0 := by decide
theorem hpExp291253 : ¬ 291253 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 291253 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp291271 : Nat.Prime 291271 := by norm_num
theorem hc1291271 : (K28Cubic.c1 : ZMod 291271) ≠ 0 := by decide
theorem hpExp291271 : ¬ 291271 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 291271 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp291287 : Nat.Prime 291287 := by norm_num
theorem hc1291287 : (K28Cubic.c1 : ZMod 291287) ≠ 0 := by decide
theorem hpExp291287 : ¬ 291287 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 291287 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp291293 : Nat.Prime 291293 := by norm_num
theorem hc1291293 : (K28Cubic.c1 : ZMod 291293) ≠ 0 := by decide
theorem hpExp291293 : ¬ 291293 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 291293 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp291299 : Nat.Prime 291299 := by norm_num
theorem hc1291299 : (K28Cubic.c1 : ZMod 291299) ≠ 0 := by decide
theorem hpExp291299 : ¬ 291299 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 291299 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp291331 : Nat.Prime 291331 := by norm_num
theorem hc1291331 : (K28Cubic.c1 : ZMod 291331) ≠ 0 := by decide
theorem hpExp291331 : ¬ 291331 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 291331 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp291337 : Nat.Prime 291337 := by norm_num
theorem hc1291337 : (K28Cubic.c1 : ZMod 291337) ≠ 0 := by decide
theorem hpExp291337 : ¬ 291337 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 291337 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp291349 : Nat.Prime 291349 := by norm_num
theorem hc1291349 : (K28Cubic.c1 : ZMod 291349) ≠ 0 := by decide
theorem hpExp291349 : ¬ 291349 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 291349 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp291367 : Nat.Prime 291367 := by norm_num
theorem hc1291367 : (K28Cubic.c1 : ZMod 291367) ≠ 0 := by decide
theorem hpExp291367 : ¬ 291367 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 291367 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block25088

/-- Raw-root certificates 25088 through 25343; original columns are stored explicitly. -/
def cert25088 : Fin 256 → RootCert := ![
  { original := ⟨25105, by norm_num⟩, p := 288307, hp := Block25088.hp288307, r := 236077, t := 163205, hrt := by decide, hc1 := Block25088.hc1288307, hpExp := Block25088.hpExp288307, ht := by decide },
  { original := ⟨25106, by norm_num⟩, p := 288313, hp := Block25088.hp288313, r := 162184, t := 52545, hrt := by decide, hc1 := Block25088.hc1288313, hpExp := Block25088.hpExp288313, ht := by decide },
  { original := ⟨25107, by norm_num⟩, p := 288313, hp := Block25088.hp288313, r := 181808, t := 251788, hrt := by decide, hc1 := Block25088.hc1288313, hpExp := Block25088.hpExp288313, ht := by decide },
  { original := ⟨25108, by norm_num⟩, p := 288313, hp := Block25088.hp288313, r := 286925, t := 272293, hrt := by decide, hc1 := Block25088.hc1288313, hpExp := Block25088.hpExp288313, ht := by decide },
  { original := ⟨25109, by norm_num⟩, p := 288349, hp := Block25088.hp288349, r := 160924, t := 165001, hrt := by decide, hc1 := Block25088.hc1288349, hpExp := Block25088.hpExp288349, ht := by decide },
  { original := ⟨25110, by norm_num⟩, p := 288349, hp := Block25088.hp288349, r := 169269, t := 66108, hrt := by decide, hc1 := Block25088.hc1288349, hpExp := Block25088.hpExp288349, ht := by decide },
  { original := ⟨25111, by norm_num⟩, p := 288349, hp := Block25088.hp288349, r := 259960, t := 57240, hrt := by decide, hc1 := Block25088.hc1288349, hpExp := Block25088.hpExp288349, ht := by decide },
  { original := ⟨25112, by norm_num⟩, p := 288359, hp := Block25088.hp288359, r := 8663, t := 46498, hrt := by decide, hc1 := Block25088.hc1288359, hpExp := Block25088.hpExp288359, ht := by decide },
  { original := ⟨25113, by norm_num⟩, p := 288361, hp := Block25088.hp288361, r := 126834, t := 203100, hrt := by decide, hc1 := Block25088.hc1288361, hpExp := Block25088.hpExp288361, ht := by decide },
  { original := ⟨25114, by norm_num⟩, p := 288383, hp := Block25088.hp288383, r := 212065, t := 31219, hrt := by decide, hc1 := Block25088.hc1288383, hpExp := Block25088.hpExp288383, ht := by decide },
  { original := ⟨25115, by norm_num⟩, p := 288389, hp := Block25088.hp288389, r := 78011, t := 282818, hrt := by decide, hc1 := Block25088.hc1288389, hpExp := Block25088.hpExp288389, ht := by decide },
  { original := ⟨25116, by norm_num⟩, p := 288403, hp := Block25088.hp288403, r := 30616, t := 56545, hrt := by decide, hc1 := Block25088.hc1288403, hpExp := Block25088.hpExp288403, ht := by decide },
  { original := ⟨25117, by norm_num⟩, p := 288403, hp := Block25088.hp288403, r := 210658, t := 173351, hrt := by decide, hc1 := Block25088.hc1288403, hpExp := Block25088.hpExp288403, ht := by decide },
  { original := ⟨25118, by norm_num⟩, p := 288403, hp := Block25088.hp288403, r := 228638, t := 58507, hrt := by decide, hc1 := Block25088.hc1288403, hpExp := Block25088.hpExp288403, ht := by decide },
  { original := ⟨25119, by norm_num⟩, p := 288413, hp := Block25088.hp288413, r := 181405, t := 81015, hrt := by decide, hc1 := Block25088.hc1288413, hpExp := Block25088.hpExp288413, ht := by decide },
  { original := ⟨25120, by norm_num⟩, p := 288427, hp := Block25088.hp288427, r := 82961, t := 69075, hrt := by decide, hc1 := Block25088.hc1288427, hpExp := Block25088.hpExp288427, ht := by decide },
  { original := ⟨25121, by norm_num⟩, p := 288433, hp := Block25088.hp288433, r := 149124, t := 47620, hrt := by decide, hc1 := Block25088.hc1288433, hpExp := Block25088.hpExp288433, ht := by decide },
  { original := ⟨25122, by norm_num⟩, p := 288467, hp := Block25088.hp288467, r := 36849, t := 77198, hrt := by decide, hc1 := Block25088.hc1288467, hpExp := Block25088.hpExp288467, ht := by decide },
  { original := ⟨25123, by norm_num⟩, p := 288481, hp := Block25088.hp288481, r := 27182, t := 101959, hrt := by decide, hc1 := Block25088.hc1288481, hpExp := Block25088.hpExp288481, ht := by decide },
  { original := ⟨25124, by norm_num⟩, p := 288493, hp := Block25088.hp288493, r := 88932, t := 61350, hrt := by decide, hc1 := Block25088.hc1288493, hpExp := Block25088.hpExp288493, ht := by decide },
  { original := ⟨25125, by norm_num⟩, p := 288493, hp := Block25088.hp288493, r := 108589, t := 74396, hrt := by decide, hc1 := Block25088.hc1288493, hpExp := Block25088.hpExp288493, ht := by decide },
  { original := ⟨25126, by norm_num⟩, p := 288493, hp := Block25088.hp288493, r := 179697, t := 152747, hrt := by decide, hc1 := Block25088.hc1288493, hpExp := Block25088.hpExp288493, ht := by decide },
  { original := ⟨25127, by norm_num⟩, p := 288499, hp := Block25088.hp288499, r := 38648, t := 74687, hrt := by decide, hc1 := Block25088.hc1288499, hpExp := Block25088.hpExp288499, ht := by decide },
  { original := ⟨25128, by norm_num⟩, p := 288527, hp := Block25088.hp288527, r := 119548, t := 251460, hrt := by decide, hc1 := Block25088.hc1288527, hpExp := Block25088.hpExp288527, ht := by decide },
  { original := ⟨25129, by norm_num⟩, p := 288527, hp := Block25088.hp288527, r := 179588, t := 270276, hrt := by decide, hc1 := Block25088.hc1288527, hpExp := Block25088.hpExp288527, ht := by decide },
  { original := ⟨25130, by norm_num⟩, p := 288527, hp := Block25088.hp288527, r := 194632, t := 55318, hrt := by decide, hc1 := Block25088.hc1288527, hpExp := Block25088.hpExp288527, ht := by decide },
  { original := ⟨25131, by norm_num⟩, p := 288539, hp := Block25088.hp288539, r := 19485, t := 201697, hrt := by decide, hc1 := Block25088.hc1288539, hpExp := Block25088.hpExp288539, ht := by decide },
  { original := ⟨25132, by norm_num⟩, p := 288551, hp := Block25088.hp288551, r := 15182, t := 9903, hrt := by decide, hc1 := Block25088.hc1288551, hpExp := Block25088.hpExp288551, ht := by decide },
  { original := ⟨25133, by norm_num⟩, p := 288559, hp := Block25088.hp288559, r := 218164, t := 92570, hrt := by decide, hc1 := Block25088.hc1288559, hpExp := Block25088.hpExp288559, ht := by decide },
  { original := ⟨25134, by norm_num⟩, p := 288571, hp := Block25088.hp288571, r := 248857, t := 199867, hrt := by decide, hc1 := Block25088.hc1288571, hpExp := Block25088.hpExp288571, ht := by decide },
  { original := ⟨25135, by norm_num⟩, p := 288583, hp := Block25088.hp288583, r := 271817, t := 73132, hrt := by decide, hc1 := Block25088.hc1288583, hpExp := Block25088.hpExp288583, ht := by decide },
  { original := ⟨25136, by norm_num⟩, p := 288649, hp := Block25088.hp288649, r := 56458, t := 212009, hrt := by decide, hc1 := Block25088.hc1288649, hpExp := Block25088.hpExp288649, ht := by decide },
  { original := ⟨25137, by norm_num⟩, p := 288653, hp := Block25088.hp288653, r := 283842, t := 138508, hrt := by decide, hc1 := Block25088.hc1288653, hpExp := Block25088.hpExp288653, ht := by decide },
  { original := ⟨25138, by norm_num⟩, p := 288679, hp := Block25088.hp288679, r := 59277, t := 130684, hrt := by decide, hc1 := Block25088.hc1288679, hpExp := Block25088.hpExp288679, ht := by decide },
  { original := ⟨25139, by norm_num⟩, p := 288683, hp := Block25088.hp288683, r := 160082, t := 281744, hrt := by decide, hc1 := Block25088.hc1288683, hpExp := Block25088.hpExp288683, ht := by decide },
  { original := ⟨25140, by norm_num⟩, p := 288689, hp := Block25088.hp288689, r := 24627, t := 172783, hrt := by decide, hc1 := Block25088.hc1288689, hpExp := Block25088.hpExp288689, ht := by decide },
  { original := ⟨25141, by norm_num⟩, p := 288697, hp := Block25088.hp288697, r := 261966, t := 262478, hrt := by decide, hc1 := Block25088.hc1288697, hpExp := Block25088.hpExp288697, ht := by decide },
  { original := ⟨25142, by norm_num⟩, p := 288731, hp := Block25088.hp288731, r := 44723, t := 79900, hrt := by decide, hc1 := Block25088.hc1288731, hpExp := Block25088.hpExp288731, ht := by decide },
  { original := ⟨25143, by norm_num⟩, p := 288731, hp := Block25088.hp288731, r := 91172, t := 209511, hrt := by decide, hc1 := Block25088.hc1288731, hpExp := Block25088.hpExp288731, ht := by decide },
  { original := ⟨25144, by norm_num⟩, p := 288731, hp := Block25088.hp288731, r := 140428, t := 288051, hrt := by decide, hc1 := Block25088.hc1288731, hpExp := Block25088.hpExp288731, ht := by decide },
  { original := ⟨25145, by norm_num⟩, p := 288733, hp := Block25088.hp288733, r := 237375, t := 96325, hrt := by decide, hc1 := Block25088.hc1288733, hpExp := Block25088.hpExp288733, ht := by decide },
  { original := ⟨25146, by norm_num⟩, p := 288751, hp := Block25088.hp288751, r := 6096, t := 208197, hrt := by decide, hc1 := Block25088.hc1288751, hpExp := Block25088.hpExp288751, ht := by decide },
  { original := ⟨25147, by norm_num⟩, p := 288803, hp := Block25088.hp288803, r := 11873, t := 227840, hrt := by decide, hc1 := Block25088.hc1288803, hpExp := Block25088.hpExp288803, ht := by decide },
  { original := ⟨25148, by norm_num⟩, p := 288817, hp := Block25088.hp288817, r := 197821, t := 38819, hrt := by decide, hc1 := Block25088.hc1288817, hpExp := Block25088.hpExp288817, ht := by decide },
  { original := ⟨25149, by norm_num⟩, p := 288833, hp := Block25088.hp288833, r := 52550, t := 187510, hrt := by decide, hc1 := Block25088.hc1288833, hpExp := Block25088.hpExp288833, ht := by decide },
  { original := ⟨25150, by norm_num⟩, p := 288833, hp := Block25088.hp288833, r := 190888, t := 124463, hrt := by decide, hc1 := Block25088.hc1288833, hpExp := Block25088.hpExp288833, ht := by decide },
  { original := ⟨25151, by norm_num⟩, p := 288833, hp := Block25088.hp288833, r := 208238, t := 265693, hrt := by decide, hc1 := Block25088.hc1288833, hpExp := Block25088.hpExp288833, ht := by decide },
  { original := ⟨25152, by norm_num⟩, p := 288839, hp := Block25088.hp288839, r := 19695, t := 63142, hrt := by decide, hc1 := Block25088.hc1288839, hpExp := Block25088.hpExp288839, ht := by decide },
  { original := ⟨25153, by norm_num⟩, p := 288839, hp := Block25088.hp288839, r := 97752, t := 76680, hrt := by decide, hc1 := Block25088.hc1288839, hpExp := Block25088.hpExp288839, ht := by decide },
  { original := ⟨25154, by norm_num⟩, p := 288839, hp := Block25088.hp288839, r := 254517, t := 149017, hrt := by decide, hc1 := Block25088.hc1288839, hpExp := Block25088.hpExp288839, ht := by decide },
  { original := ⟨25155, by norm_num⟩, p := 288853, hp := Block25088.hp288853, r := 193305, t := 82598, hrt := by decide, hc1 := Block25088.hc1288853, hpExp := Block25088.hpExp288853, ht := by decide },
  { original := ⟨25156, by norm_num⟩, p := 288877, hp := Block25088.hp288877, r := 139025, t := 249799, hrt := by decide, hc1 := Block25088.hc1288877, hpExp := Block25088.hpExp288877, ht := by decide },
  { original := ⟨25157, by norm_num⟩, p := 288907, hp := Block25088.hp288907, r := 211587, t := 73355, hrt := by decide, hc1 := Block25088.hc1288907, hpExp := Block25088.hpExp288907, ht := by decide },
  { original := ⟨25158, by norm_num⟩, p := 288913, hp := Block25088.hp288913, r := 242718, t := 40786, hrt := by decide, hc1 := Block25088.hc1288913, hpExp := Block25088.hpExp288913, ht := by decide },
  { original := ⟨25159, by norm_num⟩, p := 288929, hp := Block25088.hp288929, r := 12365, t := 132141, hrt := by decide, hc1 := Block25088.hc1288929, hpExp := Block25088.hpExp288929, ht := by decide },
  { original := ⟨25160, by norm_num⟩, p := 288929, hp := Block25088.hp288929, r := 152566, t := 19364, hrt := by decide, hc1 := Block25088.hc1288929, hpExp := Block25088.hpExp288929, ht := by decide },
  { original := ⟨25161, by norm_num⟩, p := 288929, hp := Block25088.hp288929, r := 274159, t := 137424, hrt := by decide, hc1 := Block25088.hc1288929, hpExp := Block25088.hpExp288929, ht := by decide },
  { original := ⟨25162, by norm_num⟩, p := 288931, hp := Block25088.hp288931, r := 102119, t := 92802, hrt := by decide, hc1 := Block25088.hc1288931, hpExp := Block25088.hpExp288931, ht := by decide },
  { original := ⟨25163, by norm_num⟩, p := 288973, hp := Block25088.hp288973, r := 157810, t := 90532, hrt := by decide, hc1 := Block25088.hc1288973, hpExp := Block25088.hpExp288973, ht := by decide },
  { original := ⟨25164, by norm_num⟩, p := 288979, hp := Block25088.hp288979, r := 194058, t := 197221, hrt := by decide, hc1 := Block25088.hc1288979, hpExp := Block25088.hpExp288979, ht := by decide },
  { original := ⟨25165, by norm_num⟩, p := 288989, hp := Block25088.hp288989, r := 288465, t := 120167, hrt := by decide, hc1 := Block25088.hc1288989, hpExp := Block25088.hpExp288989, ht := by decide },
  { original := ⟨25166, by norm_num⟩, p := 289001, hp := Block25088.hp289001, r := 115328, t := 104926, hrt := by decide, hc1 := Block25088.hc1289001, hpExp := Block25088.hpExp289001, ht := by decide },
  { original := ⟨25167, by norm_num⟩, p := 289019, hp := Block25088.hp289019, r := 110949, t := 30473, hrt := by decide, hc1 := Block25088.hc1289019, hpExp := Block25088.hpExp289019, ht := by decide },
  { original := ⟨25168, by norm_num⟩, p := 289021, hp := Block25088.hp289021, r := 79692, t := 222607, hrt := by decide, hc1 := Block25088.hc1289021, hpExp := Block25088.hpExp289021, ht := by decide },
  { original := ⟨25169, by norm_num⟩, p := 289033, hp := Block25088.hp289033, r := 176600, t := 159273, hrt := by decide, hc1 := Block25088.hc1289033, hpExp := Block25088.hpExp289033, ht := by decide },
  { original := ⟨25170, by norm_num⟩, p := 289039, hp := Block25088.hp289039, r := 194131, t := 211432, hrt := by decide, hc1 := Block25088.hc1289039, hpExp := Block25088.hpExp289039, ht := by decide },
  { original := ⟨25171, by norm_num⟩, p := 289049, hp := Block25088.hp289049, r := 16100, t := 109023, hrt := by decide, hc1 := Block25088.hc1289049, hpExp := Block25088.hpExp289049, ht := by decide },
  { original := ⟨25172, by norm_num⟩, p := 289063, hp := Block25088.hp289063, r := 2141, t := 23425, hrt := by decide, hc1 := Block25088.hc1289063, hpExp := Block25088.hpExp289063, ht := by decide },
  { original := ⟨25173, by norm_num⟩, p := 289067, hp := Block25088.hp289067, r := 139520, t := 67318, hrt := by decide, hc1 := Block25088.hc1289067, hpExp := Block25088.hpExp289067, ht := by decide },
  { original := ⟨25174, by norm_num⟩, p := 289099, hp := Block25088.hp289099, r := 123860, t := 127000, hrt := by decide, hc1 := Block25088.hc1289099, hpExp := Block25088.hpExp289099, ht := by decide },
  { original := ⟨25175, by norm_num⟩, p := 289099, hp := Block25088.hp289099, r := 202643, t := 254454, hrt := by decide, hc1 := Block25088.hc1289099, hpExp := Block25088.hpExp289099, ht := by decide },
  { original := ⟨25176, by norm_num⟩, p := 289099, hp := Block25088.hp289099, r := 218483, t := 196744, hrt := by decide, hc1 := Block25088.hc1289099, hpExp := Block25088.hpExp289099, ht := by decide },
  { original := ⟨25177, by norm_num⟩, p := 289103, hp := Block25088.hp289103, r := 137140, t := 40649, hrt := by decide, hc1 := Block25088.hc1289103, hpExp := Block25088.hpExp289103, ht := by decide },
  { original := ⟨25178, by norm_num⟩, p := 289111, hp := Block25088.hp289111, r := 35058, t := 23934, hrt := by decide, hc1 := Block25088.hc1289111, hpExp := Block25088.hpExp289111, ht := by decide },
  { original := ⟨25179, by norm_num⟩, p := 289129, hp := Block25088.hp289129, r := 277659, t := 195459, hrt := by decide, hc1 := Block25088.hc1289129, hpExp := Block25088.hpExp289129, ht := by decide },
  { original := ⟨25180, by norm_num⟩, p := 289169, hp := Block25088.hp289169, r := 233214, t := 266273, hrt := by decide, hc1 := Block25088.hc1289169, hpExp := Block25088.hpExp289169, ht := by decide },
  { original := ⟨25181, by norm_num⟩, p := 289171, hp := Block25088.hp289171, r := 235363, t := 216476, hrt := by decide, hc1 := Block25088.hc1289171, hpExp := Block25088.hpExp289171, ht := by decide },
  { original := ⟨25182, by norm_num⟩, p := 289189, hp := Block25088.hp289189, r := 121824, t := 199470, hrt := by decide, hc1 := Block25088.hc1289189, hpExp := Block25088.hpExp289189, ht := by decide },
  { original := ⟨25183, by norm_num⟩, p := 289193, hp := Block25088.hp289193, r := 45984, t := 135241, hrt := by decide, hc1 := Block25088.hc1289193, hpExp := Block25088.hpExp289193, ht := by decide },
  { original := ⟨25184, by norm_num⟩, p := 289213, hp := Block25088.hp289213, r := 242451, t := 246618, hrt := by decide, hc1 := Block25088.hc1289213, hpExp := Block25088.hpExp289213, ht := by decide },
  { original := ⟨25185, by norm_num⟩, p := 289241, hp := Block25088.hp289241, r := 168678, t := 172006, hrt := by decide, hc1 := Block25088.hc1289241, hpExp := Block25088.hpExp289241, ht := by decide },
  { original := ⟨25186, by norm_num⟩, p := 289241, hp := Block25088.hp289241, r := 193639, t := 259254, hrt := by decide, hc1 := Block25088.hc1289241, hpExp := Block25088.hpExp289241, ht := by decide },
  { original := ⟨25187, by norm_num⟩, p := 289241, hp := Block25088.hp289241, r := 263217, t := 147222, hrt := by decide, hc1 := Block25088.hc1289241, hpExp := Block25088.hpExp289241, ht := by decide },
  { original := ⟨25188, by norm_num⟩, p := 289243, hp := Block25088.hp289243, r := 163562, t := 48645, hrt := by decide, hc1 := Block25088.hc1289243, hpExp := Block25088.hpExp289243, ht := by decide },
  { original := ⟨25189, by norm_num⟩, p := 289253, hp := Block25088.hp289253, r := 63462, t := 34792, hrt := by decide, hc1 := Block25088.hc1289253, hpExp := Block25088.hpExp289253, ht := by decide },
  { original := ⟨25190, by norm_num⟩, p := 289273, hp := Block25088.hp289273, r := 157786, t := 73996, hrt := by decide, hc1 := Block25088.hc1289273, hpExp := Block25088.hpExp289273, ht := by decide },
  { original := ⟨25191, by norm_num⟩, p := 289291, hp := Block25088.hp289291, r := 184508, t := 67328, hrt := by decide, hc1 := Block25088.hc1289291, hpExp := Block25088.hpExp289291, ht := by decide },
  { original := ⟨25192, by norm_num⟩, p := 289319, hp := Block25088.hp289319, r := 34586, t := 244316, hrt := by decide, hc1 := Block25088.hc1289319, hpExp := Block25088.hpExp289319, ht := by decide },
  { original := ⟨25193, by norm_num⟩, p := 289369, hp := Block25088.hp289369, r := 81082, t := 173028, hrt := by decide, hc1 := Block25088.hc1289369, hpExp := Block25088.hpExp289369, ht := by decide },
  { original := ⟨25194, by norm_num⟩, p := 289381, hp := Block25088.hp289381, r := 34314, t := 156052, hrt := by decide, hc1 := Block25088.hc1289381, hpExp := Block25088.hpExp289381, ht := by decide },
  { original := ⟨25195, by norm_num⟩, p := 289397, hp := Block25088.hp289397, r := 19476, t := 120224, hrt := by decide, hc1 := Block25088.hc1289397, hpExp := Block25088.hpExp289397, ht := by decide },
  { original := ⟨25196, by norm_num⟩, p := 289423, hp := Block25088.hp289423, r := 35155, t := 49075, hrt := by decide, hc1 := Block25088.hc1289423, hpExp := Block25088.hpExp289423, ht := by decide },
  { original := ⟨25197, by norm_num⟩, p := 289439, hp := Block25088.hp289439, r := 280106, t := 103103, hrt := by decide, hc1 := Block25088.hc1289439, hpExp := Block25088.hpExp289439, ht := by decide },
  { original := ⟨25198, by norm_num⟩, p := 289453, hp := Block25088.hp289453, r := 64667, t := 204976, hrt := by decide, hc1 := Block25088.hc1289453, hpExp := Block25088.hpExp289453, ht := by decide },
  { original := ⟨25199, by norm_num⟩, p := 289463, hp := Block25088.hp289463, r := 232102, t := 37889, hrt := by decide, hc1 := Block25088.hc1289463, hpExp := Block25088.hpExp289463, ht := by decide },
  { original := ⟨25200, by norm_num⟩, p := 289469, hp := Block25088.hp289469, r := 179780, t := 6367, hrt := by decide, hc1 := Block25088.hc1289469, hpExp := Block25088.hpExp289469, ht := by decide },
  { original := ⟨25201, by norm_num⟩, p := 289477, hp := Block25088.hp289477, r := 24416, t := 236259, hrt := by decide, hc1 := Block25088.hc1289477, hpExp := Block25088.hpExp289477, ht := by decide },
  { original := ⟨25202, by norm_num⟩, p := 289477, hp := Block25088.hp289477, r := 175754, t := 108857, hrt := by decide, hc1 := Block25088.hc1289477, hpExp := Block25088.hpExp289477, ht := by decide },
  { original := ⟨25203, by norm_num⟩, p := 289477, hp := Block25088.hp289477, r := 252735, t := 233838, hrt := by decide, hc1 := Block25088.hc1289477, hpExp := Block25088.hpExp289477, ht := by decide },
  { original := ⟨25204, by norm_num⟩, p := 289511, hp := Block25088.hp289511, r := 226027, t := 13625, hrt := by decide, hc1 := Block25088.hc1289511, hpExp := Block25088.hpExp289511, ht := by decide },
  { original := ⟨25205, by norm_num⟩, p := 289559, hp := Block25088.hp289559, r := 39430, t := 153062, hrt := by decide, hc1 := Block25088.hc1289559, hpExp := Block25088.hpExp289559, ht := by decide },
  { original := ⟨25206, by norm_num⟩, p := 289573, hp := Block25088.hp289573, r := 25995, t := 156092, hrt := by decide, hc1 := Block25088.hc1289573, hpExp := Block25088.hpExp289573, ht := by decide },
  { original := ⟨25207, by norm_num⟩, p := 289577, hp := Block25088.hp289577, r := 220233, t := 185127, hrt := by decide, hc1 := Block25088.hc1289577, hpExp := Block25088.hpExp289577, ht := by decide },
  { original := ⟨25208, by norm_num⟩, p := 289603, hp := Block25088.hp289603, r := 11446, t := 279175, hrt := by decide, hc1 := Block25088.hc1289603, hpExp := Block25088.hpExp289603, ht := by decide },
  { original := ⟨25209, by norm_num⟩, p := 289603, hp := Block25088.hp289603, r := 120460, t := 279715, hrt := by decide, hc1 := Block25088.hc1289603, hpExp := Block25088.hpExp289603, ht := by decide },
  { original := ⟨25210, by norm_num⟩, p := 289603, hp := Block25088.hp289603, r := 194234, t := 20316, hrt := by decide, hc1 := Block25088.hc1289603, hpExp := Block25088.hpExp289603, ht := by decide },
  { original := ⟨25211, by norm_num⟩, p := 289607, hp := Block25088.hp289607, r := 102472, t := 245195, hrt := by decide, hc1 := Block25088.hc1289607, hpExp := Block25088.hpExp289607, ht := by decide },
  { original := ⟨25212, by norm_num⟩, p := 289637, hp := Block25088.hp289637, r := 167435, t := 247736, hrt := by decide, hc1 := Block25088.hc1289637, hpExp := Block25088.hpExp289637, ht := by decide },
  { original := ⟨25213, by norm_num⟩, p := 289643, hp := Block25088.hp289643, r := 53536, t := 139744, hrt := by decide, hc1 := Block25088.hc1289643, hpExp := Block25088.hpExp289643, ht := by decide },
  { original := ⟨25214, by norm_num⟩, p := 289643, hp := Block25088.hp289643, r := 185408, t := 213266, hrt := by decide, hc1 := Block25088.hc1289643, hpExp := Block25088.hpExp289643, ht := by decide },
  { original := ⟨25215, by norm_num⟩, p := 289643, hp := Block25088.hp289643, r := 218860, t := 226276, hrt := by decide, hc1 := Block25088.hc1289643, hpExp := Block25088.hpExp289643, ht := by decide },
  { original := ⟨25216, by norm_num⟩, p := 289657, hp := Block25088.hp289657, r := 152978, t := 104109, hrt := by decide, hc1 := Block25088.hc1289657, hpExp := Block25088.hpExp289657, ht := by decide },
  { original := ⟨25217, by norm_num⟩, p := 289669, hp := Block25088.hp289669, r := 67361, t := 221770, hrt := by decide, hc1 := Block25088.hc1289669, hpExp := Block25088.hpExp289669, ht := by decide },
  { original := ⟨25218, by norm_num⟩, p := 289717, hp := Block25088.hp289717, r := 116319, t := 95107, hrt := by decide, hc1 := Block25088.hc1289717, hpExp := Block25088.hpExp289717, ht := by decide },
  { original := ⟨25219, by norm_num⟩, p := 289717, hp := Block25088.hp289717, r := 174689, t := 48089, hrt := by decide, hc1 := Block25088.hc1289717, hpExp := Block25088.hpExp289717, ht := by decide },
  { original := ⟨25220, by norm_num⟩, p := 289717, hp := Block25088.hp289717, r := 232565, t := 146521, hrt := by decide, hc1 := Block25088.hc1289717, hpExp := Block25088.hpExp289717, ht := by decide },
  { original := ⟨25221, by norm_num⟩, p := 289721, hp := Block25088.hp289721, r := 28902, t := 122179, hrt := by decide, hc1 := Block25088.hc1289721, hpExp := Block25088.hpExp289721, ht := by decide },
  { original := ⟨25222, by norm_num⟩, p := 289727, hp := Block25088.hp289727, r := 48993, t := 18181, hrt := by decide, hc1 := Block25088.hc1289727, hpExp := Block25088.hpExp289727, ht := by decide },
  { original := ⟨25223, by norm_num⟩, p := 289741, hp := Block25088.hp289741, r := 162690, t := 273638, hrt := by decide, hc1 := Block25088.hc1289741, hpExp := Block25088.hpExp289741, ht := by decide },
  { original := ⟨25224, by norm_num⟩, p := 289763, hp := Block25088.hp289763, r := 157566, t := 108313, hrt := by decide, hc1 := Block25088.hc1289763, hpExp := Block25088.hpExp289763, ht := by decide },
  { original := ⟨25225, by norm_num⟩, p := 289771, hp := Block25088.hp289771, r := 32198, t := 39544, hrt := by decide, hc1 := Block25088.hc1289771, hpExp := Block25088.hpExp289771, ht := by decide },
  { original := ⟨25226, by norm_num⟩, p := 289789, hp := Block25088.hp289789, r := 99026, t := 35792, hrt := by decide, hc1 := Block25088.hc1289789, hpExp := Block25088.hpExp289789, ht := by decide },
  { original := ⟨25227, by norm_num⟩, p := 289789, hp := Block25088.hp289789, r := 146382, t := 116048, hrt := by decide, hc1 := Block25088.hc1289789, hpExp := Block25088.hpExp289789, ht := by decide },
  { original := ⟨25228, by norm_num⟩, p := 289789, hp := Block25088.hp289789, r := 284340, t := 137949, hrt := by decide, hc1 := Block25088.hc1289789, hpExp := Block25088.hpExp289789, ht := by decide },
  { original := ⟨25229, by norm_num⟩, p := 289843, hp := Block25088.hp289843, r := 176359, t := 159047, hrt := by decide, hc1 := Block25088.hc1289843, hpExp := Block25088.hpExp289843, ht := by decide },
  { original := ⟨25230, by norm_num⟩, p := 289847, hp := Block25088.hp289847, r := 11685, t := 212814, hrt := by decide, hc1 := Block25088.hc1289847, hpExp := Block25088.hpExp289847, ht := by decide },
  { original := ⟨25231, by norm_num⟩, p := 289853, hp := Block25088.hp289853, r := 115122, t := 81736, hrt := by decide, hc1 := Block25088.hc1289853, hpExp := Block25088.hpExp289853, ht := by decide },
  { original := ⟨25232, by norm_num⟩, p := 289889, hp := Block25088.hp289889, r := 20190, t := 106245, hrt := by decide, hc1 := Block25088.hc1289889, hpExp := Block25088.hpExp289889, ht := by decide },
  { original := ⟨25233, by norm_num⟩, p := 289889, hp := Block25088.hp289889, r := 118317, t := 240041, hrt := by decide, hc1 := Block25088.hc1289889, hpExp := Block25088.hpExp289889, ht := by decide },
  { original := ⟨25234, by norm_num⟩, p := 289889, hp := Block25088.hp289889, r := 164922, t := 233492, hrt := by decide, hc1 := Block25088.hc1289889, hpExp := Block25088.hpExp289889, ht := by decide },
  { original := ⟨25235, by norm_num⟩, p := 289897, hp := Block25088.hp289897, r := 108911, t := 18032, hrt := by decide, hc1 := Block25088.hc1289897, hpExp := Block25088.hpExp289897, ht := by decide },
  { original := ⟨25236, by norm_num⟩, p := 289937, hp := Block25088.hp289937, r := 101471, t := 109340, hrt := by decide, hc1 := Block25088.hc1289937, hpExp := Block25088.hpExp289937, ht := by decide },
  { original := ⟨25237, by norm_num⟩, p := 289937, hp := Block25088.hp289937, r := 152420, t := 85517, hrt := by decide, hc1 := Block25088.hc1289937, hpExp := Block25088.hpExp289937, ht := by decide },
  { original := ⟨25238, by norm_num⟩, p := 289937, hp := Block25088.hp289937, r := 245336, t := 95080, hrt := by decide, hc1 := Block25088.hc1289937, hpExp := Block25088.hpExp289937, ht := by decide },
  { original := ⟨25239, by norm_num⟩, p := 289951, hp := Block25088.hp289951, r := 228110, t := 81454, hrt := by decide, hc1 := Block25088.hc1289951, hpExp := Block25088.hpExp289951, ht := by decide },
  { original := ⟨25240, by norm_num⟩, p := 289951, hp := Block25088.hp289951, r := 229343, t := 283323, hrt := by decide, hc1 := Block25088.hc1289951, hpExp := Block25088.hpExp289951, ht := by decide },
  { original := ⟨25241, by norm_num⟩, p := 289951, hp := Block25088.hp289951, r := 247244, t := 215125, hrt := by decide, hc1 := Block25088.hc1289951, hpExp := Block25088.hpExp289951, ht := by decide },
  { original := ⟨25242, by norm_num⟩, p := 289957, hp := Block25088.hp289957, r := 94508, t := 200047, hrt := by decide, hc1 := Block25088.hc1289957, hpExp := Block25088.hpExp289957, ht := by decide },
  { original := ⟨25243, by norm_num⟩, p := 289973, hp := Block25088.hp289973, r := 183283, t := 10157, hrt := by decide, hc1 := Block25088.hc1289973, hpExp := Block25088.hpExp289973, ht := by decide },
  { original := ⟨25244, by norm_num⟩, p := 290021, hp := Block25088.hp290021, r := 69660, t := 20005, hrt := by decide, hc1 := Block25088.hc1290021, hpExp := Block25088.hpExp290021, ht := by decide },
  { original := ⟨25245, by norm_num⟩, p := 290021, hp := Block25088.hp290021, r := 203769, t := 169514, hrt := by decide, hc1 := Block25088.hc1290021, hpExp := Block25088.hpExp290021, ht := by decide },
  { original := ⟨25246, by norm_num⟩, p := 290021, hp := Block25088.hp290021, r := 206320, t := 100502, hrt := by decide, hc1 := Block25088.hc1290021, hpExp := Block25088.hpExp290021, ht := by decide },
  { original := ⟨25247, by norm_num⟩, p := 290023, hp := Block25088.hp290023, r := 77149, t := 85534, hrt := by decide, hc1 := Block25088.hc1290023, hpExp := Block25088.hpExp290023, ht := by decide },
  { original := ⟨25248, by norm_num⟩, p := 290027, hp := Block25088.hp290027, r := 277030, t := 91730, hrt := by decide, hc1 := Block25088.hc1290027, hpExp := Block25088.hpExp290027, ht := by decide },
  { original := ⟨25249, by norm_num⟩, p := 290033, hp := Block25088.hp290033, r := 51305, t := 86238, hrt := by decide, hc1 := Block25088.hc1290033, hpExp := Block25088.hpExp290033, ht := by decide },
  { original := ⟨25250, by norm_num⟩, p := 290039, hp := Block25088.hp290039, r := 275729, t := 226640, hrt := by decide, hc1 := Block25088.hc1290039, hpExp := Block25088.hpExp290039, ht := by decide },
  { original := ⟨25251, by norm_num⟩, p := 290041, hp := Block25088.hp290041, r := 51695, t := 40270, hrt := by decide, hc1 := Block25088.hc1290041, hpExp := Block25088.hpExp290041, ht := by decide },
  { original := ⟨25252, by norm_num⟩, p := 290057, hp := Block25088.hp290057, r := 43201, t := 109883, hrt := by decide, hc1 := Block25088.hc1290057, hpExp := Block25088.hpExp290057, ht := by decide },
  { original := ⟨25253, by norm_num⟩, p := 290083, hp := Block25088.hp290083, r := 157735, t := 32327, hrt := by decide, hc1 := Block25088.hc1290083, hpExp := Block25088.hpExp290083, ht := by decide },
  { original := ⟨25254, by norm_num⟩, p := 290083, hp := Block25088.hp290083, r := 159154, t := 2519, hrt := by decide, hc1 := Block25088.hc1290083, hpExp := Block25088.hpExp290083, ht := by decide },
  { original := ⟨25255, by norm_num⟩, p := 290083, hp := Block25088.hp290083, r := 195529, t := 255237, hrt := by decide, hc1 := Block25088.hc1290083, hpExp := Block25088.hpExp290083, ht := by decide },
  { original := ⟨25256, by norm_num⟩, p := 290113, hp := Block25088.hp290113, r := 153772, t := 221733, hrt := by decide, hc1 := Block25088.hc1290113, hpExp := Block25088.hpExp290113, ht := by decide },
  { original := ⟨25257, by norm_num⟩, p := 290119, hp := Block25088.hp290119, r := 7892, t := 77051, hrt := by decide, hc1 := Block25088.hc1290119, hpExp := Block25088.hpExp290119, ht := by decide },
  { original := ⟨25258, by norm_num⟩, p := 290161, hp := Block25088.hp290161, r := 102484, t := 166330, hrt := by decide, hc1 := Block25088.hc1290161, hpExp := Block25088.hpExp290161, ht := by decide },
  { original := ⟨25259, by norm_num⟩, p := 290183, hp := Block25088.hp290183, r := 198836, t := 57956, hrt := by decide, hc1 := Block25088.hc1290183, hpExp := Block25088.hpExp290183, ht := by decide },
  { original := ⟨25260, by norm_num⟩, p := 290189, hp := Block25088.hp290189, r := 44749, t := 112248, hrt := by decide, hc1 := Block25088.hc1290189, hpExp := Block25088.hpExp290189, ht := by decide },
  { original := ⟨25261, by norm_num⟩, p := 290189, hp := Block25088.hp290189, r := 68902, t := 30148, hrt := by decide, hc1 := Block25088.hc1290189, hpExp := Block25088.hpExp290189, ht := by decide },
  { original := ⟨25262, by norm_num⟩, p := 290189, hp := Block25088.hp290189, r := 255433, t := 147793, hrt := by decide, hc1 := Block25088.hc1290189, hpExp := Block25088.hpExp290189, ht := by decide },
  { original := ⟨25263, by norm_num⟩, p := 290201, hp := Block25088.hp290201, r := 1088, t := 122640, hrt := by decide, hc1 := Block25088.hc1290201, hpExp := Block25088.hpExp290201, ht := by decide },
  { original := ⟨25264, by norm_num⟩, p := 290209, hp := Block25088.hp290209, r := 25840, t := 91182, hrt := by decide, hc1 := Block25088.hc1290209, hpExp := Block25088.hpExp290209, ht := by decide },
  { original := ⟨25265, by norm_num⟩, p := 290219, hp := Block25088.hp290219, r := 142031, t := 67518, hrt := by decide, hc1 := Block25088.hc1290219, hpExp := Block25088.hpExp290219, ht := by decide },
  { original := ⟨25266, by norm_num⟩, p := 290233, hp := Block25088.hp290233, r := 70172, t := 5324, hrt := by decide, hc1 := Block25088.hc1290233, hpExp := Block25088.hpExp290233, ht := by decide },
  { original := ⟨25267, by norm_num⟩, p := 290233, hp := Block25088.hp290233, r := 100928, t := 131585, hrt := by decide, hc1 := Block25088.hc1290233, hpExp := Block25088.hpExp290233, ht := by decide },
  { original := ⟨25268, by norm_num⟩, p := 290233, hp := Block25088.hp290233, r := 132449, t := 153324, hrt := by decide, hc1 := Block25088.hc1290233, hpExp := Block25088.hpExp290233, ht := by decide },
  { original := ⟨25269, by norm_num⟩, p := 290243, hp := Block25088.hp290243, r := 202513, t := 95634, hrt := by decide, hc1 := Block25088.hc1290243, hpExp := Block25088.hpExp290243, ht := by decide },
  { original := ⟨25270, by norm_num⟩, p := 290249, hp := Block25088.hp290249, r := 42563, t := 41129, hrt := by decide, hc1 := Block25088.hc1290249, hpExp := Block25088.hpExp290249, ht := by decide },
  { original := ⟨25271, by norm_num⟩, p := 290317, hp := Block25088.hp290317, r := 39347, t := 146627, hrt := by decide, hc1 := Block25088.hc1290317, hpExp := Block25088.hpExp290317, ht := by decide },
  { original := ⟨25272, by norm_num⟩, p := 290347, hp := Block25088.hp290347, r := 53633, t := 236439, hrt := by decide, hc1 := Block25088.hc1290347, hpExp := Block25088.hpExp290347, ht := by decide },
  { original := ⟨25273, by norm_num⟩, p := 290351, hp := Block25088.hp290351, r := 78115, t := 93799, hrt := by decide, hc1 := Block25088.hc1290351, hpExp := Block25088.hpExp290351, ht := by decide },
  { original := ⟨25274, by norm_num⟩, p := 290359, hp := Block25088.hp290359, r := 284815, t := 2681, hrt := by decide, hc1 := Block25088.hc1290359, hpExp := Block25088.hpExp290359, ht := by decide },
  { original := ⟨25275, by norm_num⟩, p := 290369, hp := Block25088.hp290369, r := 49154, t := 23388, hrt := by decide, hc1 := Block25088.hc1290369, hpExp := Block25088.hpExp290369, ht := by decide },
  { original := ⟨25276, by norm_num⟩, p := 290383, hp := Block25088.hp290383, r := 248032, t := 218658, hrt := by decide, hc1 := Block25088.hc1290383, hpExp := Block25088.hpExp290383, ht := by decide },
  { original := ⟨25277, by norm_num⟩, p := 290399, hp := Block25088.hp290399, r := 193992, t := 193211, hrt := by decide, hc1 := Block25088.hc1290399, hpExp := Block25088.hpExp290399, ht := by decide },
  { original := ⟨25278, by norm_num⟩, p := 290419, hp := Block25088.hp290419, r := 216657, t := 237622, hrt := by decide, hc1 := Block25088.hc1290419, hpExp := Block25088.hpExp290419, ht := by decide },
  { original := ⟨25279, by norm_num⟩, p := 290429, hp := Block25088.hp290429, r := 159970, t := 63115, hrt := by decide, hc1 := Block25088.hc1290429, hpExp := Block25088.hpExp290429, ht := by decide },
  { original := ⟨25280, by norm_num⟩, p := 290447, hp := Block25088.hp290447, r := 64452, t := 150129, hrt := by decide, hc1 := Block25088.hc1290447, hpExp := Block25088.hpExp290447, ht := by decide },
  { original := ⟨25281, by norm_num⟩, p := 290471, hp := Block25088.hp290471, r := 25978, t := 290029, hrt := by decide, hc1 := Block25088.hc1290471, hpExp := Block25088.hpExp290471, ht := by decide },
  { original := ⟨25282, by norm_num⟩, p := 290473, hp := Block25088.hp290473, r := 79501, t := 165623, hrt := by decide, hc1 := Block25088.hc1290473, hpExp := Block25088.hpExp290473, ht := by decide },
  { original := ⟨25283, by norm_num⟩, p := 290489, hp := Block25088.hp290489, r := 37466, t := 52266, hrt := by decide, hc1 := Block25088.hc1290489, hpExp := Block25088.hpExp290489, ht := by decide },
  { original := ⟨25284, by norm_num⟩, p := 290489, hp := Block25088.hp290489, r := 220673, t := 118109, hrt := by decide, hc1 := Block25088.hc1290489, hpExp := Block25088.hpExp290489, ht := by decide },
  { original := ⟨25285, by norm_num⟩, p := 290489, hp := Block25088.hp290489, r := 226521, t := 120114, hrt := by decide, hc1 := Block25088.hc1290489, hpExp := Block25088.hpExp290489, ht := by decide },
  { original := ⟨25286, by norm_num⟩, p := 290497, hp := Block25088.hp290497, r := 30450, t := 155878, hrt := by decide, hc1 := Block25088.hc1290497, hpExp := Block25088.hpExp290497, ht := by decide },
  { original := ⟨25287, by norm_num⟩, p := 290497, hp := Block25088.hp290497, r := 170976, t := 15908, hrt := by decide, hc1 := Block25088.hc1290497, hpExp := Block25088.hpExp290497, ht := by decide },
  { original := ⟨25288, by norm_num⟩, p := 290497, hp := Block25088.hp290497, r := 269089, t := 118711, hrt := by decide, hc1 := Block25088.hc1290497, hpExp := Block25088.hpExp290497, ht := by decide },
  { original := ⟨25289, by norm_num⟩, p := 290531, hp := Block25088.hp290531, r := 8877, t := 190794, hrt := by decide, hc1 := Block25088.hc1290531, hpExp := Block25088.hpExp290531, ht := by decide },
  { original := ⟨25290, by norm_num⟩, p := 290531, hp := Block25088.hp290531, r := 56472, t := 118874, hrt := by decide, hc1 := Block25088.hc1290531, hpExp := Block25088.hpExp290531, ht := by decide },
  { original := ⟨25291, by norm_num⟩, p := 290531, hp := Block25088.hp290531, r := 221023, t := 271394, hrt := by decide, hc1 := Block25088.hc1290531, hpExp := Block25088.hpExp290531, ht := by decide },
  { original := ⟨25292, by norm_num⟩, p := 290533, hp := Block25088.hp290533, r := 74180, t := 179856, hrt := by decide, hc1 := Block25088.hc1290533, hpExp := Block25088.hpExp290533, ht := by decide },
  { original := ⟨25293, by norm_num⟩, p := 290539, hp := Block25088.hp290539, r := 181924, t := 238197, hrt := by decide, hc1 := Block25088.hc1290539, hpExp := Block25088.hpExp290539, ht := by decide },
  { original := ⟨25294, by norm_num⟩, p := 290539, hp := Block25088.hp290539, r := 194364, t := 259934, hrt := by decide, hc1 := Block25088.hc1290539, hpExp := Block25088.hpExp290539, ht := by decide },
  { original := ⟨25295, by norm_num⟩, p := 290539, hp := Block25088.hp290539, r := 245061, t := 82947, hrt := by decide, hc1 := Block25088.hc1290539, hpExp := Block25088.hpExp290539, ht := by decide },
  { original := ⟨25296, by norm_num⟩, p := 290557, hp := Block25088.hp290557, r := 69431, t := 113119, hrt := by decide, hc1 := Block25088.hc1290557, hpExp := Block25088.hpExp290557, ht := by decide },
  { original := ⟨25297, by norm_num⟩, p := 290557, hp := Block25088.hp290557, r := 82889, t := 42201, hrt := by decide, hc1 := Block25088.hc1290557, hpExp := Block25088.hpExp290557, ht := by decide },
  { original := ⟨25298, by norm_num⟩, p := 290557, hp := Block25088.hp290557, r := 90947, t := 135237, hrt := by decide, hc1 := Block25088.hc1290557, hpExp := Block25088.hpExp290557, ht := by decide },
  { original := ⟨25299, by norm_num⟩, p := 290593, hp := Block25088.hp290593, r := 255236, t := 193920, hrt := by decide, hc1 := Block25088.hc1290593, hpExp := Block25088.hpExp290593, ht := by decide },
  { original := ⟨25300, by norm_num⟩, p := 290597, hp := Block25088.hp290597, r := 23751, t := 67296, hrt := by decide, hc1 := Block25088.hc1290597, hpExp := Block25088.hpExp290597, ht := by decide },
  { original := ⟨25301, by norm_num⟩, p := 290597, hp := Block25088.hp290597, r := 233629, t := 268117, hrt := by decide, hc1 := Block25088.hc1290597, hpExp := Block25088.hpExp290597, ht := by decide },
  { original := ⟨25302, by norm_num⟩, p := 290597, hp := Block25088.hp290597, r := 238613, t := 245781, hrt := by decide, hc1 := Block25088.hc1290597, hpExp := Block25088.hpExp290597, ht := by decide },
  { original := ⟨25303, by norm_num⟩, p := 290611, hp := Block25088.hp290611, r := 166909, t := 192067, hrt := by decide, hc1 := Block25088.hc1290611, hpExp := Block25088.hpExp290611, ht := by decide },
  { original := ⟨25304, by norm_num⟩, p := 290617, hp := Block25088.hp290617, r := 1486, t := 185168, hrt := by decide, hc1 := Block25088.hc1290617, hpExp := Block25088.hpExp290617, ht := by decide },
  { original := ⟨25305, by norm_num⟩, p := 290617, hp := Block25088.hp290617, r := 87373, t := 145342, hrt := by decide, hc1 := Block25088.hc1290617, hpExp := Block25088.hpExp290617, ht := by decide },
  { original := ⟨25306, by norm_num⟩, p := 290617, hp := Block25088.hp290617, r := 287827, t := 250724, hrt := by decide, hc1 := Block25088.hc1290617, hpExp := Block25088.hpExp290617, ht := by decide },
  { original := ⟨25307, by norm_num⟩, p := 290621, hp := Block25088.hp290621, r := 49959, t := 163054, hrt := by decide, hc1 := Block25088.hc1290621, hpExp := Block25088.hpExp290621, ht := by decide },
  { original := ⟨25308, by norm_num⟩, p := 290623, hp := Block25088.hp290623, r := 179362, t := 110666, hrt := by decide, hc1 := Block25088.hc1290623, hpExp := Block25088.hpExp290623, ht := by decide },
  { original := ⟨25309, by norm_num⟩, p := 290627, hp := Block25088.hp290627, r := 253230, t := 96151, hrt := by decide, hc1 := Block25088.hc1290627, hpExp := Block25088.hpExp290627, ht := by decide },
  { original := ⟨25310, by norm_num⟩, p := 290657, hp := Block25088.hp290657, r := 210572, t := 43648, hrt := by decide, hc1 := Block25088.hc1290657, hpExp := Block25088.hpExp290657, ht := by decide },
  { original := ⟨25311, by norm_num⟩, p := 290669, hp := Block25088.hp290669, r := 12556, t := 202932, hrt := by decide, hc1 := Block25088.hc1290669, hpExp := Block25088.hpExp290669, ht := by decide },
  { original := ⟨25312, by norm_num⟩, p := 290669, hp := Block25088.hp290669, r := 126992, t := 242793, hrt := by decide, hc1 := Block25088.hc1290669, hpExp := Block25088.hpExp290669, ht := by decide },
  { original := ⟨25313, by norm_num⟩, p := 290669, hp := Block25088.hp290669, r := 210292, t := 135613, hrt := by decide, hc1 := Block25088.hc1290669, hpExp := Block25088.hpExp290669, ht := by decide },
  { original := ⟨25314, by norm_num⟩, p := 290671, hp := Block25088.hp290671, r := 136672, t := 43996, hrt := by decide, hc1 := Block25088.hc1290671, hpExp := Block25088.hpExp290671, ht := by decide },
  { original := ⟨25315, by norm_num⟩, p := 290701, hp := Block25088.hp290701, r := 5417, t := 84519, hrt := by decide, hc1 := Block25088.hc1290701, hpExp := Block25088.hpExp290701, ht := by decide },
  { original := ⟨25316, by norm_num⟩, p := 290711, hp := Block25088.hp290711, r := 24143, t := 90958, hrt := by decide, hc1 := Block25088.hc1290711, hpExp := Block25088.hpExp290711, ht := by decide },
  { original := ⟨25317, by norm_num⟩, p := 290791, hp := Block25088.hp290791, r := 20307, t := 2357, hrt := by decide, hc1 := Block25088.hc1290791, hpExp := Block25088.hpExp290791, ht := by decide },
  { original := ⟨25318, by norm_num⟩, p := 290791, hp := Block25088.hp290791, r := 50641, t := 44715, hrt := by decide, hc1 := Block25088.hc1290791, hpExp := Block25088.hpExp290791, ht := by decide },
  { original := ⟨25319, by norm_num⟩, p := 290791, hp := Block25088.hp290791, r := 83835, t := 243719, hrt := by decide, hc1 := Block25088.hc1290791, hpExp := Block25088.hpExp290791, ht := by decide },
  { original := ⟨25320, by norm_num⟩, p := 290821, hp := Block25088.hp290821, r := 24108, t := 86360, hrt := by decide, hc1 := Block25088.hc1290821, hpExp := Block25088.hpExp290821, ht := by decide },
  { original := ⟨25321, by norm_num⟩, p := 290821, hp := Block25088.hp290821, r := 179134, t := 116520, hrt := by decide, hc1 := Block25088.hc1290821, hpExp := Block25088.hpExp290821, ht := by decide },
  { original := ⟨25322, by norm_num⟩, p := 290821, hp := Block25088.hp290821, r := 239107, t := 87941, hrt := by decide, hc1 := Block25088.hc1290821, hpExp := Block25088.hpExp290821, ht := by decide },
  { original := ⟨25323, by norm_num⟩, p := 290837, hp := Block25088.hp290837, r := 28473, t := 281815, hrt := by decide, hc1 := Block25088.hc1290837, hpExp := Block25088.hpExp290837, ht := by decide },
  { original := ⟨25324, by norm_num⟩, p := 290839, hp := Block25088.hp290839, r := 270349, t := 127769, hrt := by decide, hc1 := Block25088.hc1290839, hpExp := Block25088.hpExp290839, ht := by decide },
  { original := ⟨25325, by norm_num⟩, p := 290861, hp := Block25088.hp290861, r := 23565, t := 64883, hrt := by decide, hc1 := Block25088.hc1290861, hpExp := Block25088.hpExp290861, ht := by decide },
  { original := ⟨25326, by norm_num⟩, p := 290869, hp := Block25088.hp290869, r := 196820, t := 170279, hrt := by decide, hc1 := Block25088.hc1290869, hpExp := Block25088.hpExp290869, ht := by decide },
  { original := ⟨25327, by norm_num⟩, p := 290879, hp := Block25088.hp290879, r := 74915, t := 28195, hrt := by decide, hc1 := Block25088.hc1290879, hpExp := Block25088.hpExp290879, ht := by decide },
  { original := ⟨25328, by norm_num⟩, p := 290879, hp := Block25088.hp290879, r := 141695, t := 149929, hrt := by decide, hc1 := Block25088.hc1290879, hpExp := Block25088.hpExp290879, ht := by decide },
  { original := ⟨25329, by norm_num⟩, p := 290879, hp := Block25088.hp290879, r := 215452, t := 112755, hrt := by decide, hc1 := Block25088.hc1290879, hpExp := Block25088.hpExp290879, ht := by decide },
  { original := ⟨25330, by norm_num⟩, p := 290923, hp := Block25088.hp290923, r := 205115, t := 74409, hrt := by decide, hc1 := Block25088.hc1290923, hpExp := Block25088.hpExp290923, ht := by decide },
  { original := ⟨25331, by norm_num⟩, p := 290959, hp := Block25088.hp290959, r := 38891, t := 231988, hrt := by decide, hc1 := Block25088.hc1290959, hpExp := Block25088.hpExp290959, ht := by decide },
  { original := ⟨25332, by norm_num⟩, p := 290971, hp := Block25088.hp290971, r := 284508, t := 266397, hrt := by decide, hc1 := Block25088.hc1290971, hpExp := Block25088.hpExp290971, ht := by decide },
  { original := ⟨25333, by norm_num⟩, p := 290999, hp := Block25088.hp290999, r := 16555, t := 245945, hrt := by decide, hc1 := Block25088.hc1290999, hpExp := Block25088.hpExp290999, ht := by decide },
  { original := ⟨25334, by norm_num⟩, p := 291007, hp := Block25088.hp291007, r := 258109, t := 121952, hrt := by decide, hc1 := Block25088.hc1291007, hpExp := Block25088.hpExp291007, ht := by decide },
  { original := ⟨25335, by norm_num⟩, p := 291013, hp := Block25088.hp291013, r := 213931, t := 114532, hrt := by decide, hc1 := Block25088.hc1291013, hpExp := Block25088.hpExp291013, ht := by decide },
  { original := ⟨25336, by norm_num⟩, p := 291037, hp := Block25088.hp291037, r := 260479, t := 74039, hrt := by decide, hc1 := Block25088.hc1291037, hpExp := Block25088.hpExp291037, ht := by decide },
  { original := ⟨25337, by norm_num⟩, p := 291043, hp := Block25088.hp291043, r := 1002, t := 140428, hrt := by decide, hc1 := Block25088.hc1291043, hpExp := Block25088.hpExp291043, ht := by decide },
  { original := ⟨25338, by norm_num⟩, p := 291043, hp := Block25088.hp291043, r := 222330, t := 24705, hrt := by decide, hc1 := Block25088.hc1291043, hpExp := Block25088.hpExp291043, ht := by decide },
  { original := ⟨25339, by norm_num⟩, p := 291043, hp := Block25088.hp291043, r := 268219, t := 125910, hrt := by decide, hc1 := Block25088.hc1291043, hpExp := Block25088.hpExp291043, ht := by decide },
  { original := ⟨25340, by norm_num⟩, p := 291101, hp := Block25088.hp291101, r := 125636, t := 121586, hrt := by decide, hc1 := Block25088.hc1291101, hpExp := Block25088.hpExp291101, ht := by decide },
  { original := ⟨25341, by norm_num⟩, p := 291107, hp := Block25088.hp291107, r := 79981, t := 264995, hrt := by decide, hc1 := Block25088.hc1291107, hpExp := Block25088.hpExp291107, ht := by decide },
  { original := ⟨25342, by norm_num⟩, p := 291113, hp := Block25088.hp291113, r := 102187, t := 35956, hrt := by decide, hc1 := Block25088.hc1291113, hpExp := Block25088.hpExp291113, ht := by decide },
  { original := ⟨25343, by norm_num⟩, p := 291143, hp := Block25088.hp291143, r := 26021, t := 196187, hrt := by decide, hc1 := Block25088.hc1291143, hpExp := Block25088.hpExp291143, ht := by decide },
  { original := ⟨25344, by norm_num⟩, p := 291143, hp := Block25088.hp291143, r := 97559, t := 264168, hrt := by decide, hc1 := Block25088.hc1291143, hpExp := Block25088.hpExp291143, ht := by decide },
  { original := ⟨25345, by norm_num⟩, p := 291143, hp := Block25088.hp291143, r := 277263, t := 121931, hrt := by decide, hc1 := Block25088.hc1291143, hpExp := Block25088.hpExp291143, ht := by decide },
  { original := ⟨25346, by norm_num⟩, p := 291167, hp := Block25088.hp291167, r := 8868, t := 145066, hrt := by decide, hc1 := Block25088.hc1291167, hpExp := Block25088.hpExp291167, ht := by decide },
  { original := ⟨25347, by norm_num⟩, p := 291169, hp := Block25088.hp291169, r := 175577, t := 126230, hrt := by decide, hc1 := Block25088.hc1291169, hpExp := Block25088.hpExp291169, ht := by decide },
  { original := ⟨25348, by norm_num⟩, p := 291199, hp := Block25088.hp291199, r := 178597, t := 223512, hrt := by decide, hc1 := Block25088.hc1291199, hpExp := Block25088.hpExp291199, ht := by decide },
  { original := ⟨25349, by norm_num⟩, p := 291217, hp := Block25088.hp291217, r := 196834, t := 232416, hrt := by decide, hc1 := Block25088.hc1291217, hpExp := Block25088.hpExp291217, ht := by decide },
  { original := ⟨25350, by norm_num⟩, p := 291253, hp := Block25088.hp291253, r := 256662, t := 107666, hrt := by decide, hc1 := Block25088.hc1291253, hpExp := Block25088.hpExp291253, ht := by decide },
  { original := ⟨25351, by norm_num⟩, p := 291271, hp := Block25088.hp291271, r := 122961, t := 94919, hrt := by decide, hc1 := Block25088.hc1291271, hpExp := Block25088.hpExp291271, ht := by decide },
  { original := ⟨25352, by norm_num⟩, p := 291287, hp := Block25088.hp291287, r := 216139, t := 26899, hrt := by decide, hc1 := Block25088.hc1291287, hpExp := Block25088.hpExp291287, ht := by decide },
  { original := ⟨25353, by norm_num⟩, p := 291293, hp := Block25088.hp291293, r := 97898, t := 133295, hrt := by decide, hc1 := Block25088.hc1291293, hpExp := Block25088.hpExp291293, ht := by decide },
  { original := ⟨25354, by norm_num⟩, p := 291299, hp := Block25088.hp291299, r := 55366, t := 251369, hrt := by decide, hc1 := Block25088.hc1291299, hpExp := Block25088.hpExp291299, ht := by decide },
  { original := ⟨25355, by norm_num⟩, p := 291299, hp := Block25088.hp291299, r := 103727, t := 180805, hrt := by decide, hc1 := Block25088.hc1291299, hpExp := Block25088.hpExp291299, ht := by decide },
  { original := ⟨25356, by norm_num⟩, p := 291299, hp := Block25088.hp291299, r := 198876, t := 150424, hrt := by decide, hc1 := Block25088.hc1291299, hpExp := Block25088.hpExp291299, ht := by decide },
  { original := ⟨25357, by norm_num⟩, p := 291331, hp := Block25088.hp291331, r := 6901, t := 21431, hrt := by decide, hc1 := Block25088.hc1291331, hpExp := Block25088.hpExp291331, ht := by decide },
  { original := ⟨25358, by norm_num⟩, p := 291337, hp := Block25088.hp291337, r := 285703, t := 90061, hrt := by decide, hc1 := Block25088.hc1291337, hpExp := Block25088.hpExp291337, ht := by decide },
  { original := ⟨25359, by norm_num⟩, p := 291349, hp := Block25088.hp291349, r := 230071, t := 45768, hrt := by decide, hc1 := Block25088.hc1291349, hpExp := Block25088.hpExp291349, ht := by decide },
  { original := ⟨25360, by norm_num⟩, p := 291367, hp := Block25088.hp291367, r := 79560, t := 8093, hrt := by decide, hc1 := Block25088.hc1291367, hpExp := Block25088.hpExp291367, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime25088 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert25088 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert25088_original : CertSeq 25088 cert25088 := by intro i; fin_cases i <;> rfl

theorem cert25088_rawRoot (i : Fin 256) : rawEval (cert25088 i).p (cert25088 i).r = 0 := by
  exact cert_rawRoot (cert25088 i)

@[simp] theorem prime25088_absNorm (i : Fin 256) :
    (prime25088 i).asIdeal.absNorm = (cert25088 i).p := by
  simp [prime25088]

@[simp] theorem prime25088_inertiaDeg (i : Fin 256) :
    (prime25088 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime25088]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert25088_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert25088_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime25088_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime25088_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
