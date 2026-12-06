import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block18176
theorem hp202243 : Nat.Prime 202243 := by norm_num
theorem hc1202243 : (K28Cubic.c1 : ZMod 202243) ≠ 0 := by decide
theorem hpExp202243 : ¬ 202243 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 202243 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp202277 : Nat.Prime 202277 := by norm_num
theorem hc1202277 : (K28Cubic.c1 : ZMod 202277) ≠ 0 := by decide
theorem hpExp202277 : ¬ 202277 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 202277 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp202289 : Nat.Prime 202289 := by norm_num
theorem hc1202289 : (K28Cubic.c1 : ZMod 202289) ≠ 0 := by decide
theorem hpExp202289 : ¬ 202289 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 202289 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp202291 : Nat.Prime 202291 := by norm_num
theorem hc1202291 : (K28Cubic.c1 : ZMod 202291) ≠ 0 := by decide
theorem hpExp202291 : ¬ 202291 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 202291 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp202309 : Nat.Prime 202309 := by norm_num
theorem hc1202309 : (K28Cubic.c1 : ZMod 202309) ≠ 0 := by decide
theorem hpExp202309 : ¬ 202309 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 202309 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp202327 : Nat.Prime 202327 := by norm_num
theorem hc1202327 : (K28Cubic.c1 : ZMod 202327) ≠ 0 := by decide
theorem hpExp202327 : ¬ 202327 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 202327 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp202339 : Nat.Prime 202339 := by norm_num
theorem hc1202339 : (K28Cubic.c1 : ZMod 202339) ≠ 0 := by decide
theorem hpExp202339 : ¬ 202339 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 202339 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp202343 : Nat.Prime 202343 := by norm_num
theorem hc1202343 : (K28Cubic.c1 : ZMod 202343) ≠ 0 := by decide
theorem hpExp202343 : ¬ 202343 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 202343 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp202361 : Nat.Prime 202361 := by norm_num
theorem hc1202361 : (K28Cubic.c1 : ZMod 202361) ≠ 0 := by decide
theorem hpExp202361 : ¬ 202361 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 202361 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp202381 : Nat.Prime 202381 := by norm_num
theorem hc1202381 : (K28Cubic.c1 : ZMod 202381) ≠ 0 := by decide
theorem hpExp202381 : ¬ 202381 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 202381 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp202471 : Nat.Prime 202471 := by norm_num
theorem hc1202471 : (K28Cubic.c1 : ZMod 202471) ≠ 0 := by decide
theorem hpExp202471 : ¬ 202471 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 202471 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp202481 : Nat.Prime 202481 := by norm_num
theorem hc1202481 : (K28Cubic.c1 : ZMod 202481) ≠ 0 := by decide
theorem hpExp202481 : ¬ 202481 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 202481 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp202493 : Nat.Prime 202493 := by norm_num
theorem hc1202493 : (K28Cubic.c1 : ZMod 202493) ≠ 0 := by decide
theorem hpExp202493 : ¬ 202493 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 202493 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp202529 : Nat.Prime 202529 := by norm_num
theorem hc1202529 : (K28Cubic.c1 : ZMod 202529) ≠ 0 := by decide
theorem hpExp202529 : ¬ 202529 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 202529 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp202549 : Nat.Prime 202549 := by norm_num
theorem hc1202549 : (K28Cubic.c1 : ZMod 202549) ≠ 0 := by decide
theorem hpExp202549 : ¬ 202549 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 202549 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp202577 : Nat.Prime 202577 := by norm_num
theorem hc1202577 : (K28Cubic.c1 : ZMod 202577) ≠ 0 := by decide
theorem hpExp202577 : ¬ 202577 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 202577 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp202591 : Nat.Prime 202591 := by norm_num
theorem hc1202591 : (K28Cubic.c1 : ZMod 202591) ≠ 0 := by decide
theorem hpExp202591 : ¬ 202591 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 202591 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp202613 : Nat.Prime 202613 := by norm_num
theorem hc1202613 : (K28Cubic.c1 : ZMod 202613) ≠ 0 := by decide
theorem hpExp202613 : ¬ 202613 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 202613 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp202621 : Nat.Prime 202621 := by norm_num
theorem hc1202621 : (K28Cubic.c1 : ZMod 202621) ≠ 0 := by decide
theorem hpExp202621 : ¬ 202621 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 202621 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp202627 : Nat.Prime 202627 := by norm_num
theorem hc1202627 : (K28Cubic.c1 : ZMod 202627) ≠ 0 := by decide
theorem hpExp202627 : ¬ 202627 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 202627 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp202637 : Nat.Prime 202637 := by norm_num
theorem hc1202637 : (K28Cubic.c1 : ZMod 202637) ≠ 0 := by decide
theorem hpExp202637 : ¬ 202637 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 202637 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp202639 : Nat.Prime 202639 := by norm_num
theorem hc1202639 : (K28Cubic.c1 : ZMod 202639) ≠ 0 := by decide
theorem hpExp202639 : ¬ 202639 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 202639 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp202667 : Nat.Prime 202667 := by norm_num
theorem hc1202667 : (K28Cubic.c1 : ZMod 202667) ≠ 0 := by decide
theorem hpExp202667 : ¬ 202667 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 202667 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp202679 : Nat.Prime 202679 := by norm_num
theorem hc1202679 : (K28Cubic.c1 : ZMod 202679) ≠ 0 := by decide
theorem hpExp202679 : ¬ 202679 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 202679 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp202693 : Nat.Prime 202693 := by norm_num
theorem hc1202693 : (K28Cubic.c1 : ZMod 202693) ≠ 0 := by decide
theorem hpExp202693 : ¬ 202693 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 202693 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp202717 : Nat.Prime 202717 := by norm_num
theorem hc1202717 : (K28Cubic.c1 : ZMod 202717) ≠ 0 := by decide
theorem hpExp202717 : ¬ 202717 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 202717 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp202733 : Nat.Prime 202733 := by norm_num
theorem hc1202733 : (K28Cubic.c1 : ZMod 202733) ≠ 0 := by decide
theorem hpExp202733 : ¬ 202733 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 202733 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp202753 : Nat.Prime 202753 := by norm_num
theorem hc1202753 : (K28Cubic.c1 : ZMod 202753) ≠ 0 := by decide
theorem hpExp202753 : ¬ 202753 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 202753 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp202757 : Nat.Prime 202757 := by norm_num
theorem hc1202757 : (K28Cubic.c1 : ZMod 202757) ≠ 0 := by decide
theorem hpExp202757 : ¬ 202757 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 202757 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp202777 : Nat.Prime 202777 := by norm_num
theorem hc1202777 : (K28Cubic.c1 : ZMod 202777) ≠ 0 := by decide
theorem hpExp202777 : ¬ 202777 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 202777 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp202817 : Nat.Prime 202817 := by norm_num
theorem hc1202817 : (K28Cubic.c1 : ZMod 202817) ≠ 0 := by decide
theorem hpExp202817 : ¬ 202817 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 202817 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp202841 : Nat.Prime 202841 := by norm_num
theorem hc1202841 : (K28Cubic.c1 : ZMod 202841) ≠ 0 := by decide
theorem hpExp202841 : ¬ 202841 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 202841 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp202859 : Nat.Prime 202859 := by norm_num
theorem hc1202859 : (K28Cubic.c1 : ZMod 202859) ≠ 0 := by decide
theorem hpExp202859 : ¬ 202859 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 202859 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp202877 : Nat.Prime 202877 := by norm_num
theorem hc1202877 : (K28Cubic.c1 : ZMod 202877) ≠ 0 := by decide
theorem hpExp202877 : ¬ 202877 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 202877 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp202879 : Nat.Prime 202879 := by norm_num
theorem hc1202879 : (K28Cubic.c1 : ZMod 202879) ≠ 0 := by decide
theorem hpExp202879 : ¬ 202879 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 202879 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp202907 : Nat.Prime 202907 := by norm_num
theorem hc1202907 : (K28Cubic.c1 : ZMod 202907) ≠ 0 := by decide
theorem hpExp202907 : ¬ 202907 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 202907 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp202921 : Nat.Prime 202921 := by norm_num
theorem hc1202921 : (K28Cubic.c1 : ZMod 202921) ≠ 0 := by decide
theorem hpExp202921 : ¬ 202921 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 202921 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp202931 : Nat.Prime 202931 := by norm_num
theorem hc1202931 : (K28Cubic.c1 : ZMod 202931) ≠ 0 := by decide
theorem hpExp202931 : ¬ 202931 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 202931 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp202967 : Nat.Prime 202967 := by norm_num
theorem hc1202967 : (K28Cubic.c1 : ZMod 202967) ≠ 0 := by decide
theorem hpExp202967 : ¬ 202967 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 202967 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp202973 : Nat.Prime 202973 := by norm_num
theorem hc1202973 : (K28Cubic.c1 : ZMod 202973) ≠ 0 := by decide
theorem hpExp202973 : ¬ 202973 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 202973 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp202981 : Nat.Prime 202981 := by norm_num
theorem hc1202981 : (K28Cubic.c1 : ZMod 202981) ≠ 0 := by decide
theorem hpExp202981 : ¬ 202981 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 202981 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp202987 : Nat.Prime 202987 := by norm_num
theorem hc1202987 : (K28Cubic.c1 : ZMod 202987) ≠ 0 := by decide
theorem hpExp202987 : ¬ 202987 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 202987 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp202999 : Nat.Prime 202999 := by norm_num
theorem hc1202999 : (K28Cubic.c1 : ZMod 202999) ≠ 0 := by decide
theorem hpExp202999 : ¬ 202999 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 202999 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp203011 : Nat.Prime 203011 := by norm_num
theorem hc1203011 : (K28Cubic.c1 : ZMod 203011) ≠ 0 := by decide
theorem hpExp203011 : ¬ 203011 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 203011 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp203017 : Nat.Prime 203017 := by norm_num
theorem hc1203017 : (K28Cubic.c1 : ZMod 203017) ≠ 0 := by decide
theorem hpExp203017 : ¬ 203017 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 203017 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp203039 : Nat.Prime 203039 := by norm_num
theorem hc1203039 : (K28Cubic.c1 : ZMod 203039) ≠ 0 := by decide
theorem hpExp203039 : ¬ 203039 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 203039 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp203051 : Nat.Prime 203051 := by norm_num
theorem hc1203051 : (K28Cubic.c1 : ZMod 203051) ≠ 0 := by decide
theorem hpExp203051 : ¬ 203051 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 203051 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp203141 : Nat.Prime 203141 := by norm_num
theorem hc1203141 : (K28Cubic.c1 : ZMod 203141) ≠ 0 := by decide
theorem hpExp203141 : ¬ 203141 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 203141 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp203207 : Nat.Prime 203207 := by norm_num
theorem hc1203207 : (K28Cubic.c1 : ZMod 203207) ≠ 0 := by decide
theorem hpExp203207 : ¬ 203207 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 203207 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp203209 : Nat.Prime 203209 := by norm_num
theorem hc1203209 : (K28Cubic.c1 : ZMod 203209) ≠ 0 := by decide
theorem hpExp203209 : ¬ 203209 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 203209 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp203213 : Nat.Prime 203213 := by norm_num
theorem hc1203213 : (K28Cubic.c1 : ZMod 203213) ≠ 0 := by decide
theorem hpExp203213 : ¬ 203213 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 203213 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp203221 : Nat.Prime 203221 := by norm_num
theorem hc1203221 : (K28Cubic.c1 : ZMod 203221) ≠ 0 := by decide
theorem hpExp203221 : ¬ 203221 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 203221 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp203233 : Nat.Prime 203233 := by norm_num
theorem hc1203233 : (K28Cubic.c1 : ZMod 203233) ≠ 0 := by decide
theorem hpExp203233 : ¬ 203233 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 203233 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp203293 : Nat.Prime 203293 := by norm_num
theorem hc1203293 : (K28Cubic.c1 : ZMod 203293) ≠ 0 := by decide
theorem hpExp203293 : ¬ 203293 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 203293 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp203309 : Nat.Prime 203309 := by norm_num
theorem hc1203309 : (K28Cubic.c1 : ZMod 203309) ≠ 0 := by decide
theorem hpExp203309 : ¬ 203309 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 203309 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp203311 : Nat.Prime 203311 := by norm_num
theorem hc1203311 : (K28Cubic.c1 : ZMod 203311) ≠ 0 := by decide
theorem hpExp203311 : ¬ 203311 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 203311 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp203321 : Nat.Prime 203321 := by norm_num
theorem hc1203321 : (K28Cubic.c1 : ZMod 203321) ≠ 0 := by decide
theorem hpExp203321 : ¬ 203321 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 203321 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp203323 : Nat.Prime 203323 := by norm_num
theorem hc1203323 : (K28Cubic.c1 : ZMod 203323) ≠ 0 := by decide
theorem hpExp203323 : ¬ 203323 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 203323 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp203339 : Nat.Prime 203339 := by norm_num
theorem hc1203339 : (K28Cubic.c1 : ZMod 203339) ≠ 0 := by decide
theorem hpExp203339 : ¬ 203339 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 203339 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp203351 : Nat.Prime 203351 := by norm_num
theorem hc1203351 : (K28Cubic.c1 : ZMod 203351) ≠ 0 := by decide
theorem hpExp203351 : ¬ 203351 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 203351 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp203353 : Nat.Prime 203353 := by norm_num
theorem hc1203353 : (K28Cubic.c1 : ZMod 203353) ≠ 0 := by decide
theorem hpExp203353 : ¬ 203353 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 203353 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp203363 : Nat.Prime 203363 := by norm_num
theorem hc1203363 : (K28Cubic.c1 : ZMod 203363) ≠ 0 := by decide
theorem hpExp203363 : ¬ 203363 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 203363 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp203381 : Nat.Prime 203381 := by norm_num
theorem hc1203381 : (K28Cubic.c1 : ZMod 203381) ≠ 0 := by decide
theorem hpExp203381 : ¬ 203381 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 203381 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp203383 : Nat.Prime 203383 := by norm_num
theorem hc1203383 : (K28Cubic.c1 : ZMod 203383) ≠ 0 := by decide
theorem hpExp203383 : ¬ 203383 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 203383 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp203387 : Nat.Prime 203387 := by norm_num
theorem hc1203387 : (K28Cubic.c1 : ZMod 203387) ≠ 0 := by decide
theorem hpExp203387 : ¬ 203387 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 203387 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp203417 : Nat.Prime 203417 := by norm_num
theorem hc1203417 : (K28Cubic.c1 : ZMod 203417) ≠ 0 := by decide
theorem hpExp203417 : ¬ 203417 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 203417 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp203431 : Nat.Prime 203431 := by norm_num
theorem hc1203431 : (K28Cubic.c1 : ZMod 203431) ≠ 0 := by decide
theorem hpExp203431 : ¬ 203431 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 203431 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp203449 : Nat.Prime 203449 := by norm_num
theorem hc1203449 : (K28Cubic.c1 : ZMod 203449) ≠ 0 := by decide
theorem hpExp203449 : ¬ 203449 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 203449 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp203549 : Nat.Prime 203549 := by norm_num
theorem hc1203549 : (K28Cubic.c1 : ZMod 203549) ≠ 0 := by decide
theorem hpExp203549 : ¬ 203549 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 203549 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp203563 : Nat.Prime 203563 := by norm_num
theorem hc1203563 : (K28Cubic.c1 : ZMod 203563) ≠ 0 := by decide
theorem hpExp203563 : ¬ 203563 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 203563 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp203569 : Nat.Prime 203569 := by norm_num
theorem hc1203569 : (K28Cubic.c1 : ZMod 203569) ≠ 0 := by decide
theorem hpExp203569 : ¬ 203569 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 203569 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp203591 : Nat.Prime 203591 := by norm_num
theorem hc1203591 : (K28Cubic.c1 : ZMod 203591) ≠ 0 := by decide
theorem hpExp203591 : ¬ 203591 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 203591 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp203617 : Nat.Prime 203617 := by norm_num
theorem hc1203617 : (K28Cubic.c1 : ZMod 203617) ≠ 0 := by decide
theorem hpExp203617 : ¬ 203617 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 203617 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp203627 : Nat.Prime 203627 := by norm_num
theorem hc1203627 : (K28Cubic.c1 : ZMod 203627) ≠ 0 := by decide
theorem hpExp203627 : ¬ 203627 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 203627 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp203641 : Nat.Prime 203641 := by norm_num
theorem hc1203641 : (K28Cubic.c1 : ZMod 203641) ≠ 0 := by decide
theorem hpExp203641 : ¬ 203641 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 203641 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp203653 : Nat.Prime 203653 := by norm_num
theorem hc1203653 : (K28Cubic.c1 : ZMod 203653) ≠ 0 := by decide
theorem hpExp203653 : ¬ 203653 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 203653 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp203657 : Nat.Prime 203657 := by norm_num
theorem hc1203657 : (K28Cubic.c1 : ZMod 203657) ≠ 0 := by decide
theorem hpExp203657 : ¬ 203657 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 203657 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp203659 : Nat.Prime 203659 := by norm_num
theorem hc1203659 : (K28Cubic.c1 : ZMod 203659) ≠ 0 := by decide
theorem hpExp203659 : ¬ 203659 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 203659 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp203663 : Nat.Prime 203663 := by norm_num
theorem hc1203663 : (K28Cubic.c1 : ZMod 203663) ≠ 0 := by decide
theorem hpExp203663 : ¬ 203663 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 203663 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp203669 : Nat.Prime 203669 := by norm_num
theorem hc1203669 : (K28Cubic.c1 : ZMod 203669) ≠ 0 := by decide
theorem hpExp203669 : ¬ 203669 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 203669 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp203761 : Nat.Prime 203761 := by norm_num
theorem hc1203761 : (K28Cubic.c1 : ZMod 203761) ≠ 0 := by decide
theorem hpExp203761 : ¬ 203761 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 203761 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp203771 : Nat.Prime 203771 := by norm_num
theorem hc1203771 : (K28Cubic.c1 : ZMod 203771) ≠ 0 := by decide
theorem hpExp203771 : ¬ 203771 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 203771 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp203773 : Nat.Prime 203773 := by norm_num
theorem hc1203773 : (K28Cubic.c1 : ZMod 203773) ≠ 0 := by decide
theorem hpExp203773 : ¬ 203773 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 203773 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp203789 : Nat.Prime 203789 := by norm_num
theorem hc1203789 : (K28Cubic.c1 : ZMod 203789) ≠ 0 := by decide
theorem hpExp203789 : ¬ 203789 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 203789 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp203809 : Nat.Prime 203809 := by norm_num
theorem hc1203809 : (K28Cubic.c1 : ZMod 203809) ≠ 0 := by decide
theorem hpExp203809 : ¬ 203809 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 203809 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp203843 : Nat.Prime 203843 := by norm_num
theorem hc1203843 : (K28Cubic.c1 : ZMod 203843) ≠ 0 := by decide
theorem hpExp203843 : ¬ 203843 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 203843 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp203857 : Nat.Prime 203857 := by norm_num
theorem hc1203857 : (K28Cubic.c1 : ZMod 203857) ≠ 0 := by decide
theorem hpExp203857 : ¬ 203857 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 203857 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp203873 : Nat.Prime 203873 := by norm_num
theorem hc1203873 : (K28Cubic.c1 : ZMod 203873) ≠ 0 := by decide
theorem hpExp203873 : ¬ 203873 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 203873 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp203897 : Nat.Prime 203897 := by norm_num
theorem hc1203897 : (K28Cubic.c1 : ZMod 203897) ≠ 0 := by decide
theorem hpExp203897 : ¬ 203897 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 203897 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp203909 : Nat.Prime 203909 := by norm_num
theorem hc1203909 : (K28Cubic.c1 : ZMod 203909) ≠ 0 := by decide
theorem hpExp203909 : ¬ 203909 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 203909 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp203921 : Nat.Prime 203921 := by norm_num
theorem hc1203921 : (K28Cubic.c1 : ZMod 203921) ≠ 0 := by decide
theorem hpExp203921 : ¬ 203921 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 203921 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp203947 : Nat.Prime 203947 := by norm_num
theorem hc1203947 : (K28Cubic.c1 : ZMod 203947) ≠ 0 := by decide
theorem hpExp203947 : ¬ 203947 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 203947 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp203953 : Nat.Prime 203953 := by norm_num
theorem hc1203953 : (K28Cubic.c1 : ZMod 203953) ≠ 0 := by decide
theorem hpExp203953 : ¬ 203953 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 203953 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp203971 : Nat.Prime 203971 := by norm_num
theorem hc1203971 : (K28Cubic.c1 : ZMod 203971) ≠ 0 := by decide
theorem hpExp203971 : ¬ 203971 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 203971 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp203977 : Nat.Prime 203977 := by norm_num
theorem hc1203977 : (K28Cubic.c1 : ZMod 203977) ≠ 0 := by decide
theorem hpExp203977 : ¬ 203977 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 203977 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp203989 : Nat.Prime 203989 := by norm_num
theorem hc1203989 : (K28Cubic.c1 : ZMod 203989) ≠ 0 := by decide
theorem hpExp203989 : ¬ 203989 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 203989 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp204013 : Nat.Prime 204013 := by norm_num
theorem hc1204013 : (K28Cubic.c1 : ZMod 204013) ≠ 0 := by decide
theorem hpExp204013 : ¬ 204013 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 204013 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp204047 : Nat.Prime 204047 := by norm_num
theorem hc1204047 : (K28Cubic.c1 : ZMod 204047) ≠ 0 := by decide
theorem hpExp204047 : ¬ 204047 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 204047 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp204059 : Nat.Prime 204059 := by norm_num
theorem hc1204059 : (K28Cubic.c1 : ZMod 204059) ≠ 0 := by decide
theorem hpExp204059 : ¬ 204059 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 204059 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp204133 : Nat.Prime 204133 := by norm_num
theorem hc1204133 : (K28Cubic.c1 : ZMod 204133) ≠ 0 := by decide
theorem hpExp204133 : ¬ 204133 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 204133 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp204137 : Nat.Prime 204137 := by norm_num
theorem hc1204137 : (K28Cubic.c1 : ZMod 204137) ≠ 0 := by decide
theorem hpExp204137 : ¬ 204137 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 204137 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp204143 : Nat.Prime 204143 := by norm_num
theorem hc1204143 : (K28Cubic.c1 : ZMod 204143) ≠ 0 := by decide
theorem hpExp204143 : ¬ 204143 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 204143 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp204151 : Nat.Prime 204151 := by norm_num
theorem hc1204151 : (K28Cubic.c1 : ZMod 204151) ≠ 0 := by decide
theorem hpExp204151 : ¬ 204151 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 204151 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp204163 : Nat.Prime 204163 := by norm_num
theorem hc1204163 : (K28Cubic.c1 : ZMod 204163) ≠ 0 := by decide
theorem hpExp204163 : ¬ 204163 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 204163 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp204173 : Nat.Prime 204173 := by norm_num
theorem hc1204173 : (K28Cubic.c1 : ZMod 204173) ≠ 0 := by decide
theorem hpExp204173 : ¬ 204173 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 204173 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp204233 : Nat.Prime 204233 := by norm_num
theorem hc1204233 : (K28Cubic.c1 : ZMod 204233) ≠ 0 := by decide
theorem hpExp204233 : ¬ 204233 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 204233 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp204251 : Nat.Prime 204251 := by norm_num
theorem hc1204251 : (K28Cubic.c1 : ZMod 204251) ≠ 0 := by decide
theorem hpExp204251 : ¬ 204251 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 204251 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp204311 : Nat.Prime 204311 := by norm_num
theorem hc1204311 : (K28Cubic.c1 : ZMod 204311) ≠ 0 := by decide
theorem hpExp204311 : ¬ 204311 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 204311 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp204319 : Nat.Prime 204319 := by norm_num
theorem hc1204319 : (K28Cubic.c1 : ZMod 204319) ≠ 0 := by decide
theorem hpExp204319 : ¬ 204319 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 204319 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp204359 : Nat.Prime 204359 := by norm_num
theorem hc1204359 : (K28Cubic.c1 : ZMod 204359) ≠ 0 := by decide
theorem hpExp204359 : ¬ 204359 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 204359 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp204361 : Nat.Prime 204361 := by norm_num
theorem hc1204361 : (K28Cubic.c1 : ZMod 204361) ≠ 0 := by decide
theorem hpExp204361 : ¬ 204361 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 204361 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp204371 : Nat.Prime 204371 := by norm_num
theorem hc1204371 : (K28Cubic.c1 : ZMod 204371) ≠ 0 := by decide
theorem hpExp204371 : ¬ 204371 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 204371 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp204377 : Nat.Prime 204377 := by norm_num
theorem hc1204377 : (K28Cubic.c1 : ZMod 204377) ≠ 0 := by decide
theorem hpExp204377 : ¬ 204377 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 204377 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp204397 : Nat.Prime 204397 := by norm_num
theorem hc1204397 : (K28Cubic.c1 : ZMod 204397) ≠ 0 := by decide
theorem hpExp204397 : ¬ 204397 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 204397 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp204427 : Nat.Prime 204427 := by norm_num
theorem hc1204427 : (K28Cubic.c1 : ZMod 204427) ≠ 0 := by decide
theorem hpExp204427 : ¬ 204427 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 204427 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp204431 : Nat.Prime 204431 := by norm_num
theorem hc1204431 : (K28Cubic.c1 : ZMod 204431) ≠ 0 := by decide
theorem hpExp204431 : ¬ 204431 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 204431 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp204439 : Nat.Prime 204439 := by norm_num
theorem hc1204439 : (K28Cubic.c1 : ZMod 204439) ≠ 0 := by decide
theorem hpExp204439 : ¬ 204439 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 204439 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp204461 : Nat.Prime 204461 := by norm_num
theorem hc1204461 : (K28Cubic.c1 : ZMod 204461) ≠ 0 := by decide
theorem hpExp204461 : ¬ 204461 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 204461 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp204481 : Nat.Prime 204481 := by norm_num
theorem hc1204481 : (K28Cubic.c1 : ZMod 204481) ≠ 0 := by decide
theorem hpExp204481 : ¬ 204481 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 204481 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp204487 : Nat.Prime 204487 := by norm_num
theorem hc1204487 : (K28Cubic.c1 : ZMod 204487) ≠ 0 := by decide
theorem hpExp204487 : ¬ 204487 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 204487 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp204509 : Nat.Prime 204509 := by norm_num
theorem hc1204509 : (K28Cubic.c1 : ZMod 204509) ≠ 0 := by decide
theorem hpExp204509 : ¬ 204509 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 204509 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp204517 : Nat.Prime 204517 := by norm_num
theorem hc1204517 : (K28Cubic.c1 : ZMod 204517) ≠ 0 := by decide
theorem hpExp204517 : ¬ 204517 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 204517 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp204557 : Nat.Prime 204557 := by norm_num
theorem hc1204557 : (K28Cubic.c1 : ZMod 204557) ≠ 0 := by decide
theorem hpExp204557 : ¬ 204557 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 204557 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp204583 : Nat.Prime 204583 := by norm_num
theorem hc1204583 : (K28Cubic.c1 : ZMod 204583) ≠ 0 := by decide
theorem hpExp204583 : ¬ 204583 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 204583 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp204587 : Nat.Prime 204587 := by norm_num
theorem hc1204587 : (K28Cubic.c1 : ZMod 204587) ≠ 0 := by decide
theorem hpExp204587 : ¬ 204587 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 204587 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp204599 : Nat.Prime 204599 := by norm_num
theorem hc1204599 : (K28Cubic.c1 : ZMod 204599) ≠ 0 := by decide
theorem hpExp204599 : ¬ 204599 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 204599 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp204601 : Nat.Prime 204601 := by norm_num
theorem hc1204601 : (K28Cubic.c1 : ZMod 204601) ≠ 0 := by decide
theorem hpExp204601 : ¬ 204601 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 204601 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp204613 : Nat.Prime 204613 := by norm_num
theorem hc1204613 : (K28Cubic.c1 : ZMod 204613) ≠ 0 := by decide
theorem hpExp204613 : ¬ 204613 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 204613 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp204623 : Nat.Prime 204623 := by norm_num
theorem hc1204623 : (K28Cubic.c1 : ZMod 204623) ≠ 0 := by decide
theorem hpExp204623 : ¬ 204623 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 204623 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp204641 : Nat.Prime 204641 := by norm_num
theorem hc1204641 : (K28Cubic.c1 : ZMod 204641) ≠ 0 := by decide
theorem hpExp204641 : ¬ 204641 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 204641 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp204667 : Nat.Prime 204667 := by norm_num
theorem hc1204667 : (K28Cubic.c1 : ZMod 204667) ≠ 0 := by decide
theorem hpExp204667 : ¬ 204667 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 204667 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp204679 : Nat.Prime 204679 := by norm_num
theorem hc1204679 : (K28Cubic.c1 : ZMod 204679) ≠ 0 := by decide
theorem hpExp204679 : ¬ 204679 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 204679 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp204749 : Nat.Prime 204749 := by norm_num
theorem hc1204749 : (K28Cubic.c1 : ZMod 204749) ≠ 0 := by decide
theorem hpExp204749 : ¬ 204749 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 204749 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp204781 : Nat.Prime 204781 := by norm_num
theorem hc1204781 : (K28Cubic.c1 : ZMod 204781) ≠ 0 := by decide
theorem hpExp204781 : ¬ 204781 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 204781 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp204791 : Nat.Prime 204791 := by norm_num
theorem hc1204791 : (K28Cubic.c1 : ZMod 204791) ≠ 0 := by decide
theorem hpExp204791 : ¬ 204791 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 204791 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp204793 : Nat.Prime 204793 := by norm_num
theorem hc1204793 : (K28Cubic.c1 : ZMod 204793) ≠ 0 := by decide
theorem hpExp204793 : ¬ 204793 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 204793 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp204797 : Nat.Prime 204797 := by norm_num
theorem hc1204797 : (K28Cubic.c1 : ZMod 204797) ≠ 0 := by decide
theorem hpExp204797 : ¬ 204797 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 204797 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp204803 : Nat.Prime 204803 := by norm_num
theorem hc1204803 : (K28Cubic.c1 : ZMod 204803) ≠ 0 := by decide
theorem hpExp204803 : ¬ 204803 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 204803 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp204821 : Nat.Prime 204821 := by norm_num
theorem hc1204821 : (K28Cubic.c1 : ZMod 204821) ≠ 0 := by decide
theorem hpExp204821 : ¬ 204821 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 204821 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp204857 : Nat.Prime 204857 := by norm_num
theorem hc1204857 : (K28Cubic.c1 : ZMod 204857) ≠ 0 := by decide
theorem hpExp204857 : ¬ 204857 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 204857 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp204859 : Nat.Prime 204859 := by norm_num
theorem hc1204859 : (K28Cubic.c1 : ZMod 204859) ≠ 0 := by decide
theorem hpExp204859 : ¬ 204859 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 204859 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp204917 : Nat.Prime 204917 := by norm_num
theorem hc1204917 : (K28Cubic.c1 : ZMod 204917) ≠ 0 := by decide
theorem hpExp204917 : ¬ 204917 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 204917 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp204923 : Nat.Prime 204923 := by norm_num
theorem hc1204923 : (K28Cubic.c1 : ZMod 204923) ≠ 0 := by decide
theorem hpExp204923 : ¬ 204923 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 204923 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp204931 : Nat.Prime 204931 := by norm_num
theorem hc1204931 : (K28Cubic.c1 : ZMod 204931) ≠ 0 := by decide
theorem hpExp204931 : ¬ 204931 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 204931 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp204947 : Nat.Prime 204947 := by norm_num
theorem hc1204947 : (K28Cubic.c1 : ZMod 204947) ≠ 0 := by decide
theorem hpExp204947 : ¬ 204947 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 204947 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp204973 : Nat.Prime 204973 := by norm_num
theorem hc1204973 : (K28Cubic.c1 : ZMod 204973) ≠ 0 := by decide
theorem hpExp204973 : ¬ 204973 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 204973 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp204979 : Nat.Prime 204979 := by norm_num
theorem hc1204979 : (K28Cubic.c1 : ZMod 204979) ≠ 0 := by decide
theorem hpExp204979 : ¬ 204979 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 204979 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp204983 : Nat.Prime 204983 := by norm_num
theorem hc1204983 : (K28Cubic.c1 : ZMod 204983) ≠ 0 := by decide
theorem hpExp204983 : ¬ 204983 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 204983 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp205033 : Nat.Prime 205033 := by norm_num
theorem hc1205033 : (K28Cubic.c1 : ZMod 205033) ≠ 0 := by decide
theorem hpExp205033 : ¬ 205033 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 205033 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp205043 : Nat.Prime 205043 := by norm_num
theorem hc1205043 : (K28Cubic.c1 : ZMod 205043) ≠ 0 := by decide
theorem hpExp205043 : ¬ 205043 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 205043 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp205063 : Nat.Prime 205063 := by norm_num
theorem hc1205063 : (K28Cubic.c1 : ZMod 205063) ≠ 0 := by decide
theorem hpExp205063 : ¬ 205063 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 205063 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp205069 : Nat.Prime 205069 := by norm_num
theorem hc1205069 : (K28Cubic.c1 : ZMod 205069) ≠ 0 := by decide
theorem hpExp205069 : ¬ 205069 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 205069 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp205081 : Nat.Prime 205081 := by norm_num
theorem hc1205081 : (K28Cubic.c1 : ZMod 205081) ≠ 0 := by decide
theorem hpExp205081 : ¬ 205081 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 205081 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp205111 : Nat.Prime 205111 := by norm_num
theorem hc1205111 : (K28Cubic.c1 : ZMod 205111) ≠ 0 := by decide
theorem hpExp205111 : ¬ 205111 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 205111 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp205129 : Nat.Prime 205129 := by norm_num
theorem hc1205129 : (K28Cubic.c1 : ZMod 205129) ≠ 0 := by decide
theorem hpExp205129 : ¬ 205129 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 205129 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp205141 : Nat.Prime 205141 := by norm_num
theorem hc1205141 : (K28Cubic.c1 : ZMod 205141) ≠ 0 := by decide
theorem hpExp205141 : ¬ 205141 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 205141 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp205151 : Nat.Prime 205151 := by norm_num
theorem hc1205151 : (K28Cubic.c1 : ZMod 205151) ≠ 0 := by decide
theorem hpExp205151 : ¬ 205151 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 205151 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp205187 : Nat.Prime 205187 := by norm_num
theorem hc1205187 : (K28Cubic.c1 : ZMod 205187) ≠ 0 := by decide
theorem hpExp205187 : ¬ 205187 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 205187 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp205201 : Nat.Prime 205201 := by norm_num
theorem hc1205201 : (K28Cubic.c1 : ZMod 205201) ≠ 0 := by decide
theorem hpExp205201 : ¬ 205201 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 205201 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp205211 : Nat.Prime 205211 := by norm_num
theorem hc1205211 : (K28Cubic.c1 : ZMod 205211) ≠ 0 := by decide
theorem hpExp205211 : ¬ 205211 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 205211 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp205223 : Nat.Prime 205223 := by norm_num
theorem hc1205223 : (K28Cubic.c1 : ZMod 205223) ≠ 0 := by decide
theorem hpExp205223 : ¬ 205223 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 205223 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp205253 : Nat.Prime 205253 := by norm_num
theorem hc1205253 : (K28Cubic.c1 : ZMod 205253) ≠ 0 := by decide
theorem hpExp205253 : ¬ 205253 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 205253 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp205267 : Nat.Prime 205267 := by norm_num
theorem hc1205267 : (K28Cubic.c1 : ZMod 205267) ≠ 0 := by decide
theorem hpExp205267 : ¬ 205267 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 205267 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp205297 : Nat.Prime 205297 := by norm_num
theorem hc1205297 : (K28Cubic.c1 : ZMod 205297) ≠ 0 := by decide
theorem hpExp205297 : ¬ 205297 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 205297 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp205307 : Nat.Prime 205307 := by norm_num
theorem hc1205307 : (K28Cubic.c1 : ZMod 205307) ≠ 0 := by decide
theorem hpExp205307 : ¬ 205307 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 205307 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp205319 : Nat.Prime 205319 := by norm_num
theorem hc1205319 : (K28Cubic.c1 : ZMod 205319) ≠ 0 := by decide
theorem hpExp205319 : ¬ 205319 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 205319 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp205339 : Nat.Prime 205339 := by norm_num
theorem hc1205339 : (K28Cubic.c1 : ZMod 205339) ≠ 0 := by decide
theorem hpExp205339 : ¬ 205339 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 205339 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp205397 : Nat.Prime 205397 := by norm_num
theorem hc1205397 : (K28Cubic.c1 : ZMod 205397) ≠ 0 := by decide
theorem hpExp205397 : ¬ 205397 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 205397 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp205421 : Nat.Prime 205421 := by norm_num
theorem hc1205421 : (K28Cubic.c1 : ZMod 205421) ≠ 0 := by decide
theorem hpExp205421 : ¬ 205421 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 205421 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp205423 : Nat.Prime 205423 := by norm_num
theorem hc1205423 : (K28Cubic.c1 : ZMod 205423) ≠ 0 := by decide
theorem hpExp205423 : ¬ 205423 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 205423 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp205427 : Nat.Prime 205427 := by norm_num
theorem hc1205427 : (K28Cubic.c1 : ZMod 205427) ≠ 0 := by decide
theorem hpExp205427 : ¬ 205427 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 205427 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp205441 : Nat.Prime 205441 := by norm_num
theorem hc1205441 : (K28Cubic.c1 : ZMod 205441) ≠ 0 := by decide
theorem hpExp205441 : ¬ 205441 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 205441 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp205453 : Nat.Prime 205453 := by norm_num
theorem hc1205453 : (K28Cubic.c1 : ZMod 205453) ≠ 0 := by decide
theorem hpExp205453 : ¬ 205453 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 205453 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp205463 : Nat.Prime 205463 := by norm_num
theorem hc1205463 : (K28Cubic.c1 : ZMod 205463) ≠ 0 := by decide
theorem hpExp205463 : ¬ 205463 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 205463 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block18176

/-- Raw-root certificates 18176 through 18431; original columns are stored explicitly. -/
def cert18176 : Fin 256 → RootCert := ![
  { original := ⟨18193, by norm_num⟩, p := 202243, hp := Block18176.hp202243, r := 110473, t := 20721, hrt := by decide, hc1 := Block18176.hc1202243, hpExp := Block18176.hpExp202243, ht := by decide },
  { original := ⟨18194, by norm_num⟩, p := 202277, hp := Block18176.hp202277, r := 25038, t := 199527, hrt := by decide, hc1 := Block18176.hc1202277, hpExp := Block18176.hpExp202277, ht := by decide },
  { original := ⟨18195, by norm_num⟩, p := 202289, hp := Block18176.hp202289, r := 74010, t := 124863, hrt := by decide, hc1 := Block18176.hc1202289, hpExp := Block18176.hpExp202289, ht := by decide },
  { original := ⟨18196, by norm_num⟩, p := 202289, hp := Block18176.hp202289, r := 111604, t := 24352, hrt := by decide, hc1 := Block18176.hc1202289, hpExp := Block18176.hpExp202289, ht := by decide },
  { original := ⟨18197, by norm_num⟩, p := 202289, hp := Block18176.hp202289, r := 146660, t := 53074, hrt := by decide, hc1 := Block18176.hc1202289, hpExp := Block18176.hpExp202289, ht := by decide },
  { original := ⟨18198, by norm_num⟩, p := 202291, hp := Block18176.hp202291, r := 21392, t := 77209, hrt := by decide, hc1 := Block18176.hc1202291, hpExp := Block18176.hpExp202291, ht := by decide },
  { original := ⟨18199, by norm_num⟩, p := 202309, hp := Block18176.hp202309, r := 13224, t := 113858, hrt := by decide, hc1 := Block18176.hc1202309, hpExp := Block18176.hpExp202309, ht := by decide },
  { original := ⟨18200, by norm_num⟩, p := 202327, hp := Block18176.hp202327, r := 80527, t := 60313, hrt := by decide, hc1 := Block18176.hc1202327, hpExp := Block18176.hpExp202327, ht := by decide },
  { original := ⟨18201, by norm_num⟩, p := 202327, hp := Block18176.hp202327, r := 134017, t := 186581, hrt := by decide, hc1 := Block18176.hc1202327, hpExp := Block18176.hpExp202327, ht := by decide },
  { original := ⟨18202, by norm_num⟩, p := 202327, hp := Block18176.hp202327, r := 156704, t := 157760, hrt := by decide, hc1 := Block18176.hc1202327, hpExp := Block18176.hpExp202327, ht := by decide },
  { original := ⟨18203, by norm_num⟩, p := 202339, hp := Block18176.hp202339, r := 66150, t := 192934, hrt := by decide, hc1 := Block18176.hc1202339, hpExp := Block18176.hpExp202339, ht := by decide },
  { original := ⟨18204, by norm_num⟩, p := 202339, hp := Block18176.hp202339, r := 101417, t := 92098, hrt := by decide, hc1 := Block18176.hc1202339, hpExp := Block18176.hpExp202339, ht := by decide },
  { original := ⟨18205, by norm_num⟩, p := 202339, hp := Block18176.hp202339, r := 129643, t := 119646, hrt := by decide, hc1 := Block18176.hc1202339, hpExp := Block18176.hpExp202339, ht := by decide },
  { original := ⟨18206, by norm_num⟩, p := 202343, hp := Block18176.hp202343, r := 116812, t := 78105, hrt := by decide, hc1 := Block18176.hc1202343, hpExp := Block18176.hpExp202343, ht := by decide },
  { original := ⟨18207, by norm_num⟩, p := 202361, hp := Block18176.hp202361, r := 51461, t := 139860, hrt := by decide, hc1 := Block18176.hc1202361, hpExp := Block18176.hpExp202361, ht := by decide },
  { original := ⟨18208, by norm_num⟩, p := 202381, hp := Block18176.hp202381, r := 39175, t := 98424, hrt := by decide, hc1 := Block18176.hc1202381, hpExp := Block18176.hpExp202381, ht := by decide },
  { original := ⟨18209, by norm_num⟩, p := 202381, hp := Block18176.hp202381, r := 109339, t := 45198, hrt := by decide, hc1 := Block18176.hc1202381, hpExp := Block18176.hpExp202381, ht := by decide },
  { original := ⟨18210, by norm_num⟩, p := 202381, hp := Block18176.hp202381, r := 153881, t := 58759, hrt := by decide, hc1 := Block18176.hc1202381, hpExp := Block18176.hpExp202381, ht := by decide },
  { original := ⟨18211, by norm_num⟩, p := 202471, hp := Block18176.hp202471, r := 87955, t := 3198, hrt := by decide, hc1 := Block18176.hc1202471, hpExp := Block18176.hpExp202471, ht := by decide },
  { original := ⟨18212, by norm_num⟩, p := 202481, hp := Block18176.hp202481, r := 98258, t := 190606, hrt := by decide, hc1 := Block18176.hc1202481, hpExp := Block18176.hpExp202481, ht := by decide },
  { original := ⟨18213, by norm_num⟩, p := 202493, hp := Block18176.hp202493, r := 20314, t := 44652, hrt := by decide, hc1 := Block18176.hc1202493, hpExp := Block18176.hpExp202493, ht := by decide },
  { original := ⟨18214, by norm_num⟩, p := 202529, hp := Block18176.hp202529, r := 13183, t := 120813, hrt := by decide, hc1 := Block18176.hc1202529, hpExp := Block18176.hpExp202529, ht := by decide },
  { original := ⟨18215, by norm_num⟩, p := 202549, hp := Block18176.hp202549, r := 13698, t := 65303, hrt := by decide, hc1 := Block18176.hc1202549, hpExp := Block18176.hpExp202549, ht := by decide },
  { original := ⟨18216, by norm_num⟩, p := 202577, hp := Block18176.hp202577, r := 82299, t := 91954, hrt := by decide, hc1 := Block18176.hc1202577, hpExp := Block18176.hpExp202577, ht := by decide },
  { original := ⟨18217, by norm_num⟩, p := 202591, hp := Block18176.hp202591, r := 66416, t := 27025, hrt := by decide, hc1 := Block18176.hc1202591, hpExp := Block18176.hpExp202591, ht := by decide },
  { original := ⟨18218, by norm_num⟩, p := 202613, hp := Block18176.hp202613, r := 38944, t := 7209, hrt := by decide, hc1 := Block18176.hc1202613, hpExp := Block18176.hpExp202613, ht := by decide },
  { original := ⟨18219, by norm_num⟩, p := 202621, hp := Block18176.hp202621, r := 192708, t := 125955, hrt := by decide, hc1 := Block18176.hc1202621, hpExp := Block18176.hpExp202621, ht := by decide },
  { original := ⟨18220, by norm_num⟩, p := 202627, hp := Block18176.hp202627, r := 38460, t := 154362, hrt := by decide, hc1 := Block18176.hc1202627, hpExp := Block18176.hpExp202627, ht := by decide },
  { original := ⟨18221, by norm_num⟩, p := 202637, hp := Block18176.hp202637, r := 10090, t := 200146, hrt := by decide, hc1 := Block18176.hc1202637, hpExp := Block18176.hpExp202637, ht := by decide },
  { original := ⟨18222, by norm_num⟩, p := 202637, hp := Block18176.hp202637, r := 27938, t := 19502, hrt := by decide, hc1 := Block18176.hc1202637, hpExp := Block18176.hpExp202637, ht := by decide },
  { original := ⟨18223, by norm_num⟩, p := 202637, hp := Block18176.hp202637, r := 190744, t := 185626, hrt := by decide, hc1 := Block18176.hc1202637, hpExp := Block18176.hpExp202637, ht := by decide },
  { original := ⟨18224, by norm_num⟩, p := 202639, hp := Block18176.hp202639, r := 145262, t := 72780, hrt := by decide, hc1 := Block18176.hc1202639, hpExp := Block18176.hpExp202639, ht := by decide },
  { original := ⟨18225, by norm_num⟩, p := 202667, hp := Block18176.hp202667, r := 150729, t := 80892, hrt := by decide, hc1 := Block18176.hc1202667, hpExp := Block18176.hpExp202667, ht := by decide },
  { original := ⟨18226, by norm_num⟩, p := 202679, hp := Block18176.hp202679, r := 50622, t := 173388, hrt := by decide, hc1 := Block18176.hc1202679, hpExp := Block18176.hpExp202679, ht := by decide },
  { original := ⟨18227, by norm_num⟩, p := 202693, hp := Block18176.hp202693, r := 51263, t := 109507, hrt := by decide, hc1 := Block18176.hc1202693, hpExp := Block18176.hpExp202693, ht := by decide },
  { original := ⟨18228, by norm_num⟩, p := 202717, hp := Block18176.hp202717, r := 31592, t := 202710, hrt := by decide, hc1 := Block18176.hc1202717, hpExp := Block18176.hpExp202717, ht := by decide },
  { original := ⟨18229, by norm_num⟩, p := 202717, hp := Block18176.hp202717, r := 94122, t := 39052, hrt := by decide, hc1 := Block18176.hc1202717, hpExp := Block18176.hpExp202717, ht := by decide },
  { original := ⟨18230, by norm_num⟩, p := 202717, hp := Block18176.hp202717, r := 156637, t := 163672, hrt := by decide, hc1 := Block18176.hc1202717, hpExp := Block18176.hpExp202717, ht := by decide },
  { original := ⟨18231, by norm_num⟩, p := 202733, hp := Block18176.hp202733, r := 116282, t := 149900, hrt := by decide, hc1 := Block18176.hc1202733, hpExp := Block18176.hpExp202733, ht := by decide },
  { original := ⟨18232, by norm_num⟩, p := 202753, hp := Block18176.hp202753, r := 19396, t := 172745, hrt := by decide, hc1 := Block18176.hc1202753, hpExp := Block18176.hpExp202753, ht := by decide },
  { original := ⟨18233, by norm_num⟩, p := 202757, hp := Block18176.hp202757, r := 72480, t := 38303, hrt := by decide, hc1 := Block18176.hc1202757, hpExp := Block18176.hpExp202757, ht := by decide },
  { original := ⟨18234, by norm_num⟩, p := 202777, hp := Block18176.hp202777, r := 172528, t := 39948, hrt := by decide, hc1 := Block18176.hc1202777, hpExp := Block18176.hpExp202777, ht := by decide },
  { original := ⟨18235, by norm_num⟩, p := 202817, hp := Block18176.hp202817, r := 55812, t := 189202, hrt := by decide, hc1 := Block18176.hc1202817, hpExp := Block18176.hpExp202817, ht := by decide },
  { original := ⟨18236, by norm_num⟩, p := 202841, hp := Block18176.hp202841, r := 87585, t := 189281, hrt := by decide, hc1 := Block18176.hc1202841, hpExp := Block18176.hpExp202841, ht := by decide },
  { original := ⟨18237, by norm_num⟩, p := 202859, hp := Block18176.hp202859, r := 52909, t := 108526, hrt := by decide, hc1 := Block18176.hc1202859, hpExp := Block18176.hpExp202859, ht := by decide },
  { original := ⟨18238, by norm_num⟩, p := 202877, hp := Block18176.hp202877, r := 15482, t := 21753, hrt := by decide, hc1 := Block18176.hc1202877, hpExp := Block18176.hpExp202877, ht := by decide },
  { original := ⟨18239, by norm_num⟩, p := 202877, hp := Block18176.hp202877, r := 65721, t := 192788, hrt := by decide, hc1 := Block18176.hc1202877, hpExp := Block18176.hpExp202877, ht := by decide },
  { original := ⟨18240, by norm_num⟩, p := 202877, hp := Block18176.hp202877, r := 153818, t := 191213, hrt := by decide, hc1 := Block18176.hc1202877, hpExp := Block18176.hpExp202877, ht := by decide },
  { original := ⟨18241, by norm_num⟩, p := 202879, hp := Block18176.hp202879, r := 86199, t := 153531, hrt := by decide, hc1 := Block18176.hc1202879, hpExp := Block18176.hpExp202879, ht := by decide },
  { original := ⟨18242, by norm_num⟩, p := 202907, hp := Block18176.hp202907, r := 179662, t := 27713, hrt := by decide, hc1 := Block18176.hc1202907, hpExp := Block18176.hpExp202907, ht := by decide },
  { original := ⟨18243, by norm_num⟩, p := 202921, hp := Block18176.hp202921, r := 42672, t := 144307, hrt := by decide, hc1 := Block18176.hc1202921, hpExp := Block18176.hpExp202921, ht := by decide },
  { original := ⟨18244, by norm_num⟩, p := 202931, hp := Block18176.hp202931, r := 67632, t := 11641, hrt := by decide, hc1 := Block18176.hc1202931, hpExp := Block18176.hpExp202931, ht := by decide },
  { original := ⟨18245, by norm_num⟩, p := 202931, hp := Block18176.hp202931, r := 70270, t := 54279, hrt := by decide, hc1 := Block18176.hc1202931, hpExp := Block18176.hpExp202931, ht := by decide },
  { original := ⟨18246, by norm_num⟩, p := 202931, hp := Block18176.hp202931, r := 201503, t := 137011, hrt := by decide, hc1 := Block18176.hc1202931, hpExp := Block18176.hpExp202931, ht := by decide },
  { original := ⟨18247, by norm_num⟩, p := 202967, hp := Block18176.hp202967, r := 85667, t := 174973, hrt := by decide, hc1 := Block18176.hc1202967, hpExp := Block18176.hpExp202967, ht := by decide },
  { original := ⟨18248, by norm_num⟩, p := 202967, hp := Block18176.hp202967, r := 99648, t := 105115, hrt := by decide, hc1 := Block18176.hc1202967, hpExp := Block18176.hpExp202967, ht := by decide },
  { original := ⟨18249, by norm_num⟩, p := 202967, hp := Block18176.hp202967, r := 155987, t := 125846, hrt := by decide, hc1 := Block18176.hc1202967, hpExp := Block18176.hpExp202967, ht := by decide },
  { original := ⟨18250, by norm_num⟩, p := 202973, hp := Block18176.hp202973, r := 105100, t := 144484, hrt := by decide, hc1 := Block18176.hc1202973, hpExp := Block18176.hpExp202973, ht := by decide },
  { original := ⟨18251, by norm_num⟩, p := 202973, hp := Block18176.hp202973, r := 106108, t := 8342, hrt := by decide, hc1 := Block18176.hc1202973, hpExp := Block18176.hpExp202973, ht := by decide },
  { original := ⟨18252, by norm_num⟩, p := 202973, hp := Block18176.hp202973, r := 107513, t := 50147, hrt := by decide, hc1 := Block18176.hc1202973, hpExp := Block18176.hpExp202973, ht := by decide },
  { original := ⟨18253, by norm_num⟩, p := 202981, hp := Block18176.hp202981, r := 93622, t := 41601, hrt := by decide, hc1 := Block18176.hc1202981, hpExp := Block18176.hpExp202981, ht := by decide },
  { original := ⟨18254, by norm_num⟩, p := 202987, hp := Block18176.hp202987, r := 58294, t := 82991, hrt := by decide, hc1 := Block18176.hc1202987, hpExp := Block18176.hpExp202987, ht := by decide },
  { original := ⟨18255, by norm_num⟩, p := 202999, hp := Block18176.hp202999, r := 51938, t := 148925, hrt := by decide, hc1 := Block18176.hc1202999, hpExp := Block18176.hpExp202999, ht := by decide },
  { original := ⟨18256, by norm_num⟩, p := 203011, hp := Block18176.hp203011, r := 163447, t := 127795, hrt := by decide, hc1 := Block18176.hc1203011, hpExp := Block18176.hpExp203011, ht := by decide },
  { original := ⟨18257, by norm_num⟩, p := 203017, hp := Block18176.hp203017, r := 35292, t := 80661, hrt := by decide, hc1 := Block18176.hc1203017, hpExp := Block18176.hpExp203017, ht := by decide },
  { original := ⟨18258, by norm_num⟩, p := 203039, hp := Block18176.hp203039, r := 102309, t := 25773, hrt := by decide, hc1 := Block18176.hc1203039, hpExp := Block18176.hpExp203039, ht := by decide },
  { original := ⟨18259, by norm_num⟩, p := 203051, hp := Block18176.hp203051, r := 174748, t := 170578, hrt := by decide, hc1 := Block18176.hc1203051, hpExp := Block18176.hpExp203051, ht := by decide },
  { original := ⟨18260, by norm_num⟩, p := 203141, hp := Block18176.hp203141, r := 126965, t := 18286, hrt := by decide, hc1 := Block18176.hc1203141, hpExp := Block18176.hpExp203141, ht := by decide },
  { original := ⟨18261, by norm_num⟩, p := 203207, hp := Block18176.hp203207, r := 142930, t := 127481, hrt := by decide, hc1 := Block18176.hc1203207, hpExp := Block18176.hpExp203207, ht := by decide },
  { original := ⟨18262, by norm_num⟩, p := 203209, hp := Block18176.hp203209, r := 8332, t := 11435, hrt := by decide, hc1 := Block18176.hc1203209, hpExp := Block18176.hpExp203209, ht := by decide },
  { original := ⟨18263, by norm_num⟩, p := 203213, hp := Block18176.hp203213, r := 31429, t := 192840, hrt := by decide, hc1 := Block18176.hc1203213, hpExp := Block18176.hpExp203213, ht := by decide },
  { original := ⟨18264, by norm_num⟩, p := 203213, hp := Block18176.hp203213, r := 160326, t := 110629, hrt := by decide, hc1 := Block18176.hc1203213, hpExp := Block18176.hpExp203213, ht := by decide },
  { original := ⟨18265, by norm_num⟩, p := 203213, hp := Block18176.hp203213, r := 163204, t := 102957, hrt := by decide, hc1 := Block18176.hc1203213, hpExp := Block18176.hpExp203213, ht := by decide },
  { original := ⟨18266, by norm_num⟩, p := 203221, hp := Block18176.hp203221, r := 40307, t := 145167, hrt := by decide, hc1 := Block18176.hc1203221, hpExp := Block18176.hpExp203221, ht := by decide },
  { original := ⟨18267, by norm_num⟩, p := 203233, hp := Block18176.hp203233, r := 28997, t := 27343, hrt := by decide, hc1 := Block18176.hc1203233, hpExp := Block18176.hpExp203233, ht := by decide },
  { original := ⟨18268, by norm_num⟩, p := 203293, hp := Block18176.hp203293, r := 189248, t := 97245, hrt := by decide, hc1 := Block18176.hc1203293, hpExp := Block18176.hpExp203293, ht := by decide },
  { original := ⟨18269, by norm_num⟩, p := 203309, hp := Block18176.hp203309, r := 159891, t := 7643, hrt := by decide, hc1 := Block18176.hc1203309, hpExp := Block18176.hpExp203309, ht := by decide },
  { original := ⟨18270, by norm_num⟩, p := 203311, hp := Block18176.hp203311, r := 146442, t := 38715, hrt := by decide, hc1 := Block18176.hc1203311, hpExp := Block18176.hpExp203311, ht := by decide },
  { original := ⟨18271, by norm_num⟩, p := 203321, hp := Block18176.hp203321, r := 53735, t := 199629, hrt := by decide, hc1 := Block18176.hc1203321, hpExp := Block18176.hpExp203321, ht := by decide },
  { original := ⟨18272, by norm_num⟩, p := 203321, hp := Block18176.hp203321, r := 71253, t := 190554, hrt := by decide, hc1 := Block18176.hc1203321, hpExp := Block18176.hpExp203321, ht := by decide },
  { original := ⟨18273, by norm_num⟩, p := 203321, hp := Block18176.hp203321, r := 106314, t := 16459, hrt := by decide, hc1 := Block18176.hc1203321, hpExp := Block18176.hpExp203321, ht := by decide },
  { original := ⟨18274, by norm_num⟩, p := 203323, hp := Block18176.hp203323, r := 54614, t := 133767, hrt := by decide, hc1 := Block18176.hc1203323, hpExp := Block18176.hpExp203323, ht := by decide },
  { original := ⟨18275, by norm_num⟩, p := 203339, hp := Block18176.hp203339, r := 35617, t := 175134, hrt := by decide, hc1 := Block18176.hc1203339, hpExp := Block18176.hpExp203339, ht := by decide },
  { original := ⟨18276, by norm_num⟩, p := 203351, hp := Block18176.hp203351, r := 85926, t := 12330, hrt := by decide, hc1 := Block18176.hc1203351, hpExp := Block18176.hpExp203351, ht := by decide },
  { original := ⟨18277, by norm_num⟩, p := 203353, hp := Block18176.hp203353, r := 197620, t := 86851, hrt := by decide, hc1 := Block18176.hc1203353, hpExp := Block18176.hpExp203353, ht := by decide },
  { original := ⟨18278, by norm_num⟩, p := 203363, hp := Block18176.hp203363, r := 108893, t := 109377, hrt := by decide, hc1 := Block18176.hc1203363, hpExp := Block18176.hpExp203363, ht := by decide },
  { original := ⟨18279, by norm_num⟩, p := 203381, hp := Block18176.hp203381, r := 201601, t := 16244, hrt := by decide, hc1 := Block18176.hc1203381, hpExp := Block18176.hpExp203381, ht := by decide },
  { original := ⟨18280, by norm_num⟩, p := 203383, hp := Block18176.hp203383, r := 35736, t := 109274, hrt := by decide, hc1 := Block18176.hc1203383, hpExp := Block18176.hpExp203383, ht := by decide },
  { original := ⟨18281, by norm_num⟩, p := 203387, hp := Block18176.hp203387, r := 7689, t := 192618, hrt := by decide, hc1 := Block18176.hc1203387, hpExp := Block18176.hpExp203387, ht := by decide },
  { original := ⟨18282, by norm_num⟩, p := 203387, hp := Block18176.hp203387, r := 56554, t := 75992, hrt := by decide, hc1 := Block18176.hc1203387, hpExp := Block18176.hpExp203387, ht := by decide },
  { original := ⟨18283, by norm_num⟩, p := 203387, hp := Block18176.hp203387, r := 87953, t := 138164, hrt := by decide, hc1 := Block18176.hc1203387, hpExp := Block18176.hpExp203387, ht := by decide },
  { original := ⟨18284, by norm_num⟩, p := 203417, hp := Block18176.hp203417, r := 16380, t := 4090, hrt := by decide, hc1 := Block18176.hc1203417, hpExp := Block18176.hpExp203417, ht := by decide },
  { original := ⟨18285, by norm_num⟩, p := 203431, hp := Block18176.hp203431, r := 75710, t := 130528, hrt := by decide, hc1 := Block18176.hc1203431, hpExp := Block18176.hpExp203431, ht := by decide },
  { original := ⟨18286, by norm_num⟩, p := 203431, hp := Block18176.hp203431, r := 94836, t := 69076, hrt := by decide, hc1 := Block18176.hc1203431, hpExp := Block18176.hpExp203431, ht := by decide },
  { original := ⟨18287, by norm_num⟩, p := 203431, hp := Block18176.hp203431, r := 160781, t := 3827, hrt := by decide, hc1 := Block18176.hc1203431, hpExp := Block18176.hpExp203431, ht := by decide },
  { original := ⟨18288, by norm_num⟩, p := 203449, hp := Block18176.hp203449, r := 72426, t := 37014, hrt := by decide, hc1 := Block18176.hc1203449, hpExp := Block18176.hpExp203449, ht := by decide },
  { original := ⟨18289, by norm_num⟩, p := 203549, hp := Block18176.hp203549, r := 57575, t := 14822, hrt := by decide, hc1 := Block18176.hc1203549, hpExp := Block18176.hpExp203549, ht := by decide },
  { original := ⟨18290, by norm_num⟩, p := 203549, hp := Block18176.hp203549, r := 184688, t := 57930, hrt := by decide, hc1 := Block18176.hc1203549, hpExp := Block18176.hpExp203549, ht := by decide },
  { original := ⟨18291, by norm_num⟩, p := 203549, hp := Block18176.hp203549, r := 199426, t := 130797, hrt := by decide, hc1 := Block18176.hc1203549, hpExp := Block18176.hpExp203549, ht := by decide },
  { original := ⟨18292, by norm_num⟩, p := 203563, hp := Block18176.hp203563, r := 202411, t := 88915, hrt := by decide, hc1 := Block18176.hc1203563, hpExp := Block18176.hpExp203563, ht := by decide },
  { original := ⟨18293, by norm_num⟩, p := 203569, hp := Block18176.hp203569, r := 27140, t := 5538, hrt := by decide, hc1 := Block18176.hc1203569, hpExp := Block18176.hpExp203569, ht := by decide },
  { original := ⟨18294, by norm_num⟩, p := 203591, hp := Block18176.hp203591, r := 74688, t := 181350, hrt := by decide, hc1 := Block18176.hc1203591, hpExp := Block18176.hpExp203591, ht := by decide },
  { original := ⟨18295, by norm_num⟩, p := 203617, hp := Block18176.hp203617, r := 166441, t := 89664, hrt := by decide, hc1 := Block18176.hc1203617, hpExp := Block18176.hpExp203617, ht := by decide },
  { original := ⟨18296, by norm_num⟩, p := 203627, hp := Block18176.hp203627, r := 151775, t := 119778, hrt := by decide, hc1 := Block18176.hc1203627, hpExp := Block18176.hpExp203627, ht := by decide },
  { original := ⟨18297, by norm_num⟩, p := 203641, hp := Block18176.hp203641, r := 147658, t := 106786, hrt := by decide, hc1 := Block18176.hc1203641, hpExp := Block18176.hpExp203641, ht := by decide },
  { original := ⟨18298, by norm_num⟩, p := 203653, hp := Block18176.hp203653, r := 133804, t := 126661, hrt := by decide, hc1 := Block18176.hc1203653, hpExp := Block18176.hpExp203653, ht := by decide },
  { original := ⟨18299, by norm_num⟩, p := 203657, hp := Block18176.hp203657, r := 25767, t := 101995, hrt := by decide, hc1 := Block18176.hc1203657, hpExp := Block18176.hpExp203657, ht := by decide },
  { original := ⟨18300, by norm_num⟩, p := 203657, hp := Block18176.hp203657, r := 56368, t := 168228, hrt := by decide, hc1 := Block18176.hc1203657, hpExp := Block18176.hpExp203657, ht := by decide },
  { original := ⟨18301, by norm_num⟩, p := 203657, hp := Block18176.hp203657, r := 73567, t := 137091, hrt := by decide, hc1 := Block18176.hc1203657, hpExp := Block18176.hpExp203657, ht := by decide },
  { original := ⟨18302, by norm_num⟩, p := 203659, hp := Block18176.hp203659, r := 41988, t := 157932, hrt := by decide, hc1 := Block18176.hc1203659, hpExp := Block18176.hpExp203659, ht := by decide },
  { original := ⟨18303, by norm_num⟩, p := 203659, hp := Block18176.hp203659, r := 143837, t := 37738, hrt := by decide, hc1 := Block18176.hc1203659, hpExp := Block18176.hpExp203659, ht := by decide },
  { original := ⟨18304, by norm_num⟩, p := 203659, hp := Block18176.hp203659, r := 197998, t := 7989, hrt := by decide, hc1 := Block18176.hc1203659, hpExp := Block18176.hpExp203659, ht := by decide },
  { original := ⟨18305, by norm_num⟩, p := 203663, hp := Block18176.hp203663, r := 163415, t := 102935, hrt := by decide, hc1 := Block18176.hc1203663, hpExp := Block18176.hpExp203663, ht := by decide },
  { original := ⟨18306, by norm_num⟩, p := 203669, hp := Block18176.hp203669, r := 8675, t := 29299, hrt := by decide, hc1 := Block18176.hc1203669, hpExp := Block18176.hpExp203669, ht := by decide },
  { original := ⟨18307, by norm_num⟩, p := 203761, hp := Block18176.hp203761, r := 109741, t := 171213, hrt := by decide, hc1 := Block18176.hc1203761, hpExp := Block18176.hpExp203761, ht := by decide },
  { original := ⟨18308, by norm_num⟩, p := 203771, hp := Block18176.hp203771, r := 40142, t := 86318, hrt := by decide, hc1 := Block18176.hc1203771, hpExp := Block18176.hpExp203771, ht := by decide },
  { original := ⟨18309, by norm_num⟩, p := 203773, hp := Block18176.hp203773, r := 129922, t := 168855, hrt := by decide, hc1 := Block18176.hc1203773, hpExp := Block18176.hpExp203773, ht := by decide },
  { original := ⟨18310, by norm_num⟩, p := 203789, hp := Block18176.hp203789, r := 3784, t := 11453, hrt := by decide, hc1 := Block18176.hc1203789, hpExp := Block18176.hpExp203789, ht := by decide },
  { original := ⟨18311, by norm_num⟩, p := 203809, hp := Block18176.hp203809, r := 171063, t := 53330, hrt := by decide, hc1 := Block18176.hc1203809, hpExp := Block18176.hpExp203809, ht := by decide },
  { original := ⟨18312, by norm_num⟩, p := 203843, hp := Block18176.hp203843, r := 68950, t := 98988, hrt := by decide, hc1 := Block18176.hc1203843, hpExp := Block18176.hpExp203843, ht := by decide },
  { original := ⟨18313, by norm_num⟩, p := 203843, hp := Block18176.hp203843, r := 167595, t := 112914, hrt := by decide, hc1 := Block18176.hc1203843, hpExp := Block18176.hpExp203843, ht := by decide },
  { original := ⟨18314, by norm_num⟩, p := 203843, hp := Block18176.hp203843, r := 180344, t := 195784, hrt := by decide, hc1 := Block18176.hc1203843, hpExp := Block18176.hpExp203843, ht := by decide },
  { original := ⟨18315, by norm_num⟩, p := 203857, hp := Block18176.hp203857, r := 5920, t := 43869, hrt := by decide, hc1 := Block18176.hc1203857, hpExp := Block18176.hpExp203857, ht := by decide },
  { original := ⟨18316, by norm_num⟩, p := 203857, hp := Block18176.hp203857, r := 71372, t := 153824, hrt := by decide, hc1 := Block18176.hc1203857, hpExp := Block18176.hpExp203857, ht := by decide },
  { original := ⟨18317, by norm_num⟩, p := 203857, hp := Block18176.hp203857, r := 202656, t := 6164, hrt := by decide, hc1 := Block18176.hc1203857, hpExp := Block18176.hpExp203857, ht := by decide },
  { original := ⟨18318, by norm_num⟩, p := 203873, hp := Block18176.hp203873, r := 124670, t := 125992, hrt := by decide, hc1 := Block18176.hc1203873, hpExp := Block18176.hpExp203873, ht := by decide },
  { original := ⟨18319, by norm_num⟩, p := 203897, hp := Block18176.hp203897, r := 151645, t := 186252, hrt := by decide, hc1 := Block18176.hc1203897, hpExp := Block18176.hpExp203897, ht := by decide },
  { original := ⟨18320, by norm_num⟩, p := 203909, hp := Block18176.hp203909, r := 66212, t := 47017, hrt := by decide, hc1 := Block18176.hc1203909, hpExp := Block18176.hpExp203909, ht := by decide },
  { original := ⟨18321, by norm_num⟩, p := 203909, hp := Block18176.hp203909, r := 82896, t := 18283, hrt := by decide, hc1 := Block18176.hc1203909, hpExp := Block18176.hpExp203909, ht := by decide },
  { original := ⟨18322, by norm_num⟩, p := 203909, hp := Block18176.hp203909, r := 151567, t := 138609, hrt := by decide, hc1 := Block18176.hc1203909, hpExp := Block18176.hpExp203909, ht := by decide },
  { original := ⟨18323, by norm_num⟩, p := 203921, hp := Block18176.hp203921, r := 52592, t := 176994, hrt := by decide, hc1 := Block18176.hc1203921, hpExp := Block18176.hpExp203921, ht := by decide },
  { original := ⟨18324, by norm_num⟩, p := 203921, hp := Block18176.hp203921, r := 124322, t := 192696, hrt := by decide, hc1 := Block18176.hc1203921, hpExp := Block18176.hpExp203921, ht := by decide },
  { original := ⟨18325, by norm_num⟩, p := 203921, hp := Block18176.hp203921, r := 155316, t := 38152, hrt := by decide, hc1 := Block18176.hc1203921, hpExp := Block18176.hpExp203921, ht := by decide },
  { original := ⟨18326, by norm_num⟩, p := 203947, hp := Block18176.hp203947, r := 188235, t := 53496, hrt := by decide, hc1 := Block18176.hc1203947, hpExp := Block18176.hpExp203947, ht := by decide },
  { original := ⟨18327, by norm_num⟩, p := 203953, hp := Block18176.hp203953, r := 48131, t := 184140, hrt := by decide, hc1 := Block18176.hc1203953, hpExp := Block18176.hpExp203953, ht := by decide },
  { original := ⟨18328, by norm_num⟩, p := 203971, hp := Block18176.hp203971, r := 39256, t := 7548, hrt := by decide, hc1 := Block18176.hc1203971, hpExp := Block18176.hpExp203971, ht := by decide },
  { original := ⟨18329, by norm_num⟩, p := 203971, hp := Block18176.hp203971, r := 62078, t := 76622, hrt := by decide, hc1 := Block18176.hc1203971, hpExp := Block18176.hpExp203971, ht := by decide },
  { original := ⟨18330, by norm_num⟩, p := 203971, hp := Block18176.hp203971, r := 62749, t := 119801, hrt := by decide, hc1 := Block18176.hc1203971, hpExp := Block18176.hpExp203971, ht := by decide },
  { original := ⟨18331, by norm_num⟩, p := 203977, hp := Block18176.hp203977, r := 81388, t := 84403, hrt := by decide, hc1 := Block18176.hc1203977, hpExp := Block18176.hpExp203977, ht := by decide },
  { original := ⟨18332, by norm_num⟩, p := 203977, hp := Block18176.hp203977, r := 147809, t := 169904, hrt := by decide, hc1 := Block18176.hc1203977, hpExp := Block18176.hpExp203977, ht := by decide },
  { original := ⟨18333, by norm_num⟩, p := 203977, hp := Block18176.hp203977, r := 181927, t := 153647, hrt := by decide, hc1 := Block18176.hc1203977, hpExp := Block18176.hpExp203977, ht := by decide },
  { original := ⟨18334, by norm_num⟩, p := 203989, hp := Block18176.hp203989, r := 65579, t := 33031, hrt := by decide, hc1 := Block18176.hc1203989, hpExp := Block18176.hpExp203989, ht := by decide },
  { original := ⟨18335, by norm_num⟩, p := 204013, hp := Block18176.hp204013, r := 100331, t := 74288, hrt := by decide, hc1 := Block18176.hc1204013, hpExp := Block18176.hpExp204013, ht := by decide },
  { original := ⟨18336, by norm_num⟩, p := 204047, hp := Block18176.hp204047, r := 88098, t := 6143, hrt := by decide, hc1 := Block18176.hc1204047, hpExp := Block18176.hpExp204047, ht := by decide },
  { original := ⟨18337, by norm_num⟩, p := 204059, hp := Block18176.hp204059, r := 56286, t := 191952, hrt := by decide, hc1 := Block18176.hc1204059, hpExp := Block18176.hpExp204059, ht := by decide },
  { original := ⟨18338, by norm_num⟩, p := 204133, hp := Block18176.hp204133, r := 129813, t := 78978, hrt := by decide, hc1 := Block18176.hc1204133, hpExp := Block18176.hpExp204133, ht := by decide },
  { original := ⟨18339, by norm_num⟩, p := 204133, hp := Block18176.hp204133, r := 142486, t := 52831, hrt := by decide, hc1 := Block18176.hc1204133, hpExp := Block18176.hpExp204133, ht := by decide },
  { original := ⟨18340, by norm_num⟩, p := 204133, hp := Block18176.hp204133, r := 153321, t := 72324, hrt := by decide, hc1 := Block18176.hc1204133, hpExp := Block18176.hpExp204133, ht := by decide },
  { original := ⟨18341, by norm_num⟩, p := 204137, hp := Block18176.hp204137, r := 131706, t := 126247, hrt := by decide, hc1 := Block18176.hc1204137, hpExp := Block18176.hpExp204137, ht := by decide },
  { original := ⟨18342, by norm_num⟩, p := 204143, hp := Block18176.hp204143, r := 15486, t := 84637, hrt := by decide, hc1 := Block18176.hc1204143, hpExp := Block18176.hpExp204143, ht := by decide },
  { original := ⟨18343, by norm_num⟩, p := 204151, hp := Block18176.hp204151, r := 67001, t := 76975, hrt := by decide, hc1 := Block18176.hc1204151, hpExp := Block18176.hpExp204151, ht := by decide },
  { original := ⟨18344, by norm_num⟩, p := 204163, hp := Block18176.hp204163, r := 126569, t := 80392, hrt := by decide, hc1 := Block18176.hc1204163, hpExp := Block18176.hpExp204163, ht := by decide },
  { original := ⟨18345, by norm_num⟩, p := 204173, hp := Block18176.hp204173, r := 25257, t := 16679, hrt := by decide, hc1 := Block18176.hc1204173, hpExp := Block18176.hpExp204173, ht := by decide },
  { original := ⟨18346, by norm_num⟩, p := 204233, hp := Block18176.hp204233, r := 120719, t := 115706, hrt := by decide, hc1 := Block18176.hc1204233, hpExp := Block18176.hpExp204233, ht := by decide },
  { original := ⟨18347, by norm_num⟩, p := 204251, hp := Block18176.hp204251, r := 62592, t := 204034, hrt := by decide, hc1 := Block18176.hc1204251, hpExp := Block18176.hpExp204251, ht := by decide },
  { original := ⟨18348, by norm_num⟩, p := 204311, hp := Block18176.hp204311, r := 113652, t := 23921, hrt := by decide, hc1 := Block18176.hc1204311, hpExp := Block18176.hpExp204311, ht := by decide },
  { original := ⟨18349, by norm_num⟩, p := 204319, hp := Block18176.hp204319, r := 68759, t := 51307, hrt := by decide, hc1 := Block18176.hc1204319, hpExp := Block18176.hpExp204319, ht := by decide },
  { original := ⟨18350, by norm_num⟩, p := 204359, hp := Block18176.hp204359, r := 38191, t := 147342, hrt := by decide, hc1 := Block18176.hc1204359, hpExp := Block18176.hpExp204359, ht := by decide },
  { original := ⟨18351, by norm_num⟩, p := 204359, hp := Block18176.hp204359, r := 128846, t := 11137, hrt := by decide, hc1 := Block18176.hc1204359, hpExp := Block18176.hpExp204359, ht := by decide },
  { original := ⟨18352, by norm_num⟩, p := 204359, hp := Block18176.hp204359, r := 138115, t := 45880, hrt := by decide, hc1 := Block18176.hc1204359, hpExp := Block18176.hpExp204359, ht := by decide },
  { original := ⟨18353, by norm_num⟩, p := 204361, hp := Block18176.hp204361, r := 7370, t := 45270, hrt := by decide, hc1 := Block18176.hc1204361, hpExp := Block18176.hpExp204361, ht := by decide },
  { original := ⟨18354, by norm_num⟩, p := 204361, hp := Block18176.hp204361, r := 28458, t := 58409, hrt := by decide, hc1 := Block18176.hc1204361, hpExp := Block18176.hpExp204361, ht := by decide },
  { original := ⟨18355, by norm_num⟩, p := 204361, hp := Block18176.hp204361, r := 194839, t := 100682, hrt := by decide, hc1 := Block18176.hc1204361, hpExp := Block18176.hpExp204361, ht := by decide },
  { original := ⟨18356, by norm_num⟩, p := 204371, hp := Block18176.hp204371, r := 67557, t := 121189, hrt := by decide, hc1 := Block18176.hc1204371, hpExp := Block18176.hpExp204371, ht := by decide },
  { original := ⟨18357, by norm_num⟩, p := 204377, hp := Block18176.hp204377, r := 28147, t := 147144, hrt := by decide, hc1 := Block18176.hc1204377, hpExp := Block18176.hpExp204377, ht := by decide },
  { original := ⟨18358, by norm_num⟩, p := 204377, hp := Block18176.hp204377, r := 54953, t := 199513, hrt := by decide, hc1 := Block18176.hc1204377, hpExp := Block18176.hpExp204377, ht := by decide },
  { original := ⟨18359, by norm_num⟩, p := 204377, hp := Block18176.hp204377, r := 64665, t := 62097, hrt := by decide, hc1 := Block18176.hc1204377, hpExp := Block18176.hpExp204377, ht := by decide },
  { original := ⟨18360, by norm_num⟩, p := 204397, hp := Block18176.hp204397, r := 124300, t := 150741, hrt := by decide, hc1 := Block18176.hc1204397, hpExp := Block18176.hpExp204397, ht := by decide },
  { original := ⟨18361, by norm_num⟩, p := 204427, hp := Block18176.hp204427, r := 72012, t := 176306, hrt := by decide, hc1 := Block18176.hc1204427, hpExp := Block18176.hpExp204427, ht := by decide },
  { original := ⟨18362, by norm_num⟩, p := 204431, hp := Block18176.hp204431, r := 8178, t := 51024, hrt := by decide, hc1 := Block18176.hc1204431, hpExp := Block18176.hpExp204431, ht := by decide },
  { original := ⟨18363, by norm_num⟩, p := 204439, hp := Block18176.hp204439, r := 137169, t := 43949, hrt := by decide, hc1 := Block18176.hc1204439, hpExp := Block18176.hpExp204439, ht := by decide },
  { original := ⟨18364, by norm_num⟩, p := 204461, hp := Block18176.hp204461, r := 177764, t := 102139, hrt := by decide, hc1 := Block18176.hc1204461, hpExp := Block18176.hpExp204461, ht := by decide },
  { original := ⟨18365, by norm_num⟩, p := 204481, hp := Block18176.hp204481, r := 12618, t := 49598, hrt := by decide, hc1 := Block18176.hc1204481, hpExp := Block18176.hpExp204481, ht := by decide },
  { original := ⟨18366, by norm_num⟩, p := 204487, hp := Block18176.hp204487, r := 97954, t := 28085, hrt := by decide, hc1 := Block18176.hc1204487, hpExp := Block18176.hpExp204487, ht := by decide },
  { original := ⟨18367, by norm_num⟩, p := 204509, hp := Block18176.hp204509, r := 24304, t := 122541, hrt := by decide, hc1 := Block18176.hc1204509, hpExp := Block18176.hpExp204509, ht := by decide },
  { original := ⟨18368, by norm_num⟩, p := 204509, hp := Block18176.hp204509, r := 24862, t := 57970, hrt := by decide, hc1 := Block18176.hc1204509, hpExp := Block18176.hpExp204509, ht := by decide },
  { original := ⟨18369, by norm_num⟩, p := 204509, hp := Block18176.hp204509, r := 69604, t := 23998, hrt := by decide, hc1 := Block18176.hc1204509, hpExp := Block18176.hpExp204509, ht := by decide },
  { original := ⟨18370, by norm_num⟩, p := 204517, hp := Block18176.hp204517, r := 46464, t := 180114, hrt := by decide, hc1 := Block18176.hc1204517, hpExp := Block18176.hpExp204517, ht := by decide },
  { original := ⟨18371, by norm_num⟩, p := 204517, hp := Block18176.hp204517, r := 124469, t := 122037, hrt := by decide, hc1 := Block18176.hc1204517, hpExp := Block18176.hpExp204517, ht := by decide },
  { original := ⟨18372, by norm_num⟩, p := 204517, hp := Block18176.hp204517, r := 131494, t := 106883, hrt := by decide, hc1 := Block18176.hc1204517, hpExp := Block18176.hpExp204517, ht := by decide },
  { original := ⟨18373, by norm_num⟩, p := 204557, hp := Block18176.hp204557, r := 57981, t := 21510, hrt := by decide, hc1 := Block18176.hc1204557, hpExp := Block18176.hpExp204557, ht := by decide },
  { original := ⟨18374, by norm_num⟩, p := 204583, hp := Block18176.hp204583, r := 60269, t := 158835, hrt := by decide, hc1 := Block18176.hc1204583, hpExp := Block18176.hpExp204583, ht := by decide },
  { original := ⟨18375, by norm_num⟩, p := 204587, hp := Block18176.hp204587, r := 27534, t := 64092, hrt := by decide, hc1 := Block18176.hc1204587, hpExp := Block18176.hpExp204587, ht := by decide },
  { original := ⟨18376, by norm_num⟩, p := 204587, hp := Block18176.hp204587, r := 89936, t := 155378, hrt := by decide, hc1 := Block18176.hc1204587, hpExp := Block18176.hpExp204587, ht := by decide },
  { original := ⟨18377, by norm_num⟩, p := 204587, hp := Block18176.hp204587, r := 106637, t := 189704, hrt := by decide, hc1 := Block18176.hc1204587, hpExp := Block18176.hpExp204587, ht := by decide },
  { original := ⟨18378, by norm_num⟩, p := 204599, hp := Block18176.hp204599, r := 162941, t := 178239, hrt := by decide, hc1 := Block18176.hc1204599, hpExp := Block18176.hpExp204599, ht := by decide },
  { original := ⟨18379, by norm_num⟩, p := 204601, hp := Block18176.hp204601, r := 67514, t := 62395, hrt := by decide, hc1 := Block18176.hc1204601, hpExp := Block18176.hpExp204601, ht := by decide },
  { original := ⟨18380, by norm_num⟩, p := 204601, hp := Block18176.hp204601, r := 106771, t := 186897, hrt := by decide, hc1 := Block18176.hc1204601, hpExp := Block18176.hpExp204601, ht := by decide },
  { original := ⟨18381, by norm_num⟩, p := 204601, hp := Block18176.hp204601, r := 187274, t := 159910, hrt := by decide, hc1 := Block18176.hc1204601, hpExp := Block18176.hpExp204601, ht := by decide },
  { original := ⟨18382, by norm_num⟩, p := 204613, hp := Block18176.hp204613, r := 38306, t := 153611, hrt := by decide, hc1 := Block18176.hc1204613, hpExp := Block18176.hpExp204613, ht := by decide },
  { original := ⟨18383, by norm_num⟩, p := 204623, hp := Block18176.hp204623, r := 160337, t := 84456, hrt := by decide, hc1 := Block18176.hc1204623, hpExp := Block18176.hpExp204623, ht := by decide },
  { original := ⟨18384, by norm_num⟩, p := 204641, hp := Block18176.hp204641, r := 90955, t := 11579, hrt := by decide, hc1 := Block18176.hc1204641, hpExp := Block18176.hpExp204641, ht := by decide },
  { original := ⟨18385, by norm_num⟩, p := 204667, hp := Block18176.hp204667, r := 136058, t := 199577, hrt := by decide, hc1 := Block18176.hc1204667, hpExp := Block18176.hpExp204667, ht := by decide },
  { original := ⟨18386, by norm_num⟩, p := 204667, hp := Block18176.hp204667, r := 151498, t := 91493, hrt := by decide, hc1 := Block18176.hc1204667, hpExp := Block18176.hpExp204667, ht := by decide },
  { original := ⟨18387, by norm_num⟩, p := 204667, hp := Block18176.hp204667, r := 164610, t := 118264, hrt := by decide, hc1 := Block18176.hc1204667, hpExp := Block18176.hpExp204667, ht := by decide },
  { original := ⟨18388, by norm_num⟩, p := 204679, hp := Block18176.hp204679, r := 103, t := 120581, hrt := by decide, hc1 := Block18176.hc1204679, hpExp := Block18176.hpExp204679, ht := by decide },
  { original := ⟨18389, by norm_num⟩, p := 204749, hp := Block18176.hp204749, r := 76993, t := 166207, hrt := by decide, hc1 := Block18176.hc1204749, hpExp := Block18176.hpExp204749, ht := by decide },
  { original := ⟨18390, by norm_num⟩, p := 204781, hp := Block18176.hp204781, r := 100473, t := 114260, hrt := by decide, hc1 := Block18176.hc1204781, hpExp := Block18176.hpExp204781, ht := by decide },
  { original := ⟨18391, by norm_num⟩, p := 204791, hp := Block18176.hp204791, r := 97225, t := 115066, hrt := by decide, hc1 := Block18176.hc1204791, hpExp := Block18176.hpExp204791, ht := by decide },
  { original := ⟨18392, by norm_num⟩, p := 204793, hp := Block18176.hp204793, r := 14316, t := 38206, hrt := by decide, hc1 := Block18176.hc1204793, hpExp := Block18176.hpExp204793, ht := by decide },
  { original := ⟨18393, by norm_num⟩, p := 204797, hp := Block18176.hp204797, r := 81413, t := 161183, hrt := by decide, hc1 := Block18176.hc1204797, hpExp := Block18176.hpExp204797, ht := by decide },
  { original := ⟨18394, by norm_num⟩, p := 204803, hp := Block18176.hp204803, r := 61499, t := 49289, hrt := by decide, hc1 := Block18176.hc1204803, hpExp := Block18176.hpExp204803, ht := by decide },
  { original := ⟨18395, by norm_num⟩, p := 204821, hp := Block18176.hp204821, r := 8266, t := 201242, hrt := by decide, hc1 := Block18176.hc1204821, hpExp := Block18176.hpExp204821, ht := by decide },
  { original := ⟨18396, by norm_num⟩, p := 204857, hp := Block18176.hp204857, r := 31915, t := 75602, hrt := by decide, hc1 := Block18176.hc1204857, hpExp := Block18176.hpExp204857, ht := by decide },
  { original := ⟨18397, by norm_num⟩, p := 204859, hp := Block18176.hp204859, r := 42848, t := 8373, hrt := by decide, hc1 := Block18176.hc1204859, hpExp := Block18176.hpExp204859, ht := by decide },
  { original := ⟨18398, by norm_num⟩, p := 204859, hp := Block18176.hp204859, r := 137001, t := 54076, hrt := by decide, hc1 := Block18176.hc1204859, hpExp := Block18176.hpExp204859, ht := by decide },
  { original := ⟨18399, by norm_num⟩, p := 204859, hp := Block18176.hp204859, r := 141202, t := 142410, hrt := by decide, hc1 := Block18176.hc1204859, hpExp := Block18176.hpExp204859, ht := by decide },
  { original := ⟨18400, by norm_num⟩, p := 204917, hp := Block18176.hp204917, r := 20451, t := 143873, hrt := by decide, hc1 := Block18176.hc1204917, hpExp := Block18176.hpExp204917, ht := by decide },
  { original := ⟨18401, by norm_num⟩, p := 204923, hp := Block18176.hp204923, r := 144137, t := 111713, hrt := by decide, hc1 := Block18176.hc1204923, hpExp := Block18176.hpExp204923, ht := by decide },
  { original := ⟨18402, by norm_num⟩, p := 204931, hp := Block18176.hp204931, r := 107311, t := 90897, hrt := by decide, hc1 := Block18176.hc1204931, hpExp := Block18176.hpExp204931, ht := by decide },
  { original := ⟨18403, by norm_num⟩, p := 204947, hp := Block18176.hp204947, r := 29529, t := 60285, hrt := by decide, hc1 := Block18176.hc1204947, hpExp := Block18176.hpExp204947, ht := by decide },
  { original := ⟨18404, by norm_num⟩, p := 204947, hp := Block18176.hp204947, r := 73389, t := 27068, hrt := by decide, hc1 := Block18176.hc1204947, hpExp := Block18176.hpExp204947, ht := by decide },
  { original := ⟨18405, by norm_num⟩, p := 204947, hp := Block18176.hp204947, r := 149593, t := 117594, hrt := by decide, hc1 := Block18176.hc1204947, hpExp := Block18176.hpExp204947, ht := by decide },
  { original := ⟨18406, by norm_num⟩, p := 204973, hp := Block18176.hp204973, r := 113263, t := 123691, hrt := by decide, hc1 := Block18176.hc1204973, hpExp := Block18176.hpExp204973, ht := by decide },
  { original := ⟨18407, by norm_num⟩, p := 204979, hp := Block18176.hp204979, r := 7258, t := 70701, hrt := by decide, hc1 := Block18176.hc1204979, hpExp := Block18176.hpExp204979, ht := by decide },
  { original := ⟨18408, by norm_num⟩, p := 204983, hp := Block18176.hp204983, r := 131299, t := 5640, hrt := by decide, hc1 := Block18176.hc1204983, hpExp := Block18176.hpExp204983, ht := by decide },
  { original := ⟨18409, by norm_num⟩, p := 205033, hp := Block18176.hp205033, r := 26500, t := 197412, hrt := by decide, hc1 := Block18176.hc1205033, hpExp := Block18176.hpExp205033, ht := by decide },
  { original := ⟨18410, by norm_num⟩, p := 205033, hp := Block18176.hp205033, r := 74170, t := 62075, hrt := by decide, hc1 := Block18176.hc1205033, hpExp := Block18176.hpExp205033, ht := by decide },
  { original := ⟨18411, by norm_num⟩, p := 205033, hp := Block18176.hp205033, r := 178902, t := 150579, hrt := by decide, hc1 := Block18176.hc1205033, hpExp := Block18176.hpExp205033, ht := by decide },
  { original := ⟨18412, by norm_num⟩, p := 205043, hp := Block18176.hp205043, r := 66171, t := 21798, hrt := by decide, hc1 := Block18176.hc1205043, hpExp := Block18176.hpExp205043, ht := by decide },
  { original := ⟨18413, by norm_num⟩, p := 205063, hp := Block18176.hp205063, r := 68653, t := 104308, hrt := by decide, hc1 := Block18176.hc1205063, hpExp := Block18176.hpExp205063, ht := by decide },
  { original := ⟨18414, by norm_num⟩, p := 205069, hp := Block18176.hp205069, r := 3159, t := 33673, hrt := by decide, hc1 := Block18176.hc1205069, hpExp := Block18176.hpExp205069, ht := by decide },
  { original := ⟨18415, by norm_num⟩, p := 205069, hp := Block18176.hp205069, r := 15343, t := 192471, hrt := by decide, hc1 := Block18176.hc1205069, hpExp := Block18176.hpExp205069, ht := by decide },
  { original := ⟨18416, by norm_num⟩, p := 205069, hp := Block18176.hp205069, r := 151184, t := 183994, hrt := by decide, hc1 := Block18176.hc1205069, hpExp := Block18176.hpExp205069, ht := by decide },
  { original := ⟨18417, by norm_num⟩, p := 205081, hp := Block18176.hp205081, r := 195933, t := 168740, hrt := by decide, hc1 := Block18176.hc1205081, hpExp := Block18176.hpExp205081, ht := by decide },
  { original := ⟨18418, by norm_num⟩, p := 205111, hp := Block18176.hp205111, r := 70790, t := 24098, hrt := by decide, hc1 := Block18176.hc1205111, hpExp := Block18176.hpExp205111, ht := by decide },
  { original := ⟨18419, by norm_num⟩, p := 205129, hp := Block18176.hp205129, r := 102931, t := 58838, hrt := by decide, hc1 := Block18176.hc1205129, hpExp := Block18176.hpExp205129, ht := by decide },
  { original := ⟨18420, by norm_num⟩, p := 205141, hp := Block18176.hp205141, r := 87416, t := 150242, hrt := by decide, hc1 := Block18176.hc1205141, hpExp := Block18176.hpExp205141, ht := by decide },
  { original := ⟨18421, by norm_num⟩, p := 205151, hp := Block18176.hp205151, r := 204873, t := 92358, hrt := by decide, hc1 := Block18176.hc1205151, hpExp := Block18176.hpExp205151, ht := by decide },
  { original := ⟨18422, by norm_num⟩, p := 205187, hp := Block18176.hp205187, r := 89193, t := 188521, hrt := by decide, hc1 := Block18176.hc1205187, hpExp := Block18176.hpExp205187, ht := by decide },
  { original := ⟨18423, by norm_num⟩, p := 205201, hp := Block18176.hp205201, r := 165542, t := 172252, hrt := by decide, hc1 := Block18176.hc1205201, hpExp := Block18176.hpExp205201, ht := by decide },
  { original := ⟨18424, by norm_num⟩, p := 205211, hp := Block18176.hp205211, r := 183936, t := 171680, hrt := by decide, hc1 := Block18176.hc1205211, hpExp := Block18176.hpExp205211, ht := by decide },
  { original := ⟨18425, by norm_num⟩, p := 205223, hp := Block18176.hp205223, r := 63061, t := 95872, hrt := by decide, hc1 := Block18176.hc1205223, hpExp := Block18176.hpExp205223, ht := by decide },
  { original := ⟨18426, by norm_num⟩, p := 205253, hp := Block18176.hp205253, r := 49622, t := 8632, hrt := by decide, hc1 := Block18176.hc1205253, hpExp := Block18176.hpExp205253, ht := by decide },
  { original := ⟨18427, by norm_num⟩, p := 205253, hp := Block18176.hp205253, r := 121614, t := 186826, hrt := by decide, hc1 := Block18176.hc1205253, hpExp := Block18176.hpExp205253, ht := by decide },
  { original := ⟨18428, by norm_num⟩, p := 205253, hp := Block18176.hp205253, r := 177535, t := 9795, hrt := by decide, hc1 := Block18176.hc1205253, hpExp := Block18176.hpExp205253, ht := by decide },
  { original := ⟨18429, by norm_num⟩, p := 205267, hp := Block18176.hp205267, r := 72513, t := 33892, hrt := by decide, hc1 := Block18176.hc1205267, hpExp := Block18176.hpExp205267, ht := by decide },
  { original := ⟨18430, by norm_num⟩, p := 205267, hp := Block18176.hp205267, r := 90160, t := 23654, hrt := by decide, hc1 := Block18176.hc1205267, hpExp := Block18176.hpExp205267, ht := by decide },
  { original := ⟨18431, by norm_num⟩, p := 205267, hp := Block18176.hp205267, r := 185372, t := 147721, hrt := by decide, hc1 := Block18176.hc1205267, hpExp := Block18176.hpExp205267, ht := by decide },
  { original := ⟨18432, by norm_num⟩, p := 205297, hp := Block18176.hp205297, r := 20111, t := 48184, hrt := by decide, hc1 := Block18176.hc1205297, hpExp := Block18176.hpExp205297, ht := by decide },
  { original := ⟨18433, by norm_num⟩, p := 205297, hp := Block18176.hp205297, r := 20615, t := 180065, hrt := by decide, hc1 := Block18176.hc1205297, hpExp := Block18176.hpExp205297, ht := by decide },
  { original := ⟨18434, by norm_num⟩, p := 205297, hp := Block18176.hp205297, r := 92007, t := 182345, hrt := by decide, hc1 := Block18176.hc1205297, hpExp := Block18176.hpExp205297, ht := by decide },
  { original := ⟨18435, by norm_num⟩, p := 205307, hp := Block18176.hp205307, r := 54882, t := 146691, hrt := by decide, hc1 := Block18176.hc1205307, hpExp := Block18176.hpExp205307, ht := by decide },
  { original := ⟨18436, by norm_num⟩, p := 205319, hp := Block18176.hp205319, r := 116252, t := 124876, hrt := by decide, hc1 := Block18176.hc1205319, hpExp := Block18176.hpExp205319, ht := by decide },
  { original := ⟨18437, by norm_num⟩, p := 205319, hp := Block18176.hp205319, r := 151300, t := 84538, hrt := by decide, hc1 := Block18176.hc1205319, hpExp := Block18176.hpExp205319, ht := by decide },
  { original := ⟨18438, by norm_num⟩, p := 205319, hp := Block18176.hp205319, r := 191336, t := 201224, hrt := by decide, hc1 := Block18176.hc1205319, hpExp := Block18176.hpExp205319, ht := by decide },
  { original := ⟨18439, by norm_num⟩, p := 205339, hp := Block18176.hp205339, r := 198519, t := 165101, hrt := by decide, hc1 := Block18176.hc1205339, hpExp := Block18176.hpExp205339, ht := by decide },
  { original := ⟨18440, by norm_num⟩, p := 205397, hp := Block18176.hp205397, r := 204655, t := 70311, hrt := by decide, hc1 := Block18176.hc1205397, hpExp := Block18176.hpExp205397, ht := by decide },
  { original := ⟨18441, by norm_num⟩, p := 205421, hp := Block18176.hp205421, r := 64860, t := 182287, hrt := by decide, hc1 := Block18176.hc1205421, hpExp := Block18176.hpExp205421, ht := by decide },
  { original := ⟨18442, by norm_num⟩, p := 205423, hp := Block18176.hp205423, r := 109035, t := 111075, hrt := by decide, hc1 := Block18176.hc1205423, hpExp := Block18176.hpExp205423, ht := by decide },
  { original := ⟨18443, by norm_num⟩, p := 205427, hp := Block18176.hp205427, r := 36505, t := 80324, hrt := by decide, hc1 := Block18176.hc1205427, hpExp := Block18176.hpExp205427, ht := by decide },
  { original := ⟨18444, by norm_num⟩, p := 205427, hp := Block18176.hp205427, r := 62116, t := 149696, hrt := by decide, hc1 := Block18176.hc1205427, hpExp := Block18176.hpExp205427, ht := by decide },
  { original := ⟨18445, by norm_num⟩, p := 205427, hp := Block18176.hp205427, r := 143562, t := 180834, hrt := by decide, hc1 := Block18176.hc1205427, hpExp := Block18176.hpExp205427, ht := by decide },
  { original := ⟨18446, by norm_num⟩, p := 205441, hp := Block18176.hp205441, r := 192317, t := 93594, hrt := by decide, hc1 := Block18176.hc1205441, hpExp := Block18176.hpExp205441, ht := by decide },
  { original := ⟨18447, by norm_num⟩, p := 205453, hp := Block18176.hp205453, r := 118514, t := 117555, hrt := by decide, hc1 := Block18176.hc1205453, hpExp := Block18176.hpExp205453, ht := by decide },
  { original := ⟨18448, by norm_num⟩, p := 205463, hp := Block18176.hp205463, r := 77520, t := 137730, hrt := by decide, hc1 := Block18176.hc1205463, hpExp := Block18176.hpExp205463, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime18176 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert18176 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert18176_original : CertSeq 18176 cert18176 := by intro i; fin_cases i <;> rfl

theorem cert18176_rawRoot (i : Fin 256) : rawEval (cert18176 i).p (cert18176 i).r = 0 := by
  exact cert_rawRoot (cert18176 i)

@[simp] theorem prime18176_absNorm (i : Fin 256) :
    (prime18176 i).asIdeal.absNorm = (cert18176 i).p := by
  simp [prime18176]

@[simp] theorem prime18176_inertiaDeg (i : Fin 256) :
    (prime18176 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime18176]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert18176_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert18176_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime18176_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime18176_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
