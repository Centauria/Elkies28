import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block56064
theorem hp696079 : Nat.Prime 696079 := by norm_num
theorem hc1696079 : (K28Cubic.c1 : ZMod 696079) ≠ 0 := by decide
theorem hpExp696079 : ¬ 696079 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 696079 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp696083 : Nat.Prime 696083 := by norm_num
theorem hc1696083 : (K28Cubic.c1 : ZMod 696083) ≠ 0 := by decide
theorem hpExp696083 : ¬ 696083 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 696083 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp696107 : Nat.Prime 696107 := by norm_num
theorem hc1696107 : (K28Cubic.c1 : ZMod 696107) ≠ 0 := by decide
theorem hpExp696107 : ¬ 696107 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 696107 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp696119 : Nat.Prime 696119 := by norm_num
theorem hc1696119 : (K28Cubic.c1 : ZMod 696119) ≠ 0 := by decide
theorem hpExp696119 : ¬ 696119 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 696119 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp696181 : Nat.Prime 696181 := by norm_num
theorem hc1696181 : (K28Cubic.c1 : ZMod 696181) ≠ 0 := by decide
theorem hpExp696181 : ¬ 696181 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 696181 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp696257 : Nat.Prime 696257 := by norm_num
theorem hc1696257 : (K28Cubic.c1 : ZMod 696257) ≠ 0 := by decide
theorem hpExp696257 : ¬ 696257 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 696257 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp696271 : Nat.Prime 696271 := by norm_num
theorem hc1696271 : (K28Cubic.c1 : ZMod 696271) ≠ 0 := by decide
theorem hpExp696271 : ¬ 696271 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 696271 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp696317 : Nat.Prime 696317 := by norm_num
theorem hc1696317 : (K28Cubic.c1 : ZMod 696317) ≠ 0 := by decide
theorem hpExp696317 : ¬ 696317 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 696317 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp696343 : Nat.Prime 696343 := by norm_num
theorem hc1696343 : (K28Cubic.c1 : ZMod 696343) ≠ 0 := by decide
theorem hpExp696343 : ¬ 696343 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 696343 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp696359 : Nat.Prime 696359 := by norm_num
theorem hc1696359 : (K28Cubic.c1 : ZMod 696359) ≠ 0 := by decide
theorem hpExp696359 : ¬ 696359 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 696359 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp696361 : Nat.Prime 696361 := by norm_num
theorem hc1696361 : (K28Cubic.c1 : ZMod 696361) ≠ 0 := by decide
theorem hpExp696361 : ¬ 696361 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 696361 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp696403 : Nat.Prime 696403 := by norm_num
theorem hc1696403 : (K28Cubic.c1 : ZMod 696403) ≠ 0 := by decide
theorem hpExp696403 : ¬ 696403 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 696403 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp696427 : Nat.Prime 696427 := by norm_num
theorem hc1696427 : (K28Cubic.c1 : ZMod 696427) ≠ 0 := by decide
theorem hpExp696427 : ¬ 696427 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 696427 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp696433 : Nat.Prime 696433 := by norm_num
theorem hc1696433 : (K28Cubic.c1 : ZMod 696433) ≠ 0 := by decide
theorem hpExp696433 : ¬ 696433 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 696433 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp696457 : Nat.Prime 696457 := by norm_num
theorem hc1696457 : (K28Cubic.c1 : ZMod 696457) ≠ 0 := by decide
theorem hpExp696457 : ¬ 696457 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 696457 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp696481 : Nat.Prime 696481 := by norm_num
theorem hc1696481 : (K28Cubic.c1 : ZMod 696481) ≠ 0 := by decide
theorem hpExp696481 : ¬ 696481 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 696481 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp696497 : Nat.Prime 696497 := by norm_num
theorem hc1696497 : (K28Cubic.c1 : ZMod 696497) ≠ 0 := by decide
theorem hpExp696497 : ¬ 696497 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 696497 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp696517 : Nat.Prime 696517 := by norm_num
theorem hc1696517 : (K28Cubic.c1 : ZMod 696517) ≠ 0 := by decide
theorem hpExp696517 : ¬ 696517 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 696517 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp696523 : Nat.Prime 696523 := by norm_num
theorem hc1696523 : (K28Cubic.c1 : ZMod 696523) ≠ 0 := by decide
theorem hpExp696523 : ¬ 696523 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 696523 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp696569 : Nat.Prime 696569 := by norm_num
theorem hc1696569 : (K28Cubic.c1 : ZMod 696569) ≠ 0 := by decide
theorem hpExp696569 : ¬ 696569 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 696569 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp696607 : Nat.Prime 696607 := by norm_num
theorem hc1696607 : (K28Cubic.c1 : ZMod 696607) ≠ 0 := by decide
theorem hpExp696607 : ¬ 696607 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 696607 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp696623 : Nat.Prime 696623 := by norm_num
theorem hc1696623 : (K28Cubic.c1 : ZMod 696623) ≠ 0 := by decide
theorem hpExp696623 : ¬ 696623 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 696623 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp696629 : Nat.Prime 696629 := by norm_num
theorem hc1696629 : (K28Cubic.c1 : ZMod 696629) ≠ 0 := by decide
theorem hpExp696629 : ¬ 696629 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 696629 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp696653 : Nat.Prime 696653 := by norm_num
theorem hc1696653 : (K28Cubic.c1 : ZMod 696653) ≠ 0 := by decide
theorem hpExp696653 : ¬ 696653 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 696653 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp696679 : Nat.Prime 696679 := by norm_num
theorem hc1696679 : (K28Cubic.c1 : ZMod 696679) ≠ 0 := by decide
theorem hpExp696679 : ¬ 696679 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 696679 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp696721 : Nat.Prime 696721 := by norm_num
theorem hc1696721 : (K28Cubic.c1 : ZMod 696721) ≠ 0 := by decide
theorem hpExp696721 : ¬ 696721 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 696721 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp696737 : Nat.Prime 696737 := by norm_num
theorem hc1696737 : (K28Cubic.c1 : ZMod 696737) ≠ 0 := by decide
theorem hpExp696737 : ¬ 696737 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 696737 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp696743 : Nat.Prime 696743 := by norm_num
theorem hc1696743 : (K28Cubic.c1 : ZMod 696743) ≠ 0 := by decide
theorem hpExp696743 : ¬ 696743 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 696743 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp696757 : Nat.Prime 696757 := by norm_num
theorem hc1696757 : (K28Cubic.c1 : ZMod 696757) ≠ 0 := by decide
theorem hpExp696757 : ¬ 696757 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 696757 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp696809 : Nat.Prime 696809 := by norm_num
theorem hc1696809 : (K28Cubic.c1 : ZMod 696809) ≠ 0 := by decide
theorem hpExp696809 : ¬ 696809 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 696809 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp696811 : Nat.Prime 696811 := by norm_num
theorem hc1696811 : (K28Cubic.c1 : ZMod 696811) ≠ 0 := by decide
theorem hpExp696811 : ¬ 696811 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 696811 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp696827 : Nat.Prime 696827 := by norm_num
theorem hc1696827 : (K28Cubic.c1 : ZMod 696827) ≠ 0 := by decide
theorem hpExp696827 : ¬ 696827 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 696827 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp696833 : Nat.Prime 696833 := by norm_num
theorem hc1696833 : (K28Cubic.c1 : ZMod 696833) ≠ 0 := by decide
theorem hpExp696833 : ¬ 696833 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 696833 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp696851 : Nat.Prime 696851 := by norm_num
theorem hc1696851 : (K28Cubic.c1 : ZMod 696851) ≠ 0 := by decide
theorem hpExp696851 : ¬ 696851 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 696851 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp696853 : Nat.Prime 696853 := by norm_num
theorem hc1696853 : (K28Cubic.c1 : ZMod 696853) ≠ 0 := by decide
theorem hpExp696853 : ¬ 696853 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 696853 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp696889 : Nat.Prime 696889 := by norm_num
theorem hc1696889 : (K28Cubic.c1 : ZMod 696889) ≠ 0 := by decide
theorem hpExp696889 : ¬ 696889 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 696889 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp696893 : Nat.Prime 696893 := by norm_num
theorem hc1696893 : (K28Cubic.c1 : ZMod 696893) ≠ 0 := by decide
theorem hpExp696893 : ¬ 696893 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 696893 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp696929 : Nat.Prime 696929 := by norm_num
theorem hc1696929 : (K28Cubic.c1 : ZMod 696929) ≠ 0 := by decide
theorem hpExp696929 : ¬ 696929 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 696929 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp696937 : Nat.Prime 696937 := by norm_num
theorem hc1696937 : (K28Cubic.c1 : ZMod 696937) ≠ 0 := by decide
theorem hpExp696937 : ¬ 696937 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 696937 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp696961 : Nat.Prime 696961 := by norm_num
theorem hc1696961 : (K28Cubic.c1 : ZMod 696961) ≠ 0 := by decide
theorem hpExp696961 : ¬ 696961 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 696961 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp696989 : Nat.Prime 696989 := by norm_num
theorem hc1696989 : (K28Cubic.c1 : ZMod 696989) ≠ 0 := by decide
theorem hpExp696989 : ¬ 696989 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 696989 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp696991 : Nat.Prime 696991 := by norm_num
theorem hc1696991 : (K28Cubic.c1 : ZMod 696991) ≠ 0 := by decide
theorem hpExp696991 : ¬ 696991 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 696991 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp697013 : Nat.Prime 697013 := by norm_num
theorem hc1697013 : (K28Cubic.c1 : ZMod 697013) ≠ 0 := by decide
theorem hpExp697013 : ¬ 697013 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 697013 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp697019 : Nat.Prime 697019 := by norm_num
theorem hc1697019 : (K28Cubic.c1 : ZMod 697019) ≠ 0 := by decide
theorem hpExp697019 : ¬ 697019 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 697019 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp697033 : Nat.Prime 697033 := by norm_num
theorem hc1697033 : (K28Cubic.c1 : ZMod 697033) ≠ 0 := by decide
theorem hpExp697033 : ¬ 697033 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 697033 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp697049 : Nat.Prime 697049 := by norm_num
theorem hc1697049 : (K28Cubic.c1 : ZMod 697049) ≠ 0 := by decide
theorem hpExp697049 : ¬ 697049 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 697049 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp697063 : Nat.Prime 697063 := by norm_num
theorem hc1697063 : (K28Cubic.c1 : ZMod 697063) ≠ 0 := by decide
theorem hpExp697063 : ¬ 697063 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 697063 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp697069 : Nat.Prime 697069 := by norm_num
theorem hc1697069 : (K28Cubic.c1 : ZMod 697069) ≠ 0 := by decide
theorem hpExp697069 : ¬ 697069 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 697069 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp697079 : Nat.Prime 697079 := by norm_num
theorem hc1697079 : (K28Cubic.c1 : ZMod 697079) ≠ 0 := by decide
theorem hpExp697079 : ¬ 697079 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 697079 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp697087 : Nat.Prime 697087 := by norm_num
theorem hc1697087 : (K28Cubic.c1 : ZMod 697087) ≠ 0 := by decide
theorem hpExp697087 : ¬ 697087 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 697087 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp697093 : Nat.Prime 697093 := by norm_num
theorem hc1697093 : (K28Cubic.c1 : ZMod 697093) ≠ 0 := by decide
theorem hpExp697093 : ¬ 697093 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 697093 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp697111 : Nat.Prime 697111 := by norm_num
theorem hc1697111 : (K28Cubic.c1 : ZMod 697111) ≠ 0 := by decide
theorem hpExp697111 : ¬ 697111 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 697111 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp697121 : Nat.Prime 697121 := by norm_num
theorem hc1697121 : (K28Cubic.c1 : ZMod 697121) ≠ 0 := by decide
theorem hpExp697121 : ¬ 697121 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 697121 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp697133 : Nat.Prime 697133 := by norm_num
theorem hc1697133 : (K28Cubic.c1 : ZMod 697133) ≠ 0 := by decide
theorem hpExp697133 : ¬ 697133 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 697133 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp697217 : Nat.Prime 697217 := by norm_num
theorem hc1697217 : (K28Cubic.c1 : ZMod 697217) ≠ 0 := by decide
theorem hpExp697217 : ¬ 697217 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 697217 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp697261 : Nat.Prime 697261 := by norm_num
theorem hc1697261 : (K28Cubic.c1 : ZMod 697261) ≠ 0 := by decide
theorem hpExp697261 : ¬ 697261 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 697261 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp697267 : Nat.Prime 697267 := by norm_num
theorem hc1697267 : (K28Cubic.c1 : ZMod 697267) ≠ 0 := by decide
theorem hpExp697267 : ¬ 697267 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 697267 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp697303 : Nat.Prime 697303 := by norm_num
theorem hc1697303 : (K28Cubic.c1 : ZMod 697303) ≠ 0 := by decide
theorem hpExp697303 : ¬ 697303 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 697303 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp697327 : Nat.Prime 697327 := by norm_num
theorem hc1697327 : (K28Cubic.c1 : ZMod 697327) ≠ 0 := by decide
theorem hpExp697327 : ¬ 697327 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 697327 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp697351 : Nat.Prime 697351 := by norm_num
theorem hc1697351 : (K28Cubic.c1 : ZMod 697351) ≠ 0 := by decide
theorem hpExp697351 : ¬ 697351 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 697351 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp697373 : Nat.Prime 697373 := by norm_num
theorem hc1697373 : (K28Cubic.c1 : ZMod 697373) ≠ 0 := by decide
theorem hpExp697373 : ¬ 697373 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 697373 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp697379 : Nat.Prime 697379 := by norm_num
theorem hc1697379 : (K28Cubic.c1 : ZMod 697379) ≠ 0 := by decide
theorem hpExp697379 : ¬ 697379 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 697379 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp697381 : Nat.Prime 697381 := by norm_num
theorem hc1697381 : (K28Cubic.c1 : ZMod 697381) ≠ 0 := by decide
theorem hpExp697381 : ¬ 697381 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 697381 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp697409 : Nat.Prime 697409 := by norm_num
theorem hc1697409 : (K28Cubic.c1 : ZMod 697409) ≠ 0 := by decide
theorem hpExp697409 : ¬ 697409 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 697409 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp697441 : Nat.Prime 697441 := by norm_num
theorem hc1697441 : (K28Cubic.c1 : ZMod 697441) ≠ 0 := by decide
theorem hpExp697441 : ¬ 697441 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 697441 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp697447 : Nat.Prime 697447 := by norm_num
theorem hc1697447 : (K28Cubic.c1 : ZMod 697447) ≠ 0 := by decide
theorem hpExp697447 : ¬ 697447 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 697447 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp697457 : Nat.Prime 697457 := by norm_num
theorem hc1697457 : (K28Cubic.c1 : ZMod 697457) ≠ 0 := by decide
theorem hpExp697457 : ¬ 697457 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 697457 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp697507 : Nat.Prime 697507 := by norm_num
theorem hc1697507 : (K28Cubic.c1 : ZMod 697507) ≠ 0 := by decide
theorem hpExp697507 : ¬ 697507 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 697507 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp697511 : Nat.Prime 697511 := by norm_num
theorem hc1697511 : (K28Cubic.c1 : ZMod 697511) ≠ 0 := by decide
theorem hpExp697511 : ¬ 697511 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 697511 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp697513 : Nat.Prime 697513 := by norm_num
theorem hc1697513 : (K28Cubic.c1 : ZMod 697513) ≠ 0 := by decide
theorem hpExp697513 : ¬ 697513 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 697513 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp697519 : Nat.Prime 697519 := by norm_num
theorem hc1697519 : (K28Cubic.c1 : ZMod 697519) ≠ 0 := by decide
theorem hpExp697519 : ¬ 697519 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 697519 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp697523 : Nat.Prime 697523 := by norm_num
theorem hc1697523 : (K28Cubic.c1 : ZMod 697523) ≠ 0 := by decide
theorem hpExp697523 : ¬ 697523 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 697523 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp697553 : Nat.Prime 697553 := by norm_num
theorem hc1697553 : (K28Cubic.c1 : ZMod 697553) ≠ 0 := by decide
theorem hpExp697553 : ¬ 697553 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 697553 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp697591 : Nat.Prime 697591 := by norm_num
theorem hc1697591 : (K28Cubic.c1 : ZMod 697591) ≠ 0 := by decide
theorem hpExp697591 : ¬ 697591 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 697591 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp697601 : Nat.Prime 697601 := by norm_num
theorem hc1697601 : (K28Cubic.c1 : ZMod 697601) ≠ 0 := by decide
theorem hpExp697601 : ¬ 697601 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 697601 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp697603 : Nat.Prime 697603 := by norm_num
theorem hc1697603 : (K28Cubic.c1 : ZMod 697603) ≠ 0 := by decide
theorem hpExp697603 : ¬ 697603 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 697603 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp697643 : Nat.Prime 697643 := by norm_num
theorem hc1697643 : (K28Cubic.c1 : ZMod 697643) ≠ 0 := by decide
theorem hpExp697643 : ¬ 697643 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 697643 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp697681 : Nat.Prime 697681 := by norm_num
theorem hc1697681 : (K28Cubic.c1 : ZMod 697681) ≠ 0 := by decide
theorem hpExp697681 : ¬ 697681 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 697681 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp697691 : Nat.Prime 697691 := by norm_num
theorem hc1697691 : (K28Cubic.c1 : ZMod 697691) ≠ 0 := by decide
theorem hpExp697691 : ¬ 697691 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 697691 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp697727 : Nat.Prime 697727 := by norm_num
theorem hc1697727 : (K28Cubic.c1 : ZMod 697727) ≠ 0 := by decide
theorem hpExp697727 : ¬ 697727 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 697727 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp697729 : Nat.Prime 697729 := by norm_num
theorem hc1697729 : (K28Cubic.c1 : ZMod 697729) ≠ 0 := by decide
theorem hpExp697729 : ¬ 697729 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 697729 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp697757 : Nat.Prime 697757 := by norm_num
theorem hc1697757 : (K28Cubic.c1 : ZMod 697757) ≠ 0 := by decide
theorem hpExp697757 : ¬ 697757 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 697757 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp697877 : Nat.Prime 697877 := by norm_num
theorem hc1697877 : (K28Cubic.c1 : ZMod 697877) ≠ 0 := by decide
theorem hpExp697877 : ¬ 697877 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 697877 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp697891 : Nat.Prime 697891 := by norm_num
theorem hc1697891 : (K28Cubic.c1 : ZMod 697891) ≠ 0 := by decide
theorem hpExp697891 : ¬ 697891 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 697891 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp697909 : Nat.Prime 697909 := by norm_num
theorem hc1697909 : (K28Cubic.c1 : ZMod 697909) ≠ 0 := by decide
theorem hpExp697909 : ¬ 697909 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 697909 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp697913 : Nat.Prime 697913 := by norm_num
theorem hc1697913 : (K28Cubic.c1 : ZMod 697913) ≠ 0 := by decide
theorem hpExp697913 : ¬ 697913 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 697913 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp697937 : Nat.Prime 697937 := by norm_num
theorem hc1697937 : (K28Cubic.c1 : ZMod 697937) ≠ 0 := by decide
theorem hpExp697937 : ¬ 697937 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 697937 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp697951 : Nat.Prime 697951 := by norm_num
theorem hc1697951 : (K28Cubic.c1 : ZMod 697951) ≠ 0 := by decide
theorem hpExp697951 : ¬ 697951 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 697951 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp697967 : Nat.Prime 697967 := by norm_num
theorem hc1697967 : (K28Cubic.c1 : ZMod 697967) ≠ 0 := by decide
theorem hpExp697967 : ¬ 697967 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 697967 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp697993 : Nat.Prime 697993 := by norm_num
theorem hc1697993 : (K28Cubic.c1 : ZMod 697993) ≠ 0 := by decide
theorem hpExp697993 : ¬ 697993 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 697993 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp698017 : Nat.Prime 698017 := by norm_num
theorem hc1698017 : (K28Cubic.c1 : ZMod 698017) ≠ 0 := by decide
theorem hpExp698017 : ¬ 698017 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 698017 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp698021 : Nat.Prime 698021 := by norm_num
theorem hc1698021 : (K28Cubic.c1 : ZMod 698021) ≠ 0 := by decide
theorem hpExp698021 : ¬ 698021 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 698021 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp698039 : Nat.Prime 698039 := by norm_num
theorem hc1698039 : (K28Cubic.c1 : ZMod 698039) ≠ 0 := by decide
theorem hpExp698039 : ¬ 698039 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 698039 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp698053 : Nat.Prime 698053 := by norm_num
theorem hc1698053 : (K28Cubic.c1 : ZMod 698053) ≠ 0 := by decide
theorem hpExp698053 : ¬ 698053 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 698053 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp698077 : Nat.Prime 698077 := by norm_num
theorem hc1698077 : (K28Cubic.c1 : ZMod 698077) ≠ 0 := by decide
theorem hpExp698077 : ¬ 698077 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 698077 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp698083 : Nat.Prime 698083 := by norm_num
theorem hc1698083 : (K28Cubic.c1 : ZMod 698083) ≠ 0 := by decide
theorem hpExp698083 : ¬ 698083 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 698083 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp698111 : Nat.Prime 698111 := by norm_num
theorem hc1698111 : (K28Cubic.c1 : ZMod 698111) ≠ 0 := by decide
theorem hpExp698111 : ¬ 698111 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 698111 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp698183 : Nat.Prime 698183 := by norm_num
theorem hc1698183 : (K28Cubic.c1 : ZMod 698183) ≠ 0 := by decide
theorem hpExp698183 : ¬ 698183 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 698183 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp698239 : Nat.Prime 698239 := by norm_num
theorem hc1698239 : (K28Cubic.c1 : ZMod 698239) ≠ 0 := by decide
theorem hpExp698239 : ¬ 698239 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 698239 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp698249 : Nat.Prime 698249 := by norm_num
theorem hc1698249 : (K28Cubic.c1 : ZMod 698249) ≠ 0 := by decide
theorem hpExp698249 : ¬ 698249 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 698249 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp698251 : Nat.Prime 698251 := by norm_num
theorem hc1698251 : (K28Cubic.c1 : ZMod 698251) ≠ 0 := by decide
theorem hpExp698251 : ¬ 698251 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 698251 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp698261 : Nat.Prime 698261 := by norm_num
theorem hc1698261 : (K28Cubic.c1 : ZMod 698261) ≠ 0 := by decide
theorem hpExp698261 : ¬ 698261 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 698261 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp698273 : Nat.Prime 698273 := by norm_num
theorem hc1698273 : (K28Cubic.c1 : ZMod 698273) ≠ 0 := by decide
theorem hpExp698273 : ¬ 698273 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 698273 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp698287 : Nat.Prime 698287 := by norm_num
theorem hc1698287 : (K28Cubic.c1 : ZMod 698287) ≠ 0 := by decide
theorem hpExp698287 : ¬ 698287 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 698287 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp698293 : Nat.Prime 698293 := by norm_num
theorem hc1698293 : (K28Cubic.c1 : ZMod 698293) ≠ 0 := by decide
theorem hpExp698293 : ¬ 698293 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 698293 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp698311 : Nat.Prime 698311 := by norm_num
theorem hc1698311 : (K28Cubic.c1 : ZMod 698311) ≠ 0 := by decide
theorem hpExp698311 : ¬ 698311 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 698311 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp698393 : Nat.Prime 698393 := by norm_num
theorem hc1698393 : (K28Cubic.c1 : ZMod 698393) ≠ 0 := by decide
theorem hpExp698393 : ¬ 698393 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 698393 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp698413 : Nat.Prime 698413 := by norm_num
theorem hc1698413 : (K28Cubic.c1 : ZMod 698413) ≠ 0 := by decide
theorem hpExp698413 : ¬ 698413 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 698413 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp698417 : Nat.Prime 698417 := by norm_num
theorem hc1698417 : (K28Cubic.c1 : ZMod 698417) ≠ 0 := by decide
theorem hpExp698417 : ¬ 698417 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 698417 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp698419 : Nat.Prime 698419 := by norm_num
theorem hc1698419 : (K28Cubic.c1 : ZMod 698419) ≠ 0 := by decide
theorem hpExp698419 : ¬ 698419 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 698419 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp698447 : Nat.Prime 698447 := by norm_num
theorem hc1698447 : (K28Cubic.c1 : ZMod 698447) ≠ 0 := by decide
theorem hpExp698447 : ¬ 698447 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 698447 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp698483 : Nat.Prime 698483 := by norm_num
theorem hc1698483 : (K28Cubic.c1 : ZMod 698483) ≠ 0 := by decide
theorem hpExp698483 : ¬ 698483 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 698483 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp698491 : Nat.Prime 698491 := by norm_num
theorem hc1698491 : (K28Cubic.c1 : ZMod 698491) ≠ 0 := by decide
theorem hpExp698491 : ¬ 698491 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 698491 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp698507 : Nat.Prime 698507 := by norm_num
theorem hc1698507 : (K28Cubic.c1 : ZMod 698507) ≠ 0 := by decide
theorem hpExp698507 : ¬ 698507 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 698507 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp698521 : Nat.Prime 698521 := by norm_num
theorem hc1698521 : (K28Cubic.c1 : ZMod 698521) ≠ 0 := by decide
theorem hpExp698521 : ¬ 698521 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 698521 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp698531 : Nat.Prime 698531 := by norm_num
theorem hc1698531 : (K28Cubic.c1 : ZMod 698531) ≠ 0 := by decide
theorem hpExp698531 : ¬ 698531 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 698531 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp698539 : Nat.Prime 698539 := by norm_num
theorem hc1698539 : (K28Cubic.c1 : ZMod 698539) ≠ 0 := by decide
theorem hpExp698539 : ¬ 698539 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 698539 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp698567 : Nat.Prime 698567 := by norm_num
theorem hc1698567 : (K28Cubic.c1 : ZMod 698567) ≠ 0 := by decide
theorem hpExp698567 : ¬ 698567 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 698567 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp698641 : Nat.Prime 698641 := by norm_num
theorem hc1698641 : (K28Cubic.c1 : ZMod 698641) ≠ 0 := by decide
theorem hpExp698641 : ¬ 698641 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 698641 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp698653 : Nat.Prime 698653 := by norm_num
theorem hc1698653 : (K28Cubic.c1 : ZMod 698653) ≠ 0 := by decide
theorem hpExp698653 : ¬ 698653 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 698653 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp698701 : Nat.Prime 698701 := by norm_num
theorem hc1698701 : (K28Cubic.c1 : ZMod 698701) ≠ 0 := by decide
theorem hpExp698701 : ¬ 698701 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 698701 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp698713 : Nat.Prime 698713 := by norm_num
theorem hc1698713 : (K28Cubic.c1 : ZMod 698713) ≠ 0 := by decide
theorem hpExp698713 : ¬ 698713 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 698713 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp698723 : Nat.Prime 698723 := by norm_num
theorem hc1698723 : (K28Cubic.c1 : ZMod 698723) ≠ 0 := by decide
theorem hpExp698723 : ¬ 698723 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 698723 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp698729 : Nat.Prime 698729 := by norm_num
theorem hc1698729 : (K28Cubic.c1 : ZMod 698729) ≠ 0 := by decide
theorem hpExp698729 : ¬ 698729 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 698729 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp698773 : Nat.Prime 698773 := by norm_num
theorem hc1698773 : (K28Cubic.c1 : ZMod 698773) ≠ 0 := by decide
theorem hpExp698773 : ¬ 698773 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 698773 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp698779 : Nat.Prime 698779 := by norm_num
theorem hc1698779 : (K28Cubic.c1 : ZMod 698779) ≠ 0 := by decide
theorem hpExp698779 : ¬ 698779 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 698779 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp698821 : Nat.Prime 698821 := by norm_num
theorem hc1698821 : (K28Cubic.c1 : ZMod 698821) ≠ 0 := by decide
theorem hpExp698821 : ¬ 698821 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 698821 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp698827 : Nat.Prime 698827 := by norm_num
theorem hc1698827 : (K28Cubic.c1 : ZMod 698827) ≠ 0 := by decide
theorem hpExp698827 : ¬ 698827 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 698827 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp698849 : Nat.Prime 698849 := by norm_num
theorem hc1698849 : (K28Cubic.c1 : ZMod 698849) ≠ 0 := by decide
theorem hpExp698849 : ¬ 698849 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 698849 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp698891 : Nat.Prime 698891 := by norm_num
theorem hc1698891 : (K28Cubic.c1 : ZMod 698891) ≠ 0 := by decide
theorem hpExp698891 : ¬ 698891 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 698891 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp698899 : Nat.Prime 698899 := by norm_num
theorem hc1698899 : (K28Cubic.c1 : ZMod 698899) ≠ 0 := by decide
theorem hpExp698899 : ¬ 698899 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 698899 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp698903 : Nat.Prime 698903 := by norm_num
theorem hc1698903 : (K28Cubic.c1 : ZMod 698903) ≠ 0 := by decide
theorem hpExp698903 : ¬ 698903 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 698903 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp698923 : Nat.Prime 698923 := by norm_num
theorem hc1698923 : (K28Cubic.c1 : ZMod 698923) ≠ 0 := by decide
theorem hpExp698923 : ¬ 698923 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 698923 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp698939 : Nat.Prime 698939 := by norm_num
theorem hc1698939 : (K28Cubic.c1 : ZMod 698939) ≠ 0 := by decide
theorem hpExp698939 : ¬ 698939 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 698939 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp698977 : Nat.Prime 698977 := by norm_num
theorem hc1698977 : (K28Cubic.c1 : ZMod 698977) ≠ 0 := by decide
theorem hpExp698977 : ¬ 698977 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 698977 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp698983 : Nat.Prime 698983 := by norm_num
theorem hc1698983 : (K28Cubic.c1 : ZMod 698983) ≠ 0 := by decide
theorem hpExp698983 : ¬ 698983 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 698983 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp699001 : Nat.Prime 699001 := by norm_num
theorem hc1699001 : (K28Cubic.c1 : ZMod 699001) ≠ 0 := by decide
theorem hpExp699001 : ¬ 699001 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 699001 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp699007 : Nat.Prime 699007 := by norm_num
theorem hc1699007 : (K28Cubic.c1 : ZMod 699007) ≠ 0 := by decide
theorem hpExp699007 : ¬ 699007 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 699007 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp699037 : Nat.Prime 699037 := by norm_num
theorem hc1699037 : (K28Cubic.c1 : ZMod 699037) ≠ 0 := by decide
theorem hpExp699037 : ¬ 699037 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 699037 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp699053 : Nat.Prime 699053 := by norm_num
theorem hc1699053 : (K28Cubic.c1 : ZMod 699053) ≠ 0 := by decide
theorem hpExp699053 : ¬ 699053 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 699053 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp699077 : Nat.Prime 699077 := by norm_num
theorem hc1699077 : (K28Cubic.c1 : ZMod 699077) ≠ 0 := by decide
theorem hpExp699077 : ¬ 699077 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 699077 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp699113 : Nat.Prime 699113 := by norm_num
theorem hc1699113 : (K28Cubic.c1 : ZMod 699113) ≠ 0 := by decide
theorem hpExp699113 : ¬ 699113 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 699113 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp699119 : Nat.Prime 699119 := by norm_num
theorem hc1699119 : (K28Cubic.c1 : ZMod 699119) ≠ 0 := by decide
theorem hpExp699119 : ¬ 699119 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 699119 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp699133 : Nat.Prime 699133 := by norm_num
theorem hc1699133 : (K28Cubic.c1 : ZMod 699133) ≠ 0 := by decide
theorem hpExp699133 : ¬ 699133 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 699133 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp699157 : Nat.Prime 699157 := by norm_num
theorem hc1699157 : (K28Cubic.c1 : ZMod 699157) ≠ 0 := by decide
theorem hpExp699157 : ¬ 699157 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 699157 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp699169 : Nat.Prime 699169 := by norm_num
theorem hc1699169 : (K28Cubic.c1 : ZMod 699169) ≠ 0 := by decide
theorem hpExp699169 : ¬ 699169 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 699169 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp699187 : Nat.Prime 699187 := by norm_num
theorem hc1699187 : (K28Cubic.c1 : ZMod 699187) ≠ 0 := by decide
theorem hpExp699187 : ¬ 699187 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 699187 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp699217 : Nat.Prime 699217 := by norm_num
theorem hc1699217 : (K28Cubic.c1 : ZMod 699217) ≠ 0 := by decide
theorem hpExp699217 : ¬ 699217 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 699217 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp699271 : Nat.Prime 699271 := by norm_num
theorem hc1699271 : (K28Cubic.c1 : ZMod 699271) ≠ 0 := by decide
theorem hpExp699271 : ¬ 699271 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 699271 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp699287 : Nat.Prime 699287 := by norm_num
theorem hc1699287 : (K28Cubic.c1 : ZMod 699287) ≠ 0 := by decide
theorem hpExp699287 : ¬ 699287 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 699287 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp699289 : Nat.Prime 699289 := by norm_num
theorem hc1699289 : (K28Cubic.c1 : ZMod 699289) ≠ 0 := by decide
theorem hpExp699289 : ¬ 699289 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 699289 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp699299 : Nat.Prime 699299 := by norm_num
theorem hc1699299 : (K28Cubic.c1 : ZMod 699299) ≠ 0 := by decide
theorem hpExp699299 : ¬ 699299 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 699299 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp699319 : Nat.Prime 699319 := by norm_num
theorem hc1699319 : (K28Cubic.c1 : ZMod 699319) ≠ 0 := by decide
theorem hpExp699319 : ¬ 699319 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 699319 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp699323 : Nat.Prime 699323 := by norm_num
theorem hc1699323 : (K28Cubic.c1 : ZMod 699323) ≠ 0 := by decide
theorem hpExp699323 : ¬ 699323 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 699323 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp699343 : Nat.Prime 699343 := by norm_num
theorem hc1699343 : (K28Cubic.c1 : ZMod 699343) ≠ 0 := by decide
theorem hpExp699343 : ¬ 699343 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 699343 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp699367 : Nat.Prime 699367 := by norm_num
theorem hc1699367 : (K28Cubic.c1 : ZMod 699367) ≠ 0 := by decide
theorem hpExp699367 : ¬ 699367 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 699367 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp699373 : Nat.Prime 699373 := by norm_num
theorem hc1699373 : (K28Cubic.c1 : ZMod 699373) ≠ 0 := by decide
theorem hpExp699373 : ¬ 699373 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 699373 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp699379 : Nat.Prime 699379 := by norm_num
theorem hc1699379 : (K28Cubic.c1 : ZMod 699379) ≠ 0 := by decide
theorem hpExp699379 : ¬ 699379 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 699379 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp699383 : Nat.Prime 699383 := by norm_num
theorem hc1699383 : (K28Cubic.c1 : ZMod 699383) ≠ 0 := by decide
theorem hpExp699383 : ¬ 699383 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 699383 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp699401 : Nat.Prime 699401 := by norm_num
theorem hc1699401 : (K28Cubic.c1 : ZMod 699401) ≠ 0 := by decide
theorem hpExp699401 : ¬ 699401 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 699401 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp699427 : Nat.Prime 699427 := by norm_num
theorem hc1699427 : (K28Cubic.c1 : ZMod 699427) ≠ 0 := by decide
theorem hpExp699427 : ¬ 699427 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 699427 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp699449 : Nat.Prime 699449 := by norm_num
theorem hc1699449 : (K28Cubic.c1 : ZMod 699449) ≠ 0 := by decide
theorem hpExp699449 : ¬ 699449 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 699449 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp699463 : Nat.Prime 699463 := by norm_num
theorem hc1699463 : (K28Cubic.c1 : ZMod 699463) ≠ 0 := by decide
theorem hpExp699463 : ¬ 699463 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 699463 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp699469 : Nat.Prime 699469 := by norm_num
theorem hc1699469 : (K28Cubic.c1 : ZMod 699469) ≠ 0 := by decide
theorem hpExp699469 : ¬ 699469 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 699469 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp699493 : Nat.Prime 699493 := by norm_num
theorem hc1699493 : (K28Cubic.c1 : ZMod 699493) ≠ 0 := by decide
theorem hpExp699493 : ¬ 699493 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 699493 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block56064

/-- Raw-root certificates 56064 through 56319; original columns are stored explicitly. -/
def cert56064 : Fin 256 → RootCert := ![
  { original := ⟨56081, by norm_num⟩, p := 696079, hp := Block56064.hp696079, r := 167538, t := 565089, hrt := by decide, hc1 := Block56064.hc1696079, hpExp := Block56064.hpExp696079, ht := by decide },
  { original := ⟨56082, by norm_num⟩, p := 696083, hp := Block56064.hp696083, r := 32010, t := 521396, hrt := by decide, hc1 := Block56064.hc1696083, hpExp := Block56064.hpExp696083, ht := by decide },
  { original := ⟨56083, by norm_num⟩, p := 696083, hp := Block56064.hp696083, r := 156431, t := 234225, hrt := by decide, hc1 := Block56064.hc1696083, hpExp := Block56064.hpExp696083, ht := by decide },
  { original := ⟨56084, by norm_num⟩, p := 696083, hp := Block56064.hp696083, r := 233443, t := 636545, hrt := by decide, hc1 := Block56064.hc1696083, hpExp := Block56064.hpExp696083, ht := by decide },
  { original := ⟨56085, by norm_num⟩, p := 696107, hp := Block56064.hp696107, r := 662999, t := 94497, hrt := by decide, hc1 := Block56064.hc1696107, hpExp := Block56064.hpExp696107, ht := by decide },
  { original := ⟨56086, by norm_num⟩, p := 696119, hp := Block56064.hp696119, r := 668598, t := 224591, hrt := by decide, hc1 := Block56064.hc1696119, hpExp := Block56064.hpExp696119, ht := by decide },
  { original := ⟨56087, by norm_num⟩, p := 696181, hp := Block56064.hp696181, r := 82469, t := 297302, hrt := by decide, hc1 := Block56064.hc1696181, hpExp := Block56064.hpExp696181, ht := by decide },
  { original := ⟨56088, by norm_num⟩, p := 696181, hp := Block56064.hp696181, r := 173908, t := 92640, hrt := by decide, hc1 := Block56064.hc1696181, hpExp := Block56064.hpExp696181, ht := by decide },
  { original := ⟨56089, by norm_num⟩, p := 696181, hp := Block56064.hp696181, r := 226647, t := 306239, hrt := by decide, hc1 := Block56064.hc1696181, hpExp := Block56064.hpExp696181, ht := by decide },
  { original := ⟨56090, by norm_num⟩, p := 696257, hp := Block56064.hp696257, r := 93876, t := 143978, hrt := by decide, hc1 := Block56064.hc1696257, hpExp := Block56064.hpExp696257, ht := by decide },
  { original := ⟨56091, by norm_num⟩, p := 696271, hp := Block56064.hp696271, r := 230042, t := 63585, hrt := by decide, hc1 := Block56064.hc1696271, hpExp := Block56064.hpExp696271, ht := by decide },
  { original := ⟨56092, by norm_num⟩, p := 696271, hp := Block56064.hp696271, r := 448123, t := 448340, hrt := by decide, hc1 := Block56064.hc1696271, hpExp := Block56064.hpExp696271, ht := by decide },
  { original := ⟨56093, by norm_num⟩, p := 696271, hp := Block56064.hp696271, r := 667611, t := 184346, hrt := by decide, hc1 := Block56064.hc1696271, hpExp := Block56064.hpExp696271, ht := by decide },
  { original := ⟨56094, by norm_num⟩, p := 696317, hp := Block56064.hp696317, r := 300904, t := 425913, hrt := by decide, hc1 := Block56064.hc1696317, hpExp := Block56064.hpExp696317, ht := by decide },
  { original := ⟨56095, by norm_num⟩, p := 696317, hp := Block56064.hp696317, r := 341090, t := 628939, hrt := by decide, hc1 := Block56064.hc1696317, hpExp := Block56064.hpExp696317, ht := by decide },
  { original := ⟨56096, by norm_num⟩, p := 696317, hp := Block56064.hp696317, r := 633851, t := 337782, hrt := by decide, hc1 := Block56064.hc1696317, hpExp := Block56064.hpExp696317, ht := by decide },
  { original := ⟨56097, by norm_num⟩, p := 696343, hp := Block56064.hp696343, r := 304887, t := 692384, hrt := by decide, hc1 := Block56064.hc1696343, hpExp := Block56064.hpExp696343, ht := by decide },
  { original := ⟨56098, by norm_num⟩, p := 696359, hp := Block56064.hp696359, r := 410305, t := 111003, hrt := by decide, hc1 := Block56064.hc1696359, hpExp := Block56064.hpExp696359, ht := by decide },
  { original := ⟨56099, by norm_num⟩, p := 696361, hp := Block56064.hp696361, r := 261836, t := 348779, hrt := by decide, hc1 := Block56064.hc1696361, hpExp := Block56064.hpExp696361, ht := by decide },
  { original := ⟨56100, by norm_num⟩, p := 696361, hp := Block56064.hp696361, r := 347900, t := 625068, hrt := by decide, hc1 := Block56064.hc1696361, hpExp := Block56064.hpExp696361, ht := by decide },
  { original := ⟨56101, by norm_num⟩, p := 696361, hp := Block56064.hp696361, r := 563290, t := 418875, hrt := by decide, hc1 := Block56064.hc1696361, hpExp := Block56064.hpExp696361, ht := by decide },
  { original := ⟨56102, by norm_num⟩, p := 696403, hp := Block56064.hp696403, r := 215975, t := 94948, hrt := by decide, hc1 := Block56064.hc1696403, hpExp := Block56064.hpExp696403, ht := by decide },
  { original := ⟨56103, by norm_num⟩, p := 696403, hp := Block56064.hp696403, r := 293837, t := 284711, hrt := by decide, hc1 := Block56064.hc1696403, hpExp := Block56064.hpExp696403, ht := by decide },
  { original := ⟨56104, by norm_num⟩, p := 696403, hp := Block56064.hp696403, r := 619689, t := 316744, hrt := by decide, hc1 := Block56064.hc1696403, hpExp := Block56064.hpExp696403, ht := by decide },
  { original := ⟨56105, by norm_num⟩, p := 696427, hp := Block56064.hp696427, r := 212530, t := 66700, hrt := by decide, hc1 := Block56064.hc1696427, hpExp := Block56064.hpExp696427, ht := by decide },
  { original := ⟨56106, by norm_num⟩, p := 696433, hp := Block56064.hp696433, r := 601847, t := 264585, hrt := by decide, hc1 := Block56064.hc1696433, hpExp := Block56064.hpExp696433, ht := by decide },
  { original := ⟨56107, by norm_num⟩, p := 696457, hp := Block56064.hp696457, r := 614244, t := 269156, hrt := by decide, hc1 := Block56064.hc1696457, hpExp := Block56064.hpExp696457, ht := by decide },
  { original := ⟨56108, by norm_num⟩, p := 696481, hp := Block56064.hp696481, r := 73649, t := 105180, hrt := by decide, hc1 := Block56064.hc1696481, hpExp := Block56064.hpExp696481, ht := by decide },
  { original := ⟨56109, by norm_num⟩, p := 696497, hp := Block56064.hp696497, r := 657528, t := 56955, hrt := by decide, hc1 := Block56064.hc1696497, hpExp := Block56064.hpExp696497, ht := by decide },
  { original := ⟨56110, by norm_num⟩, p := 696517, hp := Block56064.hp696517, r := 112466, t := 194959, hrt := by decide, hc1 := Block56064.hc1696517, hpExp := Block56064.hpExp696517, ht := by decide },
  { original := ⟨56111, by norm_num⟩, p := 696517, hp := Block56064.hp696517, r := 288354, t := 604555, hrt := by decide, hc1 := Block56064.hc1696517, hpExp := Block56064.hpExp696517, ht := by decide },
  { original := ⟨56112, by norm_num⟩, p := 696517, hp := Block56064.hp696517, r := 535942, t := 593520, hrt := by decide, hc1 := Block56064.hc1696517, hpExp := Block56064.hpExp696517, ht := by decide },
  { original := ⟨56113, by norm_num⟩, p := 696523, hp := Block56064.hp696523, r := 270073, t := 160616, hrt := by decide, hc1 := Block56064.hc1696523, hpExp := Block56064.hpExp696523, ht := by decide },
  { original := ⟨56114, by norm_num⟩, p := 696569, hp := Block56064.hp696569, r := 156076, t := 559650, hrt := by decide, hc1 := Block56064.hc1696569, hpExp := Block56064.hpExp696569, ht := by decide },
  { original := ⟨56115, by norm_num⟩, p := 696569, hp := Block56064.hp696569, r := 205521, t := 555194, hrt := by decide, hc1 := Block56064.hc1696569, hpExp := Block56064.hpExp696569, ht := by decide },
  { original := ⟨56116, by norm_num⟩, p := 696569, hp := Block56064.hp696569, r := 599978, t := 278294, hrt := by decide, hc1 := Block56064.hc1696569, hpExp := Block56064.hpExp696569, ht := by decide },
  { original := ⟨56117, by norm_num⟩, p := 696607, hp := Block56064.hp696607, r := 567964, t := 491592, hrt := by decide, hc1 := Block56064.hc1696607, hpExp := Block56064.hpExp696607, ht := by decide },
  { original := ⟨56118, by norm_num⟩, p := 696623, hp := Block56064.hp696623, r := 464454, t := 618080, hrt := by decide, hc1 := Block56064.hc1696623, hpExp := Block56064.hpExp696623, ht := by decide },
  { original := ⟨56119, by norm_num⟩, p := 696629, hp := Block56064.hp696629, r := 571722, t := 560364, hrt := by decide, hc1 := Block56064.hc1696629, hpExp := Block56064.hpExp696629, ht := by decide },
  { original := ⟨56120, by norm_num⟩, p := 696653, hp := Block56064.hp696653, r := 578738, t := 501803, hrt := by decide, hc1 := Block56064.hc1696653, hpExp := Block56064.hpExp696653, ht := by decide },
  { original := ⟨56121, by norm_num⟩, p := 696679, hp := Block56064.hp696679, r := 666747, t := 334803, hrt := by decide, hc1 := Block56064.hc1696679, hpExp := Block56064.hpExp696679, ht := by decide },
  { original := ⟨56122, by norm_num⟩, p := 696721, hp := Block56064.hp696721, r := 323173, t := 434216, hrt := by decide, hc1 := Block56064.hc1696721, hpExp := Block56064.hpExp696721, ht := by decide },
  { original := ⟨56123, by norm_num⟩, p := 696737, hp := Block56064.hp696737, r := 192128, t := 261119, hrt := by decide, hc1 := Block56064.hc1696737, hpExp := Block56064.hpExp696737, ht := by decide },
  { original := ⟨56124, by norm_num⟩, p := 696743, hp := Block56064.hp696743, r := 397282, t := 52101, hrt := by decide, hc1 := Block56064.hc1696743, hpExp := Block56064.hpExp696743, ht := by decide },
  { original := ⟨56125, by norm_num⟩, p := 696757, hp := Block56064.hp696757, r := 173780, t := 416358, hrt := by decide, hc1 := Block56064.hc1696757, hpExp := Block56064.hpExp696757, ht := by decide },
  { original := ⟨56126, by norm_num⟩, p := 696809, hp := Block56064.hp696809, r := 257744, t := 643486, hrt := by decide, hc1 := Block56064.hc1696809, hpExp := Block56064.hpExp696809, ht := by decide },
  { original := ⟨56127, by norm_num⟩, p := 696809, hp := Block56064.hp696809, r := 571371, t := 665016, hrt := by decide, hc1 := Block56064.hc1696809, hpExp := Block56064.hpExp696809, ht := by decide },
  { original := ⟨56128, by norm_num⟩, p := 696809, hp := Block56064.hp696809, r := 635861, t := 85116, hrt := by decide, hc1 := Block56064.hc1696809, hpExp := Block56064.hpExp696809, ht := by decide },
  { original := ⟨56129, by norm_num⟩, p := 696811, hp := Block56064.hp696811, r := 376442, t := 16058, hrt := by decide, hc1 := Block56064.hc1696811, hpExp := Block56064.hpExp696811, ht := by decide },
  { original := ⟨56130, by norm_num⟩, p := 696811, hp := Block56064.hp696811, r := 553360, t := 408162, hrt := by decide, hc1 := Block56064.hc1696811, hpExp := Block56064.hpExp696811, ht := by decide },
  { original := ⟨56131, by norm_num⟩, p := 696811, hp := Block56064.hp696811, r := 567081, t := 272591, hrt := by decide, hc1 := Block56064.hc1696811, hpExp := Block56064.hpExp696811, ht := by decide },
  { original := ⟨56132, by norm_num⟩, p := 696827, hp := Block56064.hp696827, r := 299529, t := 296246, hrt := by decide, hc1 := Block56064.hc1696827, hpExp := Block56064.hpExp696827, ht := by decide },
  { original := ⟨56133, by norm_num⟩, p := 696833, hp := Block56064.hp696833, r := 144819, t := 183565, hrt := by decide, hc1 := Block56064.hc1696833, hpExp := Block56064.hpExp696833, ht := by decide },
  { original := ⟨56134, by norm_num⟩, p := 696833, hp := Block56064.hp696833, r := 370407, t := 473278, hrt := by decide, hc1 := Block56064.hc1696833, hpExp := Block56064.hpExp696833, ht := by decide },
  { original := ⟨56135, by norm_num⟩, p := 696833, hp := Block56064.hp696833, r := 383384, t := 39990, hrt := by decide, hc1 := Block56064.hc1696833, hpExp := Block56064.hpExp696833, ht := by decide },
  { original := ⟨56136, by norm_num⟩, p := 696851, hp := Block56064.hp696851, r := 293533, t := 270467, hrt := by decide, hc1 := Block56064.hc1696851, hpExp := Block56064.hpExp696851, ht := by decide },
  { original := ⟨56137, by norm_num⟩, p := 696853, hp := Block56064.hp696853, r := 204026, t := 251551, hrt := by decide, hc1 := Block56064.hc1696853, hpExp := Block56064.hpExp696853, ht := by decide },
  { original := ⟨56138, by norm_num⟩, p := 696853, hp := Block56064.hp696853, r := 371325, t := 418813, hrt := by decide, hc1 := Block56064.hc1696853, hpExp := Block56064.hpExp696853, ht := by decide },
  { original := ⟨56139, by norm_num⟩, p := 696853, hp := Block56064.hp696853, r := 487495, t := 26489, hrt := by decide, hc1 := Block56064.hc1696853, hpExp := Block56064.hpExp696853, ht := by decide },
  { original := ⟨56140, by norm_num⟩, p := 696889, hp := Block56064.hp696889, r := 413922, t := 237614, hrt := by decide, hc1 := Block56064.hc1696889, hpExp := Block56064.hpExp696889, ht := by decide },
  { original := ⟨56141, by norm_num⟩, p := 696893, hp := Block56064.hp696893, r := 394568, t := 160926, hrt := by decide, hc1 := Block56064.hc1696893, hpExp := Block56064.hpExp696893, ht := by decide },
  { original := ⟨56142, by norm_num⟩, p := 696929, hp := Block56064.hp696929, r := 81538, t := 665993, hrt := by decide, hc1 := Block56064.hc1696929, hpExp := Block56064.hpExp696929, ht := by decide },
  { original := ⟨56143, by norm_num⟩, p := 696937, hp := Block56064.hp696937, r := 94956, t := 141148, hrt := by decide, hc1 := Block56064.hc1696937, hpExp := Block56064.hpExp696937, ht := by decide },
  { original := ⟨56144, by norm_num⟩, p := 696937, hp := Block56064.hp696937, r := 550443, t := 628425, hrt := by decide, hc1 := Block56064.hc1696937, hpExp := Block56064.hpExp696937, ht := by decide },
  { original := ⟨56145, by norm_num⟩, p := 696937, hp := Block56064.hp696937, r := 615168, t := 624301, hrt := by decide, hc1 := Block56064.hc1696937, hpExp := Block56064.hpExp696937, ht := by decide },
  { original := ⟨56146, by norm_num⟩, p := 696961, hp := Block56064.hp696961, r := 575389, t := 507392, hrt := by decide, hc1 := Block56064.hc1696961, hpExp := Block56064.hpExp696961, ht := by decide },
  { original := ⟨56147, by norm_num⟩, p := 696961, hp := Block56064.hp696961, r := 653360, t := 469686, hrt := by decide, hc1 := Block56064.hc1696961, hpExp := Block56064.hpExp696961, ht := by decide },
  { original := ⟨56148, by norm_num⟩, p := 696961, hp := Block56064.hp696961, r := 673463, t := 416844, hrt := by decide, hc1 := Block56064.hc1696961, hpExp := Block56064.hpExp696961, ht := by decide },
  { original := ⟨56149, by norm_num⟩, p := 696989, hp := Block56064.hp696989, r := 666144, t := 363565, hrt := by decide, hc1 := Block56064.hc1696989, hpExp := Block56064.hpExp696989, ht := by decide },
  { original := ⟨56150, by norm_num⟩, p := 696991, hp := Block56064.hp696991, r := 245287, t := 131460, hrt := by decide, hc1 := Block56064.hc1696991, hpExp := Block56064.hpExp696991, ht := by decide },
  { original := ⟨56151, by norm_num⟩, p := 697013, hp := Block56064.hp697013, r := 675752, t := 669639, hrt := by decide, hc1 := Block56064.hc1697013, hpExp := Block56064.hpExp697013, ht := by decide },
  { original := ⟨56152, by norm_num⟩, p := 697019, hp := Block56064.hp697019, r := 62480, t := 262633, hrt := by decide, hc1 := Block56064.hc1697019, hpExp := Block56064.hpExp697019, ht := by decide },
  { original := ⟨56153, by norm_num⟩, p := 697033, hp := Block56064.hp697033, r := 8666, t := 528320, hrt := by decide, hc1 := Block56064.hc1697033, hpExp := Block56064.hpExp697033, ht := by decide },
  { original := ⟨56154, by norm_num⟩, p := 697033, hp := Block56064.hp697033, r := 280308, t := 100446, hrt := by decide, hc1 := Block56064.hc1697033, hpExp := Block56064.hpExp697033, ht := by decide },
  { original := ⟨56155, by norm_num⟩, p := 697033, hp := Block56064.hp697033, r := 366799, t := 68267, hrt := by decide, hc1 := Block56064.hc1697033, hpExp := Block56064.hpExp697033, ht := by decide },
  { original := ⟨56156, by norm_num⟩, p := 697049, hp := Block56064.hp697049, r := 361854, t := 382373, hrt := by decide, hc1 := Block56064.hc1697049, hpExp := Block56064.hpExp697049, ht := by decide },
  { original := ⟨56157, by norm_num⟩, p := 697063, hp := Block56064.hp697063, r := 195022, t := 635695, hrt := by decide, hc1 := Block56064.hc1697063, hpExp := Block56064.hpExp697063, ht := by decide },
  { original := ⟨56158, by norm_num⟩, p := 697069, hp := Block56064.hp697069, r := 30434, t := 578399, hrt := by decide, hc1 := Block56064.hc1697069, hpExp := Block56064.hpExp697069, ht := by decide },
  { original := ⟨56159, by norm_num⟩, p := 697069, hp := Block56064.hp697069, r := 168881, t := 519763, hrt := by decide, hc1 := Block56064.hc1697069, hpExp := Block56064.hpExp697069, ht := by decide },
  { original := ⟨56160, by norm_num⟩, p := 697069, hp := Block56064.hp697069, r := 299864, t := 295976, hrt := by decide, hc1 := Block56064.hc1697069, hpExp := Block56064.hpExp697069, ht := by decide },
  { original := ⟨56161, by norm_num⟩, p := 697079, hp := Block56064.hp697079, r := 203782, t := 361703, hrt := by decide, hc1 := Block56064.hc1697079, hpExp := Block56064.hpExp697079, ht := by decide },
  { original := ⟨56162, by norm_num⟩, p := 697087, hp := Block56064.hp697087, r := 381892, t := 375745, hrt := by decide, hc1 := Block56064.hc1697087, hpExp := Block56064.hpExp697087, ht := by decide },
  { original := ⟨56163, by norm_num⟩, p := 697093, hp := Block56064.hp697093, r := 202738, t := 194828, hrt := by decide, hc1 := Block56064.hc1697093, hpExp := Block56064.hpExp697093, ht := by decide },
  { original := ⟨56164, by norm_num⟩, p := 697093, hp := Block56064.hp697093, r := 297389, t := 384425, hrt := by decide, hc1 := Block56064.hc1697093, hpExp := Block56064.hpExp697093, ht := by decide },
  { original := ⟨56165, by norm_num⟩, p := 697093, hp := Block56064.hp697093, r := 688871, t := 117840, hrt := by decide, hc1 := Block56064.hc1697093, hpExp := Block56064.hpExp697093, ht := by decide },
  { original := ⟨56166, by norm_num⟩, p := 697111, hp := Block56064.hp697111, r := 1805, t := 621714, hrt := by decide, hc1 := Block56064.hc1697111, hpExp := Block56064.hpExp697111, ht := by decide },
  { original := ⟨56167, by norm_num⟩, p := 697111, hp := Block56064.hp697111, r := 460880, t := 208948, hrt := by decide, hc1 := Block56064.hc1697111, hpExp := Block56064.hpExp697111, ht := by decide },
  { original := ⟨56168, by norm_num⟩, p := 697111, hp := Block56064.hp697111, r := 565935, t := 563560, hrt := by decide, hc1 := Block56064.hc1697111, hpExp := Block56064.hpExp697111, ht := by decide },
  { original := ⟨56169, by norm_num⟩, p := 697121, hp := Block56064.hp697121, r := 635140, t := 7476, hrt := by decide, hc1 := Block56064.hc1697121, hpExp := Block56064.hpExp697121, ht := by decide },
  { original := ⟨56170, by norm_num⟩, p := 697133, hp := Block56064.hp697133, r := 648485, t := 64673, hrt := by decide, hc1 := Block56064.hc1697133, hpExp := Block56064.hpExp697133, ht := by decide },
  { original := ⟨56171, by norm_num⟩, p := 697217, hp := Block56064.hp697217, r := 18558, t := 77451, hrt := by decide, hc1 := Block56064.hc1697217, hpExp := Block56064.hpExp697217, ht := by decide },
  { original := ⟨56172, by norm_num⟩, p := 697261, hp := Block56064.hp697261, r := 2494, t := 243744, hrt := by decide, hc1 := Block56064.hc1697261, hpExp := Block56064.hpExp697261, ht := by decide },
  { original := ⟨56173, by norm_num⟩, p := 697267, hp := Block56064.hp697267, r := 685806, t := 654872, hrt := by decide, hc1 := Block56064.hc1697267, hpExp := Block56064.hpExp697267, ht := by decide },
  { original := ⟨56174, by norm_num⟩, p := 697303, hp := Block56064.hp697303, r := 81461, t := 66172, hrt := by decide, hc1 := Block56064.hc1697303, hpExp := Block56064.hpExp697303, ht := by decide },
  { original := ⟨56175, by norm_num⟩, p := 697327, hp := Block56064.hp697327, r := 473442, t := 15494, hrt := by decide, hc1 := Block56064.hc1697327, hpExp := Block56064.hpExp697327, ht := by decide },
  { original := ⟨56176, by norm_num⟩, p := 697351, hp := Block56064.hp697351, r := 561580, t := 152173, hrt := by decide, hc1 := Block56064.hc1697351, hpExp := Block56064.hpExp697351, ht := by decide },
  { original := ⟨56177, by norm_num⟩, p := 697373, hp := Block56064.hp697373, r := 364853, t := 393022, hrt := by decide, hc1 := Block56064.hc1697373, hpExp := Block56064.hpExp697373, ht := by decide },
  { original := ⟨56178, by norm_num⟩, p := 697379, hp := Block56064.hp697379, r := 544362, t := 303676, hrt := by decide, hc1 := Block56064.hc1697379, hpExp := Block56064.hpExp697379, ht := by decide },
  { original := ⟨56179, by norm_num⟩, p := 697381, hp := Block56064.hp697381, r := 348900, t := 89751, hrt := by decide, hc1 := Block56064.hc1697381, hpExp := Block56064.hpExp697381, ht := by decide },
  { original := ⟨56180, by norm_num⟩, p := 697409, hp := Block56064.hp697409, r := 183431, t := 388621, hrt := by decide, hc1 := Block56064.hc1697409, hpExp := Block56064.hpExp697409, ht := by decide },
  { original := ⟨56181, by norm_num⟩, p := 697441, hp := Block56064.hp697441, r := 337554, t := 557551, hrt := by decide, hc1 := Block56064.hc1697441, hpExp := Block56064.hpExp697441, ht := by decide },
  { original := ⟨56182, by norm_num⟩, p := 697441, hp := Block56064.hp697441, r := 529382, t := 366428, hrt := by decide, hc1 := Block56064.hc1697441, hpExp := Block56064.hpExp697441, ht := by decide },
  { original := ⟨56183, by norm_num⟩, p := 697441, hp := Block56064.hp697441, r := 548911, t := 470903, hrt := by decide, hc1 := Block56064.hc1697441, hpExp := Block56064.hpExp697441, ht := by decide },
  { original := ⟨56184, by norm_num⟩, p := 697447, hp := Block56064.hp697447, r := 54544, t := 433016, hrt := by decide, hc1 := Block56064.hc1697447, hpExp := Block56064.hpExp697447, ht := by decide },
  { original := ⟨56185, by norm_num⟩, p := 697457, hp := Block56064.hp697457, r := 223286, t := 196852, hrt := by decide, hc1 := Block56064.hc1697457, hpExp := Block56064.hpExp697457, ht := by decide },
  { original := ⟨56186, by norm_num⟩, p := 697507, hp := Block56064.hp697507, r := 545154, t := 461193, hrt := by decide, hc1 := Block56064.hc1697507, hpExp := Block56064.hpExp697507, ht := by decide },
  { original := ⟨56187, by norm_num⟩, p := 697511, hp := Block56064.hp697511, r := 586705, t := 602689, hrt := by decide, hc1 := Block56064.hc1697511, hpExp := Block56064.hpExp697511, ht := by decide },
  { original := ⟨56188, by norm_num⟩, p := 697513, hp := Block56064.hp697513, r := 40938, t := 39888, hrt := by decide, hc1 := Block56064.hc1697513, hpExp := Block56064.hpExp697513, ht := by decide },
  { original := ⟨56189, by norm_num⟩, p := 697519, hp := Block56064.hp697519, r := 157487, t := 92633, hrt := by decide, hc1 := Block56064.hc1697519, hpExp := Block56064.hpExp697519, ht := by decide },
  { original := ⟨56190, by norm_num⟩, p := 697519, hp := Block56064.hp697519, r := 168577, t := 434385, hrt := by decide, hc1 := Block56064.hc1697519, hpExp := Block56064.hpExp697519, ht := by decide },
  { original := ⟨56191, by norm_num⟩, p := 697519, hp := Block56064.hp697519, r := 443110, t := 170501, hrt := by decide, hc1 := Block56064.hc1697519, hpExp := Block56064.hpExp697519, ht := by decide },
  { original := ⟨56192, by norm_num⟩, p := 697523, hp := Block56064.hp697523, r := 324490, t := 283202, hrt := by decide, hc1 := Block56064.hc1697523, hpExp := Block56064.hpExp697523, ht := by decide },
  { original := ⟨56193, by norm_num⟩, p := 697553, hp := Block56064.hp697553, r := 396347, t := 242508, hrt := by decide, hc1 := Block56064.hc1697553, hpExp := Block56064.hpExp697553, ht := by decide },
  { original := ⟨56194, by norm_num⟩, p := 697591, hp := Block56064.hp697591, r := 117225, t := 408907, hrt := by decide, hc1 := Block56064.hc1697591, hpExp := Block56064.hpExp697591, ht := by decide },
  { original := ⟨56195, by norm_num⟩, p := 697601, hp := Block56064.hp697601, r := 62658, t := 523984, hrt := by decide, hc1 := Block56064.hc1697601, hpExp := Block56064.hpExp697601, ht := by decide },
  { original := ⟨56196, by norm_num⟩, p := 697601, hp := Block56064.hp697601, r := 381436, t := 302531, hrt := by decide, hc1 := Block56064.hc1697601, hpExp := Block56064.hpExp697601, ht := by decide },
  { original := ⟨56197, by norm_num⟩, p := 697601, hp := Block56064.hp697601, r := 534725, t := 568687, hrt := by decide, hc1 := Block56064.hc1697601, hpExp := Block56064.hpExp697601, ht := by decide },
  { original := ⟨56198, by norm_num⟩, p := 697603, hp := Block56064.hp697603, r := 397765, t := 249951, hrt := by decide, hc1 := Block56064.hc1697603, hpExp := Block56064.hpExp697603, ht := by decide },
  { original := ⟨56199, by norm_num⟩, p := 697643, hp := Block56064.hp697643, r := 511407, t := 631508, hrt := by decide, hc1 := Block56064.hc1697643, hpExp := Block56064.hpExp697643, ht := by decide },
  { original := ⟨56200, by norm_num⟩, p := 697681, hp := Block56064.hp697681, r := 241316, t := 671092, hrt := by decide, hc1 := Block56064.hc1697681, hpExp := Block56064.hpExp697681, ht := by decide },
  { original := ⟨56201, by norm_num⟩, p := 697681, hp := Block56064.hp697681, r := 454298, t := 115889, hrt := by decide, hc1 := Block56064.hc1697681, hpExp := Block56064.hpExp697681, ht := by decide },
  { original := ⟨56202, by norm_num⟩, p := 697681, hp := Block56064.hp697681, r := 531822, t := 608381, hrt := by decide, hc1 := Block56064.hc1697681, hpExp := Block56064.hpExp697681, ht := by decide },
  { original := ⟨56203, by norm_num⟩, p := 697691, hp := Block56064.hp697691, r := 538207, t := 594687, hrt := by decide, hc1 := Block56064.hc1697691, hpExp := Block56064.hpExp697691, ht := by decide },
  { original := ⟨56204, by norm_num⟩, p := 697727, hp := Block56064.hp697727, r := 50568, t := 364572, hrt := by decide, hc1 := Block56064.hc1697727, hpExp := Block56064.hpExp697727, ht := by decide },
  { original := ⟨56205, by norm_num⟩, p := 697727, hp := Block56064.hp697727, r := 201004, t := 163313, hrt := by decide, hc1 := Block56064.hc1697727, hpExp := Block56064.hpExp697727, ht := by decide },
  { original := ⟨56206, by norm_num⟩, p := 697727, hp := Block56064.hp697727, r := 279036, t := 169842, hrt := by decide, hc1 := Block56064.hc1697727, hpExp := Block56064.hpExp697727, ht := by decide },
  { original := ⟨56207, by norm_num⟩, p := 697729, hp := Block56064.hp697729, r := 528795, t := 565011, hrt := by decide, hc1 := Block56064.hc1697729, hpExp := Block56064.hpExp697729, ht := by decide },
  { original := ⟨56208, by norm_num⟩, p := 697757, hp := Block56064.hp697757, r := 264450, t := 45232, hrt := by decide, hc1 := Block56064.hc1697757, hpExp := Block56064.hpExp697757, ht := by decide },
  { original := ⟨56209, by norm_num⟩, p := 697877, hp := Block56064.hp697877, r := 179269, t := 411336, hrt := by decide, hc1 := Block56064.hc1697877, hpExp := Block56064.hpExp697877, ht := by decide },
  { original := ⟨56210, by norm_num⟩, p := 697891, hp := Block56064.hp697891, r := 302251, t := 292993, hrt := by decide, hc1 := Block56064.hc1697891, hpExp := Block56064.hpExp697891, ht := by decide },
  { original := ⟨56211, by norm_num⟩, p := 697909, hp := Block56064.hp697909, r := 259351, t := 466790, hrt := by decide, hc1 := Block56064.hc1697909, hpExp := Block56064.hpExp697909, ht := by decide },
  { original := ⟨56212, by norm_num⟩, p := 697913, hp := Block56064.hp697913, r := 253846, t := 102784, hrt := by decide, hc1 := Block56064.hc1697913, hpExp := Block56064.hpExp697913, ht := by decide },
  { original := ⟨56213, by norm_num⟩, p := 697937, hp := Block56064.hp697937, r := 134807, t := 233798, hrt := by decide, hc1 := Block56064.hc1697937, hpExp := Block56064.hpExp697937, ht := by decide },
  { original := ⟨56214, by norm_num⟩, p := 697937, hp := Block56064.hp697937, r := 394724, t := 516904, hrt := by decide, hc1 := Block56064.hc1697937, hpExp := Block56064.hpExp697937, ht := by decide },
  { original := ⟨56215, by norm_num⟩, p := 697937, hp := Block56064.hp697937, r := 419574, t := 645172, hrt := by decide, hc1 := Block56064.hc1697937, hpExp := Block56064.hpExp697937, ht := by decide },
  { original := ⟨56216, by norm_num⟩, p := 697951, hp := Block56064.hp697951, r := 429013, t := 480000, hrt := by decide, hc1 := Block56064.hc1697951, hpExp := Block56064.hpExp697951, ht := by decide },
  { original := ⟨56217, by norm_num⟩, p := 697967, hp := Block56064.hp697967, r := 82938, t := 429232, hrt := by decide, hc1 := Block56064.hc1697967, hpExp := Block56064.hpExp697967, ht := by decide },
  { original := ⟨56218, by norm_num⟩, p := 697993, hp := Block56064.hp697993, r := 378194, t := 691319, hrt := by decide, hc1 := Block56064.hc1697993, hpExp := Block56064.hpExp697993, ht := by decide },
  { original := ⟨56219, by norm_num⟩, p := 697993, hp := Block56064.hp697993, r := 606558, t := 278787, hrt := by decide, hc1 := Block56064.hc1697993, hpExp := Block56064.hpExp697993, ht := by decide },
  { original := ⟨56220, by norm_num⟩, p := 697993, hp := Block56064.hp697993, r := 662270, t := 425880, hrt := by decide, hc1 := Block56064.hc1697993, hpExp := Block56064.hpExp697993, ht := by decide },
  { original := ⟨56221, by norm_num⟩, p := 698017, hp := Block56064.hp698017, r := 337811, t := 83254, hrt := by decide, hc1 := Block56064.hc1698017, hpExp := Block56064.hpExp698017, ht := by decide },
  { original := ⟨56222, by norm_num⟩, p := 698021, hp := Block56064.hp698021, r := 500230, t := 493176, hrt := by decide, hc1 := Block56064.hc1698021, hpExp := Block56064.hpExp698021, ht := by decide },
  { original := ⟨56223, by norm_num⟩, p := 698039, hp := Block56064.hp698039, r := 524844, t := 179220, hrt := by decide, hc1 := Block56064.hc1698039, hpExp := Block56064.hpExp698039, ht := by decide },
  { original := ⟨56224, by norm_num⟩, p := 698053, hp := Block56064.hp698053, r := 3461, t := 363148, hrt := by decide, hc1 := Block56064.hc1698053, hpExp := Block56064.hpExp698053, ht := by decide },
  { original := ⟨56225, by norm_num⟩, p := 698077, hp := Block56064.hp698077, r := 181375, t := 462940, hrt := by decide, hc1 := Block56064.hc1698077, hpExp := Block56064.hpExp698077, ht := by decide },
  { original := ⟨56226, by norm_num⟩, p := 698083, hp := Block56064.hp698083, r := 98624, t := 4404, hrt := by decide, hc1 := Block56064.hc1698083, hpExp := Block56064.hpExp698083, ht := by decide },
  { original := ⟨56227, by norm_num⟩, p := 698111, hp := Block56064.hp698111, r := 439914, t := 270426, hrt := by decide, hc1 := Block56064.hc1698111, hpExp := Block56064.hpExp698111, ht := by decide },
  { original := ⟨56228, by norm_num⟩, p := 698183, hp := Block56064.hp698183, r := 220305, t := 91646, hrt := by decide, hc1 := Block56064.hc1698183, hpExp := Block56064.hpExp698183, ht := by decide },
  { original := ⟨56229, by norm_num⟩, p := 698183, hp := Block56064.hp698183, r := 520661, t := 235546, hrt := by decide, hc1 := Block56064.hc1698183, hpExp := Block56064.hpExp698183, ht := by decide },
  { original := ⟨56230, by norm_num⟩, p := 698183, hp := Block56064.hp698183, r := 633360, t := 370991, hrt := by decide, hc1 := Block56064.hc1698183, hpExp := Block56064.hpExp698183, ht := by decide },
  { original := ⟨56231, by norm_num⟩, p := 698239, hp := Block56064.hp698239, r := 658872, t := 678080, hrt := by decide, hc1 := Block56064.hc1698239, hpExp := Block56064.hpExp698239, ht := by decide },
  { original := ⟨56232, by norm_num⟩, p := 698249, hp := Block56064.hp698249, r := 584054, t := 204609, hrt := by decide, hc1 := Block56064.hc1698249, hpExp := Block56064.hpExp698249, ht := by decide },
  { original := ⟨56233, by norm_num⟩, p := 698251, hp := Block56064.hp698251, r := 209246, t := 426872, hrt := by decide, hc1 := Block56064.hc1698251, hpExp := Block56064.hpExp698251, ht := by decide },
  { original := ⟨56234, by norm_num⟩, p := 698261, hp := Block56064.hp698261, r := 596529, t := 113418, hrt := by decide, hc1 := Block56064.hc1698261, hpExp := Block56064.hpExp698261, ht := by decide },
  { original := ⟨56235, by norm_num⟩, p := 698273, hp := Block56064.hp698273, r := 478322, t := 529534, hrt := by decide, hc1 := Block56064.hc1698273, hpExp := Block56064.hpExp698273, ht := by decide },
  { original := ⟨56236, by norm_num⟩, p := 698287, hp := Block56064.hp698287, r := 204329, t := 443163, hrt := by decide, hc1 := Block56064.hc1698287, hpExp := Block56064.hpExp698287, ht := by decide },
  { original := ⟨56237, by norm_num⟩, p := 698293, hp := Block56064.hp698293, r := 57578, t := 165263, hrt := by decide, hc1 := Block56064.hc1698293, hpExp := Block56064.hpExp698293, ht := by decide },
  { original := ⟨56238, by norm_num⟩, p := 698293, hp := Block56064.hp698293, r := 208396, t := 655680, hrt := by decide, hc1 := Block56064.hc1698293, hpExp := Block56064.hpExp698293, ht := by decide },
  { original := ⟨56239, by norm_num⟩, p := 698293, hp := Block56064.hp698293, r := 430950, t := 575643, hrt := by decide, hc1 := Block56064.hc1698293, hpExp := Block56064.hpExp698293, ht := by decide },
  { original := ⟨56240, by norm_num⟩, p := 698311, hp := Block56064.hp698311, r := 254804, t := 348877, hrt := by decide, hc1 := Block56064.hc1698311, hpExp := Block56064.hpExp698311, ht := by decide },
  { original := ⟨56241, by norm_num⟩, p := 698393, hp := Block56064.hp698393, r := 126718, t := 208405, hrt := by decide, hc1 := Block56064.hc1698393, hpExp := Block56064.hpExp698393, ht := by decide },
  { original := ⟨56242, by norm_num⟩, p := 698413, hp := Block56064.hp698413, r := 407443, t := 105709, hrt := by decide, hc1 := Block56064.hc1698413, hpExp := Block56064.hpExp698413, ht := by decide },
  { original := ⟨56243, by norm_num⟩, p := 698413, hp := Block56064.hp698413, r := 621341, t := 437581, hrt := by decide, hc1 := Block56064.hc1698413, hpExp := Block56064.hpExp698413, ht := by decide },
  { original := ⟨56244, by norm_num⟩, p := 698413, hp := Block56064.hp698413, r := 676515, t := 155123, hrt := by decide, hc1 := Block56064.hc1698413, hpExp := Block56064.hpExp698413, ht := by decide },
  { original := ⟨56245, by norm_num⟩, p := 698417, hp := Block56064.hp698417, r := 27704, t := 144492, hrt := by decide, hc1 := Block56064.hc1698417, hpExp := Block56064.hpExp698417, ht := by decide },
  { original := ⟨56246, by norm_num⟩, p := 698419, hp := Block56064.hp698419, r := 501801, t := 278465, hrt := by decide, hc1 := Block56064.hc1698419, hpExp := Block56064.hpExp698419, ht := by decide },
  { original := ⟨56247, by norm_num⟩, p := 698447, hp := Block56064.hp698447, r := 580486, t := 201128, hrt := by decide, hc1 := Block56064.hc1698447, hpExp := Block56064.hpExp698447, ht := by decide },
  { original := ⟨56248, by norm_num⟩, p := 698483, hp := Block56064.hp698483, r := 629743, t := 588793, hrt := by decide, hc1 := Block56064.hc1698483, hpExp := Block56064.hpExp698483, ht := by decide },
  { original := ⟨56249, by norm_num⟩, p := 698491, hp := Block56064.hp698491, r := 599498, t := 429407, hrt := by decide, hc1 := Block56064.hc1698491, hpExp := Block56064.hpExp698491, ht := by decide },
  { original := ⟨56250, by norm_num⟩, p := 698507, hp := Block56064.hp698507, r := 84563, t := 30418, hrt := by decide, hc1 := Block56064.hc1698507, hpExp := Block56064.hpExp698507, ht := by decide },
  { original := ⟨56251, by norm_num⟩, p := 698507, hp := Block56064.hp698507, r := 293709, t := 239092, hrt := by decide, hc1 := Block56064.hc1698507, hpExp := Block56064.hpExp698507, ht := by decide },
  { original := ⟨56252, by norm_num⟩, p := 698507, hp := Block56064.hp698507, r := 630042, t := 428997, hrt := by decide, hc1 := Block56064.hc1698507, hpExp := Block56064.hpExp698507, ht := by decide },
  { original := ⟨56253, by norm_num⟩, p := 698521, hp := Block56064.hp698521, r := 408318, t := 9471, hrt := by decide, hc1 := Block56064.hc1698521, hpExp := Block56064.hpExp698521, ht := by decide },
  { original := ⟨56254, by norm_num⟩, p := 698521, hp := Block56064.hp698521, r := 414205, t := 687123, hrt := by decide, hc1 := Block56064.hc1698521, hpExp := Block56064.hpExp698521, ht := by decide },
  { original := ⟨56255, by norm_num⟩, p := 698521, hp := Block56064.hp698521, r := 527095, t := 1927, hrt := by decide, hc1 := Block56064.hc1698521, hpExp := Block56064.hpExp698521, ht := by decide },
  { original := ⟨56256, by norm_num⟩, p := 698531, hp := Block56064.hp698531, r := 244215, t := 520603, hrt := by decide, hc1 := Block56064.hc1698531, hpExp := Block56064.hpExp698531, ht := by decide },
  { original := ⟨56257, by norm_num⟩, p := 698539, hp := Block56064.hp698539, r := 310157, t := 98036, hrt := by decide, hc1 := Block56064.hc1698539, hpExp := Block56064.hpExp698539, ht := by decide },
  { original := ⟨56258, by norm_num⟩, p := 698567, hp := Block56064.hp698567, r := 42046, t := 296831, hrt := by decide, hc1 := Block56064.hc1698567, hpExp := Block56064.hpExp698567, ht := by decide },
  { original := ⟨56259, by norm_num⟩, p := 698567, hp := Block56064.hp698567, r := 63796, t := 521260, hrt := by decide, hc1 := Block56064.hc1698567, hpExp := Block56064.hpExp698567, ht := by decide },
  { original := ⟨56260, by norm_num⟩, p := 698567, hp := Block56064.hp698567, r := 316163, t := 579043, hrt := by decide, hc1 := Block56064.hc1698567, hpExp := Block56064.hpExp698567, ht := by decide },
  { original := ⟨56261, by norm_num⟩, p := 698641, hp := Block56064.hp698641, r := 221050, t := 543145, hrt := by decide, hc1 := Block56064.hc1698641, hpExp := Block56064.hpExp698641, ht := by decide },
  { original := ⟨56262, by norm_num⟩, p := 698653, hp := Block56064.hp698653, r := 57716, t := 93994, hrt := by decide, hc1 := Block56064.hc1698653, hpExp := Block56064.hpExp698653, ht := by decide },
  { original := ⟨56263, by norm_num⟩, p := 698653, hp := Block56064.hp698653, r := 591109, t := 687404, hrt := by decide, hc1 := Block56064.hc1698653, hpExp := Block56064.hpExp698653, ht := by decide },
  { original := ⟨56264, by norm_num⟩, p := 698653, hp := Block56064.hp698653, r := 686041, t := 615908, hrt := by decide, hc1 := Block56064.hc1698653, hpExp := Block56064.hpExp698653, ht := by decide },
  { original := ⟨56265, by norm_num⟩, p := 698701, hp := Block56064.hp698701, r := 189826, t := 547599, hrt := by decide, hc1 := Block56064.hc1698701, hpExp := Block56064.hpExp698701, ht := by decide },
  { original := ⟨56266, by norm_num⟩, p := 698701, hp := Block56064.hp698701, r := 261091, t := 73040, hrt := by decide, hc1 := Block56064.hc1698701, hpExp := Block56064.hpExp698701, ht := by decide },
  { original := ⟨56267, by norm_num⟩, p := 698701, hp := Block56064.hp698701, r := 654074, t := 78062, hrt := by decide, hc1 := Block56064.hc1698701, hpExp := Block56064.hpExp698701, ht := by decide },
  { original := ⟨56268, by norm_num⟩, p := 698713, hp := Block56064.hp698713, r := 35761, t := 381084, hrt := by decide, hc1 := Block56064.hc1698713, hpExp := Block56064.hpExp698713, ht := by decide },
  { original := ⟨56269, by norm_num⟩, p := 698723, hp := Block56064.hp698723, r := 365818, t := 523908, hrt := by decide, hc1 := Block56064.hc1698723, hpExp := Block56064.hpExp698723, ht := by decide },
  { original := ⟨56270, by norm_num⟩, p := 698729, hp := Block56064.hp698729, r := 194974, t := 61000, hrt := by decide, hc1 := Block56064.hc1698729, hpExp := Block56064.hpExp698729, ht := by decide },
  { original := ⟨56271, by norm_num⟩, p := 698773, hp := Block56064.hp698773, r := 453339, t := 438481, hrt := by decide, hc1 := Block56064.hc1698773, hpExp := Block56064.hpExp698773, ht := by decide },
  { original := ⟨56272, by norm_num⟩, p := 698779, hp := Block56064.hp698779, r := 83056, t := 237566, hrt := by decide, hc1 := Block56064.hc1698779, hpExp := Block56064.hpExp698779, ht := by decide },
  { original := ⟨56273, by norm_num⟩, p := 698821, hp := Block56064.hp698821, r := 258172, t := 270785, hrt := by decide, hc1 := Block56064.hc1698821, hpExp := Block56064.hpExp698821, ht := by decide },
  { original := ⟨56274, by norm_num⟩, p := 698821, hp := Block56064.hp698821, r := 635997, t := 252214, hrt := by decide, hc1 := Block56064.hc1698821, hpExp := Block56064.hpExp698821, ht := by decide },
  { original := ⟨56275, by norm_num⟩, p := 698821, hp := Block56064.hp698821, r := 636868, t := 175822, hrt := by decide, hc1 := Block56064.hc1698821, hpExp := Block56064.hpExp698821, ht := by decide },
  { original := ⟨56276, by norm_num⟩, p := 698827, hp := Block56064.hp698827, r := 409448, t := 623058, hrt := by decide, hc1 := Block56064.hc1698827, hpExp := Block56064.hpExp698827, ht := by decide },
  { original := ⟨56277, by norm_num⟩, p := 698827, hp := Block56064.hp698827, r := 448882, t := 431696, hrt := by decide, hc1 := Block56064.hc1698827, hpExp := Block56064.hpExp698827, ht := by decide },
  { original := ⟨56278, by norm_num⟩, p := 698827, hp := Block56064.hp698827, r := 604103, t := 342900, hrt := by decide, hc1 := Block56064.hc1698827, hpExp := Block56064.hpExp698827, ht := by decide },
  { original := ⟨56279, by norm_num⟩, p := 698849, hp := Block56064.hp698849, r := 373293, t := 651338, hrt := by decide, hc1 := Block56064.hc1698849, hpExp := Block56064.hpExp698849, ht := by decide },
  { original := ⟨56280, by norm_num⟩, p := 698891, hp := Block56064.hp698891, r := 351628, t := 229915, hrt := by decide, hc1 := Block56064.hc1698891, hpExp := Block56064.hpExp698891, ht := by decide },
  { original := ⟨56281, by norm_num⟩, p := 698899, hp := Block56064.hp698899, r := 654394, t := 371387, hrt := by decide, hc1 := Block56064.hc1698899, hpExp := Block56064.hpExp698899, ht := by decide },
  { original := ⟨56282, by norm_num⟩, p := 698903, hp := Block56064.hp698903, r := 313439, t := 224901, hrt := by decide, hc1 := Block56064.hc1698903, hpExp := Block56064.hpExp698903, ht := by decide },
  { original := ⟨56283, by norm_num⟩, p := 698923, hp := Block56064.hp698923, r := 383580, t := 240007, hrt := by decide, hc1 := Block56064.hc1698923, hpExp := Block56064.hpExp698923, ht := by decide },
  { original := ⟨56284, by norm_num⟩, p := 698939, hp := Block56064.hp698939, r := 559266, t := 353776, hrt := by decide, hc1 := Block56064.hc1698939, hpExp := Block56064.hpExp698939, ht := by decide },
  { original := ⟨56285, by norm_num⟩, p := 698977, hp := Block56064.hp698977, r := 580175, t := 637276, hrt := by decide, hc1 := Block56064.hc1698977, hpExp := Block56064.hpExp698977, ht := by decide },
  { original := ⟨56286, by norm_num⟩, p := 698983, hp := Block56064.hp698983, r := 477290, t := 182077, hrt := by decide, hc1 := Block56064.hc1698983, hpExp := Block56064.hpExp698983, ht := by decide },
  { original := ⟨56287, by norm_num⟩, p := 699001, hp := Block56064.hp699001, r := 71109, t := 682915, hrt := by decide, hc1 := Block56064.hc1699001, hpExp := Block56064.hpExp699001, ht := by decide },
  { original := ⟨56288, by norm_num⟩, p := 699001, hp := Block56064.hp699001, r := 180071, t := 538023, hrt := by decide, hc1 := Block56064.hc1699001, hpExp := Block56064.hpExp699001, ht := by decide },
  { original := ⟨56289, by norm_num⟩, p := 699001, hp := Block56064.hp699001, r := 646682, t := 177064, hrt := by decide, hc1 := Block56064.hc1699001, hpExp := Block56064.hpExp699001, ht := by decide },
  { original := ⟨56290, by norm_num⟩, p := 699007, hp := Block56064.hp699007, r := 505387, t := 412453, hrt := by decide, hc1 := Block56064.hc1699007, hpExp := Block56064.hpExp699007, ht := by decide },
  { original := ⟨56291, by norm_num⟩, p := 699037, hp := Block56064.hp699037, r := 245889, t := 21807, hrt := by decide, hc1 := Block56064.hc1699037, hpExp := Block56064.hpExp699037, ht := by decide },
  { original := ⟨56292, by norm_num⟩, p := 699053, hp := Block56064.hp699053, r := 189695, t := 633015, hrt := by decide, hc1 := Block56064.hc1699053, hpExp := Block56064.hpExp699053, ht := by decide },
  { original := ⟨56293, by norm_num⟩, p := 699077, hp := Block56064.hp699077, r := 552868, t := 173827, hrt := by decide, hc1 := Block56064.hc1699077, hpExp := Block56064.hpExp699077, ht := by decide },
  { original := ⟨56294, by norm_num⟩, p := 699113, hp := Block56064.hp699113, r := 212212, t := 295442, hrt := by decide, hc1 := Block56064.hc1699113, hpExp := Block56064.hpExp699113, ht := by decide },
  { original := ⟨56295, by norm_num⟩, p := 699113, hp := Block56064.hp699113, r := 389286, t := 144770, hrt := by decide, hc1 := Block56064.hc1699113, hpExp := Block56064.hpExp699113, ht := by decide },
  { original := ⟨56296, by norm_num⟩, p := 699113, hp := Block56064.hp699113, r := 609900, t := 258901, hrt := by decide, hc1 := Block56064.hc1699113, hpExp := Block56064.hpExp699113, ht := by decide },
  { original := ⟨56297, by norm_num⟩, p := 699119, hp := Block56064.hp699119, r := 126388, t := 44197, hrt := by decide, hc1 := Block56064.hc1699119, hpExp := Block56064.hpExp699119, ht := by decide },
  { original := ⟨56298, by norm_num⟩, p := 699133, hp := Block56064.hp699133, r := 104730, t := 34413, hrt := by decide, hc1 := Block56064.hc1699133, hpExp := Block56064.hpExp699133, ht := by decide },
  { original := ⟨56299, by norm_num⟩, p := 699157, hp := Block56064.hp699157, r := 501609, t := 42078, hrt := by decide, hc1 := Block56064.hc1699157, hpExp := Block56064.hpExp699157, ht := by decide },
  { original := ⟨56300, by norm_num⟩, p := 699169, hp := Block56064.hp699169, r := 155822, t := 85708, hrt := by decide, hc1 := Block56064.hc1699169, hpExp := Block56064.hpExp699169, ht := by decide },
  { original := ⟨56301, by norm_num⟩, p := 699187, hp := Block56064.hp699187, r := 201598, t := 210979, hrt := by decide, hc1 := Block56064.hc1699187, hpExp := Block56064.hpExp699187, ht := by decide },
  { original := ⟨56302, by norm_num⟩, p := 699217, hp := Block56064.hp699217, r := 92475, t := 567286, hrt := by decide, hc1 := Block56064.hc1699217, hpExp := Block56064.hpExp699217, ht := by decide },
  { original := ⟨56303, by norm_num⟩, p := 699217, hp := Block56064.hp699217, r := 329061, t := 110285, hrt := by decide, hc1 := Block56064.hc1699217, hpExp := Block56064.hpExp699217, ht := by decide },
  { original := ⟨56304, by norm_num⟩, p := 699217, hp := Block56064.hp699217, r := 431524, t := 21646, hrt := by decide, hc1 := Block56064.hc1699217, hpExp := Block56064.hpExp699217, ht := by decide },
  { original := ⟨56305, by norm_num⟩, p := 699271, hp := Block56064.hp699271, r := 351882, t := 611803, hrt := by decide, hc1 := Block56064.hc1699271, hpExp := Block56064.hpExp699271, ht := by decide },
  { original := ⟨56306, by norm_num⟩, p := 699271, hp := Block56064.hp699271, r := 617405, t := 376207, hrt := by decide, hc1 := Block56064.hc1699271, hpExp := Block56064.hpExp699271, ht := by decide },
  { original := ⟨56307, by norm_num⟩, p := 699271, hp := Block56064.hp699271, r := 627447, t := 410532, hrt := by decide, hc1 := Block56064.hc1699271, hpExp := Block56064.hpExp699271, ht := by decide },
  { original := ⟨56308, by norm_num⟩, p := 699287, hp := Block56064.hp699287, r := 163990, t := 479014, hrt := by decide, hc1 := Block56064.hc1699287, hpExp := Block56064.hpExp699287, ht := by decide },
  { original := ⟨56309, by norm_num⟩, p := 699289, hp := Block56064.hp699289, r := 224822, t := 273108, hrt := by decide, hc1 := Block56064.hc1699289, hpExp := Block56064.hpExp699289, ht := by decide },
  { original := ⟨56310, by norm_num⟩, p := 699289, hp := Block56064.hp699289, r := 289209, t := 467790, hrt := by decide, hc1 := Block56064.hc1699289, hpExp := Block56064.hpExp699289, ht := by decide },
  { original := ⟨56311, by norm_num⟩, p := 699289, hp := Block56064.hp699289, r := 595948, t := 657680, hrt := by decide, hc1 := Block56064.hc1699289, hpExp := Block56064.hpExp699289, ht := by decide },
  { original := ⟨56312, by norm_num⟩, p := 699299, hp := Block56064.hp699299, r := 32244, t := 236280, hrt := by decide, hc1 := Block56064.hc1699299, hpExp := Block56064.hpExp699299, ht := by decide },
  { original := ⟨56313, by norm_num⟩, p := 699299, hp := Block56064.hp699299, r := 177217, t := 35439, hrt := by decide, hc1 := Block56064.hc1699299, hpExp := Block56064.hpExp699299, ht := by decide },
  { original := ⟨56314, by norm_num⟩, p := 699299, hp := Block56064.hp699299, r := 652551, t := 427580, hrt := by decide, hc1 := Block56064.hc1699299, hpExp := Block56064.hpExp699299, ht := by decide },
  { original := ⟨56315, by norm_num⟩, p := 699319, hp := Block56064.hp699319, r := 543624, t := 166115, hrt := by decide, hc1 := Block56064.hc1699319, hpExp := Block56064.hpExp699319, ht := by decide },
  { original := ⟨56316, by norm_num⟩, p := 699323, hp := Block56064.hp699323, r := 403874, t := 425925, hrt := by decide, hc1 := Block56064.hc1699323, hpExp := Block56064.hpExp699323, ht := by decide },
  { original := ⟨56317, by norm_num⟩, p := 699343, hp := Block56064.hp699343, r := 569812, t := 647845, hrt := by decide, hc1 := Block56064.hc1699343, hpExp := Block56064.hpExp699343, ht := by decide },
  { original := ⟨56318, by norm_num⟩, p := 699367, hp := Block56064.hp699367, r := 479428, t := 49884, hrt := by decide, hc1 := Block56064.hc1699367, hpExp := Block56064.hpExp699367, ht := by decide },
  { original := ⟨56319, by norm_num⟩, p := 699373, hp := Block56064.hp699373, r := 317747, t := 503113, hrt := by decide, hc1 := Block56064.hc1699373, hpExp := Block56064.hpExp699373, ht := by decide },
  { original := ⟨56320, by norm_num⟩, p := 699373, hp := Block56064.hp699373, r := 561235, t := 74750, hrt := by decide, hc1 := Block56064.hc1699373, hpExp := Block56064.hpExp699373, ht := by decide },
  { original := ⟨56321, by norm_num⟩, p := 699373, hp := Block56064.hp699373, r := 662807, t := 121510, hrt := by decide, hc1 := Block56064.hc1699373, hpExp := Block56064.hpExp699373, ht := by decide },
  { original := ⟨56322, by norm_num⟩, p := 699379, hp := Block56064.hp699379, r := 541637, t := 25920, hrt := by decide, hc1 := Block56064.hc1699379, hpExp := Block56064.hpExp699379, ht := by decide },
  { original := ⟨56323, by norm_num⟩, p := 699383, hp := Block56064.hp699383, r := 154347, t := 85639, hrt := by decide, hc1 := Block56064.hc1699383, hpExp := Block56064.hpExp699383, ht := by decide },
  { original := ⟨56324, by norm_num⟩, p := 699401, hp := Block56064.hp699401, r := 207364, t := 375958, hrt := by decide, hc1 := Block56064.hc1699401, hpExp := Block56064.hpExp699401, ht := by decide },
  { original := ⟨56325, by norm_num⟩, p := 699401, hp := Block56064.hp699401, r := 350496, t := 281452, hrt := by decide, hc1 := Block56064.hc1699401, hpExp := Block56064.hpExp699401, ht := by decide },
  { original := ⟨56326, by norm_num⟩, p := 699401, hp := Block56064.hp699401, r := 646043, t := 41991, hrt := by decide, hc1 := Block56064.hc1699401, hpExp := Block56064.hpExp699401, ht := by decide },
  { original := ⟨56327, by norm_num⟩, p := 699427, hp := Block56064.hp699427, r := 221758, t := 288143, hrt := by decide, hc1 := Block56064.hc1699427, hpExp := Block56064.hpExp699427, ht := by decide },
  { original := ⟨56328, by norm_num⟩, p := 699427, hp := Block56064.hp699427, r := 351724, t := 284783, hrt := by decide, hc1 := Block56064.hc1699427, hpExp := Block56064.hpExp699427, ht := by decide },
  { original := ⟨56329, by norm_num⟩, p := 699427, hp := Block56064.hp699427, r := 571464, t := 126501, hrt := by decide, hc1 := Block56064.hc1699427, hpExp := Block56064.hpExp699427, ht := by decide },
  { original := ⟨56330, by norm_num⟩, p := 699449, hp := Block56064.hp699449, r := 204593, t := 54292, hrt := by decide, hc1 := Block56064.hc1699449, hpExp := Block56064.hpExp699449, ht := by decide },
  { original := ⟨56331, by norm_num⟩, p := 699463, hp := Block56064.hp699463, r := 334685, t := 30715, hrt := by decide, hc1 := Block56064.hc1699463, hpExp := Block56064.hpExp699463, ht := by decide },
  { original := ⟨56332, by norm_num⟩, p := 699469, hp := Block56064.hp699469, r := 469020, t := 147154, hrt := by decide, hc1 := Block56064.hc1699469, hpExp := Block56064.hpExp699469, ht := by decide },
  { original := ⟨56333, by norm_num⟩, p := 699469, hp := Block56064.hp699469, r := 477858, t := 199295, hrt := by decide, hc1 := Block56064.hc1699469, hpExp := Block56064.hpExp699469, ht := by decide },
  { original := ⟨56334, by norm_num⟩, p := 699469, hp := Block56064.hp699469, r := 667671, t := 353020, hrt := by decide, hc1 := Block56064.hc1699469, hpExp := Block56064.hpExp699469, ht := by decide },
  { original := ⟨56335, by norm_num⟩, p := 699493, hp := Block56064.hp699493, r := 13892, t := 551981, hrt := by decide, hc1 := Block56064.hc1699493, hpExp := Block56064.hpExp699493, ht := by decide },
  { original := ⟨56336, by norm_num⟩, p := 699493, hp := Block56064.hp699493, r := 377404, t := 279043, hrt := by decide, hc1 := Block56064.hc1699493, hpExp := Block56064.hpExp699493, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime56064 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert56064 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert56064_original : CertSeq 56064 cert56064 := by intro i; fin_cases i <;> rfl

theorem cert56064_rawRoot (i : Fin 256) : rawEval (cert56064 i).p (cert56064 i).r = 0 := by
  exact cert_rawRoot (cert56064 i)

@[simp] theorem prime56064_absNorm (i : Fin 256) :
    (prime56064 i).asIdeal.absNorm = (cert56064 i).p := by
  simp [prime56064]

@[simp] theorem prime56064_inertiaDeg (i : Fin 256) :
    (prime56064 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime56064]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert56064_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert56064_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime56064_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime56064_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
