import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block24576
theorem hp281947 : Nat.Prime 281947 := by norm_num
theorem hc1281947 : (K28Cubic.c1 : ZMod 281947) ≠ 0 := by decide
theorem hpExp281947 : ¬ 281947 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 281947 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp281959 : Nat.Prime 281959 := by norm_num
theorem hc1281959 : (K28Cubic.c1 : ZMod 281959) ≠ 0 := by decide
theorem hpExp281959 : ¬ 281959 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 281959 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp281989 : Nat.Prime 281989 := by norm_num
theorem hc1281989 : (K28Cubic.c1 : ZMod 281989) ≠ 0 := by decide
theorem hpExp281989 : ¬ 281989 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 281989 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp281993 : Nat.Prime 281993 := by norm_num
theorem hc1281993 : (K28Cubic.c1 : ZMod 281993) ≠ 0 := by decide
theorem hpExp281993 : ¬ 281993 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 281993 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp282001 : Nat.Prime 282001 := by norm_num
theorem hc1282001 : (K28Cubic.c1 : ZMod 282001) ≠ 0 := by decide
theorem hpExp282001 : ¬ 282001 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 282001 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp282011 : Nat.Prime 282011 := by norm_num
theorem hc1282011 : (K28Cubic.c1 : ZMod 282011) ≠ 0 := by decide
theorem hpExp282011 : ¬ 282011 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 282011 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp282019 : Nat.Prime 282019 := by norm_num
theorem hc1282019 : (K28Cubic.c1 : ZMod 282019) ≠ 0 := by decide
theorem hpExp282019 : ¬ 282019 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 282019 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp282059 : Nat.Prime 282059 := by norm_num
theorem hc1282059 : (K28Cubic.c1 : ZMod 282059) ≠ 0 := by decide
theorem hpExp282059 : ¬ 282059 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 282059 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp282071 : Nat.Prime 282071 := by norm_num
theorem hc1282071 : (K28Cubic.c1 : ZMod 282071) ≠ 0 := by decide
theorem hpExp282071 : ¬ 282071 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 282071 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp282089 : Nat.Prime 282089 := by norm_num
theorem hc1282089 : (K28Cubic.c1 : ZMod 282089) ≠ 0 := by decide
theorem hpExp282089 : ¬ 282089 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 282089 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp282091 : Nat.Prime 282091 := by norm_num
theorem hc1282091 : (K28Cubic.c1 : ZMod 282091) ≠ 0 := by decide
theorem hpExp282091 : ¬ 282091 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 282091 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp282097 : Nat.Prime 282097 := by norm_num
theorem hc1282097 : (K28Cubic.c1 : ZMod 282097) ≠ 0 := by decide
theorem hpExp282097 : ¬ 282097 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 282097 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp282101 : Nat.Prime 282101 := by norm_num
theorem hc1282101 : (K28Cubic.c1 : ZMod 282101) ≠ 0 := by decide
theorem hpExp282101 : ¬ 282101 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 282101 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp282127 : Nat.Prime 282127 := by norm_num
theorem hc1282127 : (K28Cubic.c1 : ZMod 282127) ≠ 0 := by decide
theorem hpExp282127 : ¬ 282127 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 282127 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp282167 : Nat.Prime 282167 := by norm_num
theorem hc1282167 : (K28Cubic.c1 : ZMod 282167) ≠ 0 := by decide
theorem hpExp282167 : ¬ 282167 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 282167 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp282221 : Nat.Prime 282221 := by norm_num
theorem hc1282221 : (K28Cubic.c1 : ZMod 282221) ≠ 0 := by decide
theorem hpExp282221 : ¬ 282221 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 282221 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp282229 : Nat.Prime 282229 := by norm_num
theorem hc1282229 : (K28Cubic.c1 : ZMod 282229) ≠ 0 := by decide
theorem hpExp282229 : ¬ 282229 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 282229 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp282239 : Nat.Prime 282239 := by norm_num
theorem hc1282239 : (K28Cubic.c1 : ZMod 282239) ≠ 0 := by decide
theorem hpExp282239 : ¬ 282239 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 282239 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp282241 : Nat.Prime 282241 := by norm_num
theorem hc1282241 : (K28Cubic.c1 : ZMod 282241) ≠ 0 := by decide
theorem hpExp282241 : ¬ 282241 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 282241 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp282281 : Nat.Prime 282281 := by norm_num
theorem hc1282281 : (K28Cubic.c1 : ZMod 282281) ≠ 0 := by decide
theorem hpExp282281 : ¬ 282281 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 282281 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp282311 : Nat.Prime 282311 := by norm_num
theorem hc1282311 : (K28Cubic.c1 : ZMod 282311) ≠ 0 := by decide
theorem hpExp282311 : ¬ 282311 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 282311 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp282313 : Nat.Prime 282313 := by norm_num
theorem hc1282313 : (K28Cubic.c1 : ZMod 282313) ≠ 0 := by decide
theorem hpExp282313 : ¬ 282313 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 282313 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp282349 : Nat.Prime 282349 := by norm_num
theorem hc1282349 : (K28Cubic.c1 : ZMod 282349) ≠ 0 := by decide
theorem hpExp282349 : ¬ 282349 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 282349 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp282377 : Nat.Prime 282377 := by norm_num
theorem hc1282377 : (K28Cubic.c1 : ZMod 282377) ≠ 0 := by decide
theorem hpExp282377 : ¬ 282377 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 282377 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp282383 : Nat.Prime 282383 := by norm_num
theorem hc1282383 : (K28Cubic.c1 : ZMod 282383) ≠ 0 := by decide
theorem hpExp282383 : ¬ 282383 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 282383 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp282391 : Nat.Prime 282391 := by norm_num
theorem hc1282391 : (K28Cubic.c1 : ZMod 282391) ≠ 0 := by decide
theorem hpExp282391 : ¬ 282391 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 282391 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp282407 : Nat.Prime 282407 := by norm_num
theorem hc1282407 : (K28Cubic.c1 : ZMod 282407) ≠ 0 := by decide
theorem hpExp282407 : ¬ 282407 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 282407 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp282413 : Nat.Prime 282413 := by norm_num
theorem hc1282413 : (K28Cubic.c1 : ZMod 282413) ≠ 0 := by decide
theorem hpExp282413 : ¬ 282413 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 282413 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp282461 : Nat.Prime 282461 := by norm_num
theorem hc1282461 : (K28Cubic.c1 : ZMod 282461) ≠ 0 := by decide
theorem hpExp282461 : ¬ 282461 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 282461 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp282487 : Nat.Prime 282487 := by norm_num
theorem hc1282487 : (K28Cubic.c1 : ZMod 282487) ≠ 0 := by decide
theorem hpExp282487 : ¬ 282487 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 282487 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp282493 : Nat.Prime 282493 := by norm_num
theorem hc1282493 : (K28Cubic.c1 : ZMod 282493) ≠ 0 := by decide
theorem hpExp282493 : ¬ 282493 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 282493 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp282559 : Nat.Prime 282559 := by norm_num
theorem hc1282559 : (K28Cubic.c1 : ZMod 282559) ≠ 0 := by decide
theorem hpExp282559 : ¬ 282559 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 282559 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp282563 : Nat.Prime 282563 := by norm_num
theorem hc1282563 : (K28Cubic.c1 : ZMod 282563) ≠ 0 := by decide
theorem hpExp282563 : ¬ 282563 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 282563 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp282571 : Nat.Prime 282571 := by norm_num
theorem hc1282571 : (K28Cubic.c1 : ZMod 282571) ≠ 0 := by decide
theorem hpExp282571 : ¬ 282571 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 282571 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp282577 : Nat.Prime 282577 := by norm_num
theorem hc1282577 : (K28Cubic.c1 : ZMod 282577) ≠ 0 := by decide
theorem hpExp282577 : ¬ 282577 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 282577 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp282589 : Nat.Prime 282589 := by norm_num
theorem hc1282589 : (K28Cubic.c1 : ZMod 282589) ≠ 0 := by decide
theorem hpExp282589 : ¬ 282589 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 282589 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp282599 : Nat.Prime 282599 := by norm_num
theorem hc1282599 : (K28Cubic.c1 : ZMod 282599) ≠ 0 := by decide
theorem hpExp282599 : ¬ 282599 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 282599 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp282617 : Nat.Prime 282617 := by norm_num
theorem hc1282617 : (K28Cubic.c1 : ZMod 282617) ≠ 0 := by decide
theorem hpExp282617 : ¬ 282617 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 282617 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp282661 : Nat.Prime 282661 := by norm_num
theorem hc1282661 : (K28Cubic.c1 : ZMod 282661) ≠ 0 := by decide
theorem hpExp282661 : ¬ 282661 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 282661 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp282679 : Nat.Prime 282679 := by norm_num
theorem hc1282679 : (K28Cubic.c1 : ZMod 282679) ≠ 0 := by decide
theorem hpExp282679 : ¬ 282679 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 282679 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp282683 : Nat.Prime 282683 := by norm_num
theorem hc1282683 : (K28Cubic.c1 : ZMod 282683) ≠ 0 := by decide
theorem hpExp282683 : ¬ 282683 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 282683 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp282691 : Nat.Prime 282691 := by norm_num
theorem hc1282691 : (K28Cubic.c1 : ZMod 282691) ≠ 0 := by decide
theorem hpExp282691 : ¬ 282691 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 282691 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp282697 : Nat.Prime 282697 := by norm_num
theorem hc1282697 : (K28Cubic.c1 : ZMod 282697) ≠ 0 := by decide
theorem hpExp282697 : ¬ 282697 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 282697 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp282703 : Nat.Prime 282703 := by norm_num
theorem hc1282703 : (K28Cubic.c1 : ZMod 282703) ≠ 0 := by decide
theorem hpExp282703 : ¬ 282703 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 282703 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp282707 : Nat.Prime 282707 := by norm_num
theorem hc1282707 : (K28Cubic.c1 : ZMod 282707) ≠ 0 := by decide
theorem hpExp282707 : ¬ 282707 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 282707 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp282713 : Nat.Prime 282713 := by norm_num
theorem hc1282713 : (K28Cubic.c1 : ZMod 282713) ≠ 0 := by decide
theorem hpExp282713 : ¬ 282713 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 282713 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp282767 : Nat.Prime 282767 := by norm_num
theorem hc1282767 : (K28Cubic.c1 : ZMod 282767) ≠ 0 := by decide
theorem hpExp282767 : ¬ 282767 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 282767 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp282769 : Nat.Prime 282769 := by norm_num
theorem hc1282769 : (K28Cubic.c1 : ZMod 282769) ≠ 0 := by decide
theorem hpExp282769 : ¬ 282769 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 282769 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp282773 : Nat.Prime 282773 := by norm_num
theorem hc1282773 : (K28Cubic.c1 : ZMod 282773) ≠ 0 := by decide
theorem hpExp282773 : ¬ 282773 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 282773 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp282833 : Nat.Prime 282833 := by norm_num
theorem hc1282833 : (K28Cubic.c1 : ZMod 282833) ≠ 0 := by decide
theorem hpExp282833 : ¬ 282833 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 282833 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp282847 : Nat.Prime 282847 := by norm_num
theorem hc1282847 : (K28Cubic.c1 : ZMod 282847) ≠ 0 := by decide
theorem hpExp282847 : ¬ 282847 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 282847 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp282869 : Nat.Prime 282869 := by norm_num
theorem hc1282869 : (K28Cubic.c1 : ZMod 282869) ≠ 0 := by decide
theorem hpExp282869 : ¬ 282869 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 282869 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp282881 : Nat.Prime 282881 := by norm_num
theorem hc1282881 : (K28Cubic.c1 : ZMod 282881) ≠ 0 := by decide
theorem hpExp282881 : ¬ 282881 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 282881 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp282889 : Nat.Prime 282889 := by norm_num
theorem hc1282889 : (K28Cubic.c1 : ZMod 282889) ≠ 0 := by decide
theorem hpExp282889 : ¬ 282889 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 282889 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp282907 : Nat.Prime 282907 := by norm_num
theorem hc1282907 : (K28Cubic.c1 : ZMod 282907) ≠ 0 := by decide
theorem hpExp282907 : ¬ 282907 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 282907 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp282911 : Nat.Prime 282911 := by norm_num
theorem hc1282911 : (K28Cubic.c1 : ZMod 282911) ≠ 0 := by decide
theorem hpExp282911 : ¬ 282911 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 282911 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp282913 : Nat.Prime 282913 := by norm_num
theorem hc1282913 : (K28Cubic.c1 : ZMod 282913) ≠ 0 := by decide
theorem hpExp282913 : ¬ 282913 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 282913 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp282917 : Nat.Prime 282917 := by norm_num
theorem hc1282917 : (K28Cubic.c1 : ZMod 282917) ≠ 0 := by decide
theorem hpExp282917 : ¬ 282917 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 282917 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp282959 : Nat.Prime 282959 := by norm_num
theorem hc1282959 : (K28Cubic.c1 : ZMod 282959) ≠ 0 := by decide
theorem hpExp282959 : ¬ 282959 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 282959 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp282973 : Nat.Prime 282973 := by norm_num
theorem hc1282973 : (K28Cubic.c1 : ZMod 282973) ≠ 0 := by decide
theorem hpExp282973 : ¬ 282973 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 282973 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp282977 : Nat.Prime 282977 := by norm_num
theorem hc1282977 : (K28Cubic.c1 : ZMod 282977) ≠ 0 := by decide
theorem hpExp282977 : ¬ 282977 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 282977 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp282991 : Nat.Prime 282991 := by norm_num
theorem hc1282991 : (K28Cubic.c1 : ZMod 282991) ≠ 0 := by decide
theorem hpExp282991 : ¬ 282991 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 282991 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp283001 : Nat.Prime 283001 := by norm_num
theorem hc1283001 : (K28Cubic.c1 : ZMod 283001) ≠ 0 := by decide
theorem hpExp283001 : ¬ 283001 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 283001 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp283009 : Nat.Prime 283009 := by norm_num
theorem hc1283009 : (K28Cubic.c1 : ZMod 283009) ≠ 0 := by decide
theorem hpExp283009 : ¬ 283009 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 283009 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp283093 : Nat.Prime 283093 := by norm_num
theorem hc1283093 : (K28Cubic.c1 : ZMod 283093) ≠ 0 := by decide
theorem hpExp283093 : ¬ 283093 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 283093 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp283097 : Nat.Prime 283097 := by norm_num
theorem hc1283097 : (K28Cubic.c1 : ZMod 283097) ≠ 0 := by decide
theorem hpExp283097 : ¬ 283097 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 283097 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp283099 : Nat.Prime 283099 := by norm_num
theorem hc1283099 : (K28Cubic.c1 : ZMod 283099) ≠ 0 := by decide
theorem hpExp283099 : ¬ 283099 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 283099 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp283111 : Nat.Prime 283111 := by norm_num
theorem hc1283111 : (K28Cubic.c1 : ZMod 283111) ≠ 0 := by decide
theorem hpExp283111 : ¬ 283111 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 283111 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp283117 : Nat.Prime 283117 := by norm_num
theorem hc1283117 : (K28Cubic.c1 : ZMod 283117) ≠ 0 := by decide
theorem hpExp283117 : ¬ 283117 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 283117 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp283121 : Nat.Prime 283121 := by norm_num
theorem hc1283121 : (K28Cubic.c1 : ZMod 283121) ≠ 0 := by decide
theorem hpExp283121 : ¬ 283121 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 283121 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp283133 : Nat.Prime 283133 := by norm_num
theorem hc1283133 : (K28Cubic.c1 : ZMod 283133) ≠ 0 := by decide
theorem hpExp283133 : ¬ 283133 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 283133 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp283159 : Nat.Prime 283159 := by norm_num
theorem hc1283159 : (K28Cubic.c1 : ZMod 283159) ≠ 0 := by decide
theorem hpExp283159 : ¬ 283159 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 283159 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp283163 : Nat.Prime 283163 := by norm_num
theorem hc1283163 : (K28Cubic.c1 : ZMod 283163) ≠ 0 := by decide
theorem hpExp283163 : ¬ 283163 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 283163 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp283193 : Nat.Prime 283193 := by norm_num
theorem hc1283193 : (K28Cubic.c1 : ZMod 283193) ≠ 0 := by decide
theorem hpExp283193 : ¬ 283193 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 283193 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp283211 : Nat.Prime 283211 := by norm_num
theorem hc1283211 : (K28Cubic.c1 : ZMod 283211) ≠ 0 := by decide
theorem hpExp283211 : ¬ 283211 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 283211 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp283267 : Nat.Prime 283267 := by norm_num
theorem hc1283267 : (K28Cubic.c1 : ZMod 283267) ≠ 0 := by decide
theorem hpExp283267 : ¬ 283267 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 283267 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp283277 : Nat.Prime 283277 := by norm_num
theorem hc1283277 : (K28Cubic.c1 : ZMod 283277) ≠ 0 := by decide
theorem hpExp283277 : ¬ 283277 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 283277 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp283289 : Nat.Prime 283289 := by norm_num
theorem hc1283289 : (K28Cubic.c1 : ZMod 283289) ≠ 0 := by decide
theorem hpExp283289 : ¬ 283289 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 283289 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp283369 : Nat.Prime 283369 := by norm_num
theorem hc1283369 : (K28Cubic.c1 : ZMod 283369) ≠ 0 := by decide
theorem hpExp283369 : ¬ 283369 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 283369 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp283397 : Nat.Prime 283397 := by norm_num
theorem hc1283397 : (K28Cubic.c1 : ZMod 283397) ≠ 0 := by decide
theorem hpExp283397 : ¬ 283397 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 283397 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp283411 : Nat.Prime 283411 := by norm_num
theorem hc1283411 : (K28Cubic.c1 : ZMod 283411) ≠ 0 := by decide
theorem hpExp283411 : ¬ 283411 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 283411 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp283463 : Nat.Prime 283463 := by norm_num
theorem hc1283463 : (K28Cubic.c1 : ZMod 283463) ≠ 0 := by decide
theorem hpExp283463 : ¬ 283463 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 283463 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp283501 : Nat.Prime 283501 := by norm_num
theorem hc1283501 : (K28Cubic.c1 : ZMod 283501) ≠ 0 := by decide
theorem hpExp283501 : ¬ 283501 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 283501 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp283511 : Nat.Prime 283511 := by norm_num
theorem hc1283511 : (K28Cubic.c1 : ZMod 283511) ≠ 0 := by decide
theorem hpExp283511 : ¬ 283511 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 283511 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp283519 : Nat.Prime 283519 := by norm_num
theorem hc1283519 : (K28Cubic.c1 : ZMod 283519) ≠ 0 := by decide
theorem hpExp283519 : ¬ 283519 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 283519 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp283541 : Nat.Prime 283541 := by norm_num
theorem hc1283541 : (K28Cubic.c1 : ZMod 283541) ≠ 0 := by decide
theorem hpExp283541 : ¬ 283541 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 283541 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp283553 : Nat.Prime 283553 := by norm_num
theorem hc1283553 : (K28Cubic.c1 : ZMod 283553) ≠ 0 := by decide
theorem hpExp283553 : ¬ 283553 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 283553 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp283573 : Nat.Prime 283573 := by norm_num
theorem hc1283573 : (K28Cubic.c1 : ZMod 283573) ≠ 0 := by decide
theorem hpExp283573 : ¬ 283573 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 283573 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp283583 : Nat.Prime 283583 := by norm_num
theorem hc1283583 : (K28Cubic.c1 : ZMod 283583) ≠ 0 := by decide
theorem hpExp283583 : ¬ 283583 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 283583 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp283601 : Nat.Prime 283601 := by norm_num
theorem hc1283601 : (K28Cubic.c1 : ZMod 283601) ≠ 0 := by decide
theorem hpExp283601 : ¬ 283601 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 283601 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp283631 : Nat.Prime 283631 := by norm_num
theorem hc1283631 : (K28Cubic.c1 : ZMod 283631) ≠ 0 := by decide
theorem hpExp283631 : ¬ 283631 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 283631 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp283637 : Nat.Prime 283637 := by norm_num
theorem hc1283637 : (K28Cubic.c1 : ZMod 283637) ≠ 0 := by decide
theorem hpExp283637 : ¬ 283637 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 283637 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp283639 : Nat.Prime 283639 := by norm_num
theorem hc1283639 : (K28Cubic.c1 : ZMod 283639) ≠ 0 := by decide
theorem hpExp283639 : ¬ 283639 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 283639 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp283669 : Nat.Prime 283669 := by norm_num
theorem hc1283669 : (K28Cubic.c1 : ZMod 283669) ≠ 0 := by decide
theorem hpExp283669 : ¬ 283669 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 283669 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp283687 : Nat.Prime 283687 := by norm_num
theorem hc1283687 : (K28Cubic.c1 : ZMod 283687) ≠ 0 := by decide
theorem hpExp283687 : ¬ 283687 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 283687 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp283741 : Nat.Prime 283741 := by norm_num
theorem hc1283741 : (K28Cubic.c1 : ZMod 283741) ≠ 0 := by decide
theorem hpExp283741 : ¬ 283741 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 283741 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp283763 : Nat.Prime 283763 := by norm_num
theorem hc1283763 : (K28Cubic.c1 : ZMod 283763) ≠ 0 := by decide
theorem hpExp283763 : ¬ 283763 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 283763 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp283799 : Nat.Prime 283799 := by norm_num
theorem hc1283799 : (K28Cubic.c1 : ZMod 283799) ≠ 0 := by decide
theorem hpExp283799 : ¬ 283799 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 283799 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp283817 : Nat.Prime 283817 := by norm_num
theorem hc1283817 : (K28Cubic.c1 : ZMod 283817) ≠ 0 := by decide
theorem hpExp283817 : ¬ 283817 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 283817 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp283831 : Nat.Prime 283831 := by norm_num
theorem hc1283831 : (K28Cubic.c1 : ZMod 283831) ≠ 0 := by decide
theorem hpExp283831 : ¬ 283831 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 283831 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp283837 : Nat.Prime 283837 := by norm_num
theorem hc1283837 : (K28Cubic.c1 : ZMod 283837) ≠ 0 := by decide
theorem hpExp283837 : ¬ 283837 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 283837 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp283909 : Nat.Prime 283909 := by norm_num
theorem hc1283909 : (K28Cubic.c1 : ZMod 283909) ≠ 0 := by decide
theorem hpExp283909 : ¬ 283909 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 283909 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp283937 : Nat.Prime 283937 := by norm_num
theorem hc1283937 : (K28Cubic.c1 : ZMod 283937) ≠ 0 := by decide
theorem hpExp283937 : ¬ 283937 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 283937 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp283949 : Nat.Prime 283949 := by norm_num
theorem hc1283949 : (K28Cubic.c1 : ZMod 283949) ≠ 0 := by decide
theorem hpExp283949 : ¬ 283949 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 283949 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp283957 : Nat.Prime 283957 := by norm_num
theorem hc1283957 : (K28Cubic.c1 : ZMod 283957) ≠ 0 := by decide
theorem hpExp283957 : ¬ 283957 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 283957 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp283961 : Nat.Prime 283961 := by norm_num
theorem hc1283961 : (K28Cubic.c1 : ZMod 283961) ≠ 0 := by decide
theorem hpExp283961 : ¬ 283961 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 283961 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp283979 : Nat.Prime 283979 := by norm_num
theorem hc1283979 : (K28Cubic.c1 : ZMod 283979) ≠ 0 := by decide
theorem hpExp283979 : ¬ 283979 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 283979 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp284003 : Nat.Prime 284003 := by norm_num
theorem hc1284003 : (K28Cubic.c1 : ZMod 284003) ≠ 0 := by decide
theorem hpExp284003 : ¬ 284003 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 284003 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp284023 : Nat.Prime 284023 := by norm_num
theorem hc1284023 : (K28Cubic.c1 : ZMod 284023) ≠ 0 := by decide
theorem hpExp284023 : ¬ 284023 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 284023 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp284057 : Nat.Prime 284057 := by norm_num
theorem hc1284057 : (K28Cubic.c1 : ZMod 284057) ≠ 0 := by decide
theorem hpExp284057 : ¬ 284057 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 284057 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp284059 : Nat.Prime 284059 := by norm_num
theorem hc1284059 : (K28Cubic.c1 : ZMod 284059) ≠ 0 := by decide
theorem hpExp284059 : ¬ 284059 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 284059 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp284093 : Nat.Prime 284093 := by norm_num
theorem hc1284093 : (K28Cubic.c1 : ZMod 284093) ≠ 0 := by decide
theorem hpExp284093 : ¬ 284093 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 284093 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp284117 : Nat.Prime 284117 := by norm_num
theorem hc1284117 : (K28Cubic.c1 : ZMod 284117) ≠ 0 := by decide
theorem hpExp284117 : ¬ 284117 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 284117 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp284129 : Nat.Prime 284129 := by norm_num
theorem hc1284129 : (K28Cubic.c1 : ZMod 284129) ≠ 0 := by decide
theorem hpExp284129 : ¬ 284129 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 284129 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp284159 : Nat.Prime 284159 := by norm_num
theorem hc1284159 : (K28Cubic.c1 : ZMod 284159) ≠ 0 := by decide
theorem hpExp284159 : ¬ 284159 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 284159 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp284173 : Nat.Prime 284173 := by norm_num
theorem hc1284173 : (K28Cubic.c1 : ZMod 284173) ≠ 0 := by decide
theorem hpExp284173 : ¬ 284173 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 284173 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp284191 : Nat.Prime 284191 := by norm_num
theorem hc1284191 : (K28Cubic.c1 : ZMod 284191) ≠ 0 := by decide
theorem hpExp284191 : ¬ 284191 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 284191 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp284201 : Nat.Prime 284201 := by norm_num
theorem hc1284201 : (K28Cubic.c1 : ZMod 284201) ≠ 0 := by decide
theorem hpExp284201 : ¬ 284201 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 284201 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp284227 : Nat.Prime 284227 := by norm_num
theorem hc1284227 : (K28Cubic.c1 : ZMod 284227) ≠ 0 := by decide
theorem hpExp284227 : ¬ 284227 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 284227 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp284231 : Nat.Prime 284231 := by norm_num
theorem hc1284231 : (K28Cubic.c1 : ZMod 284231) ≠ 0 := by decide
theorem hpExp284231 : ¬ 284231 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 284231 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp284237 : Nat.Prime 284237 := by norm_num
theorem hc1284237 : (K28Cubic.c1 : ZMod 284237) ≠ 0 := by decide
theorem hpExp284237 : ¬ 284237 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 284237 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp284243 : Nat.Prime 284243 := by norm_num
theorem hc1284243 : (K28Cubic.c1 : ZMod 284243) ≠ 0 := by decide
theorem hpExp284243 : ¬ 284243 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 284243 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp284261 : Nat.Prime 284261 := by norm_num
theorem hc1284261 : (K28Cubic.c1 : ZMod 284261) ≠ 0 := by decide
theorem hpExp284261 : ¬ 284261 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 284261 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp284269 : Nat.Prime 284269 := by norm_num
theorem hc1284269 : (K28Cubic.c1 : ZMod 284269) ≠ 0 := by decide
theorem hpExp284269 : ¬ 284269 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 284269 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp284311 : Nat.Prime 284311 := by norm_num
theorem hc1284311 : (K28Cubic.c1 : ZMod 284311) ≠ 0 := by decide
theorem hpExp284311 : ¬ 284311 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 284311 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp284341 : Nat.Prime 284341 := by norm_num
theorem hc1284341 : (K28Cubic.c1 : ZMod 284341) ≠ 0 := by decide
theorem hpExp284341 : ¬ 284341 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 284341 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp284377 : Nat.Prime 284377 := by norm_num
theorem hc1284377 : (K28Cubic.c1 : ZMod 284377) ≠ 0 := by decide
theorem hpExp284377 : ¬ 284377 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 284377 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp284387 : Nat.Prime 284387 := by norm_num
theorem hc1284387 : (K28Cubic.c1 : ZMod 284387) ≠ 0 := by decide
theorem hpExp284387 : ¬ 284387 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 284387 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp284407 : Nat.Prime 284407 := by norm_num
theorem hc1284407 : (K28Cubic.c1 : ZMod 284407) ≠ 0 := by decide
theorem hpExp284407 : ¬ 284407 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 284407 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp284423 : Nat.Prime 284423 := by norm_num
theorem hc1284423 : (K28Cubic.c1 : ZMod 284423) ≠ 0 := by decide
theorem hpExp284423 : ¬ 284423 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 284423 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp284429 : Nat.Prime 284429 := by norm_num
theorem hc1284429 : (K28Cubic.c1 : ZMod 284429) ≠ 0 := by decide
theorem hpExp284429 : ¬ 284429 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 284429 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp284447 : Nat.Prime 284447 := by norm_num
theorem hc1284447 : (K28Cubic.c1 : ZMod 284447) ≠ 0 := by decide
theorem hpExp284447 : ¬ 284447 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 284447 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp284467 : Nat.Prime 284467 := by norm_num
theorem hc1284467 : (K28Cubic.c1 : ZMod 284467) ≠ 0 := by decide
theorem hpExp284467 : ¬ 284467 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 284467 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp284489 : Nat.Prime 284489 := by norm_num
theorem hc1284489 : (K28Cubic.c1 : ZMod 284489) ≠ 0 := by decide
theorem hpExp284489 : ¬ 284489 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 284489 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp284509 : Nat.Prime 284509 := by norm_num
theorem hc1284509 : (K28Cubic.c1 : ZMod 284509) ≠ 0 := by decide
theorem hpExp284509 : ¬ 284509 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 284509 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp284521 : Nat.Prime 284521 := by norm_num
theorem hc1284521 : (K28Cubic.c1 : ZMod 284521) ≠ 0 := by decide
theorem hpExp284521 : ¬ 284521 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 284521 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp284527 : Nat.Prime 284527 := by norm_num
theorem hc1284527 : (K28Cubic.c1 : ZMod 284527) ≠ 0 := by decide
theorem hpExp284527 : ¬ 284527 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 284527 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp284539 : Nat.Prime 284539 := by norm_num
theorem hc1284539 : (K28Cubic.c1 : ZMod 284539) ≠ 0 := by decide
theorem hpExp284539 : ¬ 284539 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 284539 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp284551 : Nat.Prime 284551 := by norm_num
theorem hc1284551 : (K28Cubic.c1 : ZMod 284551) ≠ 0 := by decide
theorem hpExp284551 : ¬ 284551 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 284551 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp284561 : Nat.Prime 284561 := by norm_num
theorem hc1284561 : (K28Cubic.c1 : ZMod 284561) ≠ 0 := by decide
theorem hpExp284561 : ¬ 284561 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 284561 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp284573 : Nat.Prime 284573 := by norm_num
theorem hc1284573 : (K28Cubic.c1 : ZMod 284573) ≠ 0 := by decide
theorem hpExp284573 : ¬ 284573 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 284573 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp284587 : Nat.Prime 284587 := by norm_num
theorem hc1284587 : (K28Cubic.c1 : ZMod 284587) ≠ 0 := by decide
theorem hpExp284587 : ¬ 284587 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 284587 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp284591 : Nat.Prime 284591 := by norm_num
theorem hc1284591 : (K28Cubic.c1 : ZMod 284591) ≠ 0 := by decide
theorem hpExp284591 : ¬ 284591 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 284591 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp284623 : Nat.Prime 284623 := by norm_num
theorem hc1284623 : (K28Cubic.c1 : ZMod 284623) ≠ 0 := by decide
theorem hpExp284623 : ¬ 284623 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 284623 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp284657 : Nat.Prime 284657 := by norm_num
theorem hc1284657 : (K28Cubic.c1 : ZMod 284657) ≠ 0 := by decide
theorem hpExp284657 : ¬ 284657 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 284657 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp284689 : Nat.Prime 284689 := by norm_num
theorem hc1284689 : (K28Cubic.c1 : ZMod 284689) ≠ 0 := by decide
theorem hpExp284689 : ¬ 284689 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 284689 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp284701 : Nat.Prime 284701 := by norm_num
theorem hc1284701 : (K28Cubic.c1 : ZMod 284701) ≠ 0 := by decide
theorem hpExp284701 : ¬ 284701 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 284701 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp284707 : Nat.Prime 284707 := by norm_num
theorem hc1284707 : (K28Cubic.c1 : ZMod 284707) ≠ 0 := by decide
theorem hpExp284707 : ¬ 284707 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 284707 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp284723 : Nat.Prime 284723 := by norm_num
theorem hc1284723 : (K28Cubic.c1 : ZMod 284723) ≠ 0 := by decide
theorem hpExp284723 : ¬ 284723 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 284723 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp284729 : Nat.Prime 284729 := by norm_num
theorem hc1284729 : (K28Cubic.c1 : ZMod 284729) ≠ 0 := by decide
theorem hpExp284729 : ¬ 284729 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 284729 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp284731 : Nat.Prime 284731 := by norm_num
theorem hc1284731 : (K28Cubic.c1 : ZMod 284731) ≠ 0 := by decide
theorem hpExp284731 : ¬ 284731 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 284731 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp284741 : Nat.Prime 284741 := by norm_num
theorem hc1284741 : (K28Cubic.c1 : ZMod 284741) ≠ 0 := by decide
theorem hpExp284741 : ¬ 284741 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 284741 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp284743 : Nat.Prime 284743 := by norm_num
theorem hc1284743 : (K28Cubic.c1 : ZMod 284743) ≠ 0 := by decide
theorem hpExp284743 : ¬ 284743 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 284743 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp284747 : Nat.Prime 284747 := by norm_num
theorem hc1284747 : (K28Cubic.c1 : ZMod 284747) ≠ 0 := by decide
theorem hpExp284747 : ¬ 284747 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 284747 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp284749 : Nat.Prime 284749 := by norm_num
theorem hc1284749 : (K28Cubic.c1 : ZMod 284749) ≠ 0 := by decide
theorem hpExp284749 : ¬ 284749 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 284749 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp284777 : Nat.Prime 284777 := by norm_num
theorem hc1284777 : (K28Cubic.c1 : ZMod 284777) ≠ 0 := by decide
theorem hpExp284777 : ¬ 284777 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 284777 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp284783 : Nat.Prime 284783 := by norm_num
theorem hc1284783 : (K28Cubic.c1 : ZMod 284783) ≠ 0 := by decide
theorem hpExp284783 : ¬ 284783 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 284783 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp284807 : Nat.Prime 284807 := by norm_num
theorem hc1284807 : (K28Cubic.c1 : ZMod 284807) ≠ 0 := by decide
theorem hpExp284807 : ¬ 284807 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 284807 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp284819 : Nat.Prime 284819 := by norm_num
theorem hc1284819 : (K28Cubic.c1 : ZMod 284819) ≠ 0 := by decide
theorem hpExp284819 : ¬ 284819 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 284819 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp284831 : Nat.Prime 284831 := by norm_num
theorem hc1284831 : (K28Cubic.c1 : ZMod 284831) ≠ 0 := by decide
theorem hpExp284831 : ¬ 284831 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 284831 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp284833 : Nat.Prime 284833 := by norm_num
theorem hc1284833 : (K28Cubic.c1 : ZMod 284833) ≠ 0 := by decide
theorem hpExp284833 : ¬ 284833 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 284833 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp284839 : Nat.Prime 284839 := by norm_num
theorem hc1284839 : (K28Cubic.c1 : ZMod 284839) ≠ 0 := by decide
theorem hpExp284839 : ¬ 284839 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 284839 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp284857 : Nat.Prime 284857 := by norm_num
theorem hc1284857 : (K28Cubic.c1 : ZMod 284857) ≠ 0 := by decide
theorem hpExp284857 : ¬ 284857 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 284857 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp284881 : Nat.Prime 284881 := by norm_num
theorem hc1284881 : (K28Cubic.c1 : ZMod 284881) ≠ 0 := by decide
theorem hpExp284881 : ¬ 284881 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 284881 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp284897 : Nat.Prime 284897 := by norm_num
theorem hc1284897 : (K28Cubic.c1 : ZMod 284897) ≠ 0 := by decide
theorem hpExp284897 : ¬ 284897 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 284897 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp284917 : Nat.Prime 284917 := by norm_num
theorem hc1284917 : (K28Cubic.c1 : ZMod 284917) ≠ 0 := by decide
theorem hpExp284917 : ¬ 284917 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 284917 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp284927 : Nat.Prime 284927 := by norm_num
theorem hc1284927 : (K28Cubic.c1 : ZMod 284927) ≠ 0 := by decide
theorem hpExp284927 : ¬ 284927 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 284927 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp284969 : Nat.Prime 284969 := by norm_num
theorem hc1284969 : (K28Cubic.c1 : ZMod 284969) ≠ 0 := by decide
theorem hpExp284969 : ¬ 284969 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 284969 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block24576

/-- Raw-root certificates 24576 through 24831; original columns are stored explicitly. -/
def cert24576 : Fin 256 → RootCert := ![
  { original := ⟨24593, by norm_num⟩, p := 281947, hp := Block24576.hp281947, r := 187341, t := 29260, hrt := by decide, hc1 := Block24576.hc1281947, hpExp := Block24576.hpExp281947, ht := by decide },
  { original := ⟨24594, by norm_num⟩, p := 281959, hp := Block24576.hp281959, r := 238091, t := 148660, hrt := by decide, hc1 := Block24576.hc1281959, hpExp := Block24576.hpExp281959, ht := by decide },
  { original := ⟨24595, by norm_num⟩, p := 281989, hp := Block24576.hp281989, r := 12863, t := 161825, hrt := by decide, hc1 := Block24576.hc1281989, hpExp := Block24576.hpExp281989, ht := by decide },
  { original := ⟨24596, by norm_num⟩, p := 281993, hp := Block24576.hp281993, r := 48797, t := 32854, hrt := by decide, hc1 := Block24576.hc1281993, hpExp := Block24576.hpExp281993, ht := by decide },
  { original := ⟨24597, by norm_num⟩, p := 281993, hp := Block24576.hp281993, r := 58596, t := 3287, hrt := by decide, hc1 := Block24576.hc1281993, hpExp := Block24576.hpExp281993, ht := by decide },
  { original := ⟨24598, by norm_num⟩, p := 281993, hp := Block24576.hp281993, r := 126303, t := 245852, hrt := by decide, hc1 := Block24576.hc1281993, hpExp := Block24576.hpExp281993, ht := by decide },
  { original := ⟨24599, by norm_num⟩, p := 282001, hp := Block24576.hp282001, r := 42553, t := 198687, hrt := by decide, hc1 := Block24576.hc1282001, hpExp := Block24576.hpExp282001, ht := by decide },
  { original := ⟨24600, by norm_num⟩, p := 282001, hp := Block24576.hp282001, r := 207948, t := 157830, hrt := by decide, hc1 := Block24576.hc1282001, hpExp := Block24576.hpExp282001, ht := by decide },
  { original := ⟨24601, by norm_num⟩, p := 282001, hp := Block24576.hp282001, r := 261178, t := 207485, hrt := by decide, hc1 := Block24576.hc1282001, hpExp := Block24576.hpExp282001, ht := by decide },
  { original := ⟨24602, by norm_num⟩, p := 282011, hp := Block24576.hp282011, r := 55192, t := 131158, hrt := by decide, hc1 := Block24576.hc1282011, hpExp := Block24576.hpExp282011, ht := by decide },
  { original := ⟨24603, by norm_num⟩, p := 282019, hp := Block24576.hp282019, r := 5607, t := 185663, hrt := by decide, hc1 := Block24576.hc1282019, hpExp := Block24576.hpExp282019, ht := by decide },
  { original := ⟨24604, by norm_num⟩, p := 282059, hp := Block24576.hp282059, r := 1792, t := 228236, hrt := by decide, hc1 := Block24576.hc1282059, hpExp := Block24576.hpExp282059, ht := by decide },
  { original := ⟨24605, by norm_num⟩, p := 282071, hp := Block24576.hp282071, r := 8301, t := 145914, hrt := by decide, hc1 := Block24576.hc1282071, hpExp := Block24576.hpExp282071, ht := by decide },
  { original := ⟨24606, by norm_num⟩, p := 282071, hp := Block24576.hp282071, r := 106147, t := 176748, hrt := by decide, hc1 := Block24576.hc1282071, hpExp := Block24576.hpExp282071, ht := by decide },
  { original := ⟨24607, by norm_num⟩, p := 282071, hp := Block24576.hp282071, r := 214117, t := 241480, hrt := by decide, hc1 := Block24576.hc1282071, hpExp := Block24576.hpExp282071, ht := by decide },
  { original := ⟨24608, by norm_num⟩, p := 282089, hp := Block24576.hp282089, r := 178581, t := 16265, hrt := by decide, hc1 := Block24576.hc1282089, hpExp := Block24576.hpExp282089, ht := by decide },
  { original := ⟨24609, by norm_num⟩, p := 282091, hp := Block24576.hp282091, r := 30028, t := 98344, hrt := by decide, hc1 := Block24576.hc1282091, hpExp := Block24576.hpExp282091, ht := by decide },
  { original := ⟨24610, by norm_num⟩, p := 282097, hp := Block24576.hp282097, r := 79472, t := 132369, hrt := by decide, hc1 := Block24576.hc1282097, hpExp := Block24576.hpExp282097, ht := by decide },
  { original := ⟨24611, by norm_num⟩, p := 282101, hp := Block24576.hp282101, r := 106357, t := 2077, hrt := by decide, hc1 := Block24576.hc1282101, hpExp := Block24576.hpExp282101, ht := by decide },
  { original := ⟨24612, by norm_num⟩, p := 282127, hp := Block24576.hp282127, r := 29677, t := 39471, hrt := by decide, hc1 := Block24576.hc1282127, hpExp := Block24576.hpExp282127, ht := by decide },
  { original := ⟨24613, by norm_num⟩, p := 282167, hp := Block24576.hp282167, r := 39448, t := 153665, hrt := by decide, hc1 := Block24576.hc1282167, hpExp := Block24576.hpExp282167, ht := by decide },
  { original := ⟨24614, by norm_num⟩, p := 282221, hp := Block24576.hp282221, r := 64344, t := 71539, hrt := by decide, hc1 := Block24576.hc1282221, hpExp := Block24576.hpExp282221, ht := by decide },
  { original := ⟨24615, by norm_num⟩, p := 282229, hp := Block24576.hp282229, r := 259532, t := 5417, hrt := by decide, hc1 := Block24576.hc1282229, hpExp := Block24576.hpExp282229, ht := by decide },
  { original := ⟨24616, by norm_num⟩, p := 282239, hp := Block24576.hp282239, r := 217872, t := 150905, hrt := by decide, hc1 := Block24576.hc1282239, hpExp := Block24576.hpExp282239, ht := by decide },
  { original := ⟨24617, by norm_num⟩, p := 282241, hp := Block24576.hp282241, r := 137399, t := 98204, hrt := by decide, hc1 := Block24576.hc1282241, hpExp := Block24576.hpExp282241, ht := by decide },
  { original := ⟨24618, by norm_num⟩, p := 282281, hp := Block24576.hp282281, r := 46533, t := 278375, hrt := by decide, hc1 := Block24576.hc1282281, hpExp := Block24576.hpExp282281, ht := by decide },
  { original := ⟨24619, by norm_num⟩, p := 282311, hp := Block24576.hp282311, r := 127402, t := 212189, hrt := by decide, hc1 := Block24576.hc1282311, hpExp := Block24576.hpExp282311, ht := by decide },
  { original := ⟨24620, by norm_num⟩, p := 282313, hp := Block24576.hp282313, r := 125264, t := 183132, hrt := by decide, hc1 := Block24576.hc1282313, hpExp := Block24576.hpExp282313, ht := by decide },
  { original := ⟨24621, by norm_num⟩, p := 282313, hp := Block24576.hp282313, r := 160565, t := 217711, hrt := by decide, hc1 := Block24576.hc1282313, hpExp := Block24576.hpExp282313, ht := by decide },
  { original := ⟨24622, by norm_num⟩, p := 282313, hp := Block24576.hp282313, r := 182239, t := 163783, hrt := by decide, hc1 := Block24576.hc1282313, hpExp := Block24576.hpExp282313, ht := by decide },
  { original := ⟨24623, by norm_num⟩, p := 282349, hp := Block24576.hp282349, r := 30447, t := 225078, hrt := by decide, hc1 := Block24576.hc1282349, hpExp := Block24576.hpExp282349, ht := by decide },
  { original := ⟨24624, by norm_num⟩, p := 282349, hp := Block24576.hp282349, r := 52561, t := 12129, hrt := by decide, hc1 := Block24576.hc1282349, hpExp := Block24576.hpExp282349, ht := by decide },
  { original := ⟨24625, by norm_num⟩, p := 282349, hp := Block24576.hp282349, r := 138680, t := 45142, hrt := by decide, hc1 := Block24576.hc1282349, hpExp := Block24576.hpExp282349, ht := by decide },
  { original := ⟨24626, by norm_num⟩, p := 282377, hp := Block24576.hp282377, r := 181896, t := 179346, hrt := by decide, hc1 := Block24576.hc1282377, hpExp := Block24576.hpExp282377, ht := by decide },
  { original := ⟨24627, by norm_num⟩, p := 282383, hp := Block24576.hp282383, r := 121742, t := 196429, hrt := by decide, hc1 := Block24576.hc1282383, hpExp := Block24576.hpExp282383, ht := by decide },
  { original := ⟨24628, by norm_num⟩, p := 282391, hp := Block24576.hp282391, r := 60824, t := 211755, hrt := by decide, hc1 := Block24576.hc1282391, hpExp := Block24576.hpExp282391, ht := by decide },
  { original := ⟨24629, by norm_num⟩, p := 282391, hp := Block24576.hp282391, r := 133009, t := 230155, hrt := by decide, hc1 := Block24576.hc1282391, hpExp := Block24576.hpExp282391, ht := by decide },
  { original := ⟨24630, by norm_num⟩, p := 282391, hp := Block24576.hp282391, r := 138860, t := 122872, hrt := by decide, hc1 := Block24576.hc1282391, hpExp := Block24576.hpExp282391, ht := by decide },
  { original := ⟨24631, by norm_num⟩, p := 282407, hp := Block24576.hp282407, r := 230381, t := 72219, hrt := by decide, hc1 := Block24576.hc1282407, hpExp := Block24576.hpExp282407, ht := by decide },
  { original := ⟨24632, by norm_num⟩, p := 282413, hp := Block24576.hp282413, r := 214421, t := 65213, hrt := by decide, hc1 := Block24576.hc1282413, hpExp := Block24576.hpExp282413, ht := by decide },
  { original := ⟨24633, by norm_num⟩, p := 282461, hp := Block24576.hp282461, r := 37361, t := 220727, hrt := by decide, hc1 := Block24576.hc1282461, hpExp := Block24576.hpExp282461, ht := by decide },
  { original := ⟨24634, by norm_num⟩, p := 282487, hp := Block24576.hp282487, r := 30763, t := 81154, hrt := by decide, hc1 := Block24576.hc1282487, hpExp := Block24576.hpExp282487, ht := by decide },
  { original := ⟨24635, by norm_num⟩, p := 282493, hp := Block24576.hp282493, r := 145777, t := 228555, hrt := by decide, hc1 := Block24576.hc1282493, hpExp := Block24576.hpExp282493, ht := by decide },
  { original := ⟨24636, by norm_num⟩, p := 282493, hp := Block24576.hp282493, r := 166069, t := 200413, hrt := by decide, hc1 := Block24576.hc1282493, hpExp := Block24576.hpExp282493, ht := by decide },
  { original := ⟨24637, by norm_num⟩, p := 282493, hp := Block24576.hp282493, r := 208948, t := 136018, hrt := by decide, hc1 := Block24576.hc1282493, hpExp := Block24576.hpExp282493, ht := by decide },
  { original := ⟨24638, by norm_num⟩, p := 282559, hp := Block24576.hp282559, r := 188105, t := 66407, hrt := by decide, hc1 := Block24576.hc1282559, hpExp := Block24576.hpExp282559, ht := by decide },
  { original := ⟨24639, by norm_num⟩, p := 282563, hp := Block24576.hp282563, r := 225273, t := 73299, hrt := by decide, hc1 := Block24576.hc1282563, hpExp := Block24576.hpExp282563, ht := by decide },
  { original := ⟨24640, by norm_num⟩, p := 282571, hp := Block24576.hp282571, r := 62496, t := 272131, hrt := by decide, hc1 := Block24576.hc1282571, hpExp := Block24576.hpExp282571, ht := by decide },
  { original := ⟨24641, by norm_num⟩, p := 282577, hp := Block24576.hp282577, r := 64235, t := 107176, hrt := by decide, hc1 := Block24576.hc1282577, hpExp := Block24576.hpExp282577, ht := by decide },
  { original := ⟨24642, by norm_num⟩, p := 282589, hp := Block24576.hp282589, r := 214846, t := 219651, hrt := by decide, hc1 := Block24576.hc1282589, hpExp := Block24576.hpExp282589, ht := by decide },
  { original := ⟨24643, by norm_num⟩, p := 282599, hp := Block24576.hp282599, r := 160233, t := 4101, hrt := by decide, hc1 := Block24576.hc1282599, hpExp := Block24576.hpExp282599, ht := by decide },
  { original := ⟨24644, by norm_num⟩, p := 282617, hp := Block24576.hp282617, r := 136808, t := 117448, hrt := by decide, hc1 := Block24576.hc1282617, hpExp := Block24576.hpExp282617, ht := by decide },
  { original := ⟨24645, by norm_num⟩, p := 282661, hp := Block24576.hp282661, r := 184750, t := 256466, hrt := by decide, hc1 := Block24576.hc1282661, hpExp := Block24576.hpExp282661, ht := by decide },
  { original := ⟨24646, by norm_num⟩, p := 282679, hp := Block24576.hp282679, r := 108142, t := 46663, hrt := by decide, hc1 := Block24576.hc1282679, hpExp := Block24576.hpExp282679, ht := by decide },
  { original := ⟨24647, by norm_num⟩, p := 282683, hp := Block24576.hp282683, r := 15746, t := 75899, hrt := by decide, hc1 := Block24576.hc1282683, hpExp := Block24576.hpExp282683, ht := by decide },
  { original := ⟨24648, by norm_num⟩, p := 282683, hp := Block24576.hp282683, r := 169588, t := 54629, hrt := by decide, hc1 := Block24576.hc1282683, hpExp := Block24576.hpExp282683, ht := by decide },
  { original := ⟨24649, by norm_num⟩, p := 282683, hp := Block24576.hp282683, r := 238276, t := 152155, hrt := by decide, hc1 := Block24576.hc1282683, hpExp := Block24576.hpExp282683, ht := by decide },
  { original := ⟨24650, by norm_num⟩, p := 282691, hp := Block24576.hp282691, r := 115072, t := 52722, hrt := by decide, hc1 := Block24576.hc1282691, hpExp := Block24576.hpExp282691, ht := by decide },
  { original := ⟨24651, by norm_num⟩, p := 282697, hp := Block24576.hp282697, r := 76097, t := 195441, hrt := by decide, hc1 := Block24576.hc1282697, hpExp := Block24576.hpExp282697, ht := by decide },
  { original := ⟨24652, by norm_num⟩, p := 282703, hp := Block24576.hp282703, r := 48728, t := 151640, hrt := by decide, hc1 := Block24576.hc1282703, hpExp := Block24576.hpExp282703, ht := by decide },
  { original := ⟨24653, by norm_num⟩, p := 282703, hp := Block24576.hp282703, r := 200827, t := 228401, hrt := by decide, hc1 := Block24576.hc1282703, hpExp := Block24576.hpExp282703, ht := by decide },
  { original := ⟨24654, by norm_num⟩, p := 282703, hp := Block24576.hp282703, r := 224655, t := 185365, hrt := by decide, hc1 := Block24576.hc1282703, hpExp := Block24576.hpExp282703, ht := by decide },
  { original := ⟨24655, by norm_num⟩, p := 282707, hp := Block24576.hp282707, r := 38985, t := 53986, hrt := by decide, hc1 := Block24576.hc1282707, hpExp := Block24576.hpExp282707, ht := by decide },
  { original := ⟨24656, by norm_num⟩, p := 282713, hp := Block24576.hp282713, r := 191891, t := 63368, hrt := by decide, hc1 := Block24576.hc1282713, hpExp := Block24576.hpExp282713, ht := by decide },
  { original := ⟨24657, by norm_num⟩, p := 282767, hp := Block24576.hp282767, r := 2061, t := 177552, hrt := by decide, hc1 := Block24576.hc1282767, hpExp := Block24576.hpExp282767, ht := by decide },
  { original := ⟨24658, by norm_num⟩, p := 282769, hp := Block24576.hp282769, r := 174775, t := 63660, hrt := by decide, hc1 := Block24576.hc1282769, hpExp := Block24576.hpExp282769, ht := by decide },
  { original := ⟨24659, by norm_num⟩, p := 282773, hp := Block24576.hp282773, r := 74682, t := 192384, hrt := by decide, hc1 := Block24576.hc1282773, hpExp := Block24576.hpExp282773, ht := by decide },
  { original := ⟨24660, by norm_num⟩, p := 282833, hp := Block24576.hp282833, r := 130917, t := 117652, hrt := by decide, hc1 := Block24576.hc1282833, hpExp := Block24576.hpExp282833, ht := by decide },
  { original := ⟨24661, by norm_num⟩, p := 282847, hp := Block24576.hp282847, r := 125116, t := 101246, hrt := by decide, hc1 := Block24576.hc1282847, hpExp := Block24576.hpExp282847, ht := by decide },
  { original := ⟨24662, by norm_num⟩, p := 282869, hp := Block24576.hp282869, r := 7269, t := 58315, hrt := by decide, hc1 := Block24576.hc1282869, hpExp := Block24576.hpExp282869, ht := by decide },
  { original := ⟨24663, by norm_num⟩, p := 282881, hp := Block24576.hp282881, r := 137643, t := 1125, hrt := by decide, hc1 := Block24576.hc1282881, hpExp := Block24576.hpExp282881, ht := by decide },
  { original := ⟨24664, by norm_num⟩, p := 282889, hp := Block24576.hp282889, r := 250583, t := 143030, hrt := by decide, hc1 := Block24576.hc1282889, hpExp := Block24576.hpExp282889, ht := by decide },
  { original := ⟨24665, by norm_num⟩, p := 282907, hp := Block24576.hp282907, r := 63797, t := 170446, hrt := by decide, hc1 := Block24576.hc1282907, hpExp := Block24576.hpExp282907, ht := by decide },
  { original := ⟨24666, by norm_num⟩, p := 282907, hp := Block24576.hp282907, r := 242821, t := 119945, hrt := by decide, hc1 := Block24576.hc1282907, hpExp := Block24576.hpExp282907, ht := by decide },
  { original := ⟨24667, by norm_num⟩, p := 282907, hp := Block24576.hp282907, r := 273135, t := 275423, hrt := by decide, hc1 := Block24576.hc1282907, hpExp := Block24576.hpExp282907, ht := by decide },
  { original := ⟨24668, by norm_num⟩, p := 282911, hp := Block24576.hp282911, r := 42981, t := 176029, hrt := by decide, hc1 := Block24576.hc1282911, hpExp := Block24576.hpExp282911, ht := by decide },
  { original := ⟨24669, by norm_num⟩, p := 282913, hp := Block24576.hp282913, r := 110579, t := 112019, hrt := by decide, hc1 := Block24576.hc1282913, hpExp := Block24576.hpExp282913, ht := by decide },
  { original := ⟨24670, by norm_num⟩, p := 282917, hp := Block24576.hp282917, r := 65618, t := 57010, hrt := by decide, hc1 := Block24576.hc1282917, hpExp := Block24576.hpExp282917, ht := by decide },
  { original := ⟨24671, by norm_num⟩, p := 282917, hp := Block24576.hp282917, r := 277900, t := 213916, hrt := by decide, hc1 := Block24576.hc1282917, hpExp := Block24576.hpExp282917, ht := by decide },
  { original := ⟨24672, by norm_num⟩, p := 282917, hp := Block24576.hp282917, r := 278385, t := 11991, hrt := by decide, hc1 := Block24576.hc1282917, hpExp := Block24576.hpExp282917, ht := by decide },
  { original := ⟨24673, by norm_num⟩, p := 282959, hp := Block24576.hp282959, r := 115561, t := 258080, hrt := by decide, hc1 := Block24576.hc1282959, hpExp := Block24576.hpExp282959, ht := by decide },
  { original := ⟨24674, by norm_num⟩, p := 282973, hp := Block24576.hp282973, r := 218749, t := 97093, hrt := by decide, hc1 := Block24576.hc1282973, hpExp := Block24576.hpExp282973, ht := by decide },
  { original := ⟨24675, by norm_num⟩, p := 282977, hp := Block24576.hp282977, r := 149042, t := 133347, hrt := by decide, hc1 := Block24576.hc1282977, hpExp := Block24576.hpExp282977, ht := by decide },
  { original := ⟨24676, by norm_num⟩, p := 282991, hp := Block24576.hp282991, r := 70229, t := 170786, hrt := by decide, hc1 := Block24576.hc1282991, hpExp := Block24576.hpExp282991, ht := by decide },
  { original := ⟨24677, by norm_num⟩, p := 282991, hp := Block24576.hp282991, r := 95842, t := 56831, hrt := by decide, hc1 := Block24576.hc1282991, hpExp := Block24576.hpExp282991, ht := by decide },
  { original := ⟨24678, by norm_num⟩, p := 282991, hp := Block24576.hp282991, r := 199276, t := 55374, hrt := by decide, hc1 := Block24576.hc1282991, hpExp := Block24576.hpExp282991, ht := by decide },
  { original := ⟨24679, by norm_num⟩, p := 283001, hp := Block24576.hp283001, r := 52719, t := 32345, hrt := by decide, hc1 := Block24576.hc1283001, hpExp := Block24576.hpExp283001, ht := by decide },
  { original := ⟨24680, by norm_num⟩, p := 283001, hp := Block24576.hp283001, r := 97480, t := 124256, hrt := by decide, hc1 := Block24576.hc1283001, hpExp := Block24576.hpExp283001, ht := by decide },
  { original := ⟨24681, by norm_num⟩, p := 283001, hp := Block24576.hp283001, r := 134186, t := 126400, hrt := by decide, hc1 := Block24576.hc1283001, hpExp := Block24576.hpExp283001, ht := by decide },
  { original := ⟨24682, by norm_num⟩, p := 283009, hp := Block24576.hp283009, r := 20822, t := 231152, hrt := by decide, hc1 := Block24576.hc1283009, hpExp := Block24576.hpExp283009, ht := by decide },
  { original := ⟨24683, by norm_num⟩, p := 283093, hp := Block24576.hp283093, r := 248596, t := 222595, hrt := by decide, hc1 := Block24576.hc1283093, hpExp := Block24576.hpExp283093, ht := by decide },
  { original := ⟨24684, by norm_num⟩, p := 283097, hp := Block24576.hp283097, r := 15496, t := 135469, hrt := by decide, hc1 := Block24576.hc1283097, hpExp := Block24576.hpExp283097, ht := by decide },
  { original := ⟨24685, by norm_num⟩, p := 283097, hp := Block24576.hp283097, r := 38777, t := 157938, hrt := by decide, hc1 := Block24576.hc1283097, hpExp := Block24576.hpExp283097, ht := by decide },
  { original := ⟨24686, by norm_num⟩, p := 283097, hp := Block24576.hp283097, r := 223785, t := 272787, hrt := by decide, hc1 := Block24576.hc1283097, hpExp := Block24576.hpExp283097, ht := by decide },
  { original := ⟨24687, by norm_num⟩, p := 283099, hp := Block24576.hp283099, r := 77310, t := 79518, hrt := by decide, hc1 := Block24576.hc1283099, hpExp := Block24576.hpExp283099, ht := by decide },
  { original := ⟨24688, by norm_num⟩, p := 283111, hp := Block24576.hp283111, r := 188734, t := 126050, hrt := by decide, hc1 := Block24576.hc1283111, hpExp := Block24576.hpExp283111, ht := by decide },
  { original := ⟨24689, by norm_num⟩, p := 283117, hp := Block24576.hp283117, r := 60357, t := 6740, hrt := by decide, hc1 := Block24576.hc1283117, hpExp := Block24576.hpExp283117, ht := by decide },
  { original := ⟨24690, by norm_num⟩, p := 283117, hp := Block24576.hp283117, r := 131080, t := 47336, hrt := by decide, hc1 := Block24576.hc1283117, hpExp := Block24576.hpExp283117, ht := by decide },
  { original := ⟨24691, by norm_num⟩, p := 283117, hp := Block24576.hp283117, r := 195765, t := 229041, hrt := by decide, hc1 := Block24576.hc1283117, hpExp := Block24576.hpExp283117, ht := by decide },
  { original := ⟨24692, by norm_num⟩, p := 283121, hp := Block24576.hp283121, r := 12497, t := 98582, hrt := by decide, hc1 := Block24576.hc1283121, hpExp := Block24576.hpExp283121, ht := by decide },
  { original := ⟨24693, by norm_num⟩, p := 283121, hp := Block24576.hp283121, r := 200256, t := 123393, hrt := by decide, hc1 := Block24576.hc1283121, hpExp := Block24576.hpExp283121, ht := by decide },
  { original := ⟨24694, by norm_num⟩, p := 283121, hp := Block24576.hp283121, r := 240358, t := 61146, hrt := by decide, hc1 := Block24576.hc1283121, hpExp := Block24576.hpExp283121, ht := by decide },
  { original := ⟨24695, by norm_num⟩, p := 283133, hp := Block24576.hp283133, r := 42947, t := 224882, hrt := by decide, hc1 := Block24576.hc1283133, hpExp := Block24576.hpExp283133, ht := by decide },
  { original := ⟨24696, by norm_num⟩, p := 283159, hp := Block24576.hp283159, r := 5207, t := 200411, hrt := by decide, hc1 := Block24576.hc1283159, hpExp := Block24576.hpExp283159, ht := by decide },
  { original := ⟨24697, by norm_num⟩, p := 283159, hp := Block24576.hp283159, r := 161423, t := 229273, hrt := by decide, hc1 := Block24576.hc1283159, hpExp := Block24576.hpExp283159, ht := by decide },
  { original := ⟨24698, by norm_num⟩, p := 283159, hp := Block24576.hp283159, r := 223741, t := 136634, hrt := by decide, hc1 := Block24576.hc1283159, hpExp := Block24576.hpExp283159, ht := by decide },
  { original := ⟨24699, by norm_num⟩, p := 283163, hp := Block24576.hp283163, r := 44109, t := 39178, hrt := by decide, hc1 := Block24576.hc1283163, hpExp := Block24576.hpExp283163, ht := by decide },
  { original := ⟨24700, by norm_num⟩, p := 283193, hp := Block24576.hp283193, r := 241818, t := 225189, hrt := by decide, hc1 := Block24576.hc1283193, hpExp := Block24576.hpExp283193, ht := by decide },
  { original := ⟨24701, by norm_num⟩, p := 283211, hp := Block24576.hp283211, r := 314, t := 232458, hrt := by decide, hc1 := Block24576.hc1283211, hpExp := Block24576.hpExp283211, ht := by decide },
  { original := ⟨24702, by norm_num⟩, p := 283211, hp := Block24576.hp283211, r := 196392, t := 33875, hrt := by decide, hc1 := Block24576.hc1283211, hpExp := Block24576.hpExp283211, ht := by decide },
  { original := ⟨24703, by norm_num⟩, p := 283211, hp := Block24576.hp283211, r := 235233, t := 16878, hrt := by decide, hc1 := Block24576.hc1283211, hpExp := Block24576.hpExp283211, ht := by decide },
  { original := ⟨24704, by norm_num⟩, p := 283267, hp := Block24576.hp283267, r := 167421, t := 270434, hrt := by decide, hc1 := Block24576.hc1283267, hpExp := Block24576.hpExp283267, ht := by decide },
  { original := ⟨24705, by norm_num⟩, p := 283277, hp := Block24576.hp283277, r := 85614, t := 127697, hrt := by decide, hc1 := Block24576.hc1283277, hpExp := Block24576.hpExp283277, ht := by decide },
  { original := ⟨24706, by norm_num⟩, p := 283289, hp := Block24576.hp283289, r := 134786, t := 157673, hrt := by decide, hc1 := Block24576.hc1283289, hpExp := Block24576.hpExp283289, ht := by decide },
  { original := ⟨24707, by norm_num⟩, p := 283369, hp := Block24576.hp283369, r := 280685, t := 169689, hrt := by decide, hc1 := Block24576.hc1283369, hpExp := Block24576.hpExp283369, ht := by decide },
  { original := ⟨24708, by norm_num⟩, p := 283397, hp := Block24576.hp283397, r := 237870, t := 266726, hrt := by decide, hc1 := Block24576.hc1283397, hpExp := Block24576.hpExp283397, ht := by decide },
  { original := ⟨24709, by norm_num⟩, p := 283411, hp := Block24576.hp283411, r := 212949, t := 199644, hrt := by decide, hc1 := Block24576.hc1283411, hpExp := Block24576.hpExp283411, ht := by decide },
  { original := ⟨24710, by norm_num⟩, p := 283463, hp := Block24576.hp283463, r := 14357, t := 271695, hrt := by decide, hc1 := Block24576.hc1283463, hpExp := Block24576.hpExp283463, ht := by decide },
  { original := ⟨24711, by norm_num⟩, p := 283501, hp := Block24576.hp283501, r := 34229, t := 203803, hrt := by decide, hc1 := Block24576.hc1283501, hpExp := Block24576.hpExp283501, ht := by decide },
  { original := ⟨24712, by norm_num⟩, p := 283511, hp := Block24576.hp283511, r := 90861, t := 46241, hrt := by decide, hc1 := Block24576.hc1283511, hpExp := Block24576.hpExp283511, ht := by decide },
  { original := ⟨24713, by norm_num⟩, p := 283519, hp := Block24576.hp283519, r := 181980, t := 280275, hrt := by decide, hc1 := Block24576.hc1283519, hpExp := Block24576.hpExp283519, ht := by decide },
  { original := ⟨24714, by norm_num⟩, p := 283541, hp := Block24576.hp283541, r := 49953, t := 181667, hrt := by decide, hc1 := Block24576.hc1283541, hpExp := Block24576.hpExp283541, ht := by decide },
  { original := ⟨24715, by norm_num⟩, p := 283553, hp := Block24576.hp283553, r := 166716, t := 144535, hrt := by decide, hc1 := Block24576.hc1283553, hpExp := Block24576.hpExp283553, ht := by decide },
  { original := ⟨24716, by norm_num⟩, p := 283573, hp := Block24576.hp283573, r := 78923, t := 219596, hrt := by decide, hc1 := Block24576.hc1283573, hpExp := Block24576.hpExp283573, ht := by decide },
  { original := ⟨24717, by norm_num⟩, p := 283573, hp := Block24576.hp283573, r := 199968, t := 14910, hrt := by decide, hc1 := Block24576.hc1283573, hpExp := Block24576.hpExp283573, ht := by decide },
  { original := ⟨24718, by norm_num⟩, p := 283573, hp := Block24576.hp283573, r := 220149, t := 49067, hrt := by decide, hc1 := Block24576.hc1283573, hpExp := Block24576.hpExp283573, ht := by decide },
  { original := ⟨24719, by norm_num⟩, p := 283583, hp := Block24576.hp283583, r := 42541, t := 261564, hrt := by decide, hc1 := Block24576.hc1283583, hpExp := Block24576.hpExp283583, ht := by decide },
  { original := ⟨24720, by norm_num⟩, p := 283583, hp := Block24576.hp283583, r := 103619, t := 107752, hrt := by decide, hc1 := Block24576.hc1283583, hpExp := Block24576.hpExp283583, ht := by decide },
  { original := ⟨24721, by norm_num⟩, p := 283583, hp := Block24576.hp283583, r := 190123, t := 197850, hrt := by decide, hc1 := Block24576.hc1283583, hpExp := Block24576.hpExp283583, ht := by decide },
  { original := ⟨24722, by norm_num⟩, p := 283601, hp := Block24576.hp283601, r := 164903, t := 177624, hrt := by decide, hc1 := Block24576.hc1283601, hpExp := Block24576.hpExp283601, ht := by decide },
  { original := ⟨24723, by norm_num⟩, p := 283631, hp := Block24576.hp283631, r := 154609, t := 272690, hrt := by decide, hc1 := Block24576.hc1283631, hpExp := Block24576.hpExp283631, ht := by decide },
  { original := ⟨24724, by norm_num⟩, p := 283637, hp := Block24576.hp283637, r := 14613, t := 207590, hrt := by decide, hc1 := Block24576.hc1283637, hpExp := Block24576.hpExp283637, ht := by decide },
  { original := ⟨24725, by norm_num⟩, p := 283637, hp := Block24576.hp283637, r := 131268, t := 62583, hrt := by decide, hc1 := Block24576.hc1283637, hpExp := Block24576.hpExp283637, ht := by decide },
  { original := ⟨24726, by norm_num⟩, p := 283637, hp := Block24576.hp283637, r := 210332, t := 13464, hrt := by decide, hc1 := Block24576.hc1283637, hpExp := Block24576.hpExp283637, ht := by decide },
  { original := ⟨24727, by norm_num⟩, p := 283639, hp := Block24576.hp283639, r := 188779, t := 271211, hrt := by decide, hc1 := Block24576.hc1283639, hpExp := Block24576.hpExp283639, ht := by decide },
  { original := ⟨24728, by norm_num⟩, p := 283669, hp := Block24576.hp283669, r := 132769, t := 123293, hrt := by decide, hc1 := Block24576.hc1283669, hpExp := Block24576.hpExp283669, ht := by decide },
  { original := ⟨24729, by norm_num⟩, p := 283687, hp := Block24576.hp283687, r := 7779, t := 9087, hrt := by decide, hc1 := Block24576.hc1283687, hpExp := Block24576.hpExp283687, ht := by decide },
  { original := ⟨24730, by norm_num⟩, p := 283741, hp := Block24576.hp283741, r := 120078, t := 66890, hrt := by decide, hc1 := Block24576.hc1283741, hpExp := Block24576.hpExp283741, ht := by decide },
  { original := ⟨24731, by norm_num⟩, p := 283741, hp := Block24576.hp283741, r := 129887, t := 33451, hrt := by decide, hc1 := Block24576.hc1283741, hpExp := Block24576.hpExp283741, ht := by decide },
  { original := ⟨24732, by norm_num⟩, p := 283741, hp := Block24576.hp283741, r := 268955, t := 183400, hrt := by decide, hc1 := Block24576.hc1283741, hpExp := Block24576.hpExp283741, ht := by decide },
  { original := ⟨24733, by norm_num⟩, p := 283763, hp := Block24576.hp283763, r := 94979, t := 265680, hrt := by decide, hc1 := Block24576.hc1283763, hpExp := Block24576.hpExp283763, ht := by decide },
  { original := ⟨24734, by norm_num⟩, p := 283763, hp := Block24576.hp283763, r := 137131, t := 82705, hrt := by decide, hc1 := Block24576.hc1283763, hpExp := Block24576.hpExp283763, ht := by decide },
  { original := ⟨24735, by norm_num⟩, p := 283763, hp := Block24576.hp283763, r := 211535, t := 219141, hrt := by decide, hc1 := Block24576.hc1283763, hpExp := Block24576.hpExp283763, ht := by decide },
  { original := ⟨24736, by norm_num⟩, p := 283799, hp := Block24576.hp283799, r := 79484, t := 79307, hrt := by decide, hc1 := Block24576.hc1283799, hpExp := Block24576.hpExp283799, ht := by decide },
  { original := ⟨24737, by norm_num⟩, p := 283799, hp := Block24576.hp283799, r := 135581, t := 75742, hrt := by decide, hc1 := Block24576.hc1283799, hpExp := Block24576.hpExp283799, ht := by decide },
  { original := ⟨24738, by norm_num⟩, p := 283799, hp := Block24576.hp283799, r := 222448, t := 128750, hrt := by decide, hc1 := Block24576.hc1283799, hpExp := Block24576.hpExp283799, ht := by decide },
  { original := ⟨24739, by norm_num⟩, p := 283817, hp := Block24576.hp283817, r := 57131, t := 167795, hrt := by decide, hc1 := Block24576.hc1283817, hpExp := Block24576.hpExp283817, ht := by decide },
  { original := ⟨24740, by norm_num⟩, p := 283831, hp := Block24576.hp283831, r := 231148, t := 163388, hrt := by decide, hc1 := Block24576.hc1283831, hpExp := Block24576.hpExp283831, ht := by decide },
  { original := ⟨24741, by norm_num⟩, p := 283837, hp := Block24576.hp283837, r := 3395, t := 1082, hrt := by decide, hc1 := Block24576.hc1283837, hpExp := Block24576.hpExp283837, ht := by decide },
  { original := ⟨24742, by norm_num⟩, p := 283837, hp := Block24576.hp283837, r := 104834, t := 240517, hrt := by decide, hc1 := Block24576.hc1283837, hpExp := Block24576.hpExp283837, ht := by decide },
  { original := ⟨24743, by norm_num⟩, p := 283837, hp := Block24576.hp283837, r := 256839, t := 42238, hrt := by decide, hc1 := Block24576.hc1283837, hpExp := Block24576.hpExp283837, ht := by decide },
  { original := ⟨24744, by norm_num⟩, p := 283909, hp := Block24576.hp283909, r := 137993, t := 88864, hrt := by decide, hc1 := Block24576.hc1283909, hpExp := Block24576.hpExp283909, ht := by decide },
  { original := ⟨24745, by norm_num⟩, p := 283937, hp := Block24576.hp283937, r := 94618, t := 61133, hrt := by decide, hc1 := Block24576.hc1283937, hpExp := Block24576.hpExp283937, ht := by decide },
  { original := ⟨24746, by norm_num⟩, p := 283949, hp := Block24576.hp283949, r := 50147, t := 262041, hrt := by decide, hc1 := Block24576.hc1283949, hpExp := Block24576.hpExp283949, ht := by decide },
  { original := ⟨24747, by norm_num⟩, p := 283949, hp := Block24576.hp283949, r := 93989, t := 36527, hrt := by decide, hc1 := Block24576.hc1283949, hpExp := Block24576.hpExp283949, ht := by decide },
  { original := ⟨24748, by norm_num⟩, p := 283949, hp := Block24576.hp283949, r := 223055, t := 269330, hrt := by decide, hc1 := Block24576.hc1283949, hpExp := Block24576.hpExp283949, ht := by decide },
  { original := ⟨24749, by norm_num⟩, p := 283957, hp := Block24576.hp283957, r := 196220, t := 199126, hrt := by decide, hc1 := Block24576.hc1283957, hpExp := Block24576.hpExp283957, ht := by decide },
  { original := ⟨24750, by norm_num⟩, p := 283961, hp := Block24576.hp283961, r := 111879, t := 175849, hrt := by decide, hc1 := Block24576.hc1283961, hpExp := Block24576.hpExp283961, ht := by decide },
  { original := ⟨24751, by norm_num⟩, p := 283961, hp := Block24576.hp283961, r := 154147, t := 109671, hrt := by decide, hc1 := Block24576.hc1283961, hpExp := Block24576.hpExp283961, ht := by decide },
  { original := ⟨24752, by norm_num⟩, p := 283961, hp := Block24576.hp283961, r := 188726, t := 282402, hrt := by decide, hc1 := Block24576.hc1283961, hpExp := Block24576.hpExp283961, ht := by decide },
  { original := ⟨24753, by norm_num⟩, p := 283979, hp := Block24576.hp283979, r := 11797, t := 99232, hrt := by decide, hc1 := Block24576.hc1283979, hpExp := Block24576.hpExp283979, ht := by decide },
  { original := ⟨24754, by norm_num⟩, p := 283979, hp := Block24576.hp283979, r := 62410, t := 126161, hrt := by decide, hc1 := Block24576.hc1283979, hpExp := Block24576.hpExp283979, ht := by decide },
  { original := ⟨24755, by norm_num⟩, p := 283979, hp := Block24576.hp283979, r := 94745, t := 58586, hrt := by decide, hc1 := Block24576.hc1283979, hpExp := Block24576.hpExp283979, ht := by decide },
  { original := ⟨24756, by norm_num⟩, p := 284003, hp := Block24576.hp284003, r := 162088, t := 275130, hrt := by decide, hc1 := Block24576.hc1284003, hpExp := Block24576.hpExp284003, ht := by decide },
  { original := ⟨24757, by norm_num⟩, p := 284003, hp := Block24576.hp284003, r := 233488, t := 93068, hrt := by decide, hc1 := Block24576.hc1284003, hpExp := Block24576.hpExp284003, ht := by decide },
  { original := ⟨24758, by norm_num⟩, p := 284003, hp := Block24576.hp284003, r := 282234, t := 199808, hrt := by decide, hc1 := Block24576.hc1284003, hpExp := Block24576.hpExp284003, ht := by decide },
  { original := ⟨24759, by norm_num⟩, p := 284023, hp := Block24576.hp284023, r := 9832, t := 68757, hrt := by decide, hc1 := Block24576.hc1284023, hpExp := Block24576.hpExp284023, ht := by decide },
  { original := ⟨24760, by norm_num⟩, p := 284057, hp := Block24576.hp284057, r := 101959, t := 171564, hrt := by decide, hc1 := Block24576.hc1284057, hpExp := Block24576.hpExp284057, ht := by decide },
  { original := ⟨24761, by norm_num⟩, p := 284057, hp := Block24576.hp284057, r := 109305, t := 67005, hrt := by decide, hc1 := Block24576.hc1284057, hpExp := Block24576.hpExp284057, ht := by decide },
  { original := ⟨24762, by norm_num⟩, p := 284057, hp := Block24576.hp284057, r := 231591, t := 45488, hrt := by decide, hc1 := Block24576.hc1284057, hpExp := Block24576.hpExp284057, ht := by decide },
  { original := ⟨24763, by norm_num⟩, p := 284059, hp := Block24576.hp284059, r := 9963, t := 34895, hrt := by decide, hc1 := Block24576.hc1284059, hpExp := Block24576.hpExp284059, ht := by decide },
  { original := ⟨24764, by norm_num⟩, p := 284093, hp := Block24576.hp284093, r := 183324, t := 227318, hrt := by decide, hc1 := Block24576.hc1284093, hpExp := Block24576.hpExp284093, ht := by decide },
  { original := ⟨24765, by norm_num⟩, p := 284117, hp := Block24576.hp284117, r := 41704, t := 269160, hrt := by decide, hc1 := Block24576.hc1284117, hpExp := Block24576.hpExp284117, ht := by decide },
  { original := ⟨24766, by norm_num⟩, p := 284129, hp := Block24576.hp284129, r := 105924, t := 9130, hrt := by decide, hc1 := Block24576.hc1284129, hpExp := Block24576.hpExp284129, ht := by decide },
  { original := ⟨24767, by norm_num⟩, p := 284129, hp := Block24576.hp284129, r := 175124, t := 141080, hrt := by decide, hc1 := Block24576.hc1284129, hpExp := Block24576.hpExp284129, ht := by decide },
  { original := ⟨24768, by norm_num⟩, p := 284129, hp := Block24576.hp284129, r := 212066, t := 133919, hrt := by decide, hc1 := Block24576.hc1284129, hpExp := Block24576.hpExp284129, ht := by decide },
  { original := ⟨24769, by norm_num⟩, p := 284159, hp := Block24576.hp284159, r := 7270, t := 137248, hrt := by decide, hc1 := Block24576.hc1284159, hpExp := Block24576.hpExp284159, ht := by decide },
  { original := ⟨24770, by norm_num⟩, p := 284159, hp := Block24576.hp284159, r := 180750, t := 69443, hrt := by decide, hc1 := Block24576.hc1284159, hpExp := Block24576.hpExp284159, ht := by decide },
  { original := ⟨24771, by norm_num⟩, p := 284159, hp := Block24576.hp284159, r := 225972, t := 77468, hrt := by decide, hc1 := Block24576.hc1284159, hpExp := Block24576.hpExp284159, ht := by decide },
  { original := ⟨24772, by norm_num⟩, p := 284173, hp := Block24576.hp284173, r := 114389, t := 95627, hrt := by decide, hc1 := Block24576.hc1284173, hpExp := Block24576.hpExp284173, ht := by decide },
  { original := ⟨24773, by norm_num⟩, p := 284191, hp := Block24576.hp284191, r := 275788, t := 231827, hrt := by decide, hc1 := Block24576.hc1284191, hpExp := Block24576.hpExp284191, ht := by decide },
  { original := ⟨24774, by norm_num⟩, p := 284201, hp := Block24576.hp284201, r := 262127, t := 126611, hrt := by decide, hc1 := Block24576.hc1284201, hpExp := Block24576.hpExp284201, ht := by decide },
  { original := ⟨24775, by norm_num⟩, p := 284227, hp := Block24576.hp284227, r := 63757, t := 31907, hrt := by decide, hc1 := Block24576.hc1284227, hpExp := Block24576.hpExp284227, ht := by decide },
  { original := ⟨24776, by norm_num⟩, p := 284231, hp := Block24576.hp284231, r := 266588, t := 18162, hrt := by decide, hc1 := Block24576.hc1284231, hpExp := Block24576.hpExp284231, ht := by decide },
  { original := ⟨24777, by norm_num⟩, p := 284237, hp := Block24576.hp284237, r := 164975, t := 130098, hrt := by decide, hc1 := Block24576.hc1284237, hpExp := Block24576.hpExp284237, ht := by decide },
  { original := ⟨24778, by norm_num⟩, p := 284243, hp := Block24576.hp284243, r := 107319, t := 160181, hrt := by decide, hc1 := Block24576.hc1284243, hpExp := Block24576.hpExp284243, ht := by decide },
  { original := ⟨24779, by norm_num⟩, p := 284261, hp := Block24576.hp284261, r := 176164, t := 127962, hrt := by decide, hc1 := Block24576.hc1284261, hpExp := Block24576.hpExp284261, ht := by decide },
  { original := ⟨24780, by norm_num⟩, p := 284261, hp := Block24576.hp284261, r := 251110, t := 69005, hrt := by decide, hc1 := Block24576.hc1284261, hpExp := Block24576.hpExp284261, ht := by decide },
  { original := ⟨24781, by norm_num⟩, p := 284261, hp := Block24576.hp284261, r := 270999, t := 87294, hrt := by decide, hc1 := Block24576.hc1284261, hpExp := Block24576.hpExp284261, ht := by decide },
  { original := ⟨24782, by norm_num⟩, p := 284269, hp := Block24576.hp284269, r := 21191, t := 272012, hrt := by decide, hc1 := Block24576.hc1284269, hpExp := Block24576.hpExp284269, ht := by decide },
  { original := ⟨24783, by norm_num⟩, p := 284269, hp := Block24576.hp284269, r := 77921, t := 119204, hrt := by decide, hc1 := Block24576.hc1284269, hpExp := Block24576.hpExp284269, ht := by decide },
  { original := ⟨24784, by norm_num⟩, p := 284269, hp := Block24576.hp284269, r := 197363, t := 177322, hrt := by decide, hc1 := Block24576.hc1284269, hpExp := Block24576.hpExp284269, ht := by decide },
  { original := ⟨24785, by norm_num⟩, p := 284311, hp := Block24576.hp284311, r := 72056, t := 10407, hrt := by decide, hc1 := Block24576.hc1284311, hpExp := Block24576.hpExp284311, ht := by decide },
  { original := ⟨24786, by norm_num⟩, p := 284311, hp := Block24576.hp284311, r := 221054, t := 189915, hrt := by decide, hc1 := Block24576.hc1284311, hpExp := Block24576.hpExp284311, ht := by decide },
  { original := ⟨24787, by norm_num⟩, p := 284311, hp := Block24576.hp284311, r := 263703, t := 83989, hrt := by decide, hc1 := Block24576.hc1284311, hpExp := Block24576.hpExp284311, ht := by decide },
  { original := ⟨24788, by norm_num⟩, p := 284341, hp := Block24576.hp284341, r := 106634, t := 138774, hrt := by decide, hc1 := Block24576.hc1284341, hpExp := Block24576.hpExp284341, ht := by decide },
  { original := ⟨24789, by norm_num⟩, p := 284377, hp := Block24576.hp284377, r := 254072, t := 168773, hrt := by decide, hc1 := Block24576.hc1284377, hpExp := Block24576.hpExp284377, ht := by decide },
  { original := ⟨24790, by norm_num⟩, p := 284387, hp := Block24576.hp284387, r := 150242, t := 214607, hrt := by decide, hc1 := Block24576.hc1284387, hpExp := Block24576.hpExp284387, ht := by decide },
  { original := ⟨24791, by norm_num⟩, p := 284407, hp := Block24576.hp284407, r := 176354, t := 115166, hrt := by decide, hc1 := Block24576.hc1284407, hpExp := Block24576.hpExp284407, ht := by decide },
  { original := ⟨24792, by norm_num⟩, p := 284423, hp := Block24576.hp284423, r := 275989, t := 140856, hrt := by decide, hc1 := Block24576.hc1284423, hpExp := Block24576.hpExp284423, ht := by decide },
  { original := ⟨24793, by norm_num⟩, p := 284429, hp := Block24576.hp284429, r := 177518, t := 225666, hrt := by decide, hc1 := Block24576.hc1284429, hpExp := Block24576.hpExp284429, ht := by decide },
  { original := ⟨24794, by norm_num⟩, p := 284447, hp := Block24576.hp284447, r := 63789, t := 211614, hrt := by decide, hc1 := Block24576.hc1284447, hpExp := Block24576.hpExp284447, ht := by decide },
  { original := ⟨24795, by norm_num⟩, p := 284467, hp := Block24576.hp284467, r := 136014, t := 107357, hrt := by decide, hc1 := Block24576.hc1284467, hpExp := Block24576.hpExp284467, ht := by decide },
  { original := ⟨24796, by norm_num⟩, p := 284489, hp := Block24576.hp284489, r := 92992, t := 84414, hrt := by decide, hc1 := Block24576.hc1284489, hpExp := Block24576.hpExp284489, ht := by decide },
  { original := ⟨24797, by norm_num⟩, p := 284489, hp := Block24576.hp284489, r := 181578, t := 48044, hrt := by decide, hc1 := Block24576.hc1284489, hpExp := Block24576.hpExp284489, ht := by decide },
  { original := ⟨24798, by norm_num⟩, p := 284489, hp := Block24576.hp284489, r := 215822, t := 152031, hrt := by decide, hc1 := Block24576.hc1284489, hpExp := Block24576.hpExp284489, ht := by decide },
  { original := ⟨24799, by norm_num⟩, p := 284509, hp := Block24576.hp284509, r := 172952, t := 249112, hrt := by decide, hc1 := Block24576.hc1284509, hpExp := Block24576.hpExp284509, ht := by decide },
  { original := ⟨24800, by norm_num⟩, p := 284521, hp := Block24576.hp284521, r := 220313, t := 230743, hrt := by decide, hc1 := Block24576.hc1284521, hpExp := Block24576.hpExp284521, ht := by decide },
  { original := ⟨24801, by norm_num⟩, p := 284527, hp := Block24576.hp284527, r := 86573, t := 265608, hrt := by decide, hc1 := Block24576.hc1284527, hpExp := Block24576.hpExp284527, ht := by decide },
  { original := ⟨24802, by norm_num⟩, p := 284527, hp := Block24576.hp284527, r := 129040, t := 51700, hrt := by decide, hc1 := Block24576.hc1284527, hpExp := Block24576.hpExp284527, ht := by decide },
  { original := ⟨24803, by norm_num⟩, p := 284527, hp := Block24576.hp284527, r := 175063, t := 251746, hrt := by decide, hc1 := Block24576.hc1284527, hpExp := Block24576.hpExp284527, ht := by decide },
  { original := ⟨24804, by norm_num⟩, p := 284539, hp := Block24576.hp284539, r := 266915, t := 151553, hrt := by decide, hc1 := Block24576.hc1284539, hpExp := Block24576.hpExp284539, ht := by decide },
  { original := ⟨24805, by norm_num⟩, p := 284551, hp := Block24576.hp284551, r := 6137, t := 17404, hrt := by decide, hc1 := Block24576.hc1284551, hpExp := Block24576.hpExp284551, ht := by decide },
  { original := ⟨24806, by norm_num⟩, p := 284561, hp := Block24576.hp284561, r := 150279, t := 169515, hrt := by decide, hc1 := Block24576.hc1284561, hpExp := Block24576.hpExp284561, ht := by decide },
  { original := ⟨24807, by norm_num⟩, p := 284561, hp := Block24576.hp284561, r := 158786, t := 180095, hrt := by decide, hc1 := Block24576.hc1284561, hpExp := Block24576.hpExp284561, ht := by decide },
  { original := ⟨24808, by norm_num⟩, p := 284561, hp := Block24576.hp284561, r := 195348, t := 219512, hrt := by decide, hc1 := Block24576.hc1284561, hpExp := Block24576.hpExp284561, ht := by decide },
  { original := ⟨24809, by norm_num⟩, p := 284573, hp := Block24576.hp284573, r := 269061, t := 84084, hrt := by decide, hc1 := Block24576.hc1284573, hpExp := Block24576.hpExp284573, ht := by decide },
  { original := ⟨24810, by norm_num⟩, p := 284587, hp := Block24576.hp284587, r := 71279, t := 270496, hrt := by decide, hc1 := Block24576.hc1284587, hpExp := Block24576.hpExp284587, ht := by decide },
  { original := ⟨24811, by norm_num⟩, p := 284587, hp := Block24576.hp284587, r := 151969, t := 30311, hrt := by decide, hc1 := Block24576.hc1284587, hpExp := Block24576.hpExp284587, ht := by decide },
  { original := ⟨24812, by norm_num⟩, p := 284587, hp := Block24576.hp284587, r := 232822, t := 268367, hrt := by decide, hc1 := Block24576.hc1284587, hpExp := Block24576.hpExp284587, ht := by decide },
  { original := ⟨24813, by norm_num⟩, p := 284591, hp := Block24576.hp284591, r := 183577, t := 118456, hrt := by decide, hc1 := Block24576.hc1284591, hpExp := Block24576.hpExp284591, ht := by decide },
  { original := ⟨24814, by norm_num⟩, p := 284623, hp := Block24576.hp284623, r := 221672, t := 220474, hrt := by decide, hc1 := Block24576.hc1284623, hpExp := Block24576.hpExp284623, ht := by decide },
  { original := ⟨24815, by norm_num⟩, p := 284657, hp := Block24576.hp284657, r := 43979, t := 193540, hrt := by decide, hc1 := Block24576.hc1284657, hpExp := Block24576.hpExp284657, ht := by decide },
  { original := ⟨24816, by norm_num⟩, p := 284689, hp := Block24576.hp284689, r := 149877, t := 101131, hrt := by decide, hc1 := Block24576.hc1284689, hpExp := Block24576.hpExp284689, ht := by decide },
  { original := ⟨24817, by norm_num⟩, p := 284701, hp := Block24576.hp284701, r := 57760, t := 119992, hrt := by decide, hc1 := Block24576.hc1284701, hpExp := Block24576.hpExp284701, ht := by decide },
  { original := ⟨24818, by norm_num⟩, p := 284701, hp := Block24576.hp284701, r := 192922, t := 137015, hrt := by decide, hc1 := Block24576.hc1284701, hpExp := Block24576.hpExp284701, ht := by decide },
  { original := ⟨24819, by norm_num⟩, p := 284701, hp := Block24576.hp284701, r := 270637, t := 27694, hrt := by decide, hc1 := Block24576.hc1284701, hpExp := Block24576.hpExp284701, ht := by decide },
  { original := ⟨24820, by norm_num⟩, p := 284707, hp := Block24576.hp284707, r := 30451, t := 35074, hrt := by decide, hc1 := Block24576.hc1284707, hpExp := Block24576.hpExp284707, ht := by decide },
  { original := ⟨24821, by norm_num⟩, p := 284707, hp := Block24576.hp284707, r := 36205, t := 114862, hrt := by decide, hc1 := Block24576.hc1284707, hpExp := Block24576.hpExp284707, ht := by decide },
  { original := ⟨24822, by norm_num⟩, p := 284707, hp := Block24576.hp284707, r := 43871, t := 134771, hrt := by decide, hc1 := Block24576.hc1284707, hpExp := Block24576.hpExp284707, ht := by decide },
  { original := ⟨24823, by norm_num⟩, p := 284723, hp := Block24576.hp284723, r := 250403, t := 127522, hrt := by decide, hc1 := Block24576.hc1284723, hpExp := Block24576.hpExp284723, ht := by decide },
  { original := ⟨24824, by norm_num⟩, p := 284729, hp := Block24576.hp284729, r := 15468, t := 202818, hrt := by decide, hc1 := Block24576.hc1284729, hpExp := Block24576.hpExp284729, ht := by decide },
  { original := ⟨24825, by norm_num⟩, p := 284731, hp := Block24576.hp284731, r := 170907, t := 218726, hrt := by decide, hc1 := Block24576.hc1284731, hpExp := Block24576.hpExp284731, ht := by decide },
  { original := ⟨24826, by norm_num⟩, p := 284741, hp := Block24576.hp284741, r := 153940, t := 208295, hrt := by decide, hc1 := Block24576.hc1284741, hpExp := Block24576.hpExp284741, ht := by decide },
  { original := ⟨24827, by norm_num⟩, p := 284743, hp := Block24576.hp284743, r := 149843, t := 89744, hrt := by decide, hc1 := Block24576.hc1284743, hpExp := Block24576.hpExp284743, ht := by decide },
  { original := ⟨24828, by norm_num⟩, p := 284747, hp := Block24576.hp284747, r := 146102, t := 97961, hrt := by decide, hc1 := Block24576.hc1284747, hpExp := Block24576.hpExp284747, ht := by decide },
  { original := ⟨24829, by norm_num⟩, p := 284749, hp := Block24576.hp284749, r := 25934, t := 15351, hrt := by decide, hc1 := Block24576.hc1284749, hpExp := Block24576.hpExp284749, ht := by decide },
  { original := ⟨24830, by norm_num⟩, p := 284777, hp := Block24576.hp284777, r := 258602, t := 29101, hrt := by decide, hc1 := Block24576.hc1284777, hpExp := Block24576.hpExp284777, ht := by decide },
  { original := ⟨24831, by norm_num⟩, p := 284777, hp := Block24576.hp284777, r := 270344, t := 155549, hrt := by decide, hc1 := Block24576.hc1284777, hpExp := Block24576.hpExp284777, ht := by decide },
  { original := ⟨24832, by norm_num⟩, p := 284777, hp := Block24576.hp284777, r := 283728, t := 100127, hrt := by decide, hc1 := Block24576.hc1284777, hpExp := Block24576.hpExp284777, ht := by decide },
  { original := ⟨24833, by norm_num⟩, p := 284783, hp := Block24576.hp284783, r := 62157, t := 193455, hrt := by decide, hc1 := Block24576.hc1284783, hpExp := Block24576.hpExp284783, ht := by decide },
  { original := ⟨24834, by norm_num⟩, p := 284783, hp := Block24576.hp284783, r := 96359, t := 208898, hrt := by decide, hc1 := Block24576.hc1284783, hpExp := Block24576.hpExp284783, ht := by decide },
  { original := ⟨24835, by norm_num⟩, p := 284783, hp := Block24576.hp284783, r := 119257, t := 167213, hrt := by decide, hc1 := Block24576.hc1284783, hpExp := Block24576.hpExp284783, ht := by decide },
  { original := ⟨24836, by norm_num⟩, p := 284807, hp := Block24576.hp284807, r := 64761, t := 233855, hrt := by decide, hc1 := Block24576.hc1284807, hpExp := Block24576.hpExp284807, ht := by decide },
  { original := ⟨24837, by norm_num⟩, p := 284819, hp := Block24576.hp284819, r := 259485, t := 277715, hrt := by decide, hc1 := Block24576.hc1284819, hpExp := Block24576.hpExp284819, ht := by decide },
  { original := ⟨24838, by norm_num⟩, p := 284831, hp := Block24576.hp284831, r := 152906, t := 176746, hrt := by decide, hc1 := Block24576.hc1284831, hpExp := Block24576.hpExp284831, ht := by decide },
  { original := ⟨24839, by norm_num⟩, p := 284833, hp := Block24576.hp284833, r := 48131, t := 93695, hrt := by decide, hc1 := Block24576.hc1284833, hpExp := Block24576.hpExp284833, ht := by decide },
  { original := ⟨24840, by norm_num⟩, p := 284833, hp := Block24576.hp284833, r := 178665, t := 165482, hrt := by decide, hc1 := Block24576.hc1284833, hpExp := Block24576.hpExp284833, ht := by decide },
  { original := ⟨24841, by norm_num⟩, p := 284833, hp := Block24576.hp284833, r := 201147, t := 25656, hrt := by decide, hc1 := Block24576.hc1284833, hpExp := Block24576.hpExp284833, ht := by decide },
  { original := ⟨24842, by norm_num⟩, p := 284839, hp := Block24576.hp284839, r := 99108, t := 33826, hrt := by decide, hc1 := Block24576.hc1284839, hpExp := Block24576.hpExp284839, ht := by decide },
  { original := ⟨24843, by norm_num⟩, p := 284857, hp := Block24576.hp284857, r := 97748, t := 122024, hrt := by decide, hc1 := Block24576.hc1284857, hpExp := Block24576.hpExp284857, ht := by decide },
  { original := ⟨24844, by norm_num⟩, p := 284881, hp := Block24576.hp284881, r := 154054, t := 94374, hrt := by decide, hc1 := Block24576.hc1284881, hpExp := Block24576.hpExp284881, ht := by decide },
  { original := ⟨24845, by norm_num⟩, p := 284897, hp := Block24576.hp284897, r := 90658, t := 156923, hrt := by decide, hc1 := Block24576.hc1284897, hpExp := Block24576.hpExp284897, ht := by decide },
  { original := ⟨24846, by norm_num⟩, p := 284917, hp := Block24576.hp284917, r := 63673, t := 264785, hrt := by decide, hc1 := Block24576.hc1284917, hpExp := Block24576.hpExp284917, ht := by decide },
  { original := ⟨24847, by norm_num⟩, p := 284927, hp := Block24576.hp284927, r := 205292, t := 67142, hrt := by decide, hc1 := Block24576.hc1284927, hpExp := Block24576.hpExp284927, ht := by decide },
  { original := ⟨24848, by norm_num⟩, p := 284969, hp := Block24576.hp284969, r := 74512, t := 226744, hrt := by decide, hc1 := Block24576.hc1284969, hpExp := Block24576.hpExp284969, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime24576 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert24576 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert24576_original : CertSeq 24576 cert24576 := by intro i; fin_cases i <;> rfl

theorem cert24576_rawRoot (i : Fin 256) : rawEval (cert24576 i).p (cert24576 i).r = 0 := by
  exact cert_rawRoot (cert24576 i)

@[simp] theorem prime24576_absNorm (i : Fin 256) :
    (prime24576 i).asIdeal.absNorm = (cert24576 i).p := by
  simp [prime24576]

@[simp] theorem prime24576_inertiaDeg (i : Fin 256) :
    (prime24576 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime24576]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert24576_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert24576_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime24576_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime24576_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
