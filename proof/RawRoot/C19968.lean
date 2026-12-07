import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block19968
theorem hp224363 : Nat.Prime 224363 := by norm_num
theorem hc1224363 : (K28Cubic.c1 : ZMod 224363) ≠ 0 := by decide
theorem hpExp224363 : ¬ 224363 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 224363 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp224401 : Nat.Prime 224401 := by norm_num
theorem hc1224401 : (K28Cubic.c1 : ZMod 224401) ≠ 0 := by decide
theorem hpExp224401 : ¬ 224401 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 224401 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp224429 : Nat.Prime 224429 := by norm_num
theorem hc1224429 : (K28Cubic.c1 : ZMod 224429) ≠ 0 := by decide
theorem hpExp224429 : ¬ 224429 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 224429 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp224467 : Nat.Prime 224467 := by norm_num
theorem hc1224467 : (K28Cubic.c1 : ZMod 224467) ≠ 0 := by decide
theorem hpExp224467 : ¬ 224467 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 224467 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp224473 : Nat.Prime 224473 := by norm_num
theorem hc1224473 : (K28Cubic.c1 : ZMod 224473) ≠ 0 := by decide
theorem hpExp224473 : ¬ 224473 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 224473 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp224491 : Nat.Prime 224491 := by norm_num
theorem hc1224491 : (K28Cubic.c1 : ZMod 224491) ≠ 0 := by decide
theorem hpExp224491 : ¬ 224491 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 224491 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp224513 : Nat.Prime 224513 := by norm_num
theorem hc1224513 : (K28Cubic.c1 : ZMod 224513) ≠ 0 := by decide
theorem hpExp224513 : ¬ 224513 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 224513 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp224527 : Nat.Prime 224527 := by norm_num
theorem hc1224527 : (K28Cubic.c1 : ZMod 224527) ≠ 0 := by decide
theorem hpExp224527 : ¬ 224527 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 224527 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp224591 : Nat.Prime 224591 := by norm_num
theorem hc1224591 : (K28Cubic.c1 : ZMod 224591) ≠ 0 := by decide
theorem hpExp224591 : ¬ 224591 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 224591 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp224603 : Nat.Prime 224603 := by norm_num
theorem hc1224603 : (K28Cubic.c1 : ZMod 224603) ≠ 0 := by decide
theorem hpExp224603 : ¬ 224603 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 224603 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp224611 : Nat.Prime 224611 := by norm_num
theorem hc1224611 : (K28Cubic.c1 : ZMod 224611) ≠ 0 := by decide
theorem hpExp224611 : ¬ 224611 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 224611 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp224617 : Nat.Prime 224617 := by norm_num
theorem hc1224617 : (K28Cubic.c1 : ZMod 224617) ≠ 0 := by decide
theorem hpExp224617 : ¬ 224617 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 224617 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp224633 : Nat.Prime 224633 := by norm_num
theorem hc1224633 : (K28Cubic.c1 : ZMod 224633) ≠ 0 := by decide
theorem hpExp224633 : ¬ 224633 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 224633 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp224677 : Nat.Prime 224677 := by norm_num
theorem hc1224677 : (K28Cubic.c1 : ZMod 224677) ≠ 0 := by decide
theorem hpExp224677 : ¬ 224677 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 224677 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp224683 : Nat.Prime 224683 := by norm_num
theorem hc1224683 : (K28Cubic.c1 : ZMod 224683) ≠ 0 := by decide
theorem hpExp224683 : ¬ 224683 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 224683 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp224717 : Nat.Prime 224717 := by norm_num
theorem hc1224717 : (K28Cubic.c1 : ZMod 224717) ≠ 0 := by decide
theorem hpExp224717 : ¬ 224717 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 224717 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp224729 : Nat.Prime 224729 := by norm_num
theorem hc1224729 : (K28Cubic.c1 : ZMod 224729) ≠ 0 := by decide
theorem hpExp224729 : ¬ 224729 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 224729 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp224737 : Nat.Prime 224737 := by norm_num
theorem hc1224737 : (K28Cubic.c1 : ZMod 224737) ≠ 0 := by decide
theorem hpExp224737 : ¬ 224737 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 224737 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp224743 : Nat.Prime 224743 := by norm_num
theorem hc1224743 : (K28Cubic.c1 : ZMod 224743) ≠ 0 := by decide
theorem hpExp224743 : ¬ 224743 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 224743 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp224759 : Nat.Prime 224759 := by norm_num
theorem hc1224759 : (K28Cubic.c1 : ZMod 224759) ≠ 0 := by decide
theorem hpExp224759 : ¬ 224759 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 224759 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp224771 : Nat.Prime 224771 := by norm_num
theorem hc1224771 : (K28Cubic.c1 : ZMod 224771) ≠ 0 := by decide
theorem hpExp224771 : ¬ 224771 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 224771 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp224813 : Nat.Prime 224813 := by norm_num
theorem hc1224813 : (K28Cubic.c1 : ZMod 224813) ≠ 0 := by decide
theorem hpExp224813 : ¬ 224813 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 224813 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp224831 : Nat.Prime 224831 := by norm_num
theorem hc1224831 : (K28Cubic.c1 : ZMod 224831) ≠ 0 := by decide
theorem hpExp224831 : ¬ 224831 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 224831 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp224863 : Nat.Prime 224863 := by norm_num
theorem hc1224863 : (K28Cubic.c1 : ZMod 224863) ≠ 0 := by decide
theorem hpExp224863 : ¬ 224863 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 224863 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp224881 : Nat.Prime 224881 := by norm_num
theorem hc1224881 : (K28Cubic.c1 : ZMod 224881) ≠ 0 := by decide
theorem hpExp224881 : ¬ 224881 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 224881 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp224891 : Nat.Prime 224891 := by norm_num
theorem hc1224891 : (K28Cubic.c1 : ZMod 224891) ≠ 0 := by decide
theorem hpExp224891 : ¬ 224891 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 224891 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp224897 : Nat.Prime 224897 := by norm_num
theorem hc1224897 : (K28Cubic.c1 : ZMod 224897) ≠ 0 := by decide
theorem hpExp224897 : ¬ 224897 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 224897 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp224911 : Nat.Prime 224911 := by norm_num
theorem hc1224911 : (K28Cubic.c1 : ZMod 224911) ≠ 0 := by decide
theorem hpExp224911 : ¬ 224911 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 224911 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp224929 : Nat.Prime 224929 := by norm_num
theorem hc1224929 : (K28Cubic.c1 : ZMod 224929) ≠ 0 := by decide
theorem hpExp224929 : ¬ 224929 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 224929 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp224947 : Nat.Prime 224947 := by norm_num
theorem hc1224947 : (K28Cubic.c1 : ZMod 224947) ≠ 0 := by decide
theorem hpExp224947 : ¬ 224947 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 224947 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp224969 : Nat.Prime 224969 := by norm_num
theorem hc1224969 : (K28Cubic.c1 : ZMod 224969) ≠ 0 := by decide
theorem hpExp224969 : ¬ 224969 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 224969 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp224993 : Nat.Prime 224993 := by norm_num
theorem hc1224993 : (K28Cubic.c1 : ZMod 224993) ≠ 0 := by decide
theorem hpExp224993 : ¬ 224993 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 224993 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp225023 : Nat.Prime 225023 := by norm_num
theorem hc1225023 : (K28Cubic.c1 : ZMod 225023) ≠ 0 := by decide
theorem hpExp225023 : ¬ 225023 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 225023 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp225067 : Nat.Prime 225067 := by norm_num
theorem hc1225067 : (K28Cubic.c1 : ZMod 225067) ≠ 0 := by decide
theorem hpExp225067 : ¬ 225067 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 225067 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp225077 : Nat.Prime 225077 := by norm_num
theorem hc1225077 : (K28Cubic.c1 : ZMod 225077) ≠ 0 := by decide
theorem hpExp225077 : ¬ 225077 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 225077 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp225079 : Nat.Prime 225079 := by norm_num
theorem hc1225079 : (K28Cubic.c1 : ZMod 225079) ≠ 0 := by decide
theorem hpExp225079 : ¬ 225079 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 225079 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp225089 : Nat.Prime 225089 := by norm_num
theorem hc1225089 : (K28Cubic.c1 : ZMod 225089) ≠ 0 := by decide
theorem hpExp225089 : ¬ 225089 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 225089 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp225109 : Nat.Prime 225109 := by norm_num
theorem hc1225109 : (K28Cubic.c1 : ZMod 225109) ≠ 0 := by decide
theorem hpExp225109 : ¬ 225109 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 225109 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp225143 : Nat.Prime 225143 := by norm_num
theorem hc1225143 : (K28Cubic.c1 : ZMod 225143) ≠ 0 := by decide
theorem hpExp225143 : ¬ 225143 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 225143 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp225149 : Nat.Prime 225149 := by norm_num
theorem hc1225149 : (K28Cubic.c1 : ZMod 225149) ≠ 0 := by decide
theorem hpExp225149 : ¬ 225149 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 225149 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp225161 : Nat.Prime 225161 := by norm_num
theorem hc1225161 : (K28Cubic.c1 : ZMod 225161) ≠ 0 := by decide
theorem hpExp225161 : ¬ 225161 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 225161 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp225167 : Nat.Prime 225167 := by norm_num
theorem hc1225167 : (K28Cubic.c1 : ZMod 225167) ≠ 0 := by decide
theorem hpExp225167 : ¬ 225167 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 225167 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp225217 : Nat.Prime 225217 := by norm_num
theorem hc1225217 : (K28Cubic.c1 : ZMod 225217) ≠ 0 := by decide
theorem hpExp225217 : ¬ 225217 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 225217 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp225221 : Nat.Prime 225221 := by norm_num
theorem hc1225221 : (K28Cubic.c1 : ZMod 225221) ≠ 0 := by decide
theorem hpExp225221 : ¬ 225221 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 225221 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp225223 : Nat.Prime 225223 := by norm_num
theorem hc1225223 : (K28Cubic.c1 : ZMod 225223) ≠ 0 := by decide
theorem hpExp225223 : ¬ 225223 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 225223 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp225227 : Nat.Prime 225227 := by norm_num
theorem hc1225227 : (K28Cubic.c1 : ZMod 225227) ≠ 0 := by decide
theorem hpExp225227 : ¬ 225227 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 225227 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp225241 : Nat.Prime 225241 := by norm_num
theorem hc1225241 : (K28Cubic.c1 : ZMod 225241) ≠ 0 := by decide
theorem hpExp225241 : ¬ 225241 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 225241 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp225263 : Nat.Prime 225263 := by norm_num
theorem hc1225263 : (K28Cubic.c1 : ZMod 225263) ≠ 0 := by decide
theorem hpExp225263 : ¬ 225263 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 225263 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp225287 : Nat.Prime 225287 := by norm_num
theorem hc1225287 : (K28Cubic.c1 : ZMod 225287) ≠ 0 := by decide
theorem hpExp225287 : ¬ 225287 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 225287 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp225289 : Nat.Prime 225289 := by norm_num
theorem hc1225289 : (K28Cubic.c1 : ZMod 225289) ≠ 0 := by decide
theorem hpExp225289 : ¬ 225289 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 225289 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp225299 : Nat.Prime 225299 := by norm_num
theorem hc1225299 : (K28Cubic.c1 : ZMod 225299) ≠ 0 := by decide
theorem hpExp225299 : ¬ 225299 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 225299 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp225341 : Nat.Prime 225341 := by norm_num
theorem hc1225341 : (K28Cubic.c1 : ZMod 225341) ≠ 0 := by decide
theorem hpExp225341 : ¬ 225341 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 225341 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp225343 : Nat.Prime 225343 := by norm_num
theorem hc1225343 : (K28Cubic.c1 : ZMod 225343) ≠ 0 := by decide
theorem hpExp225343 : ¬ 225343 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 225343 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp225347 : Nat.Prime 225347 := by norm_num
theorem hc1225347 : (K28Cubic.c1 : ZMod 225347) ≠ 0 := by decide
theorem hpExp225347 : ¬ 225347 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 225347 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp225349 : Nat.Prime 225349 := by norm_num
theorem hc1225349 : (K28Cubic.c1 : ZMod 225349) ≠ 0 := by decide
theorem hpExp225349 : ¬ 225349 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 225349 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp225353 : Nat.Prime 225353 := by norm_num
theorem hc1225353 : (K28Cubic.c1 : ZMod 225353) ≠ 0 := by decide
theorem hpExp225353 : ¬ 225353 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 225353 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp225371 : Nat.Prime 225371 := by norm_num
theorem hc1225371 : (K28Cubic.c1 : ZMod 225371) ≠ 0 := by decide
theorem hpExp225371 : ¬ 225371 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 225371 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp225373 : Nat.Prime 225373 := by norm_num
theorem hc1225373 : (K28Cubic.c1 : ZMod 225373) ≠ 0 := by decide
theorem hpExp225373 : ¬ 225373 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 225373 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp225431 : Nat.Prime 225431 := by norm_num
theorem hc1225431 : (K28Cubic.c1 : ZMod 225431) ≠ 0 := by decide
theorem hpExp225431 : ¬ 225431 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 225431 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp225457 : Nat.Prime 225457 := by norm_num
theorem hc1225457 : (K28Cubic.c1 : ZMod 225457) ≠ 0 := by decide
theorem hpExp225457 : ¬ 225457 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 225457 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp225461 : Nat.Prime 225461 := by norm_num
theorem hc1225461 : (K28Cubic.c1 : ZMod 225461) ≠ 0 := by decide
theorem hpExp225461 : ¬ 225461 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 225461 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp225493 : Nat.Prime 225493 := by norm_num
theorem hc1225493 : (K28Cubic.c1 : ZMod 225493) ≠ 0 := by decide
theorem hpExp225493 : ¬ 225493 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 225493 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp225499 : Nat.Prime 225499 := by norm_num
theorem hc1225499 : (K28Cubic.c1 : ZMod 225499) ≠ 0 := by decide
theorem hpExp225499 : ¬ 225499 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 225499 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp225503 : Nat.Prime 225503 := by norm_num
theorem hc1225503 : (K28Cubic.c1 : ZMod 225503) ≠ 0 := by decide
theorem hpExp225503 : ¬ 225503 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 225503 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp225509 : Nat.Prime 225509 := by norm_num
theorem hc1225509 : (K28Cubic.c1 : ZMod 225509) ≠ 0 := by decide
theorem hpExp225509 : ¬ 225509 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 225509 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp225523 : Nat.Prime 225523 := by norm_num
theorem hc1225523 : (K28Cubic.c1 : ZMod 225523) ≠ 0 := by decide
theorem hpExp225523 : ¬ 225523 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 225523 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp225529 : Nat.Prime 225529 := by norm_num
theorem hc1225529 : (K28Cubic.c1 : ZMod 225529) ≠ 0 := by decide
theorem hpExp225529 : ¬ 225529 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 225529 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp225581 : Nat.Prime 225581 := by norm_num
theorem hc1225581 : (K28Cubic.c1 : ZMod 225581) ≠ 0 := by decide
theorem hpExp225581 : ¬ 225581 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 225581 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp225611 : Nat.Prime 225611 := by norm_num
theorem hc1225611 : (K28Cubic.c1 : ZMod 225611) ≠ 0 := by decide
theorem hpExp225611 : ¬ 225611 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 225611 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp225619 : Nat.Prime 225619 := by norm_num
theorem hc1225619 : (K28Cubic.c1 : ZMod 225619) ≠ 0 := by decide
theorem hpExp225619 : ¬ 225619 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 225619 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp225629 : Nat.Prime 225629 := by norm_num
theorem hc1225629 : (K28Cubic.c1 : ZMod 225629) ≠ 0 := by decide
theorem hpExp225629 : ¬ 225629 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 225629 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp225637 : Nat.Prime 225637 := by norm_num
theorem hc1225637 : (K28Cubic.c1 : ZMod 225637) ≠ 0 := by decide
theorem hpExp225637 : ¬ 225637 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 225637 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp225671 : Nat.Prime 225671 := by norm_num
theorem hc1225671 : (K28Cubic.c1 : ZMod 225671) ≠ 0 := by decide
theorem hpExp225671 : ¬ 225671 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 225671 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp225697 : Nat.Prime 225697 := by norm_num
theorem hc1225697 : (K28Cubic.c1 : ZMod 225697) ≠ 0 := by decide
theorem hpExp225697 : ¬ 225697 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 225697 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp225749 : Nat.Prime 225749 := by norm_num
theorem hc1225749 : (K28Cubic.c1 : ZMod 225749) ≠ 0 := by decide
theorem hpExp225749 : ¬ 225749 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 225749 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp225767 : Nat.Prime 225767 := by norm_num
theorem hc1225767 : (K28Cubic.c1 : ZMod 225767) ≠ 0 := by decide
theorem hpExp225767 : ¬ 225767 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 225767 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp225781 : Nat.Prime 225781 := by norm_num
theorem hc1225781 : (K28Cubic.c1 : ZMod 225781) ≠ 0 := by decide
theorem hpExp225781 : ¬ 225781 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 225781 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp225809 : Nat.Prime 225809 := by norm_num
theorem hc1225809 : (K28Cubic.c1 : ZMod 225809) ≠ 0 := by decide
theorem hpExp225809 : ¬ 225809 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 225809 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp225821 : Nat.Prime 225821 := by norm_num
theorem hc1225821 : (K28Cubic.c1 : ZMod 225821) ≠ 0 := by decide
theorem hpExp225821 : ¬ 225821 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 225821 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp225829 : Nat.Prime 225829 := by norm_num
theorem hc1225829 : (K28Cubic.c1 : ZMod 225829) ≠ 0 := by decide
theorem hpExp225829 : ¬ 225829 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 225829 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp225859 : Nat.Prime 225859 := by norm_num
theorem hc1225859 : (K28Cubic.c1 : ZMod 225859) ≠ 0 := by decide
theorem hpExp225859 : ¬ 225859 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 225859 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp225871 : Nat.Prime 225871 := by norm_num
theorem hc1225871 : (K28Cubic.c1 : ZMod 225871) ≠ 0 := by decide
theorem hpExp225871 : ¬ 225871 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 225871 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp225889 : Nat.Prime 225889 := by norm_num
theorem hc1225889 : (K28Cubic.c1 : ZMod 225889) ≠ 0 := by decide
theorem hpExp225889 : ¬ 225889 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 225889 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp225919 : Nat.Prime 225919 := by norm_num
theorem hc1225919 : (K28Cubic.c1 : ZMod 225919) ≠ 0 := by decide
theorem hpExp225919 : ¬ 225919 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 225919 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp225931 : Nat.Prime 225931 := by norm_num
theorem hc1225931 : (K28Cubic.c1 : ZMod 225931) ≠ 0 := by decide
theorem hpExp225931 : ¬ 225931 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 225931 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp225943 : Nat.Prime 225943 := by norm_num
theorem hc1225943 : (K28Cubic.c1 : ZMod 225943) ≠ 0 := by decide
theorem hpExp225943 : ¬ 225943 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 225943 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp225949 : Nat.Prime 225949 := by norm_num
theorem hc1225949 : (K28Cubic.c1 : ZMod 225949) ≠ 0 := by decide
theorem hpExp225949 : ¬ 225949 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 225949 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp225977 : Nat.Prime 225977 := by norm_num
theorem hc1225977 : (K28Cubic.c1 : ZMod 225977) ≠ 0 := by decide
theorem hpExp225977 : ¬ 225977 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 225977 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp225989 : Nat.Prime 225989 := by norm_num
theorem hc1225989 : (K28Cubic.c1 : ZMod 225989) ≠ 0 := by decide
theorem hpExp225989 : ¬ 225989 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 225989 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp226007 : Nat.Prime 226007 := by norm_num
theorem hc1226007 : (K28Cubic.c1 : ZMod 226007) ≠ 0 := by decide
theorem hpExp226007 : ¬ 226007 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 226007 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp226013 : Nat.Prime 226013 := by norm_num
theorem hc1226013 : (K28Cubic.c1 : ZMod 226013) ≠ 0 := by decide
theorem hpExp226013 : ¬ 226013 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 226013 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp226103 : Nat.Prime 226103 := by norm_num
theorem hc1226103 : (K28Cubic.c1 : ZMod 226103) ≠ 0 := by decide
theorem hpExp226103 : ¬ 226103 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 226103 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp226141 : Nat.Prime 226141 := by norm_num
theorem hc1226141 : (K28Cubic.c1 : ZMod 226141) ≠ 0 := by decide
theorem hpExp226141 : ¬ 226141 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 226141 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp226183 : Nat.Prime 226183 := by norm_num
theorem hc1226183 : (K28Cubic.c1 : ZMod 226183) ≠ 0 := by decide
theorem hpExp226183 : ¬ 226183 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 226183 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp226189 : Nat.Prime 226189 := by norm_num
theorem hc1226189 : (K28Cubic.c1 : ZMod 226189) ≠ 0 := by decide
theorem hpExp226189 : ¬ 226189 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 226189 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp226199 : Nat.Prime 226199 := by norm_num
theorem hc1226199 : (K28Cubic.c1 : ZMod 226199) ≠ 0 := by decide
theorem hpExp226199 : ¬ 226199 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 226199 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp226217 : Nat.Prime 226217 := by norm_num
theorem hc1226217 : (K28Cubic.c1 : ZMod 226217) ≠ 0 := by decide
theorem hpExp226217 : ¬ 226217 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 226217 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp226231 : Nat.Prime 226231 := by norm_num
theorem hc1226231 : (K28Cubic.c1 : ZMod 226231) ≠ 0 := by decide
theorem hpExp226231 : ¬ 226231 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 226231 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp226241 : Nat.Prime 226241 := by norm_num
theorem hc1226241 : (K28Cubic.c1 : ZMod 226241) ≠ 0 := by decide
theorem hpExp226241 : ¬ 226241 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 226241 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp226267 : Nat.Prime 226267 := by norm_num
theorem hc1226267 : (K28Cubic.c1 : ZMod 226267) ≠ 0 := by decide
theorem hpExp226267 : ¬ 226267 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 226267 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp226307 : Nat.Prime 226307 := by norm_num
theorem hc1226307 : (K28Cubic.c1 : ZMod 226307) ≠ 0 := by decide
theorem hpExp226307 : ¬ 226307 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 226307 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp226313 : Nat.Prime 226313 := by norm_num
theorem hc1226313 : (K28Cubic.c1 : ZMod 226313) ≠ 0 := by decide
theorem hpExp226313 : ¬ 226313 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 226313 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp226379 : Nat.Prime 226379 := by norm_num
theorem hc1226379 : (K28Cubic.c1 : ZMod 226379) ≠ 0 := by decide
theorem hpExp226379 : ¬ 226379 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 226379 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp226381 : Nat.Prime 226381 := by norm_num
theorem hc1226381 : (K28Cubic.c1 : ZMod 226381) ≠ 0 := by decide
theorem hpExp226381 : ¬ 226381 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 226381 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp226409 : Nat.Prime 226409 := by norm_num
theorem hc1226409 : (K28Cubic.c1 : ZMod 226409) ≠ 0 := by decide
theorem hpExp226409 : ¬ 226409 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 226409 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp226427 : Nat.Prime 226427 := by norm_num
theorem hc1226427 : (K28Cubic.c1 : ZMod 226427) ≠ 0 := by decide
theorem hpExp226427 : ¬ 226427 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 226427 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp226433 : Nat.Prime 226433 := by norm_num
theorem hc1226433 : (K28Cubic.c1 : ZMod 226433) ≠ 0 := by decide
theorem hpExp226433 : ¬ 226433 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 226433 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp226451 : Nat.Prime 226451 := by norm_num
theorem hc1226451 : (K28Cubic.c1 : ZMod 226451) ≠ 0 := by decide
theorem hpExp226451 : ¬ 226451 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 226451 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp226453 : Nat.Prime 226453 := by norm_num
theorem hc1226453 : (K28Cubic.c1 : ZMod 226453) ≠ 0 := by decide
theorem hpExp226453 : ¬ 226453 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 226453 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp226463 : Nat.Prime 226463 := by norm_num
theorem hc1226463 : (K28Cubic.c1 : ZMod 226463) ≠ 0 := by decide
theorem hpExp226463 : ¬ 226463 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 226463 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp226483 : Nat.Prime 226483 := by norm_num
theorem hc1226483 : (K28Cubic.c1 : ZMod 226483) ≠ 0 := by decide
theorem hpExp226483 : ¬ 226483 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 226483 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp226487 : Nat.Prime 226487 := by norm_num
theorem hc1226487 : (K28Cubic.c1 : ZMod 226487) ≠ 0 := by decide
theorem hpExp226487 : ¬ 226487 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 226487 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp226547 : Nat.Prime 226547 := by norm_num
theorem hc1226547 : (K28Cubic.c1 : ZMod 226547) ≠ 0 := by decide
theorem hpExp226547 : ¬ 226547 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 226547 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp226549 : Nat.Prime 226549 := by norm_num
theorem hc1226549 : (K28Cubic.c1 : ZMod 226549) ≠ 0 := by decide
theorem hpExp226549 : ¬ 226549 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 226549 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp226621 : Nat.Prime 226621 := by norm_num
theorem hc1226621 : (K28Cubic.c1 : ZMod 226621) ≠ 0 := by decide
theorem hpExp226621 : ¬ 226621 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 226621 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp226631 : Nat.Prime 226631 := by norm_num
theorem hc1226631 : (K28Cubic.c1 : ZMod 226631) ≠ 0 := by decide
theorem hpExp226631 : ¬ 226631 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 226631 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp226637 : Nat.Prime 226637 := by norm_num
theorem hc1226637 : (K28Cubic.c1 : ZMod 226637) ≠ 0 := by decide
theorem hpExp226637 : ¬ 226637 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 226637 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp226643 : Nat.Prime 226643 := by norm_num
theorem hc1226643 : (K28Cubic.c1 : ZMod 226643) ≠ 0 := by decide
theorem hpExp226643 : ¬ 226643 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 226643 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp226649 : Nat.Prime 226649 := by norm_num
theorem hc1226649 : (K28Cubic.c1 : ZMod 226649) ≠ 0 := by decide
theorem hpExp226649 : ¬ 226649 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 226649 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp226657 : Nat.Prime 226657 := by norm_num
theorem hc1226657 : (K28Cubic.c1 : ZMod 226657) ≠ 0 := by decide
theorem hpExp226657 : ¬ 226657 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 226657 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp226697 : Nat.Prime 226697 := by norm_num
theorem hc1226697 : (K28Cubic.c1 : ZMod 226697) ≠ 0 := by decide
theorem hpExp226697 : ¬ 226697 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 226697 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp226777 : Nat.Prime 226777 := by norm_num
theorem hc1226777 : (K28Cubic.c1 : ZMod 226777) ≠ 0 := by decide
theorem hpExp226777 : ¬ 226777 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 226777 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp226783 : Nat.Prime 226783 := by norm_num
theorem hc1226783 : (K28Cubic.c1 : ZMod 226783) ≠ 0 := by decide
theorem hpExp226783 : ¬ 226783 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 226783 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp226789 : Nat.Prime 226789 := by norm_num
theorem hc1226789 : (K28Cubic.c1 : ZMod 226789) ≠ 0 := by decide
theorem hpExp226789 : ¬ 226789 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 226789 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp226799 : Nat.Prime 226799 := by norm_num
theorem hc1226799 : (K28Cubic.c1 : ZMod 226799) ≠ 0 := by decide
theorem hpExp226799 : ¬ 226799 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 226799 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp226813 : Nat.Prime 226813 := by norm_num
theorem hc1226813 : (K28Cubic.c1 : ZMod 226813) ≠ 0 := by decide
theorem hpExp226813 : ¬ 226813 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 226813 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp226817 : Nat.Prime 226817 := by norm_num
theorem hc1226817 : (K28Cubic.c1 : ZMod 226817) ≠ 0 := by decide
theorem hpExp226817 : ¬ 226817 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 226817 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp226819 : Nat.Prime 226819 := by norm_num
theorem hc1226819 : (K28Cubic.c1 : ZMod 226819) ≠ 0 := by decide
theorem hpExp226819 : ¬ 226819 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 226819 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp226823 : Nat.Prime 226823 := by norm_num
theorem hc1226823 : (K28Cubic.c1 : ZMod 226823) ≠ 0 := by decide
theorem hpExp226823 : ¬ 226823 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 226823 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp226843 : Nat.Prime 226843 := by norm_num
theorem hc1226843 : (K28Cubic.c1 : ZMod 226843) ≠ 0 := by decide
theorem hpExp226843 : ¬ 226843 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 226843 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp226871 : Nat.Prime 226871 := by norm_num
theorem hc1226871 : (K28Cubic.c1 : ZMod 226871) ≠ 0 := by decide
theorem hpExp226871 : ¬ 226871 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 226871 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp226901 : Nat.Prime 226901 := by norm_num
theorem hc1226901 : (K28Cubic.c1 : ZMod 226901) ≠ 0 := by decide
theorem hpExp226901 : ¬ 226901 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 226901 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp226903 : Nat.Prime 226903 := by norm_num
theorem hc1226903 : (K28Cubic.c1 : ZMod 226903) ≠ 0 := by decide
theorem hpExp226903 : ¬ 226903 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 226903 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp226907 : Nat.Prime 226907 := by norm_num
theorem hc1226907 : (K28Cubic.c1 : ZMod 226907) ≠ 0 := by decide
theorem hpExp226907 : ¬ 226907 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 226907 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp227011 : Nat.Prime 227011 := by norm_num
theorem hc1227011 : (K28Cubic.c1 : ZMod 227011) ≠ 0 := by decide
theorem hpExp227011 : ¬ 227011 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 227011 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp227081 : Nat.Prime 227081 := by norm_num
theorem hc1227081 : (K28Cubic.c1 : ZMod 227081) ≠ 0 := by decide
theorem hpExp227081 : ¬ 227081 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 227081 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp227089 : Nat.Prime 227089 := by norm_num
theorem hc1227089 : (K28Cubic.c1 : ZMod 227089) ≠ 0 := by decide
theorem hpExp227089 : ¬ 227089 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 227089 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp227093 : Nat.Prime 227093 := by norm_num
theorem hc1227093 : (K28Cubic.c1 : ZMod 227093) ≠ 0 := by decide
theorem hpExp227093 : ¬ 227093 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 227093 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp227111 : Nat.Prime 227111 := by norm_num
theorem hc1227111 : (K28Cubic.c1 : ZMod 227111) ≠ 0 := by decide
theorem hpExp227111 : ¬ 227111 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 227111 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp227113 : Nat.Prime 227113 := by norm_num
theorem hc1227113 : (K28Cubic.c1 : ZMod 227113) ≠ 0 := by decide
theorem hpExp227113 : ¬ 227113 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 227113 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp227147 : Nat.Prime 227147 := by norm_num
theorem hc1227147 : (K28Cubic.c1 : ZMod 227147) ≠ 0 := by decide
theorem hpExp227147 : ¬ 227147 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 227147 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp227153 : Nat.Prime 227153 := by norm_num
theorem hc1227153 : (K28Cubic.c1 : ZMod 227153) ≠ 0 := by decide
theorem hpExp227153 : ¬ 227153 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 227153 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp227159 : Nat.Prime 227159 := by norm_num
theorem hc1227159 : (K28Cubic.c1 : ZMod 227159) ≠ 0 := by decide
theorem hpExp227159 : ¬ 227159 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 227159 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp227191 : Nat.Prime 227191 := by norm_num
theorem hc1227191 : (K28Cubic.c1 : ZMod 227191) ≠ 0 := by decide
theorem hpExp227191 : ¬ 227191 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 227191 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp227207 : Nat.Prime 227207 := by norm_num
theorem hc1227207 : (K28Cubic.c1 : ZMod 227207) ≠ 0 := by decide
theorem hpExp227207 : ¬ 227207 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 227207 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp227219 : Nat.Prime 227219 := by norm_num
theorem hc1227219 : (K28Cubic.c1 : ZMod 227219) ≠ 0 := by decide
theorem hpExp227219 : ¬ 227219 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 227219 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp227231 : Nat.Prime 227231 := by norm_num
theorem hc1227231 : (K28Cubic.c1 : ZMod 227231) ≠ 0 := by decide
theorem hpExp227231 : ¬ 227231 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 227231 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp227257 : Nat.Prime 227257 := by norm_num
theorem hc1227257 : (K28Cubic.c1 : ZMod 227257) ≠ 0 := by decide
theorem hpExp227257 : ¬ 227257 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 227257 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp227267 : Nat.Prime 227267 := by norm_num
theorem hc1227267 : (K28Cubic.c1 : ZMod 227267) ≠ 0 := by decide
theorem hpExp227267 : ¬ 227267 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 227267 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp227281 : Nat.Prime 227281 := by norm_num
theorem hc1227281 : (K28Cubic.c1 : ZMod 227281) ≠ 0 := by decide
theorem hpExp227281 : ¬ 227281 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 227281 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp227299 : Nat.Prime 227299 := by norm_num
theorem hc1227299 : (K28Cubic.c1 : ZMod 227299) ≠ 0 := by decide
theorem hpExp227299 : ¬ 227299 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 227299 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp227303 : Nat.Prime 227303 := by norm_num
theorem hc1227303 : (K28Cubic.c1 : ZMod 227303) ≠ 0 := by decide
theorem hpExp227303 : ¬ 227303 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 227303 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp227377 : Nat.Prime 227377 := by norm_num
theorem hc1227377 : (K28Cubic.c1 : ZMod 227377) ≠ 0 := by decide
theorem hpExp227377 : ¬ 227377 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 227377 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp227393 : Nat.Prime 227393 := by norm_num
theorem hc1227393 : (K28Cubic.c1 : ZMod 227393) ≠ 0 := by decide
theorem hpExp227393 : ¬ 227393 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 227393 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp227399 : Nat.Prime 227399 := by norm_num
theorem hc1227399 : (K28Cubic.c1 : ZMod 227399) ≠ 0 := by decide
theorem hpExp227399 : ¬ 227399 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 227399 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp227419 : Nat.Prime 227419 := by norm_num
theorem hc1227419 : (K28Cubic.c1 : ZMod 227419) ≠ 0 := by decide
theorem hpExp227419 : ¬ 227419 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 227419 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp227431 : Nat.Prime 227431 := by norm_num
theorem hc1227431 : (K28Cubic.c1 : ZMod 227431) ≠ 0 := by decide
theorem hpExp227431 : ¬ 227431 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 227431 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp227453 : Nat.Prime 227453 := by norm_num
theorem hc1227453 : (K28Cubic.c1 : ZMod 227453) ≠ 0 := by decide
theorem hpExp227453 : ¬ 227453 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 227453 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp227467 : Nat.Prime 227467 := by norm_num
theorem hc1227467 : (K28Cubic.c1 : ZMod 227467) ≠ 0 := by decide
theorem hpExp227467 : ¬ 227467 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 227467 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp227473 : Nat.Prime 227473 := by norm_num
theorem hc1227473 : (K28Cubic.c1 : ZMod 227473) ≠ 0 := by decide
theorem hpExp227473 : ¬ 227473 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 227473 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp227489 : Nat.Prime 227489 := by norm_num
theorem hc1227489 : (K28Cubic.c1 : ZMod 227489) ≠ 0 := by decide
theorem hpExp227489 : ¬ 227489 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 227489 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp227497 : Nat.Prime 227497 := by norm_num
theorem hc1227497 : (K28Cubic.c1 : ZMod 227497) ≠ 0 := by decide
theorem hpExp227497 : ¬ 227497 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 227497 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp227501 : Nat.Prime 227501 := by norm_num
theorem hc1227501 : (K28Cubic.c1 : ZMod 227501) ≠ 0 := by decide
theorem hpExp227501 : ¬ 227501 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 227501 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp227519 : Nat.Prime 227519 := by norm_num
theorem hc1227519 : (K28Cubic.c1 : ZMod 227519) ≠ 0 := by decide
theorem hpExp227519 : ¬ 227519 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 227519 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp227531 : Nat.Prime 227531 := by norm_num
theorem hc1227531 : (K28Cubic.c1 : ZMod 227531) ≠ 0 := by decide
theorem hpExp227531 : ¬ 227531 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 227531 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp227533 : Nat.Prime 227533 := by norm_num
theorem hc1227533 : (K28Cubic.c1 : ZMod 227533) ≠ 0 := by decide
theorem hpExp227533 : ¬ 227533 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 227533 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp227537 : Nat.Prime 227537 := by norm_num
theorem hc1227537 : (K28Cubic.c1 : ZMod 227537) ≠ 0 := by decide
theorem hpExp227537 : ¬ 227537 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 227537 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp227569 : Nat.Prime 227569 := by norm_num
theorem hc1227569 : (K28Cubic.c1 : ZMod 227569) ≠ 0 := by decide
theorem hpExp227569 : ¬ 227569 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 227569 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp227597 : Nat.Prime 227597 := by norm_num
theorem hc1227597 : (K28Cubic.c1 : ZMod 227597) ≠ 0 := by decide
theorem hpExp227597 : ¬ 227597 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 227597 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp227603 : Nat.Prime 227603 := by norm_num
theorem hc1227603 : (K28Cubic.c1 : ZMod 227603) ≠ 0 := by decide
theorem hpExp227603 : ¬ 227603 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 227603 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp227609 : Nat.Prime 227609 := by norm_num
theorem hc1227609 : (K28Cubic.c1 : ZMod 227609) ≠ 0 := by decide
theorem hpExp227609 : ¬ 227609 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 227609 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp227627 : Nat.Prime 227627 := by norm_num
theorem hc1227627 : (K28Cubic.c1 : ZMod 227627) ≠ 0 := by decide
theorem hpExp227627 : ¬ 227627 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 227627 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block19968

/-- Raw-root certificates 19968 through 20223; original columns are stored explicitly. -/
def cert19968 : Fin 256 → RootCert := ![
  { original := ⟨19985, by norm_num⟩, p := 224363, hp := Block19968.hp224363, r := 6421, t := 219691, hrt := by decide, hc1 := Block19968.hc1224363, hpExp := Block19968.hpExp224363, ht := by decide },
  { original := ⟨19986, by norm_num⟩, p := 224401, hp := Block19968.hp224401, r := 52658, t := 139910, hrt := by decide, hc1 := Block19968.hc1224401, hpExp := Block19968.hpExp224401, ht := by decide },
  { original := ⟨19987, by norm_num⟩, p := 224429, hp := Block19968.hp224429, r := 15435, t := 131971, hrt := by decide, hc1 := Block19968.hc1224429, hpExp := Block19968.hpExp224429, ht := by decide },
  { original := ⟨19988, by norm_num⟩, p := 224429, hp := Block19968.hp224429, r := 45976, t := 188303, hrt := by decide, hc1 := Block19968.hc1224429, hpExp := Block19968.hpExp224429, ht := by decide },
  { original := ⟨19989, by norm_num⟩, p := 224429, hp := Block19968.hp224429, r := 110136, t := 128584, hrt := by decide, hc1 := Block19968.hc1224429, hpExp := Block19968.hpExp224429, ht := by decide },
  { original := ⟨19990, by norm_num⟩, p := 224467, hp := Block19968.hp224467, r := 23193, t := 109960, hrt := by decide, hc1 := Block19968.hc1224467, hpExp := Block19968.hpExp224467, ht := by decide },
  { original := ⟨19991, by norm_num⟩, p := 224467, hp := Block19968.hp224467, r := 66766, t := 48166, hrt := by decide, hc1 := Block19968.hc1224467, hpExp := Block19968.hpExp224467, ht := by decide },
  { original := ⟨19992, by norm_num⟩, p := 224467, hp := Block19968.hp224467, r := 151443, t := 66341, hrt := by decide, hc1 := Block19968.hc1224467, hpExp := Block19968.hpExp224467, ht := by decide },
  { original := ⟨19993, by norm_num⟩, p := 224473, hp := Block19968.hp224473, r := 60405, t := 5268, hrt := by decide, hc1 := Block19968.hc1224473, hpExp := Block19968.hpExp224473, ht := by decide },
  { original := ⟨19994, by norm_num⟩, p := 224473, hp := Block19968.hp224473, r := 150778, t := 83416, hrt := by decide, hc1 := Block19968.hc1224473, hpExp := Block19968.hpExp224473, ht := by decide },
  { original := ⟨19995, by norm_num⟩, p := 224473, hp := Block19968.hp224473, r := 204183, t := 135789, hrt := by decide, hc1 := Block19968.hc1224473, hpExp := Block19968.hpExp224473, ht := by decide },
  { original := ⟨19996, by norm_num⟩, p := 224491, hp := Block19968.hp224491, r := 83781, t := 83836, hrt := by decide, hc1 := Block19968.hc1224491, hpExp := Block19968.hpExp224491, ht := by decide },
  { original := ⟨19997, by norm_num⟩, p := 224513, hp := Block19968.hp224513, r := 59300, t := 118085, hrt := by decide, hc1 := Block19968.hc1224513, hpExp := Block19968.hpExp224513, ht := by decide },
  { original := ⟨19998, by norm_num⟩, p := 224527, hp := Block19968.hp224527, r := 45449, t := 145577, hrt := by decide, hc1 := Block19968.hc1224527, hpExp := Block19968.hpExp224527, ht := by decide },
  { original := ⟨19999, by norm_num⟩, p := 224527, hp := Block19968.hp224527, r := 172328, t := 106050, hrt := by decide, hc1 := Block19968.hc1224527, hpExp := Block19968.hpExp224527, ht := by decide },
  { original := ⟨20000, by norm_num⟩, p := 224527, hp := Block19968.hp224527, r := 181197, t := 197427, hrt := by decide, hc1 := Block19968.hc1224527, hpExp := Block19968.hpExp224527, ht := by decide },
  { original := ⟨20001, by norm_num⟩, p := 224591, hp := Block19968.hp224591, r := 62521, t := 23611, hrt := by decide, hc1 := Block19968.hc1224591, hpExp := Block19968.hpExp224591, ht := by decide },
  { original := ⟨20002, by norm_num⟩, p := 224603, hp := Block19968.hp224603, r := 14743, t := 44903, hrt := by decide, hc1 := Block19968.hc1224603, hpExp := Block19968.hpExp224603, ht := by decide },
  { original := ⟨20003, by norm_num⟩, p := 224611, hp := Block19968.hp224611, r := 62831, t := 65516, hrt := by decide, hc1 := Block19968.hc1224611, hpExp := Block19968.hpExp224611, ht := by decide },
  { original := ⟨20004, by norm_num⟩, p := 224617, hp := Block19968.hp224617, r := 74180, t := 76000, hrt := by decide, hc1 := Block19968.hc1224617, hpExp := Block19968.hpExp224617, ht := by decide },
  { original := ⟨20005, by norm_num⟩, p := 224633, hp := Block19968.hp224633, r := 19752, t := 4609, hrt := by decide, hc1 := Block19968.hc1224633, hpExp := Block19968.hpExp224633, ht := by decide },
  { original := ⟨20006, by norm_num⟩, p := 224677, hp := Block19968.hp224677, r := 217226, t := 180862, hrt := by decide, hc1 := Block19968.hc1224677, hpExp := Block19968.hpExp224677, ht := by decide },
  { original := ⟨20007, by norm_num⟩, p := 224683, hp := Block19968.hp224683, r := 201191, t := 114507, hrt := by decide, hc1 := Block19968.hc1224683, hpExp := Block19968.hpExp224683, ht := by decide },
  { original := ⟨20008, by norm_num⟩, p := 224717, hp := Block19968.hp224717, r := 205122, t := 42328, hrt := by decide, hc1 := Block19968.hc1224717, hpExp := Block19968.hpExp224717, ht := by decide },
  { original := ⟨20009, by norm_num⟩, p := 224729, hp := Block19968.hp224729, r := 83542, t := 222259, hrt := by decide, hc1 := Block19968.hc1224729, hpExp := Block19968.hpExp224729, ht := by decide },
  { original := ⟨20010, by norm_num⟩, p := 224737, hp := Block19968.hp224737, r := 154479, t := 68339, hrt := by decide, hc1 := Block19968.hc1224737, hpExp := Block19968.hpExp224737, ht := by decide },
  { original := ⟨20011, by norm_num⟩, p := 224737, hp := Block19968.hp224737, r := 173238, t := 206491, hrt := by decide, hc1 := Block19968.hc1224737, hpExp := Block19968.hpExp224737, ht := by decide },
  { original := ⟨20012, by norm_num⟩, p := 224737, hp := Block19968.hp224737, r := 173340, t := 174644, hrt := by decide, hc1 := Block19968.hc1224737, hpExp := Block19968.hpExp224737, ht := by decide },
  { original := ⟨20013, by norm_num⟩, p := 224743, hp := Block19968.hp224743, r := 185610, t := 12081, hrt := by decide, hc1 := Block19968.hc1224743, hpExp := Block19968.hpExp224743, ht := by decide },
  { original := ⟨20014, by norm_num⟩, p := 224759, hp := Block19968.hp224759, r := 29886, t := 133440, hrt := by decide, hc1 := Block19968.hc1224759, hpExp := Block19968.hpExp224759, ht := by decide },
  { original := ⟨20015, by norm_num⟩, p := 224771, hp := Block19968.hp224771, r := 211817, t := 2643, hrt := by decide, hc1 := Block19968.hc1224771, hpExp := Block19968.hpExp224771, ht := by decide },
  { original := ⟨20016, by norm_num⟩, p := 224813, hp := Block19968.hp224813, r := 107157, t := 15124, hrt := by decide, hc1 := Block19968.hc1224813, hpExp := Block19968.hpExp224813, ht := by decide },
  { original := ⟨20017, by norm_num⟩, p := 224831, hp := Block19968.hp224831, r := 206793, t := 85285, hrt := by decide, hc1 := Block19968.hc1224831, hpExp := Block19968.hpExp224831, ht := by decide },
  { original := ⟨20018, by norm_num⟩, p := 224863, hp := Block19968.hp224863, r := 205413, t := 45687, hrt := by decide, hc1 := Block19968.hc1224863, hpExp := Block19968.hpExp224863, ht := by decide },
  { original := ⟨20019, by norm_num⟩, p := 224881, hp := Block19968.hp224881, r := 217054, t := 161836, hrt := by decide, hc1 := Block19968.hc1224881, hpExp := Block19968.hpExp224881, ht := by decide },
  { original := ⟨20020, by norm_num⟩, p := 224891, hp := Block19968.hp224891, r := 119520, t := 184125, hrt := by decide, hc1 := Block19968.hc1224891, hpExp := Block19968.hpExp224891, ht := by decide },
  { original := ⟨20021, by norm_num⟩, p := 224897, hp := Block19968.hp224897, r := 7697, t := 104651, hrt := by decide, hc1 := Block19968.hc1224897, hpExp := Block19968.hpExp224897, ht := by decide },
  { original := ⟨20022, by norm_num⟩, p := 224897, hp := Block19968.hp224897, r := 25511, t := 2784, hrt := by decide, hc1 := Block19968.hc1224897, hpExp := Block19968.hpExp224897, ht := by decide },
  { original := ⟨20023, by norm_num⟩, p := 224897, hp := Block19968.hp224897, r := 60805, t := 117462, hrt := by decide, hc1 := Block19968.hc1224897, hpExp := Block19968.hpExp224897, ht := by decide },
  { original := ⟨20024, by norm_num⟩, p := 224911, hp := Block19968.hp224911, r := 39974, t := 184601, hrt := by decide, hc1 := Block19968.hc1224911, hpExp := Block19968.hpExp224911, ht := by decide },
  { original := ⟨20025, by norm_num⟩, p := 224911, hp := Block19968.hp224911, r := 109541, t := 189312, hrt := by decide, hc1 := Block19968.hc1224911, hpExp := Block19968.hpExp224911, ht := by decide },
  { original := ⟨20026, by norm_num⟩, p := 224911, hp := Block19968.hp224911, r := 155489, t := 75909, hrt := by decide, hc1 := Block19968.hc1224911, hpExp := Block19968.hpExp224911, ht := by decide },
  { original := ⟨20027, by norm_num⟩, p := 224929, hp := Block19968.hp224929, r := 72088, t := 151757, hrt := by decide, hc1 := Block19968.hc1224929, hpExp := Block19968.hpExp224929, ht := by decide },
  { original := ⟨20028, by norm_num⟩, p := 224929, hp := Block19968.hp224929, r := 110294, t := 58985, hrt := by decide, hc1 := Block19968.hc1224929, hpExp := Block19968.hpExp224929, ht := by decide },
  { original := ⟨20029, by norm_num⟩, p := 224929, hp := Block19968.hp224929, r := 154414, t := 14187, hrt := by decide, hc1 := Block19968.hc1224929, hpExp := Block19968.hpExp224929, ht := by decide },
  { original := ⟨20030, by norm_num⟩, p := 224947, hp := Block19968.hp224947, r := 209600, t := 75594, hrt := by decide, hc1 := Block19968.hc1224947, hpExp := Block19968.hpExp224947, ht := by decide },
  { original := ⟨20031, by norm_num⟩, p := 224969, hp := Block19968.hp224969, r := 186637, t := 156903, hrt := by decide, hc1 := Block19968.hc1224969, hpExp := Block19968.hpExp224969, ht := by decide },
  { original := ⟨20032, by norm_num⟩, p := 224993, hp := Block19968.hp224993, r := 48088, t := 154563, hrt := by decide, hc1 := Block19968.hc1224993, hpExp := Block19968.hpExp224993, ht := by decide },
  { original := ⟨20033, by norm_num⟩, p := 225023, hp := Block19968.hp225023, r := 61946, t := 103688, hrt := by decide, hc1 := Block19968.hc1225023, hpExp := Block19968.hpExp225023, ht := by decide },
  { original := ⟨20034, by norm_num⟩, p := 225067, hp := Block19968.hp225067, r := 208402, t := 124080, hrt := by decide, hc1 := Block19968.hc1225067, hpExp := Block19968.hpExp225067, ht := by decide },
  { original := ⟨20035, by norm_num⟩, p := 225077, hp := Block19968.hp225077, r := 37821, t := 56776, hrt := by decide, hc1 := Block19968.hc1225077, hpExp := Block19968.hpExp225077, ht := by decide },
  { original := ⟨20036, by norm_num⟩, p := 225079, hp := Block19968.hp225079, r := 131080, t := 102269, hrt := by decide, hc1 := Block19968.hc1225079, hpExp := Block19968.hpExp225079, ht := by decide },
  { original := ⟨20037, by norm_num⟩, p := 225089, hp := Block19968.hp225089, r := 6774, t := 98243, hrt := by decide, hc1 := Block19968.hc1225089, hpExp := Block19968.hpExp225089, ht := by decide },
  { original := ⟨20038, by norm_num⟩, p := 225109, hp := Block19968.hp225109, r := 13835, t := 106067, hrt := by decide, hc1 := Block19968.hc1225109, hpExp := Block19968.hpExp225109, ht := by decide },
  { original := ⟨20039, by norm_num⟩, p := 225109, hp := Block19968.hp225109, r := 162792, t := 206777, hrt := by decide, hc1 := Block19968.hc1225109, hpExp := Block19968.hpExp225109, ht := by decide },
  { original := ⟨20040, by norm_num⟩, p := 225109, hp := Block19968.hp225109, r := 177867, t := 137374, hrt := by decide, hc1 := Block19968.hc1225109, hpExp := Block19968.hpExp225109, ht := by decide },
  { original := ⟨20041, by norm_num⟩, p := 225143, hp := Block19968.hp225143, r := 109495, t := 109262, hrt := by decide, hc1 := Block19968.hc1225143, hpExp := Block19968.hpExp225143, ht := by decide },
  { original := ⟨20042, by norm_num⟩, p := 225149, hp := Block19968.hp225149, r := 124196, t := 93112, hrt := by decide, hc1 := Block19968.hc1225149, hpExp := Block19968.hpExp225149, ht := by decide },
  { original := ⟨20043, by norm_num⟩, p := 225161, hp := Block19968.hp225161, r := 36136, t := 214114, hrt := by decide, hc1 := Block19968.hc1225161, hpExp := Block19968.hpExp225161, ht := by decide },
  { original := ⟨20044, by norm_num⟩, p := 225167, hp := Block19968.hp225167, r := 11919, t := 187183, hrt := by decide, hc1 := Block19968.hc1225167, hpExp := Block19968.hpExp225167, ht := by decide },
  { original := ⟨20045, by norm_num⟩, p := 225217, hp := Block19968.hp225217, r := 23810, t := 77028, hrt := by decide, hc1 := Block19968.hc1225217, hpExp := Block19968.hpExp225217, ht := by decide },
  { original := ⟨20046, by norm_num⟩, p := 225221, hp := Block19968.hp225221, r := 22184, t := 184465, hrt := by decide, hc1 := Block19968.hc1225221, hpExp := Block19968.hpExp225221, ht := by decide },
  { original := ⟨20047, by norm_num⟩, p := 225223, hp := Block19968.hp225223, r := 178718, t := 30886, hrt := by decide, hc1 := Block19968.hc1225223, hpExp := Block19968.hpExp225223, ht := by decide },
  { original := ⟨20048, by norm_num⟩, p := 225227, hp := Block19968.hp225227, r := 42134, t := 60021, hrt := by decide, hc1 := Block19968.hc1225227, hpExp := Block19968.hpExp225227, ht := by decide },
  { original := ⟨20049, by norm_num⟩, p := 225227, hp := Block19968.hp225227, r := 74616, t := 114274, hrt := by decide, hc1 := Block19968.hc1225227, hpExp := Block19968.hpExp225227, ht := by decide },
  { original := ⟨20050, by norm_num⟩, p := 225227, hp := Block19968.hp225227, r := 158167, t := 50932, hrt := by decide, hc1 := Block19968.hc1225227, hpExp := Block19968.hpExp225227, ht := by decide },
  { original := ⟨20051, by norm_num⟩, p := 225241, hp := Block19968.hp225241, r := 168293, t := 34044, hrt := by decide, hc1 := Block19968.hc1225241, hpExp := Block19968.hpExp225241, ht := by decide },
  { original := ⟨20052, by norm_num⟩, p := 225263, hp := Block19968.hp225263, r := 9058, t := 33141, hrt := by decide, hc1 := Block19968.hc1225263, hpExp := Block19968.hpExp225263, ht := by decide },
  { original := ⟨20053, by norm_num⟩, p := 225263, hp := Block19968.hp225263, r := 122235, t := 144203, hrt := by decide, hc1 := Block19968.hc1225263, hpExp := Block19968.hpExp225263, ht := by decide },
  { original := ⟨20054, by norm_num⟩, p := 225263, hp := Block19968.hp225263, r := 184046, t := 47919, hrt := by decide, hc1 := Block19968.hc1225263, hpExp := Block19968.hpExp225263, ht := by decide },
  { original := ⟨20055, by norm_num⟩, p := 225287, hp := Block19968.hp225287, r := 31120, t := 210862, hrt := by decide, hc1 := Block19968.hc1225287, hpExp := Block19968.hpExp225287, ht := by decide },
  { original := ⟨20056, by norm_num⟩, p := 225289, hp := Block19968.hp225289, r := 113533, t := 137585, hrt := by decide, hc1 := Block19968.hc1225289, hpExp := Block19968.hpExp225289, ht := by decide },
  { original := ⟨20057, by norm_num⟩, p := 225299, hp := Block19968.hp225299, r := 50078, t := 224142, hrt := by decide, hc1 := Block19968.hc1225299, hpExp := Block19968.hpExp225299, ht := by decide },
  { original := ⟨20058, by norm_num⟩, p := 225341, hp := Block19968.hp225341, r := 7192, t := 127078, hrt := by decide, hc1 := Block19968.hc1225341, hpExp := Block19968.hpExp225341, ht := by decide },
  { original := ⟨20059, by norm_num⟩, p := 225343, hp := Block19968.hp225343, r := 142470, t := 111007, hrt := by decide, hc1 := Block19968.hc1225343, hpExp := Block19968.hpExp225343, ht := by decide },
  { original := ⟨20060, by norm_num⟩, p := 225347, hp := Block19968.hp225347, r := 12375, t := 119367, hrt := by decide, hc1 := Block19968.hc1225347, hpExp := Block19968.hpExp225347, ht := by decide },
  { original := ⟨20061, by norm_num⟩, p := 225347, hp := Block19968.hp225347, r := 31397, t := 165472, hrt := by decide, hc1 := Block19968.hc1225347, hpExp := Block19968.hpExp225347, ht := by decide },
  { original := ⟨20062, by norm_num⟩, p := 225347, hp := Block19968.hp225347, r := 68809, t := 165855, hrt := by decide, hc1 := Block19968.hc1225347, hpExp := Block19968.hpExp225347, ht := by decide },
  { original := ⟨20063, by norm_num⟩, p := 225349, hp := Block19968.hp225349, r := 159315, t := 135285, hrt := by decide, hc1 := Block19968.hc1225349, hpExp := Block19968.hpExp225349, ht := by decide },
  { original := ⟨20064, by norm_num⟩, p := 225353, hp := Block19968.hp225353, r := 29813, t := 25431, hrt := by decide, hc1 := Block19968.hc1225353, hpExp := Block19968.hpExp225353, ht := by decide },
  { original := ⟨20065, by norm_num⟩, p := 225353, hp := Block19968.hp225353, r := 75690, t := 56418, hrt := by decide, hc1 := Block19968.hc1225353, hpExp := Block19968.hpExp225353, ht := by decide },
  { original := ⟨20066, by norm_num⟩, p := 225353, hp := Block19968.hp225353, r := 146472, t := 143504, hrt := by decide, hc1 := Block19968.hc1225353, hpExp := Block19968.hpExp225353, ht := by decide },
  { original := ⟨20067, by norm_num⟩, p := 225371, hp := Block19968.hp225371, r := 194393, t := 107936, hrt := by decide, hc1 := Block19968.hc1225371, hpExp := Block19968.hpExp225371, ht := by decide },
  { original := ⟨20068, by norm_num⟩, p := 225371, hp := Block19968.hp225371, r := 220729, t := 146385, hrt := by decide, hc1 := Block19968.hc1225371, hpExp := Block19968.hpExp225371, ht := by decide },
  { original := ⟨20069, by norm_num⟩, p := 225371, hp := Block19968.hp225371, r := 223062, t := 196421, hrt := by decide, hc1 := Block19968.hc1225371, hpExp := Block19968.hpExp225371, ht := by decide },
  { original := ⟨20070, by norm_num⟩, p := 225373, hp := Block19968.hp225373, r := 80293, t := 13355, hrt := by decide, hc1 := Block19968.hc1225373, hpExp := Block19968.hpExp225373, ht := by decide },
  { original := ⟨20071, by norm_num⟩, p := 225373, hp := Block19968.hp225373, r := 125835, t := 84949, hrt := by decide, hc1 := Block19968.hc1225373, hpExp := Block19968.hpExp225373, ht := by decide },
  { original := ⟨20072, by norm_num⟩, p := 225373, hp := Block19968.hp225373, r := 215102, t := 127069, hrt := by decide, hc1 := Block19968.hc1225373, hpExp := Block19968.hpExp225373, ht := by decide },
  { original := ⟨20073, by norm_num⟩, p := 225431, hp := Block19968.hp225431, r := 25171, t := 56662, hrt := by decide, hc1 := Block19968.hc1225431, hpExp := Block19968.hpExp225431, ht := by decide },
  { original := ⟨20074, by norm_num⟩, p := 225457, hp := Block19968.hp225457, r := 168466, t := 61143, hrt := by decide, hc1 := Block19968.hc1225457, hpExp := Block19968.hpExp225457, ht := by decide },
  { original := ⟨20075, by norm_num⟩, p := 225461, hp := Block19968.hp225461, r := 131979, t := 80841, hrt := by decide, hc1 := Block19968.hc1225461, hpExp := Block19968.hpExp225461, ht := by decide },
  { original := ⟨20076, by norm_num⟩, p := 225493, hp := Block19968.hp225493, r := 25546, t := 149854, hrt := by decide, hc1 := Block19968.hc1225493, hpExp := Block19968.hpExp225493, ht := by decide },
  { original := ⟨20077, by norm_num⟩, p := 225493, hp := Block19968.hp225493, r := 84211, t := 129570, hrt := by decide, hc1 := Block19968.hc1225493, hpExp := Block19968.hpExp225493, ht := by decide },
  { original := ⟨20078, by norm_num⟩, p := 225493, hp := Block19968.hp225493, r := 158507, t := 171562, hrt := by decide, hc1 := Block19968.hc1225493, hpExp := Block19968.hpExp225493, ht := by decide },
  { original := ⟨20079, by norm_num⟩, p := 225499, hp := Block19968.hp225499, r := 6976, t := 168356, hrt := by decide, hc1 := Block19968.hc1225499, hpExp := Block19968.hpExp225499, ht := by decide },
  { original := ⟨20080, by norm_num⟩, p := 225499, hp := Block19968.hp225499, r := 18797, t := 69657, hrt := by decide, hc1 := Block19968.hc1225499, hpExp := Block19968.hpExp225499, ht := by decide },
  { original := ⟨20081, by norm_num⟩, p := 225499, hp := Block19968.hp225499, r := 20578, t := 212985, hrt := by decide, hc1 := Block19968.hc1225499, hpExp := Block19968.hpExp225499, ht := by decide },
  { original := ⟨20082, by norm_num⟩, p := 225503, hp := Block19968.hp225503, r := 146960, t := 96160, hrt := by decide, hc1 := Block19968.hc1225503, hpExp := Block19968.hpExp225503, ht := by decide },
  { original := ⟨20083, by norm_num⟩, p := 225509, hp := Block19968.hp225509, r := 173355, t := 185792, hrt := by decide, hc1 := Block19968.hc1225509, hpExp := Block19968.hpExp225509, ht := by decide },
  { original := ⟨20084, by norm_num⟩, p := 225523, hp := Block19968.hp225523, r := 31411, t := 175381, hrt := by decide, hc1 := Block19968.hc1225523, hpExp := Block19968.hpExp225523, ht := by decide },
  { original := ⟨20085, by norm_num⟩, p := 225529, hp := Block19968.hp225529, r := 135243, t := 207496, hrt := by decide, hc1 := Block19968.hc1225529, hpExp := Block19968.hpExp225529, ht := by decide },
  { original := ⟨20086, by norm_num⟩, p := 225529, hp := Block19968.hp225529, r := 161146, t := 17034, hrt := by decide, hc1 := Block19968.hc1225529, hpExp := Block19968.hpExp225529, ht := by decide },
  { original := ⟨20087, by norm_num⟩, p := 225529, hp := Block19968.hp225529, r := 196244, t := 999, hrt := by decide, hc1 := Block19968.hc1225529, hpExp := Block19968.hpExp225529, ht := by decide },
  { original := ⟨20088, by norm_num⟩, p := 225581, hp := Block19968.hp225581, r := 29570, t := 79035, hrt := by decide, hc1 := Block19968.hc1225581, hpExp := Block19968.hpExp225581, ht := by decide },
  { original := ⟨20089, by norm_num⟩, p := 225611, hp := Block19968.hp225611, r := 45532, t := 165394, hrt := by decide, hc1 := Block19968.hc1225611, hpExp := Block19968.hpExp225611, ht := by decide },
  { original := ⟨20090, by norm_num⟩, p := 225619, hp := Block19968.hp225619, r := 115312, t := 167507, hrt := by decide, hc1 := Block19968.hc1225619, hpExp := Block19968.hpExp225619, ht := by decide },
  { original := ⟨20091, by norm_num⟩, p := 225629, hp := Block19968.hp225629, r := 111646, t := 67797, hrt := by decide, hc1 := Block19968.hc1225629, hpExp := Block19968.hpExp225629, ht := by decide },
  { original := ⟨20092, by norm_num⟩, p := 225637, hp := Block19968.hp225637, r := 11421, t := 134889, hrt := by decide, hc1 := Block19968.hc1225637, hpExp := Block19968.hpExp225637, ht := by decide },
  { original := ⟨20093, by norm_num⟩, p := 225637, hp := Block19968.hp225637, r := 158998, t := 77706, hrt := by decide, hc1 := Block19968.hc1225637, hpExp := Block19968.hpExp225637, ht := by decide },
  { original := ⟨20094, by norm_num⟩, p := 225637, hp := Block19968.hp225637, r := 197779, t := 13042, hrt := by decide, hc1 := Block19968.hc1225637, hpExp := Block19968.hpExp225637, ht := by decide },
  { original := ⟨20095, by norm_num⟩, p := 225671, hp := Block19968.hp225671, r := 134877, t := 143780, hrt := by decide, hc1 := Block19968.hc1225671, hpExp := Block19968.hpExp225671, ht := by decide },
  { original := ⟨20096, by norm_num⟩, p := 225671, hp := Block19968.hp225671, r := 155557, t := 196963, hrt := by decide, hc1 := Block19968.hc1225671, hpExp := Block19968.hpExp225671, ht := by decide },
  { original := ⟨20097, by norm_num⟩, p := 225671, hp := Block19968.hp225671, r := 162269, t := 110599, hrt := by decide, hc1 := Block19968.hc1225671, hpExp := Block19968.hpExp225671, ht := by decide },
  { original := ⟨20098, by norm_num⟩, p := 225697, hp := Block19968.hp225697, r := 149621, t := 167173, hrt := by decide, hc1 := Block19968.hc1225697, hpExp := Block19968.hpExp225697, ht := by decide },
  { original := ⟨20099, by norm_num⟩, p := 225749, hp := Block19968.hp225749, r := 9469, t := 119577, hrt := by decide, hc1 := Block19968.hc1225749, hpExp := Block19968.hpExp225749, ht := by decide },
  { original := ⟨20100, by norm_num⟩, p := 225749, hp := Block19968.hp225749, r := 205470, t := 55546, hrt := by decide, hc1 := Block19968.hc1225749, hpExp := Block19968.hpExp225749, ht := by decide },
  { original := ⟨20101, by norm_num⟩, p := 225749, hp := Block19968.hp225749, r := 213955, t := 50626, hrt := by decide, hc1 := Block19968.hc1225749, hpExp := Block19968.hpExp225749, ht := by decide },
  { original := ⟨20102, by norm_num⟩, p := 225767, hp := Block19968.hp225767, r := 67199, t := 59875, hrt := by decide, hc1 := Block19968.hc1225767, hpExp := Block19968.hpExp225767, ht := by decide },
  { original := ⟨20103, by norm_num⟩, p := 225781, hp := Block19968.hp225781, r := 142328, t := 219186, hrt := by decide, hc1 := Block19968.hc1225781, hpExp := Block19968.hpExp225781, ht := by decide },
  { original := ⟨20104, by norm_num⟩, p := 225809, hp := Block19968.hp225809, r := 158178, t := 49333, hrt := by decide, hc1 := Block19968.hc1225809, hpExp := Block19968.hpExp225809, ht := by decide },
  { original := ⟨20105, by norm_num⟩, p := 225821, hp := Block19968.hp225821, r := 26793, t := 1509, hrt := by decide, hc1 := Block19968.hc1225821, hpExp := Block19968.hpExp225821, ht := by decide },
  { original := ⟨20106, by norm_num⟩, p := 225829, hp := Block19968.hp225829, r := 198897, t := 137295, hrt := by decide, hc1 := Block19968.hc1225829, hpExp := Block19968.hpExp225829, ht := by decide },
  { original := ⟨20107, by norm_num⟩, p := 225859, hp := Block19968.hp225859, r := 17237, t := 165831, hrt := by decide, hc1 := Block19968.hc1225859, hpExp := Block19968.hpExp225859, ht := by decide },
  { original := ⟨20108, by norm_num⟩, p := 225859, hp := Block19968.hp225859, r := 162456, t := 79744, hrt := by decide, hc1 := Block19968.hc1225859, hpExp := Block19968.hpExp225859, ht := by decide },
  { original := ⟨20109, by norm_num⟩, p := 225859, hp := Block19968.hp225859, r := 189957, t := 206143, hrt := by decide, hc1 := Block19968.hc1225859, hpExp := Block19968.hpExp225859, ht := by decide },
  { original := ⟨20110, by norm_num⟩, p := 225871, hp := Block19968.hp225871, r := 9166, t := 52566, hrt := by decide, hc1 := Block19968.hc1225871, hpExp := Block19968.hpExp225871, ht := by decide },
  { original := ⟨20111, by norm_num⟩, p := 225871, hp := Block19968.hp225871, r := 139079, t := 7665, hrt := by decide, hc1 := Block19968.hc1225871, hpExp := Block19968.hpExp225871, ht := by decide },
  { original := ⟨20112, by norm_num⟩, p := 225871, hp := Block19968.hp225871, r := 163076, t := 165640, hrt := by decide, hc1 := Block19968.hc1225871, hpExp := Block19968.hpExp225871, ht := by decide },
  { original := ⟨20113, by norm_num⟩, p := 225889, hp := Block19968.hp225889, r := 46058, t := 115146, hrt := by decide, hc1 := Block19968.hc1225889, hpExp := Block19968.hpExp225889, ht := by decide },
  { original := ⟨20114, by norm_num⟩, p := 225889, hp := Block19968.hp225889, r := 101830, t := 175035, hrt := by decide, hc1 := Block19968.hc1225889, hpExp := Block19968.hpExp225889, ht := by decide },
  { original := ⟨20115, by norm_num⟩, p := 225889, hp := Block19968.hp225889, r := 167275, t := 161597, hrt := by decide, hc1 := Block19968.hc1225889, hpExp := Block19968.hpExp225889, ht := by decide },
  { original := ⟨20116, by norm_num⟩, p := 225919, hp := Block19968.hp225919, r := 123859, t := 1811, hrt := by decide, hc1 := Block19968.hc1225919, hpExp := Block19968.hpExp225919, ht := by decide },
  { original := ⟨20117, by norm_num⟩, p := 225931, hp := Block19968.hp225931, r := 89385, t := 153595, hrt := by decide, hc1 := Block19968.hc1225931, hpExp := Block19968.hpExp225931, ht := by decide },
  { original := ⟨20118, by norm_num⟩, p := 225931, hp := Block19968.hp225931, r := 114819, t := 112952, hrt := by decide, hc1 := Block19968.hc1225931, hpExp := Block19968.hpExp225931, ht := by decide },
  { original := ⟨20119, by norm_num⟩, p := 225931, hp := Block19968.hp225931, r := 118370, t := 185315, hrt := by decide, hc1 := Block19968.hc1225931, hpExp := Block19968.hpExp225931, ht := by decide },
  { original := ⟨20120, by norm_num⟩, p := 225943, hp := Block19968.hp225943, r := 90279, t := 197207, hrt := by decide, hc1 := Block19968.hc1225943, hpExp := Block19968.hpExp225943, ht := by decide },
  { original := ⟨20121, by norm_num⟩, p := 225949, hp := Block19968.hp225949, r := 155476, t := 148645, hrt := by decide, hc1 := Block19968.hc1225949, hpExp := Block19968.hpExp225949, ht := by decide },
  { original := ⟨20122, by norm_num⟩, p := 225977, hp := Block19968.hp225977, r := 213138, t := 43906, hrt := by decide, hc1 := Block19968.hc1225977, hpExp := Block19968.hpExp225977, ht := by decide },
  { original := ⟨20123, by norm_num⟩, p := 225989, hp := Block19968.hp225989, r := 183763, t := 175748, hrt := by decide, hc1 := Block19968.hc1225989, hpExp := Block19968.hpExp225989, ht := by decide },
  { original := ⟨20124, by norm_num⟩, p := 226007, hp := Block19968.hp226007, r := 28644, t := 45555, hrt := by decide, hc1 := Block19968.hc1226007, hpExp := Block19968.hpExp226007, ht := by decide },
  { original := ⟨20125, by norm_num⟩, p := 226007, hp := Block19968.hp226007, r := 212641, t := 19911, hrt := by decide, hc1 := Block19968.hc1226007, hpExp := Block19968.hpExp226007, ht := by decide },
  { original := ⟨20126, by norm_num⟩, p := 226007, hp := Block19968.hp226007, r := 222161, t := 160541, hrt := by decide, hc1 := Block19968.hc1226007, hpExp := Block19968.hpExp226007, ht := by decide },
  { original := ⟨20127, by norm_num⟩, p := 226013, hp := Block19968.hp226013, r := 15671, t := 183750, hrt := by decide, hc1 := Block19968.hc1226013, hpExp := Block19968.hpExp226013, ht := by decide },
  { original := ⟨20128, by norm_num⟩, p := 226103, hp := Block19968.hp226103, r := 130030, t := 128547, hrt := by decide, hc1 := Block19968.hc1226103, hpExp := Block19968.hpExp226103, ht := by decide },
  { original := ⟨20129, by norm_num⟩, p := 226141, hp := Block19968.hp226141, r := 110465, t := 191402, hrt := by decide, hc1 := Block19968.hc1226141, hpExp := Block19968.hpExp226141, ht := by decide },
  { original := ⟨20130, by norm_num⟩, p := 226183, hp := Block19968.hp226183, r := 55373, t := 6804, hrt := by decide, hc1 := Block19968.hc1226183, hpExp := Block19968.hpExp226183, ht := by decide },
  { original := ⟨20131, by norm_num⟩, p := 226189, hp := Block19968.hp226189, r := 36317, t := 109572, hrt := by decide, hc1 := Block19968.hc1226189, hpExp := Block19968.hpExp226189, ht := by decide },
  { original := ⟨20132, by norm_num⟩, p := 226189, hp := Block19968.hp226189, r := 64069, t := 155046, hrt := by decide, hc1 := Block19968.hc1226189, hpExp := Block19968.hpExp226189, ht := by decide },
  { original := ⟨20133, by norm_num⟩, p := 226189, hp := Block19968.hp226189, r := 187991, t := 187760, hrt := by decide, hc1 := Block19968.hc1226189, hpExp := Block19968.hpExp226189, ht := by decide },
  { original := ⟨20134, by norm_num⟩, p := 226199, hp := Block19968.hp226199, r := 87961, t := 41065, hrt := by decide, hc1 := Block19968.hc1226199, hpExp := Block19968.hpExp226199, ht := by decide },
  { original := ⟨20135, by norm_num⟩, p := 226217, hp := Block19968.hp226217, r := 20251, t := 198941, hrt := by decide, hc1 := Block19968.hc1226217, hpExp := Block19968.hpExp226217, ht := by decide },
  { original := ⟨20136, by norm_num⟩, p := 226217, hp := Block19968.hp226217, r := 58821, t := 53897, hrt := by decide, hc1 := Block19968.hc1226217, hpExp := Block19968.hpExp226217, ht := by decide },
  { original := ⟨20137, by norm_num⟩, p := 226217, hp := Block19968.hp226217, r := 185240, t := 199596, hrt := by decide, hc1 := Block19968.hc1226217, hpExp := Block19968.hpExp226217, ht := by decide },
  { original := ⟨20138, by norm_num⟩, p := 226231, hp := Block19968.hp226231, r := 35319, t := 158692, hrt := by decide, hc1 := Block19968.hc1226231, hpExp := Block19968.hpExp226231, ht := by decide },
  { original := ⟨20139, by norm_num⟩, p := 226241, hp := Block19968.hp226241, r := 125769, t := 201042, hrt := by decide, hc1 := Block19968.hc1226241, hpExp := Block19968.hpExp226241, ht := by decide },
  { original := ⟨20140, by norm_num⟩, p := 226267, hp := Block19968.hp226267, r := 51090, t := 28022, hrt := by decide, hc1 := Block19968.hc1226267, hpExp := Block19968.hpExp226267, ht := by decide },
  { original := ⟨20141, by norm_num⟩, p := 226267, hp := Block19968.hp226267, r := 129493, t := 170408, hrt := by decide, hc1 := Block19968.hc1226267, hpExp := Block19968.hpExp226267, ht := by decide },
  { original := ⟨20142, by norm_num⟩, p := 226267, hp := Block19968.hp226267, r := 182746, t := 27837, hrt := by decide, hc1 := Block19968.hc1226267, hpExp := Block19968.hpExp226267, ht := by decide },
  { original := ⟨20143, by norm_num⟩, p := 226307, hp := Block19968.hp226307, r := 130758, t := 224204, hrt := by decide, hc1 := Block19968.hc1226307, hpExp := Block19968.hpExp226307, ht := by decide },
  { original := ⟨20144, by norm_num⟩, p := 226313, hp := Block19968.hp226313, r := 199312, t := 140683, hrt := by decide, hc1 := Block19968.hc1226313, hpExp := Block19968.hpExp226313, ht := by decide },
  { original := ⟨20145, by norm_num⟩, p := 226379, hp := Block19968.hp226379, r := 23991, t := 86543, hrt := by decide, hc1 := Block19968.hc1226379, hpExp := Block19968.hpExp226379, ht := by decide },
  { original := ⟨20146, by norm_num⟩, p := 226381, hp := Block19968.hp226381, r := 103043, t := 32767, hrt := by decide, hc1 := Block19968.hc1226381, hpExp := Block19968.hpExp226381, ht := by decide },
  { original := ⟨20147, by norm_num⟩, p := 226409, hp := Block19968.hp226409, r := 79597, t := 149351, hrt := by decide, hc1 := Block19968.hc1226409, hpExp := Block19968.hpExp226409, ht := by decide },
  { original := ⟨20148, by norm_num⟩, p := 226427, hp := Block19968.hp226427, r := 249, t := 96680, hrt := by decide, hc1 := Block19968.hc1226427, hpExp := Block19968.hpExp226427, ht := by decide },
  { original := ⟨20149, by norm_num⟩, p := 226433, hp := Block19968.hp226433, r := 103142, t := 30631, hrt := by decide, hc1 := Block19968.hc1226433, hpExp := Block19968.hpExp226433, ht := by decide },
  { original := ⟨20150, by norm_num⟩, p := 226451, hp := Block19968.hp226451, r := 126482, t := 89823, hrt := by decide, hc1 := Block19968.hc1226451, hpExp := Block19968.hpExp226451, ht := by decide },
  { original := ⟨20151, by norm_num⟩, p := 226451, hp := Block19968.hp226451, r := 148216, t := 30822, hrt := by decide, hc1 := Block19968.hc1226451, hpExp := Block19968.hpExp226451, ht := by decide },
  { original := ⟨20152, by norm_num⟩, p := 226451, hp := Block19968.hp226451, r := 212981, t := 105806, hrt := by decide, hc1 := Block19968.hc1226451, hpExp := Block19968.hpExp226451, ht := by decide },
  { original := ⟨20153, by norm_num⟩, p := 226453, hp := Block19968.hp226453, r := 14123, t := 80281, hrt := by decide, hc1 := Block19968.hc1226453, hpExp := Block19968.hpExp226453, ht := by decide },
  { original := ⟨20154, by norm_num⟩, p := 226453, hp := Block19968.hp226453, r := 66596, t := 26683, hrt := by decide, hc1 := Block19968.hc1226453, hpExp := Block19968.hpExp226453, ht := by decide },
  { original := ⟨20155, by norm_num⟩, p := 226453, hp := Block19968.hp226453, r := 75719, t := 119489, hrt := by decide, hc1 := Block19968.hc1226453, hpExp := Block19968.hpExp226453, ht := by decide },
  { original := ⟨20156, by norm_num⟩, p := 226463, hp := Block19968.hp226463, r := 19930, t := 161393, hrt := by decide, hc1 := Block19968.hc1226463, hpExp := Block19968.hpExp226463, ht := by decide },
  { original := ⟨20157, by norm_num⟩, p := 226463, hp := Block19968.hp226463, r := 44248, t := 65374, hrt := by decide, hc1 := Block19968.hc1226463, hpExp := Block19968.hpExp226463, ht := by decide },
  { original := ⟨20158, by norm_num⟩, p := 226463, hp := Block19968.hp226463, r := 47608, t := 226159, hrt := by decide, hc1 := Block19968.hc1226463, hpExp := Block19968.hpExp226463, ht := by decide },
  { original := ⟨20159, by norm_num⟩, p := 226483, hp := Block19968.hp226483, r := 29953, t := 155294, hrt := by decide, hc1 := Block19968.hc1226483, hpExp := Block19968.hpExp226483, ht := by decide },
  { original := ⟨20160, by norm_num⟩, p := 226487, hp := Block19968.hp226487, r := 72097, t := 119106, hrt := by decide, hc1 := Block19968.hc1226487, hpExp := Block19968.hpExp226487, ht := by decide },
  { original := ⟨20161, by norm_num⟩, p := 226487, hp := Block19968.hp226487, r := 203266, t := 172134, hrt := by decide, hc1 := Block19968.hc1226487, hpExp := Block19968.hpExp226487, ht := by decide },
  { original := ⟨20162, by norm_num⟩, p := 226487, hp := Block19968.hp226487, r := 211419, t := 161734, hrt := by decide, hc1 := Block19968.hc1226487, hpExp := Block19968.hpExp226487, ht := by decide },
  { original := ⟨20163, by norm_num⟩, p := 226547, hp := Block19968.hp226547, r := 104684, t := 210124, hrt := by decide, hc1 := Block19968.hc1226547, hpExp := Block19968.hpExp226547, ht := by decide },
  { original := ⟨20164, by norm_num⟩, p := 226549, hp := Block19968.hp226549, r := 72254, t := 175600, hrt := by decide, hc1 := Block19968.hc1226549, hpExp := Block19968.hpExp226549, ht := by decide },
  { original := ⟨20165, by norm_num⟩, p := 226621, hp := Block19968.hp226621, r := 9381, t := 85782, hrt := by decide, hc1 := Block19968.hc1226621, hpExp := Block19968.hpExp226621, ht := by decide },
  { original := ⟨20166, by norm_num⟩, p := 226631, hp := Block19968.hp226631, r := 66280, t := 185843, hrt := by decide, hc1 := Block19968.hc1226631, hpExp := Block19968.hpExp226631, ht := by decide },
  { original := ⟨20167, by norm_num⟩, p := 226631, hp := Block19968.hp226631, r := 135700, t := 83849, hrt := by decide, hc1 := Block19968.hc1226631, hpExp := Block19968.hpExp226631, ht := by decide },
  { original := ⟨20168, by norm_num⟩, p := 226631, hp := Block19968.hp226631, r := 149699, t := 183570, hrt := by decide, hc1 := Block19968.hc1226631, hpExp := Block19968.hpExp226631, ht := by decide },
  { original := ⟨20169, by norm_num⟩, p := 226637, hp := Block19968.hp226637, r := 191830, t := 95248, hrt := by decide, hc1 := Block19968.hc1226637, hpExp := Block19968.hpExp226637, ht := by decide },
  { original := ⟨20170, by norm_num⟩, p := 226643, hp := Block19968.hp226643, r := 91934, t := 70105, hrt := by decide, hc1 := Block19968.hc1226643, hpExp := Block19968.hpExp226643, ht := by decide },
  { original := ⟨20171, by norm_num⟩, p := 226649, hp := Block19968.hp226649, r := 129975, t := 7552, hrt := by decide, hc1 := Block19968.hc1226649, hpExp := Block19968.hpExp226649, ht := by decide },
  { original := ⟨20172, by norm_num⟩, p := 226657, hp := Block19968.hp226657, r := 75784, t := 104840, hrt := by decide, hc1 := Block19968.hc1226657, hpExp := Block19968.hpExp226657, ht := by decide },
  { original := ⟨20173, by norm_num⟩, p := 226697, hp := Block19968.hp226697, r := 199076, t := 16854, hrt := by decide, hc1 := Block19968.hc1226697, hpExp := Block19968.hpExp226697, ht := by decide },
  { original := ⟨20174, by norm_num⟩, p := 226777, hp := Block19968.hp226777, r := 16727, t := 170589, hrt := by decide, hc1 := Block19968.hc1226777, hpExp := Block19968.hpExp226777, ht := by decide },
  { original := ⟨20175, by norm_num⟩, p := 226777, hp := Block19968.hp226777, r := 17947, t := 115705, hrt := by decide, hc1 := Block19968.hc1226777, hpExp := Block19968.hpExp226777, ht := by decide },
  { original := ⟨20176, by norm_num⟩, p := 226777, hp := Block19968.hp226777, r := 105307, t := 167260, hrt := by decide, hc1 := Block19968.hc1226777, hpExp := Block19968.hpExp226777, ht := by decide },
  { original := ⟨20177, by norm_num⟩, p := 226783, hp := Block19968.hp226783, r := 4912, t := 7566, hrt := by decide, hc1 := Block19968.hc1226783, hpExp := Block19968.hpExp226783, ht := by decide },
  { original := ⟨20178, by norm_num⟩, p := 226783, hp := Block19968.hp226783, r := 31525, t := 117449, hrt := by decide, hc1 := Block19968.hc1226783, hpExp := Block19968.hpExp226783, ht := by decide },
  { original := ⟨20179, by norm_num⟩, p := 226783, hp := Block19968.hp226783, r := 211650, t := 101768, hrt := by decide, hc1 := Block19968.hc1226783, hpExp := Block19968.hpExp226783, ht := by decide },
  { original := ⟨20180, by norm_num⟩, p := 226789, hp := Block19968.hp226789, r := 122881, t := 99247, hrt := by decide, hc1 := Block19968.hc1226789, hpExp := Block19968.hpExp226789, ht := by decide },
  { original := ⟨20181, by norm_num⟩, p := 226799, hp := Block19968.hp226799, r := 98413, t := 103285, hrt := by decide, hc1 := Block19968.hc1226799, hpExp := Block19968.hpExp226799, ht := by decide },
  { original := ⟨20182, by norm_num⟩, p := 226813, hp := Block19968.hp226813, r := 187800, t := 81991, hrt := by decide, hc1 := Block19968.hc1226813, hpExp := Block19968.hpExp226813, ht := by decide },
  { original := ⟨20183, by norm_num⟩, p := 226817, hp := Block19968.hp226817, r := 196953, t := 97866, hrt := by decide, hc1 := Block19968.hc1226817, hpExp := Block19968.hpExp226817, ht := by decide },
  { original := ⟨20184, by norm_num⟩, p := 226819, hp := Block19968.hp226819, r := 156893, t := 207275, hrt := by decide, hc1 := Block19968.hc1226819, hpExp := Block19968.hpExp226819, ht := by decide },
  { original := ⟨20185, by norm_num⟩, p := 226823, hp := Block19968.hp226823, r := 7151, t := 224830, hrt := by decide, hc1 := Block19968.hc1226823, hpExp := Block19968.hpExp226823, ht := by decide },
  { original := ⟨20186, by norm_num⟩, p := 226843, hp := Block19968.hp226843, r := 163095, t := 1356, hrt := by decide, hc1 := Block19968.hc1226843, hpExp := Block19968.hpExp226843, ht := by decide },
  { original := ⟨20187, by norm_num⟩, p := 226871, hp := Block19968.hp226871, r := 59110, t := 117149, hrt := by decide, hc1 := Block19968.hc1226871, hpExp := Block19968.hpExp226871, ht := by decide },
  { original := ⟨20188, by norm_num⟩, p := 226901, hp := Block19968.hp226901, r := 56084, t := 213734, hrt := by decide, hc1 := Block19968.hc1226901, hpExp := Block19968.hpExp226901, ht := by decide },
  { original := ⟨20189, by norm_num⟩, p := 226903, hp := Block19968.hp226903, r := 175331, t := 196836, hrt := by decide, hc1 := Block19968.hc1226903, hpExp := Block19968.hpExp226903, ht := by decide },
  { original := ⟨20190, by norm_num⟩, p := 226907, hp := Block19968.hp226907, r := 15230, t := 9150, hrt := by decide, hc1 := Block19968.hc1226907, hpExp := Block19968.hpExp226907, ht := by decide },
  { original := ⟨20191, by norm_num⟩, p := 227011, hp := Block19968.hp227011, r := 47627, t := 174035, hrt := by decide, hc1 := Block19968.hc1227011, hpExp := Block19968.hpExp227011, ht := by decide },
  { original := ⟨20192, by norm_num⟩, p := 227011, hp := Block19968.hp227011, r := 136565, t := 195645, hrt := by decide, hc1 := Block19968.hc1227011, hpExp := Block19968.hpExp227011, ht := by decide },
  { original := ⟨20193, by norm_num⟩, p := 227011, hp := Block19968.hp227011, r := 164696, t := 84342, hrt := by decide, hc1 := Block19968.hc1227011, hpExp := Block19968.hpExp227011, ht := by decide },
  { original := ⟨20194, by norm_num⟩, p := 227081, hp := Block19968.hp227081, r := 74615, t := 6566, hrt := by decide, hc1 := Block19968.hc1227081, hpExp := Block19968.hpExp227081, ht := by decide },
  { original := ⟨20195, by norm_num⟩, p := 227089, hp := Block19968.hp227089, r := 47528, t := 173963, hrt := by decide, hc1 := Block19968.hc1227089, hpExp := Block19968.hpExp227089, ht := by decide },
  { original := ⟨20196, by norm_num⟩, p := 227093, hp := Block19968.hp227093, r := 25769, t := 70552, hrt := by decide, hc1 := Block19968.hc1227093, hpExp := Block19968.hpExp227093, ht := by decide },
  { original := ⟨20197, by norm_num⟩, p := 227111, hp := Block19968.hp227111, r := 79948, t := 146171, hrt := by decide, hc1 := Block19968.hc1227111, hpExp := Block19968.hpExp227111, ht := by decide },
  { original := ⟨20198, by norm_num⟩, p := 227113, hp := Block19968.hp227113, r := 189887, t := 203579, hrt := by decide, hc1 := Block19968.hc1227113, hpExp := Block19968.hpExp227113, ht := by decide },
  { original := ⟨20199, by norm_num⟩, p := 227147, hp := Block19968.hp227147, r := 216993, t := 67993, hrt := by decide, hc1 := Block19968.hc1227147, hpExp := Block19968.hpExp227147, ht := by decide },
  { original := ⟨20200, by norm_num⟩, p := 227153, hp := Block19968.hp227153, r := 177466, t := 137578, hrt := by decide, hc1 := Block19968.hc1227153, hpExp := Block19968.hpExp227153, ht := by decide },
  { original := ⟨20201, by norm_num⟩, p := 227159, hp := Block19968.hp227159, r := 203099, t := 174611, hrt := by decide, hc1 := Block19968.hc1227159, hpExp := Block19968.hpExp227159, ht := by decide },
  { original := ⟨20202, by norm_num⟩, p := 227191, hp := Block19968.hp227191, r := 39710, t := 111155, hrt := by decide, hc1 := Block19968.hc1227191, hpExp := Block19968.hpExp227191, ht := by decide },
  { original := ⟨20203, by norm_num⟩, p := 227207, hp := Block19968.hp227207, r := 49238, t := 130692, hrt := by decide, hc1 := Block19968.hc1227207, hpExp := Block19968.hpExp227207, ht := by decide },
  { original := ⟨20204, by norm_num⟩, p := 227219, hp := Block19968.hp227219, r := 191258, t := 214737, hrt := by decide, hc1 := Block19968.hc1227219, hpExp := Block19968.hpExp227219, ht := by decide },
  { original := ⟨20205, by norm_num⟩, p := 227231, hp := Block19968.hp227231, r := 168802, t := 104444, hrt := by decide, hc1 := Block19968.hc1227231, hpExp := Block19968.hpExp227231, ht := by decide },
  { original := ⟨20206, by norm_num⟩, p := 227257, hp := Block19968.hp227257, r := 78600, t := 213566, hrt := by decide, hc1 := Block19968.hc1227257, hpExp := Block19968.hpExp227257, ht := by decide },
  { original := ⟨20207, by norm_num⟩, p := 227267, hp := Block19968.hp227267, r := 14116, t := 61457, hrt := by decide, hc1 := Block19968.hc1227267, hpExp := Block19968.hpExp227267, ht := by decide },
  { original := ⟨20208, by norm_num⟩, p := 227281, hp := Block19968.hp227281, r := 169074, t := 87802, hrt := by decide, hc1 := Block19968.hc1227281, hpExp := Block19968.hpExp227281, ht := by decide },
  { original := ⟨20209, by norm_num⟩, p := 227299, hp := Block19968.hp227299, r := 140160, t := 189644, hrt := by decide, hc1 := Block19968.hc1227299, hpExp := Block19968.hpExp227299, ht := by decide },
  { original := ⟨20210, by norm_num⟩, p := 227303, hp := Block19968.hp227303, r := 14454, t := 13896, hrt := by decide, hc1 := Block19968.hc1227303, hpExp := Block19968.hpExp227303, ht := by decide },
  { original := ⟨20211, by norm_num⟩, p := 227377, hp := Block19968.hp227377, r := 85125, t := 217154, hrt := by decide, hc1 := Block19968.hc1227377, hpExp := Block19968.hpExp227377, ht := by decide },
  { original := ⟨20212, by norm_num⟩, p := 227393, hp := Block19968.hp227393, r := 54335, t := 209798, hrt := by decide, hc1 := Block19968.hc1227393, hpExp := Block19968.hpExp227393, ht := by decide },
  { original := ⟨20213, by norm_num⟩, p := 227399, hp := Block19968.hp227399, r := 29938, t := 92821, hrt := by decide, hc1 := Block19968.hc1227399, hpExp := Block19968.hpExp227399, ht := by decide },
  { original := ⟨20214, by norm_num⟩, p := 227419, hp := Block19968.hp227419, r := 34639, t := 29939, hrt := by decide, hc1 := Block19968.hc1227419, hpExp := Block19968.hpExp227419, ht := by decide },
  { original := ⟨20215, by norm_num⟩, p := 227431, hp := Block19968.hp227431, r := 124519, t := 194612, hrt := by decide, hc1 := Block19968.hc1227431, hpExp := Block19968.hpExp227431, ht := by decide },
  { original := ⟨20216, by norm_num⟩, p := 227453, hp := Block19968.hp227453, r := 77944, t := 78559, hrt := by decide, hc1 := Block19968.hc1227453, hpExp := Block19968.hpExp227453, ht := by decide },
  { original := ⟨20217, by norm_num⟩, p := 227453, hp := Block19968.hp227453, r := 134774, t := 103552, hrt := by decide, hc1 := Block19968.hc1227453, hpExp := Block19968.hpExp227453, ht := by decide },
  { original := ⟨20218, by norm_num⟩, p := 227453, hp := Block19968.hp227453, r := 190816, t := 45342, hrt := by decide, hc1 := Block19968.hc1227453, hpExp := Block19968.hpExp227453, ht := by decide },
  { original := ⟨20219, by norm_num⟩, p := 227467, hp := Block19968.hp227467, r := 178491, t := 159, hrt := by decide, hc1 := Block19968.hc1227467, hpExp := Block19968.hpExp227467, ht := by decide },
  { original := ⟨20220, by norm_num⟩, p := 227473, hp := Block19968.hp227473, r := 20336, t := 125035, hrt := by decide, hc1 := Block19968.hc1227473, hpExp := Block19968.hpExp227473, ht := by decide },
  { original := ⟨20221, by norm_num⟩, p := 227489, hp := Block19968.hp227489, r := 90349, t := 109345, hrt := by decide, hc1 := Block19968.hc1227489, hpExp := Block19968.hpExp227489, ht := by decide },
  { original := ⟨20222, by norm_num⟩, p := 227497, hp := Block19968.hp227497, r := 71042, t := 6538, hrt := by decide, hc1 := Block19968.hc1227497, hpExp := Block19968.hpExp227497, ht := by decide },
  { original := ⟨20223, by norm_num⟩, p := 227501, hp := Block19968.hp227501, r := 67009, t := 17736, hrt := by decide, hc1 := Block19968.hc1227501, hpExp := Block19968.hpExp227501, ht := by decide },
  { original := ⟨20224, by norm_num⟩, p := 227519, hp := Block19968.hp227519, r := 190056, t := 180575, hrt := by decide, hc1 := Block19968.hc1227519, hpExp := Block19968.hpExp227519, ht := by decide },
  { original := ⟨20225, by norm_num⟩, p := 227531, hp := Block19968.hp227531, r := 1311, t := 166340, hrt := by decide, hc1 := Block19968.hc1227531, hpExp := Block19968.hpExp227531, ht := by decide },
  { original := ⟨20226, by norm_num⟩, p := 227533, hp := Block19968.hp227533, r := 73556, t := 63712, hrt := by decide, hc1 := Block19968.hc1227533, hpExp := Block19968.hpExp227533, ht := by decide },
  { original := ⟨20227, by norm_num⟩, p := 227533, hp := Block19968.hp227533, r := 74808, t := 11751, hrt := by decide, hc1 := Block19968.hc1227533, hpExp := Block19968.hpExp227533, ht := by decide },
  { original := ⟨20228, by norm_num⟩, p := 227533, hp := Block19968.hp227533, r := 88172, t := 152070, hrt := by decide, hc1 := Block19968.hc1227533, hpExp := Block19968.hpExp227533, ht := by decide },
  { original := ⟨20229, by norm_num⟩, p := 227537, hp := Block19968.hp227537, r := 110705, t := 200480, hrt := by decide, hc1 := Block19968.hc1227537, hpExp := Block19968.hpExp227537, ht := by decide },
  { original := ⟨20230, by norm_num⟩, p := 227569, hp := Block19968.hp227569, r := 93404, t := 162354, hrt := by decide, hc1 := Block19968.hc1227569, hpExp := Block19968.hpExp227569, ht := by decide },
  { original := ⟨20231, by norm_num⟩, p := 227569, hp := Block19968.hp227569, r := 172103, t := 9764, hrt := by decide, hc1 := Block19968.hc1227569, hpExp := Block19968.hpExp227569, ht := by decide },
  { original := ⟨20232, by norm_num⟩, p := 227569, hp := Block19968.hp227569, r := 225356, t := 55451, hrt := by decide, hc1 := Block19968.hc1227569, hpExp := Block19968.hpExp227569, ht := by decide },
  { original := ⟨20233, by norm_num⟩, p := 227597, hp := Block19968.hp227597, r := 26743, t := 5121, hrt := by decide, hc1 := Block19968.hc1227597, hpExp := Block19968.hpExp227597, ht := by decide },
  { original := ⟨20234, by norm_num⟩, p := 227597, hp := Block19968.hp227597, r := 83662, t := 111212, hrt := by decide, hc1 := Block19968.hc1227597, hpExp := Block19968.hpExp227597, ht := by decide },
  { original := ⟨20235, by norm_num⟩, p := 227597, hp := Block19968.hp227597, r := 193688, t := 111264, hrt := by decide, hc1 := Block19968.hc1227597, hpExp := Block19968.hpExp227597, ht := by decide },
  { original := ⟨20236, by norm_num⟩, p := 227603, hp := Block19968.hp227603, r := 43609, t := 17977, hrt := by decide, hc1 := Block19968.hc1227603, hpExp := Block19968.hpExp227603, ht := by decide },
  { original := ⟨20237, by norm_num⟩, p := 227609, hp := Block19968.hp227609, r := 76254, t := 83587, hrt := by decide, hc1 := Block19968.hc1227609, hpExp := Block19968.hpExp227609, ht := by decide },
  { original := ⟨20238, by norm_num⟩, p := 227609, hp := Block19968.hp227609, r := 180603, t := 54720, hrt := by decide, hc1 := Block19968.hc1227609, hpExp := Block19968.hpExp227609, ht := by decide },
  { original := ⟨20239, by norm_num⟩, p := 227609, hp := Block19968.hp227609, r := 193673, t := 89302, hrt := by decide, hc1 := Block19968.hc1227609, hpExp := Block19968.hpExp227609, ht := by decide },
  { original := ⟨20240, by norm_num⟩, p := 227627, hp := Block19968.hp227627, r := 159663, t := 153592, hrt := by decide, hc1 := Block19968.hc1227627, hpExp := Block19968.hpExp227627, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime19968 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert19968 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert19968_original : CertSeq 19968 cert19968 := by intro i; fin_cases i <;> rfl

theorem cert19968_rawRoot (i : Fin 256) : rawEval (cert19968 i).p (cert19968 i).r = 0 := by
  exact cert_rawRoot (cert19968 i)

@[simp] theorem prime19968_absNorm (i : Fin 256) :
    (prime19968 i).asIdeal.absNorm = (cert19968 i).p := by
  simp [prime19968]

@[simp] theorem prime19968_inertiaDeg (i : Fin 256) :
    (prime19968 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime19968]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert19968_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert19968_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime19968_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime19968_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
