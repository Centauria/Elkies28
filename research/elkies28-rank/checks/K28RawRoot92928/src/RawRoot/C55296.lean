import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block55296
theorem hp686173 : Nat.Prime 686173 := by norm_num
theorem hc1686173 : (K28Cubic.c1 : ZMod 686173) ≠ 0 := by decide
theorem hpExp686173 : ¬ 686173 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 686173 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp686177 : Nat.Prime 686177 := by norm_num
theorem hc1686177 : (K28Cubic.c1 : ZMod 686177) ≠ 0 := by decide
theorem hpExp686177 : ¬ 686177 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 686177 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp686267 : Nat.Prime 686267 := by norm_num
theorem hc1686267 : (K28Cubic.c1 : ZMod 686267) ≠ 0 := by decide
theorem hpExp686267 : ¬ 686267 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 686267 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp686269 : Nat.Prime 686269 := by norm_num
theorem hc1686269 : (K28Cubic.c1 : ZMod 686269) ≠ 0 := by decide
theorem hpExp686269 : ¬ 686269 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 686269 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp686293 : Nat.Prime 686293 := by norm_num
theorem hc1686293 : (K28Cubic.c1 : ZMod 686293) ≠ 0 := by decide
theorem hpExp686293 : ¬ 686293 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 686293 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp686321 : Nat.Prime 686321 := by norm_num
theorem hc1686321 : (K28Cubic.c1 : ZMod 686321) ≠ 0 := by decide
theorem hpExp686321 : ¬ 686321 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 686321 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp686333 : Nat.Prime 686333 := by norm_num
theorem hc1686333 : (K28Cubic.c1 : ZMod 686333) ≠ 0 := by decide
theorem hpExp686333 : ¬ 686333 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 686333 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp686339 : Nat.Prime 686339 := by norm_num
theorem hc1686339 : (K28Cubic.c1 : ZMod 686339) ≠ 0 := by decide
theorem hpExp686339 : ¬ 686339 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 686339 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp686363 : Nat.Prime 686363 := by norm_num
theorem hc1686363 : (K28Cubic.c1 : ZMod 686363) ≠ 0 := by decide
theorem hpExp686363 : ¬ 686363 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 686363 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp686417 : Nat.Prime 686417 := by norm_num
theorem hc1686417 : (K28Cubic.c1 : ZMod 686417) ≠ 0 := by decide
theorem hpExp686417 : ¬ 686417 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 686417 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp686423 : Nat.Prime 686423 := by norm_num
theorem hc1686423 : (K28Cubic.c1 : ZMod 686423) ≠ 0 := by decide
theorem hpExp686423 : ¬ 686423 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 686423 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp686449 : Nat.Prime 686449 := by norm_num
theorem hc1686449 : (K28Cubic.c1 : ZMod 686449) ≠ 0 := by decide
theorem hpExp686449 : ¬ 686449 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 686449 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp686453 : Nat.Prime 686453 := by norm_num
theorem hc1686453 : (K28Cubic.c1 : ZMod 686453) ≠ 0 := by decide
theorem hpExp686453 : ¬ 686453 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 686453 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp686473 : Nat.Prime 686473 := by norm_num
theorem hc1686473 : (K28Cubic.c1 : ZMod 686473) ≠ 0 := by decide
theorem hpExp686473 : ¬ 686473 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 686473 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp686479 : Nat.Prime 686479 := by norm_num
theorem hc1686479 : (K28Cubic.c1 : ZMod 686479) ≠ 0 := by decide
theorem hpExp686479 : ¬ 686479 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 686479 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp686503 : Nat.Prime 686503 := by norm_num
theorem hc1686503 : (K28Cubic.c1 : ZMod 686503) ≠ 0 := by decide
theorem hpExp686503 : ¬ 686503 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 686503 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp686513 : Nat.Prime 686513 := by norm_num
theorem hc1686513 : (K28Cubic.c1 : ZMod 686513) ≠ 0 := by decide
theorem hpExp686513 : ¬ 686513 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 686513 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp686551 : Nat.Prime 686551 := by norm_num
theorem hc1686551 : (K28Cubic.c1 : ZMod 686551) ≠ 0 := by decide
theorem hpExp686551 : ¬ 686551 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 686551 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp686669 : Nat.Prime 686669 := by norm_num
theorem hc1686669 : (K28Cubic.c1 : ZMod 686669) ≠ 0 := by decide
theorem hpExp686669 : ¬ 686669 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 686669 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp686671 : Nat.Prime 686671 := by norm_num
theorem hc1686671 : (K28Cubic.c1 : ZMod 686671) ≠ 0 := by decide
theorem hpExp686671 : ¬ 686671 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 686671 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp686729 : Nat.Prime 686729 := by norm_num
theorem hc1686729 : (K28Cubic.c1 : ZMod 686729) ≠ 0 := by decide
theorem hpExp686729 : ¬ 686729 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 686729 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp686731 : Nat.Prime 686731 := by norm_num
theorem hc1686731 : (K28Cubic.c1 : ZMod 686731) ≠ 0 := by decide
theorem hpExp686731 : ¬ 686731 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 686731 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp686761 : Nat.Prime 686761 := by norm_num
theorem hc1686761 : (K28Cubic.c1 : ZMod 686761) ≠ 0 := by decide
theorem hpExp686761 : ¬ 686761 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 686761 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp686773 : Nat.Prime 686773 := by norm_num
theorem hc1686773 : (K28Cubic.c1 : ZMod 686773) ≠ 0 := by decide
theorem hpExp686773 : ¬ 686773 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 686773 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp686789 : Nat.Prime 686789 := by norm_num
theorem hc1686789 : (K28Cubic.c1 : ZMod 686789) ≠ 0 := by decide
theorem hpExp686789 : ¬ 686789 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 686789 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp686801 : Nat.Prime 686801 := by norm_num
theorem hc1686801 : (K28Cubic.c1 : ZMod 686801) ≠ 0 := by decide
theorem hpExp686801 : ¬ 686801 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 686801 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp686837 : Nat.Prime 686837 := by norm_num
theorem hc1686837 : (K28Cubic.c1 : ZMod 686837) ≠ 0 := by decide
theorem hpExp686837 : ¬ 686837 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 686837 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp686843 : Nat.Prime 686843 := by norm_num
theorem hc1686843 : (K28Cubic.c1 : ZMod 686843) ≠ 0 := by decide
theorem hpExp686843 : ¬ 686843 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 686843 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp686863 : Nat.Prime 686863 := by norm_num
theorem hc1686863 : (K28Cubic.c1 : ZMod 686863) ≠ 0 := by decide
theorem hpExp686863 : ¬ 686863 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 686863 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp686879 : Nat.Prime 686879 := by norm_num
theorem hc1686879 : (K28Cubic.c1 : ZMod 686879) ≠ 0 := by decide
theorem hpExp686879 : ¬ 686879 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 686879 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp686891 : Nat.Prime 686891 := by norm_num
theorem hc1686891 : (K28Cubic.c1 : ZMod 686891) ≠ 0 := by decide
theorem hpExp686891 : ¬ 686891 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 686891 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp686893 : Nat.Prime 686893 := by norm_num
theorem hc1686893 : (K28Cubic.c1 : ZMod 686893) ≠ 0 := by decide
theorem hpExp686893 : ¬ 686893 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 686893 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp686897 : Nat.Prime 686897 := by norm_num
theorem hc1686897 : (K28Cubic.c1 : ZMod 686897) ≠ 0 := by decide
theorem hpExp686897 : ¬ 686897 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 686897 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp686911 : Nat.Prime 686911 := by norm_num
theorem hc1686911 : (K28Cubic.c1 : ZMod 686911) ≠ 0 := by decide
theorem hpExp686911 : ¬ 686911 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 686911 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp686969 : Nat.Prime 686969 := by norm_num
theorem hc1686969 : (K28Cubic.c1 : ZMod 686969) ≠ 0 := by decide
theorem hpExp686969 : ¬ 686969 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 686969 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp686971 : Nat.Prime 686971 := by norm_num
theorem hc1686971 : (K28Cubic.c1 : ZMod 686971) ≠ 0 := by decide
theorem hpExp686971 : ¬ 686971 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 686971 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp686977 : Nat.Prime 686977 := by norm_num
theorem hc1686977 : (K28Cubic.c1 : ZMod 686977) ≠ 0 := by decide
theorem hpExp686977 : ¬ 686977 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 686977 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp686993 : Nat.Prime 686993 := by norm_num
theorem hc1686993 : (K28Cubic.c1 : ZMod 686993) ≠ 0 := by decide
theorem hpExp686993 : ¬ 686993 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 686993 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp687013 : Nat.Prime 687013 := by norm_num
theorem hc1687013 : (K28Cubic.c1 : ZMod 687013) ≠ 0 := by decide
theorem hpExp687013 : ¬ 687013 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 687013 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp687017 : Nat.Prime 687017 := by norm_num
theorem hc1687017 : (K28Cubic.c1 : ZMod 687017) ≠ 0 := by decide
theorem hpExp687017 : ¬ 687017 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 687017 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp687023 : Nat.Prime 687023 := by norm_num
theorem hc1687023 : (K28Cubic.c1 : ZMod 687023) ≠ 0 := by decide
theorem hpExp687023 : ¬ 687023 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 687023 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp687031 : Nat.Prime 687031 := by norm_num
theorem hc1687031 : (K28Cubic.c1 : ZMod 687031) ≠ 0 := by decide
theorem hpExp687031 : ¬ 687031 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 687031 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp687041 : Nat.Prime 687041 := by norm_num
theorem hc1687041 : (K28Cubic.c1 : ZMod 687041) ≠ 0 := by decide
theorem hpExp687041 : ¬ 687041 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 687041 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp687061 : Nat.Prime 687061 := by norm_num
theorem hc1687061 : (K28Cubic.c1 : ZMod 687061) ≠ 0 := by decide
theorem hpExp687061 : ¬ 687061 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 687061 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp687083 : Nat.Prime 687083 := by norm_num
theorem hc1687083 : (K28Cubic.c1 : ZMod 687083) ≠ 0 := by decide
theorem hpExp687083 : ¬ 687083 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 687083 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp687107 : Nat.Prime 687107 := by norm_num
theorem hc1687107 : (K28Cubic.c1 : ZMod 687107) ≠ 0 := by decide
theorem hpExp687107 : ¬ 687107 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 687107 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp687131 : Nat.Prime 687131 := by norm_num
theorem hc1687131 : (K28Cubic.c1 : ZMod 687131) ≠ 0 := by decide
theorem hpExp687131 : ¬ 687131 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 687131 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp687151 : Nat.Prime 687151 := by norm_num
theorem hc1687151 : (K28Cubic.c1 : ZMod 687151) ≠ 0 := by decide
theorem hpExp687151 : ¬ 687151 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 687151 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp687179 : Nat.Prime 687179 := by norm_num
theorem hc1687179 : (K28Cubic.c1 : ZMod 687179) ≠ 0 := by decide
theorem hpExp687179 : ¬ 687179 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 687179 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp687223 : Nat.Prime 687223 := by norm_num
theorem hc1687223 : (K28Cubic.c1 : ZMod 687223) ≠ 0 := by decide
theorem hpExp687223 : ¬ 687223 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 687223 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp687233 : Nat.Prime 687233 := by norm_num
theorem hc1687233 : (K28Cubic.c1 : ZMod 687233) ≠ 0 := by decide
theorem hpExp687233 : ¬ 687233 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 687233 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp687277 : Nat.Prime 687277 := by norm_num
theorem hc1687277 : (K28Cubic.c1 : ZMod 687277) ≠ 0 := by decide
theorem hpExp687277 : ¬ 687277 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 687277 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp687299 : Nat.Prime 687299 := by norm_num
theorem hc1687299 : (K28Cubic.c1 : ZMod 687299) ≠ 0 := by decide
theorem hpExp687299 : ¬ 687299 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 687299 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp687307 : Nat.Prime 687307 := by norm_num
theorem hc1687307 : (K28Cubic.c1 : ZMod 687307) ≠ 0 := by decide
theorem hpExp687307 : ¬ 687307 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 687307 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp687311 : Nat.Prime 687311 := by norm_num
theorem hc1687311 : (K28Cubic.c1 : ZMod 687311) ≠ 0 := by decide
theorem hpExp687311 : ¬ 687311 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 687311 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp687331 : Nat.Prime 687331 := by norm_num
theorem hc1687331 : (K28Cubic.c1 : ZMod 687331) ≠ 0 := by decide
theorem hpExp687331 : ¬ 687331 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 687331 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp687341 : Nat.Prime 687341 := by norm_num
theorem hc1687341 : (K28Cubic.c1 : ZMod 687341) ≠ 0 := by decide
theorem hpExp687341 : ¬ 687341 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 687341 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp687359 : Nat.Prime 687359 := by norm_num
theorem hc1687359 : (K28Cubic.c1 : ZMod 687359) ≠ 0 := by decide
theorem hpExp687359 : ¬ 687359 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 687359 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp687383 : Nat.Prime 687383 := by norm_num
theorem hc1687383 : (K28Cubic.c1 : ZMod 687383) ≠ 0 := by decide
theorem hpExp687383 : ¬ 687383 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 687383 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp687397 : Nat.Prime 687397 := by norm_num
theorem hc1687397 : (K28Cubic.c1 : ZMod 687397) ≠ 0 := by decide
theorem hpExp687397 : ¬ 687397 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 687397 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp687413 : Nat.Prime 687413 := by norm_num
theorem hc1687413 : (K28Cubic.c1 : ZMod 687413) ≠ 0 := by decide
theorem hpExp687413 : ¬ 687413 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 687413 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp687431 : Nat.Prime 687431 := by norm_num
theorem hc1687431 : (K28Cubic.c1 : ZMod 687431) ≠ 0 := by decide
theorem hpExp687431 : ¬ 687431 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 687431 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp687433 : Nat.Prime 687433 := by norm_num
theorem hc1687433 : (K28Cubic.c1 : ZMod 687433) ≠ 0 := by decide
theorem hpExp687433 : ¬ 687433 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 687433 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp687443 : Nat.Prime 687443 := by norm_num
theorem hc1687443 : (K28Cubic.c1 : ZMod 687443) ≠ 0 := by decide
theorem hpExp687443 : ¬ 687443 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 687443 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp687461 : Nat.Prime 687461 := by norm_num
theorem hc1687461 : (K28Cubic.c1 : ZMod 687461) ≠ 0 := by decide
theorem hpExp687461 : ¬ 687461 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 687461 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp687473 : Nat.Prime 687473 := by norm_num
theorem hc1687473 : (K28Cubic.c1 : ZMod 687473) ≠ 0 := by decide
theorem hpExp687473 : ¬ 687473 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 687473 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp687499 : Nat.Prime 687499 := by norm_num
theorem hc1687499 : (K28Cubic.c1 : ZMod 687499) ≠ 0 := by decide
theorem hpExp687499 : ¬ 687499 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 687499 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp687517 : Nat.Prime 687517 := by norm_num
theorem hc1687517 : (K28Cubic.c1 : ZMod 687517) ≠ 0 := by decide
theorem hpExp687517 : ¬ 687517 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 687517 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp687541 : Nat.Prime 687541 := by norm_num
theorem hc1687541 : (K28Cubic.c1 : ZMod 687541) ≠ 0 := by decide
theorem hpExp687541 : ¬ 687541 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 687541 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp687551 : Nat.Prime 687551 := by norm_num
theorem hc1687551 : (K28Cubic.c1 : ZMod 687551) ≠ 0 := by decide
theorem hpExp687551 : ¬ 687551 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 687551 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp687559 : Nat.Prime 687559 := by norm_num
theorem hc1687559 : (K28Cubic.c1 : ZMod 687559) ≠ 0 := by decide
theorem hpExp687559 : ¬ 687559 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 687559 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp687581 : Nat.Prime 687581 := by norm_num
theorem hc1687581 : (K28Cubic.c1 : ZMod 687581) ≠ 0 := by decide
theorem hpExp687581 : ¬ 687581 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 687581 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp687593 : Nat.Prime 687593 := by norm_num
theorem hc1687593 : (K28Cubic.c1 : ZMod 687593) ≠ 0 := by decide
theorem hpExp687593 : ¬ 687593 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 687593 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp687637 : Nat.Prime 687637 := by norm_num
theorem hc1687637 : (K28Cubic.c1 : ZMod 687637) ≠ 0 := by decide
theorem hpExp687637 : ¬ 687637 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 687637 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp687641 : Nat.Prime 687641 := by norm_num
theorem hc1687641 : (K28Cubic.c1 : ZMod 687641) ≠ 0 := by decide
theorem hpExp687641 : ¬ 687641 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 687641 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp687647 : Nat.Prime 687647 := by norm_num
theorem hc1687647 : (K28Cubic.c1 : ZMod 687647) ≠ 0 := by decide
theorem hpExp687647 : ¬ 687647 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 687647 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp687679 : Nat.Prime 687679 := by norm_num
theorem hc1687679 : (K28Cubic.c1 : ZMod 687679) ≠ 0 := by decide
theorem hpExp687679 : ¬ 687679 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 687679 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp687683 : Nat.Prime 687683 := by norm_num
theorem hc1687683 : (K28Cubic.c1 : ZMod 687683) ≠ 0 := by decide
theorem hpExp687683 : ¬ 687683 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 687683 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp687691 : Nat.Prime 687691 := by norm_num
theorem hc1687691 : (K28Cubic.c1 : ZMod 687691) ≠ 0 := by decide
theorem hpExp687691 : ¬ 687691 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 687691 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp687707 : Nat.Prime 687707 := by norm_num
theorem hc1687707 : (K28Cubic.c1 : ZMod 687707) ≠ 0 := by decide
theorem hpExp687707 : ¬ 687707 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 687707 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp687721 : Nat.Prime 687721 := by norm_num
theorem hc1687721 : (K28Cubic.c1 : ZMod 687721) ≠ 0 := by decide
theorem hpExp687721 : ¬ 687721 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 687721 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp687737 : Nat.Prime 687737 := by norm_num
theorem hc1687737 : (K28Cubic.c1 : ZMod 687737) ≠ 0 := by decide
theorem hpExp687737 : ¬ 687737 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 687737 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp687749 : Nat.Prime 687749 := by norm_num
theorem hc1687749 : (K28Cubic.c1 : ZMod 687749) ≠ 0 := by decide
theorem hpExp687749 : ¬ 687749 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 687749 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp687767 : Nat.Prime 687767 := by norm_num
theorem hc1687767 : (K28Cubic.c1 : ZMod 687767) ≠ 0 := by decide
theorem hpExp687767 : ¬ 687767 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 687767 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp687779 : Nat.Prime 687779 := by norm_num
theorem hc1687779 : (K28Cubic.c1 : ZMod 687779) ≠ 0 := by decide
theorem hpExp687779 : ¬ 687779 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 687779 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp687809 : Nat.Prime 687809 := by norm_num
theorem hc1687809 : (K28Cubic.c1 : ZMod 687809) ≠ 0 := by decide
theorem hpExp687809 : ¬ 687809 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 687809 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp687823 : Nat.Prime 687823 := by norm_num
theorem hc1687823 : (K28Cubic.c1 : ZMod 687823) ≠ 0 := by decide
theorem hpExp687823 : ¬ 687823 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 687823 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp687839 : Nat.Prime 687839 := by norm_num
theorem hc1687839 : (K28Cubic.c1 : ZMod 687839) ≠ 0 := by decide
theorem hpExp687839 : ¬ 687839 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 687839 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp687847 : Nat.Prime 687847 := by norm_num
theorem hc1687847 : (K28Cubic.c1 : ZMod 687847) ≠ 0 := by decide
theorem hpExp687847 : ¬ 687847 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 687847 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp687893 : Nat.Prime 687893 := by norm_num
theorem hc1687893 : (K28Cubic.c1 : ZMod 687893) ≠ 0 := by decide
theorem hpExp687893 : ¬ 687893 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 687893 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp687901 : Nat.Prime 687901 := by norm_num
theorem hc1687901 : (K28Cubic.c1 : ZMod 687901) ≠ 0 := by decide
theorem hpExp687901 : ¬ 687901 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 687901 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp687917 : Nat.Prime 687917 := by norm_num
theorem hc1687917 : (K28Cubic.c1 : ZMod 687917) ≠ 0 := by decide
theorem hpExp687917 : ¬ 687917 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 687917 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp687923 : Nat.Prime 687923 := by norm_num
theorem hc1687923 : (K28Cubic.c1 : ZMod 687923) ≠ 0 := by decide
theorem hpExp687923 : ¬ 687923 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 687923 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp687931 : Nat.Prime 687931 := by norm_num
theorem hc1687931 : (K28Cubic.c1 : ZMod 687931) ≠ 0 := by decide
theorem hpExp687931 : ¬ 687931 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 687931 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp687949 : Nat.Prime 687949 := by norm_num
theorem hc1687949 : (K28Cubic.c1 : ZMod 687949) ≠ 0 := by decide
theorem hpExp687949 : ¬ 687949 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 687949 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp687961 : Nat.Prime 687961 := by norm_num
theorem hc1687961 : (K28Cubic.c1 : ZMod 687961) ≠ 0 := by decide
theorem hpExp687961 : ¬ 687961 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 687961 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp688003 : Nat.Prime 688003 := by norm_num
theorem hc1688003 : (K28Cubic.c1 : ZMod 688003) ≠ 0 := by decide
theorem hpExp688003 : ¬ 688003 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 688003 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp688013 : Nat.Prime 688013 := by norm_num
theorem hc1688013 : (K28Cubic.c1 : ZMod 688013) ≠ 0 := by decide
theorem hpExp688013 : ¬ 688013 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 688013 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp688027 : Nat.Prime 688027 := by norm_num
theorem hc1688027 : (K28Cubic.c1 : ZMod 688027) ≠ 0 := by decide
theorem hpExp688027 : ¬ 688027 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 688027 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp688063 : Nat.Prime 688063 := by norm_num
theorem hc1688063 : (K28Cubic.c1 : ZMod 688063) ≠ 0 := by decide
theorem hpExp688063 : ¬ 688063 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 688063 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp688067 : Nat.Prime 688067 := by norm_num
theorem hc1688067 : (K28Cubic.c1 : ZMod 688067) ≠ 0 := by decide
theorem hpExp688067 : ¬ 688067 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 688067 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp688073 : Nat.Prime 688073 := by norm_num
theorem hc1688073 : (K28Cubic.c1 : ZMod 688073) ≠ 0 := by decide
theorem hpExp688073 : ¬ 688073 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 688073 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp688097 : Nat.Prime 688097 := by norm_num
theorem hc1688097 : (K28Cubic.c1 : ZMod 688097) ≠ 0 := by decide
theorem hpExp688097 : ¬ 688097 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 688097 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp688133 : Nat.Prime 688133 := by norm_num
theorem hc1688133 : (K28Cubic.c1 : ZMod 688133) ≠ 0 := by decide
theorem hpExp688133 : ¬ 688133 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 688133 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp688139 : Nat.Prime 688139 := by norm_num
theorem hc1688139 : (K28Cubic.c1 : ZMod 688139) ≠ 0 := by decide
theorem hpExp688139 : ¬ 688139 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 688139 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp688147 : Nat.Prime 688147 := by norm_num
theorem hc1688147 : (K28Cubic.c1 : ZMod 688147) ≠ 0 := by decide
theorem hpExp688147 : ¬ 688147 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 688147 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp688159 : Nat.Prime 688159 := by norm_num
theorem hc1688159 : (K28Cubic.c1 : ZMod 688159) ≠ 0 := by decide
theorem hpExp688159 : ¬ 688159 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 688159 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp688201 : Nat.Prime 688201 := by norm_num
theorem hc1688201 : (K28Cubic.c1 : ZMod 688201) ≠ 0 := by decide
theorem hpExp688201 : ¬ 688201 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 688201 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp688217 : Nat.Prime 688217 := by norm_num
theorem hc1688217 : (K28Cubic.c1 : ZMod 688217) ≠ 0 := by decide
theorem hpExp688217 : ¬ 688217 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 688217 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp688249 : Nat.Prime 688249 := by norm_num
theorem hc1688249 : (K28Cubic.c1 : ZMod 688249) ≠ 0 := by decide
theorem hpExp688249 : ¬ 688249 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 688249 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp688253 : Nat.Prime 688253 := by norm_num
theorem hc1688253 : (K28Cubic.c1 : ZMod 688253) ≠ 0 := by decide
theorem hpExp688253 : ¬ 688253 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 688253 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp688297 : Nat.Prime 688297 := by norm_num
theorem hc1688297 : (K28Cubic.c1 : ZMod 688297) ≠ 0 := by decide
theorem hpExp688297 : ¬ 688297 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 688297 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp688309 : Nat.Prime 688309 := by norm_num
theorem hc1688309 : (K28Cubic.c1 : ZMod 688309) ≠ 0 := by decide
theorem hpExp688309 : ¬ 688309 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 688309 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp688357 : Nat.Prime 688357 := by norm_num
theorem hc1688357 : (K28Cubic.c1 : ZMod 688357) ≠ 0 := by decide
theorem hpExp688357 : ¬ 688357 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 688357 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp688433 : Nat.Prime 688433 := by norm_num
theorem hc1688433 : (K28Cubic.c1 : ZMod 688433) ≠ 0 := by decide
theorem hpExp688433 : ¬ 688433 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 688433 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp688447 : Nat.Prime 688447 := by norm_num
theorem hc1688447 : (K28Cubic.c1 : ZMod 688447) ≠ 0 := by decide
theorem hpExp688447 : ¬ 688447 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 688447 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp688451 : Nat.Prime 688451 := by norm_num
theorem hc1688451 : (K28Cubic.c1 : ZMod 688451) ≠ 0 := by decide
theorem hpExp688451 : ¬ 688451 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 688451 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp688453 : Nat.Prime 688453 := by norm_num
theorem hc1688453 : (K28Cubic.c1 : ZMod 688453) ≠ 0 := by decide
theorem hpExp688453 : ¬ 688453 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 688453 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp688477 : Nat.Prime 688477 := by norm_num
theorem hc1688477 : (K28Cubic.c1 : ZMod 688477) ≠ 0 := by decide
theorem hpExp688477 : ¬ 688477 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 688477 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp688511 : Nat.Prime 688511 := by norm_num
theorem hc1688511 : (K28Cubic.c1 : ZMod 688511) ≠ 0 := by decide
theorem hpExp688511 : ¬ 688511 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 688511 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp688531 : Nat.Prime 688531 := by norm_num
theorem hc1688531 : (K28Cubic.c1 : ZMod 688531) ≠ 0 := by decide
theorem hpExp688531 : ¬ 688531 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 688531 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp688543 : Nat.Prime 688543 := by norm_num
theorem hc1688543 : (K28Cubic.c1 : ZMod 688543) ≠ 0 := by decide
theorem hpExp688543 : ¬ 688543 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 688543 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp688561 : Nat.Prime 688561 := by norm_num
theorem hc1688561 : (K28Cubic.c1 : ZMod 688561) ≠ 0 := by decide
theorem hpExp688561 : ¬ 688561 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 688561 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp688621 : Nat.Prime 688621 := by norm_num
theorem hc1688621 : (K28Cubic.c1 : ZMod 688621) ≠ 0 := by decide
theorem hpExp688621 : ¬ 688621 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 688621 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp688627 : Nat.Prime 688627 := by norm_num
theorem hc1688627 : (K28Cubic.c1 : ZMod 688627) ≠ 0 := by decide
theorem hpExp688627 : ¬ 688627 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 688627 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp688637 : Nat.Prime 688637 := by norm_num
theorem hc1688637 : (K28Cubic.c1 : ZMod 688637) ≠ 0 := by decide
theorem hpExp688637 : ¬ 688637 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 688637 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp688657 : Nat.Prime 688657 := by norm_num
theorem hc1688657 : (K28Cubic.c1 : ZMod 688657) ≠ 0 := by decide
theorem hpExp688657 : ¬ 688657 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 688657 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp688661 : Nat.Prime 688661 := by norm_num
theorem hc1688661 : (K28Cubic.c1 : ZMod 688661) ≠ 0 := by decide
theorem hpExp688661 : ¬ 688661 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 688661 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp688669 : Nat.Prime 688669 := by norm_num
theorem hc1688669 : (K28Cubic.c1 : ZMod 688669) ≠ 0 := by decide
theorem hpExp688669 : ¬ 688669 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 688669 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp688679 : Nat.Prime 688679 := by norm_num
theorem hc1688679 : (K28Cubic.c1 : ZMod 688679) ≠ 0 := by decide
theorem hpExp688679 : ¬ 688679 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 688679 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp688697 : Nat.Prime 688697 := by norm_num
theorem hc1688697 : (K28Cubic.c1 : ZMod 688697) ≠ 0 := by decide
theorem hpExp688697 : ¬ 688697 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 688697 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp688717 : Nat.Prime 688717 := by norm_num
theorem hc1688717 : (K28Cubic.c1 : ZMod 688717) ≠ 0 := by decide
theorem hpExp688717 : ¬ 688717 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 688717 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp688729 : Nat.Prime 688729 := by norm_num
theorem hc1688729 : (K28Cubic.c1 : ZMod 688729) ≠ 0 := by decide
theorem hpExp688729 : ¬ 688729 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 688729 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp688733 : Nat.Prime 688733 := by norm_num
theorem hc1688733 : (K28Cubic.c1 : ZMod 688733) ≠ 0 := by decide
theorem hpExp688733 : ¬ 688733 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 688733 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp688741 : Nat.Prime 688741 := by norm_num
theorem hc1688741 : (K28Cubic.c1 : ZMod 688741) ≠ 0 := by decide
theorem hpExp688741 : ¬ 688741 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 688741 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp688747 : Nat.Prime 688747 := by norm_num
theorem hc1688747 : (K28Cubic.c1 : ZMod 688747) ≠ 0 := by decide
theorem hpExp688747 : ¬ 688747 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 688747 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp688757 : Nat.Prime 688757 := by norm_num
theorem hc1688757 : (K28Cubic.c1 : ZMod 688757) ≠ 0 := by decide
theorem hpExp688757 : ¬ 688757 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 688757 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp688763 : Nat.Prime 688763 := by norm_num
theorem hc1688763 : (K28Cubic.c1 : ZMod 688763) ≠ 0 := by decide
theorem hpExp688763 : ¬ 688763 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 688763 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp688783 : Nat.Prime 688783 := by norm_num
theorem hc1688783 : (K28Cubic.c1 : ZMod 688783) ≠ 0 := by decide
theorem hpExp688783 : ¬ 688783 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 688783 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp688799 : Nat.Prime 688799 := by norm_num
theorem hc1688799 : (K28Cubic.c1 : ZMod 688799) ≠ 0 := by decide
theorem hpExp688799 : ¬ 688799 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 688799 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp688813 : Nat.Prime 688813 := by norm_num
theorem hc1688813 : (K28Cubic.c1 : ZMod 688813) ≠ 0 := by decide
theorem hpExp688813 : ¬ 688813 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 688813 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp688889 : Nat.Prime 688889 := by norm_num
theorem hc1688889 : (K28Cubic.c1 : ZMod 688889) ≠ 0 := by decide
theorem hpExp688889 : ¬ 688889 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 688889 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp688939 : Nat.Prime 688939 := by norm_num
theorem hc1688939 : (K28Cubic.c1 : ZMod 688939) ≠ 0 := by decide
theorem hpExp688939 : ¬ 688939 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 688939 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp688957 : Nat.Prime 688957 := by norm_num
theorem hc1688957 : (K28Cubic.c1 : ZMod 688957) ≠ 0 := by decide
theorem hpExp688957 : ¬ 688957 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 688957 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp688969 : Nat.Prime 688969 := by norm_num
theorem hc1688969 : (K28Cubic.c1 : ZMod 688969) ≠ 0 := by decide
theorem hpExp688969 : ¬ 688969 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 688969 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp688979 : Nat.Prime 688979 := by norm_num
theorem hc1688979 : (K28Cubic.c1 : ZMod 688979) ≠ 0 := by decide
theorem hpExp688979 : ¬ 688979 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 688979 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp688999 : Nat.Prime 688999 := by norm_num
theorem hc1688999 : (K28Cubic.c1 : ZMod 688999) ≠ 0 := by decide
theorem hpExp688999 : ¬ 688999 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 688999 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp689033 : Nat.Prime 689033 := by norm_num
theorem hc1689033 : (K28Cubic.c1 : ZMod 689033) ≠ 0 := by decide
theorem hpExp689033 : ¬ 689033 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 689033 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp689041 : Nat.Prime 689041 := by norm_num
theorem hc1689041 : (K28Cubic.c1 : ZMod 689041) ≠ 0 := by decide
theorem hpExp689041 : ¬ 689041 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 689041 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp689063 : Nat.Prime 689063 := by norm_num
theorem hc1689063 : (K28Cubic.c1 : ZMod 689063) ≠ 0 := by decide
theorem hpExp689063 : ¬ 689063 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 689063 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp689071 : Nat.Prime 689071 := by norm_num
theorem hc1689071 : (K28Cubic.c1 : ZMod 689071) ≠ 0 := by decide
theorem hpExp689071 : ¬ 689071 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 689071 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp689077 : Nat.Prime 689077 := by norm_num
theorem hc1689077 : (K28Cubic.c1 : ZMod 689077) ≠ 0 := by decide
theorem hpExp689077 : ¬ 689077 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 689077 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp689089 : Nat.Prime 689089 := by norm_num
theorem hc1689089 : (K28Cubic.c1 : ZMod 689089) ≠ 0 := by decide
theorem hpExp689089 : ¬ 689089 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 689089 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp689093 : Nat.Prime 689093 := by norm_num
theorem hc1689093 : (K28Cubic.c1 : ZMod 689093) ≠ 0 := by decide
theorem hpExp689093 : ¬ 689093 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 689093 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp689107 : Nat.Prime 689107 := by norm_num
theorem hc1689107 : (K28Cubic.c1 : ZMod 689107) ≠ 0 := by decide
theorem hpExp689107 : ¬ 689107 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 689107 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp689113 : Nat.Prime 689113 := by norm_num
theorem hc1689113 : (K28Cubic.c1 : ZMod 689113) ≠ 0 := by decide
theorem hpExp689113 : ¬ 689113 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 689113 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp689141 : Nat.Prime 689141 := by norm_num
theorem hc1689141 : (K28Cubic.c1 : ZMod 689141) ≠ 0 := by decide
theorem hpExp689141 : ¬ 689141 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 689141 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp689167 : Nat.Prime 689167 := by norm_num
theorem hc1689167 : (K28Cubic.c1 : ZMod 689167) ≠ 0 := by decide
theorem hpExp689167 : ¬ 689167 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 689167 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp689201 : Nat.Prime 689201 := by norm_num
theorem hc1689201 : (K28Cubic.c1 : ZMod 689201) ≠ 0 := by decide
theorem hpExp689201 : ¬ 689201 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 689201 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp689219 : Nat.Prime 689219 := by norm_num
theorem hc1689219 : (K28Cubic.c1 : ZMod 689219) ≠ 0 := by decide
theorem hpExp689219 : ¬ 689219 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 689219 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp689233 : Nat.Prime 689233 := by norm_num
theorem hc1689233 : (K28Cubic.c1 : ZMod 689233) ≠ 0 := by decide
theorem hpExp689233 : ¬ 689233 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 689233 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp689257 : Nat.Prime 689257 := by norm_num
theorem hc1689257 : (K28Cubic.c1 : ZMod 689257) ≠ 0 := by decide
theorem hpExp689257 : ¬ 689257 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 689257 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp689261 : Nat.Prime 689261 := by norm_num
theorem hc1689261 : (K28Cubic.c1 : ZMod 689261) ≠ 0 := by decide
theorem hpExp689261 : ¬ 689261 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 689261 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp689309 : Nat.Prime 689309 := by norm_num
theorem hc1689309 : (K28Cubic.c1 : ZMod 689309) ≠ 0 := by decide
theorem hpExp689309 : ¬ 689309 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 689309 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp689317 : Nat.Prime 689317 := by norm_num
theorem hc1689317 : (K28Cubic.c1 : ZMod 689317) ≠ 0 := by decide
theorem hpExp689317 : ¬ 689317 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 689317 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp689321 : Nat.Prime 689321 := by norm_num
theorem hc1689321 : (K28Cubic.c1 : ZMod 689321) ≠ 0 := by decide
theorem hpExp689321 : ¬ 689321 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 689321 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp689341 : Nat.Prime 689341 := by norm_num
theorem hc1689341 : (K28Cubic.c1 : ZMod 689341) ≠ 0 := by decide
theorem hpExp689341 : ¬ 689341 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 689341 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp689357 : Nat.Prime 689357 := by norm_num
theorem hc1689357 : (K28Cubic.c1 : ZMod 689357) ≠ 0 := by decide
theorem hpExp689357 : ¬ 689357 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 689357 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp689369 : Nat.Prime 689369 := by norm_num
theorem hc1689369 : (K28Cubic.c1 : ZMod 689369) ≠ 0 := by decide
theorem hpExp689369 : ¬ 689369 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 689369 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp689383 : Nat.Prime 689383 := by norm_num
theorem hc1689383 : (K28Cubic.c1 : ZMod 689383) ≠ 0 := by decide
theorem hpExp689383 : ¬ 689383 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 689383 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block55296

/-- Raw-root certificates 55296 through 55551; original columns are stored explicitly. -/
def cert55296 : Fin 256 → RootCert := ![
  { original := ⟨55313, by norm_num⟩, p := 686173, hp := Block55296.hp686173, r := 494760, t := 91696, hrt := by decide, hc1 := Block55296.hc1686173, hpExp := Block55296.hpExp686173, ht := by decide },
  { original := ⟨55314, by norm_num⟩, p := 686177, hp := Block55296.hp686177, r := 183213, t := 442168, hrt := by decide, hc1 := Block55296.hc1686177, hpExp := Block55296.hpExp686177, ht := by decide },
  { original := ⟨55315, by norm_num⟩, p := 686177, hp := Block55296.hp686177, r := 255507, t := 214241, hrt := by decide, hc1 := Block55296.hc1686177, hpExp := Block55296.hpExp686177, ht := by decide },
  { original := ⟨55316, by norm_num⟩, p := 686177, hp := Block55296.hp686177, r := 617231, t := 29768, hrt := by decide, hc1 := Block55296.hc1686177, hpExp := Block55296.hpExp686177, ht := by decide },
  { original := ⟨55317, by norm_num⟩, p := 686267, hp := Block55296.hp686267, r := 22213, t := 436488, hrt := by decide, hc1 := Block55296.hc1686267, hpExp := Block55296.hpExp686267, ht := by decide },
  { original := ⟨55318, by norm_num⟩, p := 686267, hp := Block55296.hp686267, r := 514254, t := 361944, hrt := by decide, hc1 := Block55296.hc1686267, hpExp := Block55296.hpExp686267, ht := by decide },
  { original := ⟨55319, by norm_num⟩, p := 686267, hp := Block55296.hp686267, r := 625691, t := 574102, hrt := by decide, hc1 := Block55296.hc1686267, hpExp := Block55296.hpExp686267, ht := by decide },
  { original := ⟨55320, by norm_num⟩, p := 686269, hp := Block55296.hp686269, r := 432480, t := 304748, hrt := by decide, hc1 := Block55296.hc1686269, hpExp := Block55296.hpExp686269, ht := by decide },
  { original := ⟨55321, by norm_num⟩, p := 686293, hp := Block55296.hp686293, r := 164580, t := 564044, hrt := by decide, hc1 := Block55296.hc1686293, hpExp := Block55296.hpExp686293, ht := by decide },
  { original := ⟨55322, by norm_num⟩, p := 686321, hp := Block55296.hp686321, r := 472581, t := 337917, hrt := by decide, hc1 := Block55296.hc1686321, hpExp := Block55296.hpExp686321, ht := by decide },
  { original := ⟨55323, by norm_num⟩, p := 686333, hp := Block55296.hp686333, r := 621975, t := 361187, hrt := by decide, hc1 := Block55296.hc1686333, hpExp := Block55296.hpExp686333, ht := by decide },
  { original := ⟨55324, by norm_num⟩, p := 686339, hp := Block55296.hp686339, r := 377316, t := 248082, hrt := by decide, hc1 := Block55296.hc1686339, hpExp := Block55296.hpExp686339, ht := by decide },
  { original := ⟨55325, by norm_num⟩, p := 686339, hp := Block55296.hp686339, r := 540385, t := 376764, hrt := by decide, hc1 := Block55296.hc1686339, hpExp := Block55296.hpExp686339, ht := by decide },
  { original := ⟨55326, by norm_num⟩, p := 686339, hp := Block55296.hp686339, r := 641110, t := 61493, hrt := by decide, hc1 := Block55296.hc1686339, hpExp := Block55296.hpExp686339, ht := by decide },
  { original := ⟨55327, by norm_num⟩, p := 686363, hp := Block55296.hp686363, r := 653237, t := 451759, hrt := by decide, hc1 := Block55296.hc1686363, hpExp := Block55296.hpExp686363, ht := by decide },
  { original := ⟨55328, by norm_num⟩, p := 686417, hp := Block55296.hp686417, r := 14827, t := 486591, hrt := by decide, hc1 := Block55296.hc1686417, hpExp := Block55296.hpExp686417, ht := by decide },
  { original := ⟨55329, by norm_num⟩, p := 686417, hp := Block55296.hp686417, r := 173411, t := 613848, hrt := by decide, hc1 := Block55296.hc1686417, hpExp := Block55296.hpExp686417, ht := by decide },
  { original := ⟨55330, by norm_num⟩, p := 686417, hp := Block55296.hp686417, r := 195594, t := 272395, hrt := by decide, hc1 := Block55296.hc1686417, hpExp := Block55296.hpExp686417, ht := by decide },
  { original := ⟨55331, by norm_num⟩, p := 686423, hp := Block55296.hp686423, r := 669555, t := 285616, hrt := by decide, hc1 := Block55296.hc1686423, hpExp := Block55296.hpExp686423, ht := by decide },
  { original := ⟨55332, by norm_num⟩, p := 686449, hp := Block55296.hp686449, r := 160127, t := 659963, hrt := by decide, hc1 := Block55296.hc1686449, hpExp := Block55296.hpExp686449, ht := by decide },
  { original := ⟨55333, by norm_num⟩, p := 686453, hp := Block55296.hp686453, r := 224337, t := 348061, hrt := by decide, hc1 := Block55296.hc1686453, hpExp := Block55296.hpExp686453, ht := by decide },
  { original := ⟨55334, by norm_num⟩, p := 686453, hp := Block55296.hp686453, r := 311351, t := 33704, hrt := by decide, hc1 := Block55296.hc1686453, hpExp := Block55296.hpExp686453, ht := by decide },
  { original := ⟨55335, by norm_num⟩, p := 686453, hp := Block55296.hp686453, r := 426700, t := 304688, hrt := by decide, hc1 := Block55296.hc1686453, hpExp := Block55296.hpExp686453, ht := by decide },
  { original := ⟨55336, by norm_num⟩, p := 686473, hp := Block55296.hp686473, r := 619943, t := 639898, hrt := by decide, hc1 := Block55296.hc1686473, hpExp := Block55296.hpExp686473, ht := by decide },
  { original := ⟨55337, by norm_num⟩, p := 686479, hp := Block55296.hp686479, r := 559423, t := 14921, hrt := by decide, hc1 := Block55296.hc1686479, hpExp := Block55296.hpExp686479, ht := by decide },
  { original := ⟨55338, by norm_num⟩, p := 686503, hp := Block55296.hp686503, r := 671245, t := 284956, hrt := by decide, hc1 := Block55296.hc1686503, hpExp := Block55296.hpExp686503, ht := by decide },
  { original := ⟨55339, by norm_num⟩, p := 686513, hp := Block55296.hp686513, r := 180913, t := 24488, hrt := by decide, hc1 := Block55296.hc1686513, hpExp := Block55296.hpExp686513, ht := by decide },
  { original := ⟨55340, by norm_num⟩, p := 686551, hp := Block55296.hp686551, r := 602800, t := 588140, hrt := by decide, hc1 := Block55296.hc1686551, hpExp := Block55296.hpExp686551, ht := by decide },
  { original := ⟨55341, by norm_num⟩, p := 686669, hp := Block55296.hp686669, r := 608556, t := 546600, hrt := by decide, hc1 := Block55296.hc1686669, hpExp := Block55296.hpExp686669, ht := by decide },
  { original := ⟨55342, by norm_num⟩, p := 686671, hp := Block55296.hp686671, r := 96784, t := 581196, hrt := by decide, hc1 := Block55296.hc1686671, hpExp := Block55296.hpExp686671, ht := by decide },
  { original := ⟨55343, by norm_num⟩, p := 686671, hp := Block55296.hp686671, r := 308432, t := 289069, hrt := by decide, hc1 := Block55296.hc1686671, hpExp := Block55296.hpExp686671, ht := by decide },
  { original := ⟨55344, by norm_num⟩, p := 686671, hp := Block55296.hp686671, r := 379431, t := 503077, hrt := by decide, hc1 := Block55296.hc1686671, hpExp := Block55296.hpExp686671, ht := by decide },
  { original := ⟨55345, by norm_num⟩, p := 686729, hp := Block55296.hp686729, r := 56725, t := 44727, hrt := by decide, hc1 := Block55296.hc1686729, hpExp := Block55296.hpExp686729, ht := by decide },
  { original := ⟨55346, by norm_num⟩, p := 686729, hp := Block55296.hp686729, r := 559333, t := 343858, hrt := by decide, hc1 := Block55296.hc1686729, hpExp := Block55296.hpExp686729, ht := by decide },
  { original := ⟨55347, by norm_num⟩, p := 686729, hp := Block55296.hp686729, r := 641049, t := 298144, hrt := by decide, hc1 := Block55296.hc1686729, hpExp := Block55296.hpExp686729, ht := by decide },
  { original := ⟨55348, by norm_num⟩, p := 686731, hp := Block55296.hp686731, r := 651269, t := 94054, hrt := by decide, hc1 := Block55296.hc1686731, hpExp := Block55296.hpExp686731, ht := by decide },
  { original := ⟨55349, by norm_num⟩, p := 686761, hp := Block55296.hp686761, r := 74536, t := 410745, hrt := by decide, hc1 := Block55296.hc1686761, hpExp := Block55296.hpExp686761, ht := by decide },
  { original := ⟨55350, by norm_num⟩, p := 686773, hp := Block55296.hp686773, r := 289541, t := 58040, hrt := by decide, hc1 := Block55296.hc1686773, hpExp := Block55296.hpExp686773, ht := by decide },
  { original := ⟨55351, by norm_num⟩, p := 686789, hp := Block55296.hp686789, r := 78455, t := 244237, hrt := by decide, hc1 := Block55296.hc1686789, hpExp := Block55296.hpExp686789, ht := by decide },
  { original := ⟨55352, by norm_num⟩, p := 686789, hp := Block55296.hp686789, r := 183630, t := 222494, hrt := by decide, hc1 := Block55296.hc1686789, hpExp := Block55296.hpExp686789, ht := by decide },
  { original := ⟨55353, by norm_num⟩, p := 686789, hp := Block55296.hp686789, r := 330478, t := 220058, hrt := by decide, hc1 := Block55296.hc1686789, hpExp := Block55296.hpExp686789, ht := by decide },
  { original := ⟨55354, by norm_num⟩, p := 686801, hp := Block55296.hp686801, r := 617424, t := 499158, hrt := by decide, hc1 := Block55296.hc1686801, hpExp := Block55296.hpExp686801, ht := by decide },
  { original := ⟨55355, by norm_num⟩, p := 686837, hp := Block55296.hp686837, r := 86879, t := 670196, hrt := by decide, hc1 := Block55296.hc1686837, hpExp := Block55296.hpExp686837, ht := by decide },
  { original := ⟨55356, by norm_num⟩, p := 686843, hp := Block55296.hp686843, r := 357814, t := 612642, hrt := by decide, hc1 := Block55296.hc1686843, hpExp := Block55296.hpExp686843, ht := by decide },
  { original := ⟨55357, by norm_num⟩, p := 686863, hp := Block55296.hp686863, r := 64799, t := 288433, hrt := by decide, hc1 := Block55296.hc1686863, hpExp := Block55296.hpExp686863, ht := by decide },
  { original := ⟨55358, by norm_num⟩, p := 686879, hp := Block55296.hp686879, r := 602548, t := 447110, hrt := by decide, hc1 := Block55296.hc1686879, hpExp := Block55296.hpExp686879, ht := by decide },
  { original := ⟨55359, by norm_num⟩, p := 686891, hp := Block55296.hp686891, r := 532954, t := 48496, hrt := by decide, hc1 := Block55296.hc1686891, hpExp := Block55296.hpExp686891, ht := by decide },
  { original := ⟨55360, by norm_num⟩, p := 686893, hp := Block55296.hp686893, r := 16784, t := 61076, hrt := by decide, hc1 := Block55296.hc1686893, hpExp := Block55296.hpExp686893, ht := by decide },
  { original := ⟨55361, by norm_num⟩, p := 686897, hp := Block55296.hp686897, r := 252452, t := 96408, hrt := by decide, hc1 := Block55296.hc1686897, hpExp := Block55296.hpExp686897, ht := by decide },
  { original := ⟨55362, by norm_num⟩, p := 686911, hp := Block55296.hp686911, r := 231083, t := 293553, hrt := by decide, hc1 := Block55296.hc1686911, hpExp := Block55296.hpExp686911, ht := by decide },
  { original := ⟨55363, by norm_num⟩, p := 686969, hp := Block55296.hp686969, r := 591782, t := 250777, hrt := by decide, hc1 := Block55296.hc1686969, hpExp := Block55296.hpExp686969, ht := by decide },
  { original := ⟨55364, by norm_num⟩, p := 686971, hp := Block55296.hp686971, r := 164730, t := 126313, hrt := by decide, hc1 := Block55296.hc1686971, hpExp := Block55296.hpExp686971, ht := by decide },
  { original := ⟨55365, by norm_num⟩, p := 686977, hp := Block55296.hp686977, r := 170713, t := 669057, hrt := by decide, hc1 := Block55296.hc1686977, hpExp := Block55296.hpExp686977, ht := by decide },
  { original := ⟨55366, by norm_num⟩, p := 686977, hp := Block55296.hp686977, r := 467419, t := 223381, hrt := by decide, hc1 := Block55296.hc1686977, hpExp := Block55296.hpExp686977, ht := by decide },
  { original := ⟨55367, by norm_num⟩, p := 686977, hp := Block55296.hp686977, r := 618117, t := 481516, hrt := by decide, hc1 := Block55296.hc1686977, hpExp := Block55296.hpExp686977, ht := by decide },
  { original := ⟨55368, by norm_num⟩, p := 686993, hp := Block55296.hp686993, r := 365045, t := 622515, hrt := by decide, hc1 := Block55296.hc1686993, hpExp := Block55296.hpExp686993, ht := by decide },
  { original := ⟨55369, by norm_num⟩, p := 687013, hp := Block55296.hp687013, r := 78403, t := 42453, hrt := by decide, hc1 := Block55296.hc1687013, hpExp := Block55296.hpExp687013, ht := by decide },
  { original := ⟨55370, by norm_num⟩, p := 687013, hp := Block55296.hp687013, r := 300771, t := 401054, hrt := by decide, hc1 := Block55296.hc1687013, hpExp := Block55296.hpExp687013, ht := by decide },
  { original := ⟨55371, by norm_num⟩, p := 687013, hp := Block55296.hp687013, r := 415597, t := 243506, hrt := by decide, hc1 := Block55296.hc1687013, hpExp := Block55296.hpExp687013, ht := by decide },
  { original := ⟨55372, by norm_num⟩, p := 687017, hp := Block55296.hp687017, r := 40279, t := 375067, hrt := by decide, hc1 := Block55296.hc1687017, hpExp := Block55296.hpExp687017, ht := by decide },
  { original := ⟨55373, by norm_num⟩, p := 687017, hp := Block55296.hp687017, r := 552149, t := 197386, hrt := by decide, hc1 := Block55296.hc1687017, hpExp := Block55296.hpExp687017, ht := by decide },
  { original := ⟨55374, by norm_num⟩, p := 687017, hp := Block55296.hp687017, r := 627437, t := 114564, hrt := by decide, hc1 := Block55296.hc1687017, hpExp := Block55296.hpExp687017, ht := by decide },
  { original := ⟨55375, by norm_num⟩, p := 687023, hp := Block55296.hp687023, r := 374058, t := 365060, hrt := by decide, hc1 := Block55296.hc1687023, hpExp := Block55296.hpExp687023, ht := by decide },
  { original := ⟨55376, by norm_num⟩, p := 687031, hp := Block55296.hp687031, r := 112107, t := 357260, hrt := by decide, hc1 := Block55296.hc1687031, hpExp := Block55296.hpExp687031, ht := by decide },
  { original := ⟨55377, by norm_num⟩, p := 687031, hp := Block55296.hp687031, r := 416965, t := 314276, hrt := by decide, hc1 := Block55296.hc1687031, hpExp := Block55296.hpExp687031, ht := by decide },
  { original := ⟨55378, by norm_num⟩, p := 687031, hp := Block55296.hp687031, r := 549513, t := 15495, hrt := by decide, hc1 := Block55296.hc1687031, hpExp := Block55296.hpExp687031, ht := by decide },
  { original := ⟨55379, by norm_num⟩, p := 687041, hp := Block55296.hp687041, r := 274601, t := 530556, hrt := by decide, hc1 := Block55296.hc1687041, hpExp := Block55296.hpExp687041, ht := by decide },
  { original := ⟨55380, by norm_num⟩, p := 687041, hp := Block55296.hp687041, r := 434375, t := 569355, hrt := by decide, hc1 := Block55296.hc1687041, hpExp := Block55296.hpExp687041, ht := by decide },
  { original := ⟨55381, by norm_num⟩, p := 687041, hp := Block55296.hp687041, r := 671248, t := 274171, hrt := by decide, hc1 := Block55296.hc1687041, hpExp := Block55296.hpExp687041, ht := by decide },
  { original := ⟨55382, by norm_num⟩, p := 687061, hp := Block55296.hp687061, r := 673880, t := 196182, hrt := by decide, hc1 := Block55296.hc1687061, hpExp := Block55296.hpExp687061, ht := by decide },
  { original := ⟨55383, by norm_num⟩, p := 687083, hp := Block55296.hp687083, r := 256130, t := 396932, hrt := by decide, hc1 := Block55296.hc1687083, hpExp := Block55296.hpExp687083, ht := by decide },
  { original := ⟨55384, by norm_num⟩, p := 687107, hp := Block55296.hp687107, r := 457782, t := 283828, hrt := by decide, hc1 := Block55296.hc1687107, hpExp := Block55296.hpExp687107, ht := by decide },
  { original := ⟨55385, by norm_num⟩, p := 687107, hp := Block55296.hp687107, r := 671684, t := 327438, hrt := by decide, hc1 := Block55296.hc1687107, hpExp := Block55296.hpExp687107, ht := by decide },
  { original := ⟨55386, by norm_num⟩, p := 687107, hp := Block55296.hp687107, r := 671807, t := 75841, hrt := by decide, hc1 := Block55296.hc1687107, hpExp := Block55296.hpExp687107, ht := by decide },
  { original := ⟨55387, by norm_num⟩, p := 687131, hp := Block55296.hp687131, r := 618061, t := 605105, hrt := by decide, hc1 := Block55296.hc1687131, hpExp := Block55296.hpExp687131, ht := by decide },
  { original := ⟨55388, by norm_num⟩, p := 687151, hp := Block55296.hp687151, r := 36087, t := 405457, hrt := by decide, hc1 := Block55296.hc1687151, hpExp := Block55296.hpExp687151, ht := by decide },
  { original := ⟨55389, by norm_num⟩, p := 687151, hp := Block55296.hp687151, r := 91719, t := 480876, hrt := by decide, hc1 := Block55296.hc1687151, hpExp := Block55296.hpExp687151, ht := by decide },
  { original := ⟨55390, by norm_num⟩, p := 687151, hp := Block55296.hp687151, r := 327526, t := 487969, hrt := by decide, hc1 := Block55296.hc1687151, hpExp := Block55296.hpExp687151, ht := by decide },
  { original := ⟨55391, by norm_num⟩, p := 687179, hp := Block55296.hp687179, r := 46746, t := 71714, hrt := by decide, hc1 := Block55296.hc1687179, hpExp := Block55296.hpExp687179, ht := by decide },
  { original := ⟨55392, by norm_num⟩, p := 687223, hp := Block55296.hp687223, r := 316824, t := 23061, hrt := by decide, hc1 := Block55296.hc1687223, hpExp := Block55296.hpExp687223, ht := by decide },
  { original := ⟨55393, by norm_num⟩, p := 687233, hp := Block55296.hp687233, r := 318801, t := 131554, hrt := by decide, hc1 := Block55296.hc1687233, hpExp := Block55296.hpExp687233, ht := by decide },
  { original := ⟨55394, by norm_num⟩, p := 687277, hp := Block55296.hp687277, r := 30174, t := 338508, hrt := by decide, hc1 := Block55296.hc1687277, hpExp := Block55296.hpExp687277, ht := by decide },
  { original := ⟨55395, by norm_num⟩, p := 687299, hp := Block55296.hp687299, r := 16044, t := 382991, hrt := by decide, hc1 := Block55296.hc1687299, hpExp := Block55296.hpExp687299, ht := by decide },
  { original := ⟨55396, by norm_num⟩, p := 687299, hp := Block55296.hp687299, r := 186607, t := 633941, hrt := by decide, hc1 := Block55296.hc1687299, hpExp := Block55296.hpExp687299, ht := by decide },
  { original := ⟨55397, by norm_num⟩, p := 687299, hp := Block55296.hp687299, r := 581851, t := 357666, hrt := by decide, hc1 := Block55296.hc1687299, hpExp := Block55296.hpExp687299, ht := by decide },
  { original := ⟨55398, by norm_num⟩, p := 687307, hp := Block55296.hp687307, r := 337013, t := 586279, hrt := by decide, hc1 := Block55296.hc1687307, hpExp := Block55296.hpExp687307, ht := by decide },
  { original := ⟨55399, by norm_num⟩, p := 687311, hp := Block55296.hp687311, r := 238673, t := 49807, hrt := by decide, hc1 := Block55296.hc1687311, hpExp := Block55296.hpExp687311, ht := by decide },
  { original := ⟨55400, by norm_num⟩, p := 687331, hp := Block55296.hp687331, r := 531428, t := 659544, hrt := by decide, hc1 := Block55296.hc1687331, hpExp := Block55296.hpExp687331, ht := by decide },
  { original := ⟨55401, by norm_num⟩, p := 687341, hp := Block55296.hp687341, r := 145452, t := 446955, hrt := by decide, hc1 := Block55296.hc1687341, hpExp := Block55296.hpExp687341, ht := by decide },
  { original := ⟨55402, by norm_num⟩, p := 687359, hp := Block55296.hp687359, r := 371822, t := 415074, hrt := by decide, hc1 := Block55296.hc1687359, hpExp := Block55296.hpExp687359, ht := by decide },
  { original := ⟨55403, by norm_num⟩, p := 687383, hp := Block55296.hp687383, r := 204437, t := 61812, hrt := by decide, hc1 := Block55296.hc1687383, hpExp := Block55296.hpExp687383, ht := by decide },
  { original := ⟨55404, by norm_num⟩, p := 687383, hp := Block55296.hp687383, r := 406323, t := 192948, hrt := by decide, hc1 := Block55296.hc1687383, hpExp := Block55296.hpExp687383, ht := by decide },
  { original := ⟨55405, by norm_num⟩, p := 687383, hp := Block55296.hp687383, r := 493646, t := 432623, hrt := by decide, hc1 := Block55296.hc1687383, hpExp := Block55296.hpExp687383, ht := by decide },
  { original := ⟨55406, by norm_num⟩, p := 687397, hp := Block55296.hp687397, r := 570598, t := 388978, hrt := by decide, hc1 := Block55296.hc1687397, hpExp := Block55296.hpExp687397, ht := by decide },
  { original := ⟨55407, by norm_num⟩, p := 687413, hp := Block55296.hp687413, r := 179761, t := 652815, hrt := by decide, hc1 := Block55296.hc1687413, hpExp := Block55296.hpExp687413, ht := by decide },
  { original := ⟨55408, by norm_num⟩, p := 687431, hp := Block55296.hp687431, r := 162414, t := 99754, hrt := by decide, hc1 := Block55296.hc1687431, hpExp := Block55296.hpExp687431, ht := by decide },
  { original := ⟨55409, by norm_num⟩, p := 687433, hp := Block55296.hp687433, r := 670555, t := 222954, hrt := by decide, hc1 := Block55296.hc1687433, hpExp := Block55296.hpExp687433, ht := by decide },
  { original := ⟨55410, by norm_num⟩, p := 687443, hp := Block55296.hp687443, r := 206383, t := 459969, hrt := by decide, hc1 := Block55296.hc1687443, hpExp := Block55296.hpExp687443, ht := by decide },
  { original := ⟨55411, by norm_num⟩, p := 687443, hp := Block55296.hp687443, r := 369548, t := 243484, hrt := by decide, hc1 := Block55296.hc1687443, hpExp := Block55296.hpExp687443, ht := by decide },
  { original := ⟨55412, by norm_num⟩, p := 687443, hp := Block55296.hp687443, r := 507240, t := 671433, hrt := by decide, hc1 := Block55296.hc1687443, hpExp := Block55296.hpExp687443, ht := by decide },
  { original := ⟨55413, by norm_num⟩, p := 687461, hp := Block55296.hp687461, r := 51293, t := 76391, hrt := by decide, hc1 := Block55296.hc1687461, hpExp := Block55296.hpExp687461, ht := by decide },
  { original := ⟨55414, by norm_num⟩, p := 687461, hp := Block55296.hp687461, r := 188642, t := 392545, hrt := by decide, hc1 := Block55296.hc1687461, hpExp := Block55296.hpExp687461, ht := by decide },
  { original := ⟨55415, by norm_num⟩, p := 687461, hp := Block55296.hp687461, r := 504377, t := 218525, hrt := by decide, hc1 := Block55296.hc1687461, hpExp := Block55296.hpExp687461, ht := by decide },
  { original := ⟨55416, by norm_num⟩, p := 687473, hp := Block55296.hp687473, r := 321192, t := 11301, hrt := by decide, hc1 := Block55296.hc1687473, hpExp := Block55296.hpExp687473, ht := by decide },
  { original := ⟨55417, by norm_num⟩, p := 687499, hp := Block55296.hp687499, r := 43613, t := 408596, hrt := by decide, hc1 := Block55296.hc1687499, hpExp := Block55296.hpExp687499, ht := by decide },
  { original := ⟨55418, by norm_num⟩, p := 687499, hp := Block55296.hp687499, r := 263242, t := 500724, hrt := by decide, hc1 := Block55296.hc1687499, hpExp := Block55296.hpExp687499, ht := by decide },
  { original := ⟨55419, by norm_num⟩, p := 687499, hp := Block55296.hp687499, r := 350509, t := 465678, hrt := by decide, hc1 := Block55296.hc1687499, hpExp := Block55296.hpExp687499, ht := by decide },
  { original := ⟨55420, by norm_num⟩, p := 687517, hp := Block55296.hp687517, r := 530279, t := 159678, hrt := by decide, hc1 := Block55296.hc1687517, hpExp := Block55296.hpExp687517, ht := by decide },
  { original := ⟨55421, by norm_num⟩, p := 687541, hp := Block55296.hp687541, r := 254289, t := 462241, hrt := by decide, hc1 := Block55296.hc1687541, hpExp := Block55296.hpExp687541, ht := by decide },
  { original := ⟨55422, by norm_num⟩, p := 687551, hp := Block55296.hp687551, r := 148804, t := 685879, hrt := by decide, hc1 := Block55296.hc1687551, hpExp := Block55296.hpExp687551, ht := by decide },
  { original := ⟨55423, by norm_num⟩, p := 687559, hp := Block55296.hp687559, r := 391263, t := 231129, hrt := by decide, hc1 := Block55296.hc1687559, hpExp := Block55296.hpExp687559, ht := by decide },
  { original := ⟨55424, by norm_num⟩, p := 687581, hp := Block55296.hp687581, r := 663218, t := 431405, hrt := by decide, hc1 := Block55296.hc1687581, hpExp := Block55296.hpExp687581, ht := by decide },
  { original := ⟨55425, by norm_num⟩, p := 687593, hp := Block55296.hp687593, r := 298754, t := 220681, hrt := by decide, hc1 := Block55296.hc1687593, hpExp := Block55296.hpExp687593, ht := by decide },
  { original := ⟨55426, by norm_num⟩, p := 687637, hp := Block55296.hp687637, r := 232307, t := 141964, hrt := by decide, hc1 := Block55296.hc1687637, hpExp := Block55296.hpExp687637, ht := by decide },
  { original := ⟨55427, by norm_num⟩, p := 687637, hp := Block55296.hp687637, r := 441344, t := 368223, hrt := by decide, hc1 := Block55296.hc1687637, hpExp := Block55296.hpExp687637, ht := by decide },
  { original := ⟨55428, by norm_num⟩, p := 687637, hp := Block55296.hp687637, r := 498940, t := 177450, hrt := by decide, hc1 := Block55296.hc1687637, hpExp := Block55296.hpExp687637, ht := by decide },
  { original := ⟨55429, by norm_num⟩, p := 687641, hp := Block55296.hp687641, r := 42666, t := 337012, hrt := by decide, hc1 := Block55296.hc1687641, hpExp := Block55296.hpExp687641, ht := by decide },
  { original := ⟨55430, by norm_num⟩, p := 687647, hp := Block55296.hp687647, r := 214658, t := 122361, hrt := by decide, hc1 := Block55296.hc1687647, hpExp := Block55296.hpExp687647, ht := by decide },
  { original := ⟨55431, by norm_num⟩, p := 687679, hp := Block55296.hp687679, r := 379015, t := 554514, hrt := by decide, hc1 := Block55296.hc1687679, hpExp := Block55296.hpExp687679, ht := by decide },
  { original := ⟨55432, by norm_num⟩, p := 687679, hp := Block55296.hp687679, r := 531399, t := 49195, hrt := by decide, hc1 := Block55296.hc1687679, hpExp := Block55296.hpExp687679, ht := by decide },
  { original := ⟨55433, by norm_num⟩, p := 687679, hp := Block55296.hp687679, r := 596961, t := 83970, hrt := by decide, hc1 := Block55296.hc1687679, hpExp := Block55296.hpExp687679, ht := by decide },
  { original := ⟨55434, by norm_num⟩, p := 687683, hp := Block55296.hp687683, r := 293015, t := 7008, hrt := by decide, hc1 := Block55296.hc1687683, hpExp := Block55296.hpExp687683, ht := by decide },
  { original := ⟨55435, by norm_num⟩, p := 687691, hp := Block55296.hp687691, r := 30057, t := 415568, hrt := by decide, hc1 := Block55296.hc1687691, hpExp := Block55296.hpExp687691, ht := by decide },
  { original := ⟨55436, by norm_num⟩, p := 687707, hp := Block55296.hp687707, r := 154145, t := 657654, hrt := by decide, hc1 := Block55296.hc1687707, hpExp := Block55296.hpExp687707, ht := by decide },
  { original := ⟨55437, by norm_num⟩, p := 687721, hp := Block55296.hp687721, r := 581502, t := 575531, hrt := by decide, hc1 := Block55296.hc1687721, hpExp := Block55296.hpExp687721, ht := by decide },
  { original := ⟨55438, by norm_num⟩, p := 687737, hp := Block55296.hp687737, r := 182271, t := 327099, hrt := by decide, hc1 := Block55296.hc1687737, hpExp := Block55296.hpExp687737, ht := by decide },
  { original := ⟨55439, by norm_num⟩, p := 687749, hp := Block55296.hp687749, r := 515694, t := 480289, hrt := by decide, hc1 := Block55296.hc1687749, hpExp := Block55296.hpExp687749, ht := by decide },
  { original := ⟨55440, by norm_num⟩, p := 687767, hp := Block55296.hp687767, r := 622545, t := 629204, hrt := by decide, hc1 := Block55296.hc1687767, hpExp := Block55296.hpExp687767, ht := by decide },
  { original := ⟨55441, by norm_num⟩, p := 687779, hp := Block55296.hp687779, r := 126835, t := 600909, hrt := by decide, hc1 := Block55296.hc1687779, hpExp := Block55296.hpExp687779, ht := by decide },
  { original := ⟨55442, by norm_num⟩, p := 687779, hp := Block55296.hp687779, r := 177086, t := 79036, hrt := by decide, hc1 := Block55296.hc1687779, hpExp := Block55296.hpExp687779, ht := by decide },
  { original := ⟨55443, by norm_num⟩, p := 687779, hp := Block55296.hp687779, r := 652220, t := 7834, hrt := by decide, hc1 := Block55296.hc1687779, hpExp := Block55296.hpExp687779, ht := by decide },
  { original := ⟨55444, by norm_num⟩, p := 687809, hp := Block55296.hp687809, r := 308071, t := 390209, hrt := by decide, hc1 := Block55296.hc1687809, hpExp := Block55296.hpExp687809, ht := by decide },
  { original := ⟨55445, by norm_num⟩, p := 687823, hp := Block55296.hp687823, r := 127914, t := 105888, hrt := by decide, hc1 := Block55296.hc1687823, hpExp := Block55296.hpExp687823, ht := by decide },
  { original := ⟨55446, by norm_num⟩, p := 687823, hp := Block55296.hp687823, r := 128616, t := 538225, hrt := by decide, hc1 := Block55296.hc1687823, hpExp := Block55296.hpExp687823, ht := by decide },
  { original := ⟨55447, by norm_num⟩, p := 687823, hp := Block55296.hp687823, r := 130314, t := 43710, hrt := by decide, hc1 := Block55296.hc1687823, hpExp := Block55296.hpExp687823, ht := by decide },
  { original := ⟨55448, by norm_num⟩, p := 687839, hp := Block55296.hp687839, r := 6119, t := 195596, hrt := by decide, hc1 := Block55296.hc1687839, hpExp := Block55296.hpExp687839, ht := by decide },
  { original := ⟨55449, by norm_num⟩, p := 687847, hp := Block55296.hp687847, r := 89689, t := 660493, hrt := by decide, hc1 := Block55296.hc1687847, hpExp := Block55296.hpExp687847, ht := by decide },
  { original := ⟨55450, by norm_num⟩, p := 687847, hp := Block55296.hp687847, r := 177164, t := 415422, hrt := by decide, hc1 := Block55296.hc1687847, hpExp := Block55296.hpExp687847, ht := by decide },
  { original := ⟨55451, by norm_num⟩, p := 687847, hp := Block55296.hp687847, r := 664357, t := 299779, hrt := by decide, hc1 := Block55296.hc1687847, hpExp := Block55296.hpExp687847, ht := by decide },
  { original := ⟨55452, by norm_num⟩, p := 687893, hp := Block55296.hp687893, r := 169143, t := 17354, hrt := by decide, hc1 := Block55296.hc1687893, hpExp := Block55296.hpExp687893, ht := by decide },
  { original := ⟨55453, by norm_num⟩, p := 687893, hp := Block55296.hp687893, r := 237788, t := 155586, hrt := by decide, hc1 := Block55296.hc1687893, hpExp := Block55296.hpExp687893, ht := by decide },
  { original := ⟨55454, by norm_num⟩, p := 687893, hp := Block55296.hp687893, r := 574381, t := 514953, hrt := by decide, hc1 := Block55296.hc1687893, hpExp := Block55296.hpExp687893, ht := by decide },
  { original := ⟨55455, by norm_num⟩, p := 687901, hp := Block55296.hp687901, r := 481582, t := 426935, hrt := by decide, hc1 := Block55296.hc1687901, hpExp := Block55296.hpExp687901, ht := by decide },
  { original := ⟨55456, by norm_num⟩, p := 687917, hp := Block55296.hp687917, r := 473021, t := 85026, hrt := by decide, hc1 := Block55296.hc1687917, hpExp := Block55296.hpExp687917, ht := by decide },
  { original := ⟨55457, by norm_num⟩, p := 687923, hp := Block55296.hp687923, r := 657726, t := 445855, hrt := by decide, hc1 := Block55296.hc1687923, hpExp := Block55296.hpExp687923, ht := by decide },
  { original := ⟨55458, by norm_num⟩, p := 687931, hp := Block55296.hp687931, r := 70164, t := 525674, hrt := by decide, hc1 := Block55296.hc1687931, hpExp := Block55296.hpExp687931, ht := by decide },
  { original := ⟨55459, by norm_num⟩, p := 687931, hp := Block55296.hp687931, r := 74570, t := 597078, hrt := by decide, hc1 := Block55296.hc1687931, hpExp := Block55296.hpExp687931, ht := by decide },
  { original := ⟨55460, by norm_num⟩, p := 687931, hp := Block55296.hp687931, r := 674414, t := 253110, hrt := by decide, hc1 := Block55296.hc1687931, hpExp := Block55296.hpExp687931, ht := by decide },
  { original := ⟨55461, by norm_num⟩, p := 687949, hp := Block55296.hp687949, r := 332690, t := 489919, hrt := by decide, hc1 := Block55296.hc1687949, hpExp := Block55296.hpExp687949, ht := by decide },
  { original := ⟨55462, by norm_num⟩, p := 687961, hp := Block55296.hp687961, r := 83762, t := 255689, hrt := by decide, hc1 := Block55296.hc1687961, hpExp := Block55296.hpExp687961, ht := by decide },
  { original := ⟨55463, by norm_num⟩, p := 688003, hp := Block55296.hp688003, r := 398802, t := 181634, hrt := by decide, hc1 := Block55296.hc1688003, hpExp := Block55296.hpExp688003, ht := by decide },
  { original := ⟨55464, by norm_num⟩, p := 688013, hp := Block55296.hp688013, r := 407514, t := 671424, hrt := by decide, hc1 := Block55296.hc1688013, hpExp := Block55296.hpExp688013, ht := by decide },
  { original := ⟨55465, by norm_num⟩, p := 688027, hp := Block55296.hp688027, r := 238075, t := 623738, hrt := by decide, hc1 := Block55296.hc1688027, hpExp := Block55296.hpExp688027, ht := by decide },
  { original := ⟨55466, by norm_num⟩, p := 688027, hp := Block55296.hp688027, r := 272907, t := 394111, hrt := by decide, hc1 := Block55296.hc1688027, hpExp := Block55296.hpExp688027, ht := by decide },
  { original := ⟨55467, by norm_num⟩, p := 688027, hp := Block55296.hp688027, r := 391598, t := 358205, hrt := by decide, hc1 := Block55296.hc1688027, hpExp := Block55296.hpExp688027, ht := by decide },
  { original := ⟨55468, by norm_num⟩, p := 688063, hp := Block55296.hp688063, r := 427307, t := 34907, hrt := by decide, hc1 := Block55296.hc1688063, hpExp := Block55296.hpExp688063, ht := by decide },
  { original := ⟨55469, by norm_num⟩, p := 688067, hp := Block55296.hp688067, r := 564926, t := 201436, hrt := by decide, hc1 := Block55296.hc1688067, hpExp := Block55296.hpExp688067, ht := by decide },
  { original := ⟨55470, by norm_num⟩, p := 688073, hp := Block55296.hp688073, r := 677081, t := 351352, hrt := by decide, hc1 := Block55296.hc1688073, hpExp := Block55296.hpExp688073, ht := by decide },
  { original := ⟨55471, by norm_num⟩, p := 688097, hp := Block55296.hp688097, r := 85941, t := 568459, hrt := by decide, hc1 := Block55296.hc1688097, hpExp := Block55296.hpExp688097, ht := by decide },
  { original := ⟨55472, by norm_num⟩, p := 688097, hp := Block55296.hp688097, r := 199126, t := 106552, hrt := by decide, hc1 := Block55296.hc1688097, hpExp := Block55296.hpExp688097, ht := by decide },
  { original := ⟨55473, by norm_num⟩, p := 688097, hp := Block55296.hp688097, r := 396060, t := 13086, hrt := by decide, hc1 := Block55296.hc1688097, hpExp := Block55296.hpExp688097, ht := by decide },
  { original := ⟨55474, by norm_num⟩, p := 688133, hp := Block55296.hp688133, r := 593296, t := 57711, hrt := by decide, hc1 := Block55296.hc1688133, hpExp := Block55296.hpExp688133, ht := by decide },
  { original := ⟨55475, by norm_num⟩, p := 688139, hp := Block55296.hp688139, r := 106411, t := 398713, hrt := by decide, hc1 := Block55296.hc1688139, hpExp := Block55296.hpExp688139, ht := by decide },
  { original := ⟨55476, by norm_num⟩, p := 688147, hp := Block55296.hp688147, r := 430625, t := 74414, hrt := by decide, hc1 := Block55296.hc1688147, hpExp := Block55296.hpExp688147, ht := by decide },
  { original := ⟨55477, by norm_num⟩, p := 688159, hp := Block55296.hp688159, r := 587138, t := 173483, hrt := by decide, hc1 := Block55296.hc1688159, hpExp := Block55296.hpExp688159, ht := by decide },
  { original := ⟨55478, by norm_num⟩, p := 688201, hp := Block55296.hp688201, r := 233531, t := 175607, hrt := by decide, hc1 := Block55296.hc1688201, hpExp := Block55296.hpExp688201, ht := by decide },
  { original := ⟨55479, by norm_num⟩, p := 688201, hp := Block55296.hp688201, r := 326996, t := 306899, hrt := by decide, hc1 := Block55296.hc1688201, hpExp := Block55296.hpExp688201, ht := by decide },
  { original := ⟨55480, by norm_num⟩, p := 688201, hp := Block55296.hp688201, r := 463090, t := 205695, hrt := by decide, hc1 := Block55296.hc1688201, hpExp := Block55296.hpExp688201, ht := by decide },
  { original := ⟨55481, by norm_num⟩, p := 688217, hp := Block55296.hp688217, r := 87687, t := 687633, hrt := by decide, hc1 := Block55296.hc1688217, hpExp := Block55296.hpExp688217, ht := by decide },
  { original := ⟨55482, by norm_num⟩, p := 688249, hp := Block55296.hp688249, r := 69689, t := 450350, hrt := by decide, hc1 := Block55296.hc1688249, hpExp := Block55296.hpExp688249, ht := by decide },
  { original := ⟨55483, by norm_num⟩, p := 688249, hp := Block55296.hp688249, r := 233822, t := 549857, hrt := by decide, hc1 := Block55296.hc1688249, hpExp := Block55296.hpExp688249, ht := by decide },
  { original := ⟨55484, by norm_num⟩, p := 688249, hp := Block55296.hp688249, r := 458619, t := 376291, hrt := by decide, hc1 := Block55296.hc1688249, hpExp := Block55296.hpExp688249, ht := by decide },
  { original := ⟨55485, by norm_num⟩, p := 688253, hp := Block55296.hp688253, r := 15576, t := 224125, hrt := by decide, hc1 := Block55296.hc1688253, hpExp := Block55296.hpExp688253, ht := by decide },
  { original := ⟨55486, by norm_num⟩, p := 688297, hp := Block55296.hp688297, r := 432741, t := 375324, hrt := by decide, hc1 := Block55296.hc1688297, hpExp := Block55296.hpExp688297, ht := by decide },
  { original := ⟨55487, by norm_num⟩, p := 688309, hp := Block55296.hp688309, r := 104882, t := 114765, hrt := by decide, hc1 := Block55296.hc1688309, hpExp := Block55296.hpExp688309, ht := by decide },
  { original := ⟨55488, by norm_num⟩, p := 688357, hp := Block55296.hp688357, r := 334144, t := 165576, hrt := by decide, hc1 := Block55296.hc1688357, hpExp := Block55296.hpExp688357, ht := by decide },
  { original := ⟨55489, by norm_num⟩, p := 688433, hp := Block55296.hp688433, r := 167448, t := 154147, hrt := by decide, hc1 := Block55296.hc1688433, hpExp := Block55296.hpExp688433, ht := by decide },
  { original := ⟨55490, by norm_num⟩, p := 688433, hp := Block55296.hp688433, r := 201224, t := 635356, hrt := by decide, hc1 := Block55296.hc1688433, hpExp := Block55296.hpExp688433, ht := by decide },
  { original := ⟨55491, by norm_num⟩, p := 688433, hp := Block55296.hp688433, r := 297868, t := 587363, hrt := by decide, hc1 := Block55296.hc1688433, hpExp := Block55296.hpExp688433, ht := by decide },
  { original := ⟨55492, by norm_num⟩, p := 688447, hp := Block55296.hp688447, r := 122096, t := 34410, hrt := by decide, hc1 := Block55296.hc1688447, hpExp := Block55296.hpExp688447, ht := by decide },
  { original := ⟨55493, by norm_num⟩, p := 688451, hp := Block55296.hp688451, r := 553911, t := 151958, hrt := by decide, hc1 := Block55296.hc1688451, hpExp := Block55296.hpExp688451, ht := by decide },
  { original := ⟨55494, by norm_num⟩, p := 688453, hp := Block55296.hp688453, r := 189112, t := 406824, hrt := by decide, hc1 := Block55296.hc1688453, hpExp := Block55296.hpExp688453, ht := by decide },
  { original := ⟨55495, by norm_num⟩, p := 688477, hp := Block55296.hp688477, r := 469679, t := 582961, hrt := by decide, hc1 := Block55296.hc1688477, hpExp := Block55296.hpExp688477, ht := by decide },
  { original := ⟨55496, by norm_num⟩, p := 688511, hp := Block55296.hp688511, r := 473547, t := 496145, hrt := by decide, hc1 := Block55296.hc1688511, hpExp := Block55296.hpExp688511, ht := by decide },
  { original := ⟨55497, by norm_num⟩, p := 688531, hp := Block55296.hp688531, r := 539532, t := 303114, hrt := by decide, hc1 := Block55296.hc1688531, hpExp := Block55296.hpExp688531, ht := by decide },
  { original := ⟨55498, by norm_num⟩, p := 688543, hp := Block55296.hp688543, r := 631943, t := 395332, hrt := by decide, hc1 := Block55296.hc1688543, hpExp := Block55296.hpExp688543, ht := by decide },
  { original := ⟨55499, by norm_num⟩, p := 688561, hp := Block55296.hp688561, r := 179473, t := 613814, hrt := by decide, hc1 := Block55296.hc1688561, hpExp := Block55296.hpExp688561, ht := by decide },
  { original := ⟨55500, by norm_num⟩, p := 688621, hp := Block55296.hp688621, r := 653935, t := 265865, hrt := by decide, hc1 := Block55296.hc1688621, hpExp := Block55296.hpExp688621, ht := by decide },
  { original := ⟨55501, by norm_num⟩, p := 688627, hp := Block55296.hp688627, r := 466749, t := 138231, hrt := by decide, hc1 := Block55296.hc1688627, hpExp := Block55296.hpExp688627, ht := by decide },
  { original := ⟨55502, by norm_num⟩, p := 688637, hp := Block55296.hp688637, r := 659656, t := 214179, hrt := by decide, hc1 := Block55296.hc1688637, hpExp := Block55296.hpExp688637, ht := by decide },
  { original := ⟨55503, by norm_num⟩, p := 688657, hp := Block55296.hp688657, r := 263871, t := 623296, hrt := by decide, hc1 := Block55296.hc1688657, hpExp := Block55296.hpExp688657, ht := by decide },
  { original := ⟨55504, by norm_num⟩, p := 688661, hp := Block55296.hp688661, r := 445451, t := 396226, hrt := by decide, hc1 := Block55296.hc1688661, hpExp := Block55296.hpExp688661, ht := by decide },
  { original := ⟨55505, by norm_num⟩, p := 688669, hp := Block55296.hp688669, r := 346832, t := 644752, hrt := by decide, hc1 := Block55296.hc1688669, hpExp := Block55296.hpExp688669, ht := by decide },
  { original := ⟨55506, by norm_num⟩, p := 688669, hp := Block55296.hp688669, r := 407937, t := 668536, hrt := by decide, hc1 := Block55296.hc1688669, hpExp := Block55296.hpExp688669, ht := by decide },
  { original := ⟨55507, by norm_num⟩, p := 688669, hp := Block55296.hp688669, r := 615791, t := 64050, hrt := by decide, hc1 := Block55296.hc1688669, hpExp := Block55296.hpExp688669, ht := by decide },
  { original := ⟨55508, by norm_num⟩, p := 688679, hp := Block55296.hp688679, r := 329613, t := 141484, hrt := by decide, hc1 := Block55296.hc1688679, hpExp := Block55296.hpExp688679, ht := by decide },
  { original := ⟨55509, by norm_num⟩, p := 688697, hp := Block55296.hp688697, r := 232895, t := 147440, hrt := by decide, hc1 := Block55296.hc1688697, hpExp := Block55296.hpExp688697, ht := by decide },
  { original := ⟨55510, by norm_num⟩, p := 688697, hp := Block55296.hp688697, r := 583210, t := 411818, hrt := by decide, hc1 := Block55296.hc1688697, hpExp := Block55296.hpExp688697, ht := by decide },
  { original := ⟨55511, by norm_num⟩, p := 688697, hp := Block55296.hp688697, r := 585771, t := 129439, hrt := by decide, hc1 := Block55296.hc1688697, hpExp := Block55296.hpExp688697, ht := by decide },
  { original := ⟨55512, by norm_num⟩, p := 688717, hp := Block55296.hp688717, r := 285522, t := 308905, hrt := by decide, hc1 := Block55296.hc1688717, hpExp := Block55296.hpExp688717, ht := by decide },
  { original := ⟨55513, by norm_num⟩, p := 688729, hp := Block55296.hp688729, r := 302557, t := 326521, hrt := by decide, hc1 := Block55296.hc1688729, hpExp := Block55296.hpExp688729, ht := by decide },
  { original := ⟨55514, by norm_num⟩, p := 688733, hp := Block55296.hp688733, r := 578815, t := 597099, hrt := by decide, hc1 := Block55296.hc1688733, hpExp := Block55296.hpExp688733, ht := by decide },
  { original := ⟨55515, by norm_num⟩, p := 688741, hp := Block55296.hp688741, r := 229010, t := 615280, hrt := by decide, hc1 := Block55296.hc1688741, hpExp := Block55296.hpExp688741, ht := by decide },
  { original := ⟨55516, by norm_num⟩, p := 688741, hp := Block55296.hp688741, r := 480427, t := 177886, hrt := by decide, hc1 := Block55296.hc1688741, hpExp := Block55296.hpExp688741, ht := by decide },
  { original := ⟨55517, by norm_num⟩, p := 688741, hp := Block55296.hp688741, r := 635028, t := 584316, hrt := by decide, hc1 := Block55296.hc1688741, hpExp := Block55296.hpExp688741, ht := by decide },
  { original := ⟨55518, by norm_num⟩, p := 688747, hp := Block55296.hp688747, r := 445982, t := 623617, hrt := by decide, hc1 := Block55296.hc1688747, hpExp := Block55296.hpExp688747, ht := by decide },
  { original := ⟨55519, by norm_num⟩, p := 688757, hp := Block55296.hp688757, r := 557475, t := 315500, hrt := by decide, hc1 := Block55296.hc1688757, hpExp := Block55296.hpExp688757, ht := by decide },
  { original := ⟨55520, by norm_num⟩, p := 688763, hp := Block55296.hp688763, r := 486746, t := 227343, hrt := by decide, hc1 := Block55296.hc1688763, hpExp := Block55296.hpExp688763, ht := by decide },
  { original := ⟨55521, by norm_num⟩, p := 688763, hp := Block55296.hp688763, r := 661504, t := 468140, hrt := by decide, hc1 := Block55296.hc1688763, hpExp := Block55296.hpExp688763, ht := by decide },
  { original := ⟨55522, by norm_num⟩, p := 688763, hp := Block55296.hp688763, r := 663575, t := 682043, hrt := by decide, hc1 := Block55296.hc1688763, hpExp := Block55296.hpExp688763, ht := by decide },
  { original := ⟨55523, by norm_num⟩, p := 688783, hp := Block55296.hp688783, r := 40725, t := 161313, hrt := by decide, hc1 := Block55296.hc1688783, hpExp := Block55296.hpExp688783, ht := by decide },
  { original := ⟨55524, by norm_num⟩, p := 688783, hp := Block55296.hp688783, r := 184018, t := 77596, hrt := by decide, hc1 := Block55296.hc1688783, hpExp := Block55296.hpExp688783, ht := by decide },
  { original := ⟨55525, by norm_num⟩, p := 688783, hp := Block55296.hp688783, r := 455510, t := 449874, hrt := by decide, hc1 := Block55296.hc1688783, hpExp := Block55296.hpExp688783, ht := by decide },
  { original := ⟨55526, by norm_num⟩, p := 688799, hp := Block55296.hp688799, r := 508645, t := 463276, hrt := by decide, hc1 := Block55296.hc1688799, hpExp := Block55296.hpExp688799, ht := by decide },
  { original := ⟨55527, by norm_num⟩, p := 688813, hp := Block55296.hp688813, r := 339854, t := 232410, hrt := by decide, hc1 := Block55296.hc1688813, hpExp := Block55296.hpExp688813, ht := by decide },
  { original := ⟨55528, by norm_num⟩, p := 688889, hp := Block55296.hp688889, r := 186924, t := 490341, hrt := by decide, hc1 := Block55296.hc1688889, hpExp := Block55296.hpExp688889, ht := by decide },
  { original := ⟨55529, by norm_num⟩, p := 688889, hp := Block55296.hp688889, r := 222735, t := 522179, hrt := by decide, hc1 := Block55296.hc1688889, hpExp := Block55296.hpExp688889, ht := by decide },
  { original := ⟨55530, by norm_num⟩, p := 688889, hp := Block55296.hp688889, r := 651666, t := 365258, hrt := by decide, hc1 := Block55296.hc1688889, hpExp := Block55296.hpExp688889, ht := by decide },
  { original := ⟨55531, by norm_num⟩, p := 688939, hp := Block55296.hp688939, r := 412378, t := 488380, hrt := by decide, hc1 := Block55296.hc1688939, hpExp := Block55296.hpExp688939, ht := by decide },
  { original := ⟨55532, by norm_num⟩, p := 688957, hp := Block55296.hp688957, r := 272445, t := 2751, hrt := by decide, hc1 := Block55296.hc1688957, hpExp := Block55296.hpExp688957, ht := by decide },
  { original := ⟨55533, by norm_num⟩, p := 688969, hp := Block55296.hp688969, r := 51892, t := 35148, hrt := by decide, hc1 := Block55296.hc1688969, hpExp := Block55296.hpExp688969, ht := by decide },
  { original := ⟨55534, by norm_num⟩, p := 688979, hp := Block55296.hp688979, r := 37329, t := 98031, hrt := by decide, hc1 := Block55296.hc1688979, hpExp := Block55296.hpExp688979, ht := by decide },
  { original := ⟨55535, by norm_num⟩, p := 688999, hp := Block55296.hp688999, r := 4384, t := 366607, hrt := by decide, hc1 := Block55296.hc1688999, hpExp := Block55296.hpExp688999, ht := by decide },
  { original := ⟨55536, by norm_num⟩, p := 688999, hp := Block55296.hp688999, r := 71558, t := 220645, hrt := by decide, hc1 := Block55296.hc1688999, hpExp := Block55296.hpExp688999, ht := by decide },
  { original := ⟨55537, by norm_num⟩, p := 688999, hp := Block55296.hp688999, r := 632955, t := 101747, hrt := by decide, hc1 := Block55296.hc1688999, hpExp := Block55296.hpExp688999, ht := by decide },
  { original := ⟨55538, by norm_num⟩, p := 689033, hp := Block55296.hp689033, r := 277858, t := 586653, hrt := by decide, hc1 := Block55296.hc1689033, hpExp := Block55296.hpExp689033, ht := by decide },
  { original := ⟨55539, by norm_num⟩, p := 689041, hp := Block55296.hp689041, r := 315503, t := 271879, hrt := by decide, hc1 := Block55296.hc1689041, hpExp := Block55296.hpExp689041, ht := by decide },
  { original := ⟨55540, by norm_num⟩, p := 689063, hp := Block55296.hp689063, r := 461260, t := 662363, hrt := by decide, hc1 := Block55296.hc1689063, hpExp := Block55296.hpExp689063, ht := by decide },
  { original := ⟨55541, by norm_num⟩, p := 689071, hp := Block55296.hp689071, r := 455601, t := 168417, hrt := by decide, hc1 := Block55296.hc1689071, hpExp := Block55296.hpExp689071, ht := by decide },
  { original := ⟨55542, by norm_num⟩, p := 689077, hp := Block55296.hp689077, r := 22853, t := 385253, hrt := by decide, hc1 := Block55296.hc1689077, hpExp := Block55296.hpExp689077, ht := by decide },
  { original := ⟨55543, by norm_num⟩, p := 689077, hp := Block55296.hp689077, r := 75128, t := 540801, hrt := by decide, hc1 := Block55296.hc1689077, hpExp := Block55296.hpExp689077, ht := by decide },
  { original := ⟨55544, by norm_num⟩, p := 689077, hp := Block55296.hp689077, r := 685147, t := 452100, hrt := by decide, hc1 := Block55296.hc1689077, hpExp := Block55296.hpExp689077, ht := by decide },
  { original := ⟨55545, by norm_num⟩, p := 689089, hp := Block55296.hp689089, r := 638062, t := 521197, hrt := by decide, hc1 := Block55296.hc1689089, hpExp := Block55296.hpExp689089, ht := by decide },
  { original := ⟨55546, by norm_num⟩, p := 689093, hp := Block55296.hp689093, r := 50338, t := 591954, hrt := by decide, hc1 := Block55296.hc1689093, hpExp := Block55296.hpExp689093, ht := by decide },
  { original := ⟨55547, by norm_num⟩, p := 689107, hp := Block55296.hp689107, r := 363962, t := 556893, hrt := by decide, hc1 := Block55296.hc1689107, hpExp := Block55296.hpExp689107, ht := by decide },
  { original := ⟨55548, by norm_num⟩, p := 689113, hp := Block55296.hp689113, r := 350556, t := 181117, hrt := by decide, hc1 := Block55296.hc1689113, hpExp := Block55296.hpExp689113, ht := by decide },
  { original := ⟨55549, by norm_num⟩, p := 689141, hp := Block55296.hp689141, r := 134233, t := 175451, hrt := by decide, hc1 := Block55296.hc1689141, hpExp := Block55296.hpExp689141, ht := by decide },
  { original := ⟨55550, by norm_num⟩, p := 689167, hp := Block55296.hp689167, r := 676485, t := 318576, hrt := by decide, hc1 := Block55296.hc1689167, hpExp := Block55296.hpExp689167, ht := by decide },
  { original := ⟨55551, by norm_num⟩, p := 689201, hp := Block55296.hp689201, r := 210542, t := 131392, hrt := by decide, hc1 := Block55296.hc1689201, hpExp := Block55296.hpExp689201, ht := by decide },
  { original := ⟨55552, by norm_num⟩, p := 689201, hp := Block55296.hp689201, r := 330541, t := 506483, hrt := by decide, hc1 := Block55296.hc1689201, hpExp := Block55296.hpExp689201, ht := by decide },
  { original := ⟨55553, by norm_num⟩, p := 689201, hp := Block55296.hp689201, r := 474994, t := 51326, hrt := by decide, hc1 := Block55296.hc1689201, hpExp := Block55296.hpExp689201, ht := by decide },
  { original := ⟨55554, by norm_num⟩, p := 689219, hp := Block55296.hp689219, r := 110977, t := 315985, hrt := by decide, hc1 := Block55296.hc1689219, hpExp := Block55296.hpExp689219, ht := by decide },
  { original := ⟨55555, by norm_num⟩, p := 689233, hp := Block55296.hp689233, r := 491821, t := 551578, hrt := by decide, hc1 := Block55296.hc1689233, hpExp := Block55296.hpExp689233, ht := by decide },
  { original := ⟨55556, by norm_num⟩, p := 689257, hp := Block55296.hp689257, r := 395133, t := 469216, hrt := by decide, hc1 := Block55296.hc1689257, hpExp := Block55296.hpExp689257, ht := by decide },
  { original := ⟨55557, by norm_num⟩, p := 689261, hp := Block55296.hp689261, r := 325654, t := 592082, hrt := by decide, hc1 := Block55296.hc1689261, hpExp := Block55296.hpExp689261, ht := by decide },
  { original := ⟨55558, by norm_num⟩, p := 689309, hp := Block55296.hp689309, r := 547449, t := 562889, hrt := by decide, hc1 := Block55296.hc1689309, hpExp := Block55296.hpExp689309, ht := by decide },
  { original := ⟨55559, by norm_num⟩, p := 689317, hp := Block55296.hp689317, r := 3427, t := 136993, hrt := by decide, hc1 := Block55296.hc1689317, hpExp := Block55296.hpExp689317, ht := by decide },
  { original := ⟨55560, by norm_num⟩, p := 689321, hp := Block55296.hp689321, r := 51590, t := 305641, hrt := by decide, hc1 := Block55296.hc1689321, hpExp := Block55296.hpExp689321, ht := by decide },
  { original := ⟨55561, by norm_num⟩, p := 689341, hp := Block55296.hp689341, r := 187124, t := 619671, hrt := by decide, hc1 := Block55296.hc1689341, hpExp := Block55296.hpExp689341, ht := by decide },
  { original := ⟨55562, by norm_num⟩, p := 689341, hp := Block55296.hp689341, r := 274560, t := 191704, hrt := by decide, hc1 := Block55296.hc1689341, hpExp := Block55296.hpExp689341, ht := by decide },
  { original := ⟨55563, by norm_num⟩, p := 689341, hp := Block55296.hp689341, r := 506906, t := 567307, hrt := by decide, hc1 := Block55296.hc1689341, hpExp := Block55296.hpExp689341, ht := by decide },
  { original := ⟨55564, by norm_num⟩, p := 689357, hp := Block55296.hp689357, r := 660361, t := 542932, hrt := by decide, hc1 := Block55296.hc1689357, hpExp := Block55296.hpExp689357, ht := by decide },
  { original := ⟨55565, by norm_num⟩, p := 689369, hp := Block55296.hp689369, r := 101634, t := 614571, hrt := by decide, hc1 := Block55296.hc1689369, hpExp := Block55296.hpExp689369, ht := by decide },
  { original := ⟨55566, by norm_num⟩, p := 689369, hp := Block55296.hp689369, r := 129147, t := 411377, hrt := by decide, hc1 := Block55296.hc1689369, hpExp := Block55296.hpExp689369, ht := by decide },
  { original := ⟨55567, by norm_num⟩, p := 689369, hp := Block55296.hp689369, r := 368334, t := 352790, hrt := by decide, hc1 := Block55296.hc1689369, hpExp := Block55296.hpExp689369, ht := by decide },
  { original := ⟨55568, by norm_num⟩, p := 689383, hp := Block55296.hp689383, r := 516375, t := 256540, hrt := by decide, hc1 := Block55296.hc1689383, hpExp := Block55296.hpExp689383, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime55296 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert55296 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert55296_original : CertSeq 55296 cert55296 := by intro i; fin_cases i <;> rfl

theorem cert55296_rawRoot (i : Fin 256) : rawEval (cert55296 i).p (cert55296 i).r = 0 := by
  exact cert_rawRoot (cert55296 i)

@[simp] theorem prime55296_absNorm (i : Fin 256) :
    (prime55296 i).asIdeal.absNorm = (cert55296 i).p := by
  simp [prime55296]

@[simp] theorem prime55296_inertiaDeg (i : Fin 256) :
    (prime55296 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime55296]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert55296_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert55296_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime55296_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime55296_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
