import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block69888
theorem hp883241 : Nat.Prime 883241 := by norm_num
theorem hc1883241 : (K28Cubic.c1 : ZMod 883241) ≠ 0 := by decide
theorem hpExp883241 : ¬ 883241 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 883241 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp883249 : Nat.Prime 883249 := by norm_num
theorem hc1883249 : (K28Cubic.c1 : ZMod 883249) ≠ 0 := by decide
theorem hpExp883249 : ¬ 883249 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 883249 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp883273 : Nat.Prime 883273 := by norm_num
theorem hc1883273 : (K28Cubic.c1 : ZMod 883273) ≠ 0 := by decide
theorem hpExp883273 : ¬ 883273 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 883273 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp883307 : Nat.Prime 883307 := by norm_num
theorem hc1883307 : (K28Cubic.c1 : ZMod 883307) ≠ 0 := by decide
theorem hpExp883307 : ¬ 883307 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 883307 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp883339 : Nat.Prime 883339 := by norm_num
theorem hc1883339 : (K28Cubic.c1 : ZMod 883339) ≠ 0 := by decide
theorem hpExp883339 : ¬ 883339 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 883339 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp883397 : Nat.Prime 883397 := by norm_num
theorem hc1883397 : (K28Cubic.c1 : ZMod 883397) ≠ 0 := by decide
theorem hpExp883397 : ¬ 883397 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 883397 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp883409 : Nat.Prime 883409 := by norm_num
theorem hc1883409 : (K28Cubic.c1 : ZMod 883409) ≠ 0 := by decide
theorem hpExp883409 : ¬ 883409 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 883409 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp883411 : Nat.Prime 883411 := by norm_num
theorem hc1883411 : (K28Cubic.c1 : ZMod 883411) ≠ 0 := by decide
theorem hpExp883411 : ¬ 883411 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 883411 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp883423 : Nat.Prime 883423 := by norm_num
theorem hc1883423 : (K28Cubic.c1 : ZMod 883423) ≠ 0 := by decide
theorem hpExp883423 : ¬ 883423 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 883423 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp883429 : Nat.Prime 883429 := by norm_num
theorem hc1883429 : (K28Cubic.c1 : ZMod 883429) ≠ 0 := by decide
theorem hpExp883429 : ¬ 883429 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 883429 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp883433 : Nat.Prime 883433 := by norm_num
theorem hc1883433 : (K28Cubic.c1 : ZMod 883433) ≠ 0 := by decide
theorem hpExp883433 : ¬ 883433 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 883433 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp883483 : Nat.Prime 883483 := by norm_num
theorem hc1883483 : (K28Cubic.c1 : ZMod 883483) ≠ 0 := by decide
theorem hpExp883483 : ¬ 883483 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 883483 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp883517 : Nat.Prime 883517 := by norm_num
theorem hc1883517 : (K28Cubic.c1 : ZMod 883517) ≠ 0 := by decide
theorem hpExp883517 : ¬ 883517 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 883517 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp883537 : Nat.Prime 883537 := by norm_num
theorem hc1883537 : (K28Cubic.c1 : ZMod 883537) ≠ 0 := by decide
theorem hpExp883537 : ¬ 883537 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 883537 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp883549 : Nat.Prime 883549 := by norm_num
theorem hc1883549 : (K28Cubic.c1 : ZMod 883549) ≠ 0 := by decide
theorem hpExp883549 : ¬ 883549 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 883549 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp883577 : Nat.Prime 883577 := by norm_num
theorem hc1883577 : (K28Cubic.c1 : ZMod 883577) ≠ 0 := by decide
theorem hpExp883577 : ¬ 883577 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 883577 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp883579 : Nat.Prime 883579 := by norm_num
theorem hc1883579 : (K28Cubic.c1 : ZMod 883579) ≠ 0 := by decide
theorem hpExp883579 : ¬ 883579 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 883579 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp883613 : Nat.Prime 883613 := by norm_num
theorem hc1883613 : (K28Cubic.c1 : ZMod 883613) ≠ 0 := by decide
theorem hpExp883613 : ¬ 883613 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 883613 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp883627 : Nat.Prime 883627 := by norm_num
theorem hc1883627 : (K28Cubic.c1 : ZMod 883627) ≠ 0 := by decide
theorem hpExp883627 : ¬ 883627 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 883627 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp883639 : Nat.Prime 883639 := by norm_num
theorem hc1883639 : (K28Cubic.c1 : ZMod 883639) ≠ 0 := by decide
theorem hpExp883639 : ¬ 883639 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 883639 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp883667 : Nat.Prime 883667 := by norm_num
theorem hc1883667 : (K28Cubic.c1 : ZMod 883667) ≠ 0 := by decide
theorem hpExp883667 : ¬ 883667 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 883667 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp883691 : Nat.Prime 883691 := by norm_num
theorem hc1883691 : (K28Cubic.c1 : ZMod 883691) ≠ 0 := by decide
theorem hpExp883691 : ¬ 883691 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 883691 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp883697 : Nat.Prime 883697 := by norm_num
theorem hc1883697 : (K28Cubic.c1 : ZMod 883697) ≠ 0 := by decide
theorem hpExp883697 : ¬ 883697 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 883697 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp883699 : Nat.Prime 883699 := by norm_num
theorem hc1883699 : (K28Cubic.c1 : ZMod 883699) ≠ 0 := by decide
theorem hpExp883699 : ¬ 883699 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 883699 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp883703 : Nat.Prime 883703 := by norm_num
theorem hc1883703 : (K28Cubic.c1 : ZMod 883703) ≠ 0 := by decide
theorem hpExp883703 : ¬ 883703 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 883703 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp883721 : Nat.Prime 883721 := by norm_num
theorem hc1883721 : (K28Cubic.c1 : ZMod 883721) ≠ 0 := by decide
theorem hpExp883721 : ¬ 883721 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 883721 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp883733 : Nat.Prime 883733 := by norm_num
theorem hc1883733 : (K28Cubic.c1 : ZMod 883733) ≠ 0 := by decide
theorem hpExp883733 : ¬ 883733 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 883733 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp883763 : Nat.Prime 883763 := by norm_num
theorem hc1883763 : (K28Cubic.c1 : ZMod 883763) ≠ 0 := by decide
theorem hpExp883763 : ¬ 883763 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 883763 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp883777 : Nat.Prime 883777 := by norm_num
theorem hc1883777 : (K28Cubic.c1 : ZMod 883777) ≠ 0 := by decide
theorem hpExp883777 : ¬ 883777 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 883777 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp883781 : Nat.Prime 883781 := by norm_num
theorem hc1883781 : (K28Cubic.c1 : ZMod 883781) ≠ 0 := by decide
theorem hpExp883781 : ¬ 883781 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 883781 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp883807 : Nat.Prime 883807 := by norm_num
theorem hc1883807 : (K28Cubic.c1 : ZMod 883807) ≠ 0 := by decide
theorem hpExp883807 : ¬ 883807 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 883807 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp883871 : Nat.Prime 883871 := by norm_num
theorem hc1883871 : (K28Cubic.c1 : ZMod 883871) ≠ 0 := by decide
theorem hpExp883871 : ¬ 883871 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 883871 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp883877 : Nat.Prime 883877 := by norm_num
theorem hc1883877 : (K28Cubic.c1 : ZMod 883877) ≠ 0 := by decide
theorem hpExp883877 : ¬ 883877 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 883877 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp883921 : Nat.Prime 883921 := by norm_num
theorem hc1883921 : (K28Cubic.c1 : ZMod 883921) ≠ 0 := by decide
theorem hpExp883921 : ¬ 883921 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 883921 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp883963 : Nat.Prime 883963 := by norm_num
theorem hc1883963 : (K28Cubic.c1 : ZMod 883963) ≠ 0 := by decide
theorem hpExp883963 : ¬ 883963 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 883963 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp883969 : Nat.Prime 883969 := by norm_num
theorem hc1883969 : (K28Cubic.c1 : ZMod 883969) ≠ 0 := by decide
theorem hpExp883969 : ¬ 883969 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 883969 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp883973 : Nat.Prime 883973 := by norm_num
theorem hc1883973 : (K28Cubic.c1 : ZMod 883973) ≠ 0 := by decide
theorem hpExp883973 : ¬ 883973 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 883973 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp883979 : Nat.Prime 883979 := by norm_num
theorem hc1883979 : (K28Cubic.c1 : ZMod 883979) ≠ 0 := by decide
theorem hpExp883979 : ¬ 883979 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 883979 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp884003 : Nat.Prime 884003 := by norm_num
theorem hc1884003 : (K28Cubic.c1 : ZMod 884003) ≠ 0 := by decide
theorem hpExp884003 : ¬ 884003 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 884003 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp884011 : Nat.Prime 884011 := by norm_num
theorem hc1884011 : (K28Cubic.c1 : ZMod 884011) ≠ 0 := by decide
theorem hpExp884011 : ¬ 884011 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 884011 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp884069 : Nat.Prime 884069 := by norm_num
theorem hc1884069 : (K28Cubic.c1 : ZMod 884069) ≠ 0 := by decide
theorem hpExp884069 : ¬ 884069 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 884069 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp884087 : Nat.Prime 884087 := by norm_num
theorem hc1884087 : (K28Cubic.c1 : ZMod 884087) ≠ 0 := by decide
theorem hpExp884087 : ¬ 884087 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 884087 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp884111 : Nat.Prime 884111 := by norm_num
theorem hc1884111 : (K28Cubic.c1 : ZMod 884111) ≠ 0 := by decide
theorem hpExp884111 : ¬ 884111 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 884111 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp884131 : Nat.Prime 884131 := by norm_num
theorem hc1884131 : (K28Cubic.c1 : ZMod 884131) ≠ 0 := by decide
theorem hpExp884131 : ¬ 884131 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 884131 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp884159 : Nat.Prime 884159 := by norm_num
theorem hc1884159 : (K28Cubic.c1 : ZMod 884159) ≠ 0 := by decide
theorem hpExp884159 : ¬ 884159 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 884159 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp884183 : Nat.Prime 884183 := by norm_num
theorem hc1884183 : (K28Cubic.c1 : ZMod 884183) ≠ 0 := by decide
theorem hpExp884183 : ¬ 884183 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 884183 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp884231 : Nat.Prime 884231 := by norm_num
theorem hc1884231 : (K28Cubic.c1 : ZMod 884231) ≠ 0 := by decide
theorem hpExp884231 : ¬ 884231 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 884231 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp884243 : Nat.Prime 884243 := by norm_num
theorem hc1884243 : (K28Cubic.c1 : ZMod 884243) ≠ 0 := by decide
theorem hpExp884243 : ¬ 884243 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 884243 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp884293 : Nat.Prime 884293 := by norm_num
theorem hc1884293 : (K28Cubic.c1 : ZMod 884293) ≠ 0 := by decide
theorem hpExp884293 : ¬ 884293 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 884293 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp884309 : Nat.Prime 884309 := by norm_num
theorem hc1884309 : (K28Cubic.c1 : ZMod 884309) ≠ 0 := by decide
theorem hpExp884309 : ¬ 884309 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 884309 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp884311 : Nat.Prime 884311 := by norm_num
theorem hc1884311 : (K28Cubic.c1 : ZMod 884311) ≠ 0 := by decide
theorem hpExp884311 : ¬ 884311 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 884311 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp884321 : Nat.Prime 884321 := by norm_num
theorem hc1884321 : (K28Cubic.c1 : ZMod 884321) ≠ 0 := by decide
theorem hpExp884321 : ¬ 884321 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 884321 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp884341 : Nat.Prime 884341 := by norm_num
theorem hc1884341 : (K28Cubic.c1 : ZMod 884341) ≠ 0 := by decide
theorem hpExp884341 : ¬ 884341 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 884341 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp884353 : Nat.Prime 884353 := by norm_num
theorem hc1884353 : (K28Cubic.c1 : ZMod 884353) ≠ 0 := by decide
theorem hpExp884353 : ¬ 884353 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 884353 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp884363 : Nat.Prime 884363 := by norm_num
theorem hc1884363 : (K28Cubic.c1 : ZMod 884363) ≠ 0 := by decide
theorem hpExp884363 : ¬ 884363 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 884363 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp884369 : Nat.Prime 884369 := by norm_num
theorem hc1884369 : (K28Cubic.c1 : ZMod 884369) ≠ 0 := by decide
theorem hpExp884369 : ¬ 884369 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 884369 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp884371 : Nat.Prime 884371 := by norm_num
theorem hc1884371 : (K28Cubic.c1 : ZMod 884371) ≠ 0 := by decide
theorem hpExp884371 : ¬ 884371 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 884371 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp884417 : Nat.Prime 884417 := by norm_num
theorem hc1884417 : (K28Cubic.c1 : ZMod 884417) ≠ 0 := by decide
theorem hpExp884417 : ¬ 884417 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 884417 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp884423 : Nat.Prime 884423 := by norm_num
theorem hc1884423 : (K28Cubic.c1 : ZMod 884423) ≠ 0 := by decide
theorem hpExp884423 : ¬ 884423 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 884423 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp884437 : Nat.Prime 884437 := by norm_num
theorem hc1884437 : (K28Cubic.c1 : ZMod 884437) ≠ 0 := by decide
theorem hpExp884437 : ¬ 884437 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 884437 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp884453 : Nat.Prime 884453 := by norm_num
theorem hc1884453 : (K28Cubic.c1 : ZMod 884453) ≠ 0 := by decide
theorem hpExp884453 : ¬ 884453 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 884453 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp884483 : Nat.Prime 884483 := by norm_num
theorem hc1884483 : (K28Cubic.c1 : ZMod 884483) ≠ 0 := by decide
theorem hpExp884483 : ¬ 884483 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 884483 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp884497 : Nat.Prime 884497 := by norm_num
theorem hc1884497 : (K28Cubic.c1 : ZMod 884497) ≠ 0 := by decide
theorem hpExp884497 : ¬ 884497 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 884497 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp884501 : Nat.Prime 884501 := by norm_num
theorem hc1884501 : (K28Cubic.c1 : ZMod 884501) ≠ 0 := by decide
theorem hpExp884501 : ¬ 884501 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 884501 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp884537 : Nat.Prime 884537 := by norm_num
theorem hc1884537 : (K28Cubic.c1 : ZMod 884537) ≠ 0 := by decide
theorem hpExp884537 : ¬ 884537 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 884537 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp884579 : Nat.Prime 884579 := by norm_num
theorem hc1884579 : (K28Cubic.c1 : ZMod 884579) ≠ 0 := by decide
theorem hpExp884579 : ¬ 884579 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 884579 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp884591 : Nat.Prime 884591 := by norm_num
theorem hc1884591 : (K28Cubic.c1 : ZMod 884591) ≠ 0 := by decide
theorem hpExp884591 : ¬ 884591 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 884591 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp884593 : Nat.Prime 884593 := by norm_num
theorem hc1884593 : (K28Cubic.c1 : ZMod 884593) ≠ 0 := by decide
theorem hpExp884593 : ¬ 884593 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 884593 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp884669 : Nat.Prime 884669 := by norm_num
theorem hc1884669 : (K28Cubic.c1 : ZMod 884669) ≠ 0 := by decide
theorem hpExp884669 : ¬ 884669 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 884669 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp884693 : Nat.Prime 884693 := by norm_num
theorem hc1884693 : (K28Cubic.c1 : ZMod 884693) ≠ 0 := by decide
theorem hpExp884693 : ¬ 884693 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 884693 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp884699 : Nat.Prime 884699 := by norm_num
theorem hc1884699 : (K28Cubic.c1 : ZMod 884699) ≠ 0 := by decide
theorem hpExp884699 : ¬ 884699 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 884699 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp884789 : Nat.Prime 884789 := by norm_num
theorem hc1884789 : (K28Cubic.c1 : ZMod 884789) ≠ 0 := by decide
theorem hpExp884789 : ¬ 884789 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 884789 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp884803 : Nat.Prime 884803 := by norm_num
theorem hc1884803 : (K28Cubic.c1 : ZMod 884803) ≠ 0 := by decide
theorem hpExp884803 : ¬ 884803 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 884803 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp884813 : Nat.Prime 884813 := by norm_num
theorem hc1884813 : (K28Cubic.c1 : ZMod 884813) ≠ 0 := by decide
theorem hpExp884813 : ¬ 884813 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 884813 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp884827 : Nat.Prime 884827 := by norm_num
theorem hc1884827 : (K28Cubic.c1 : ZMod 884827) ≠ 0 := by decide
theorem hpExp884827 : ¬ 884827 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 884827 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp884831 : Nat.Prime 884831 := by norm_num
theorem hc1884831 : (K28Cubic.c1 : ZMod 884831) ≠ 0 := by decide
theorem hpExp884831 : ¬ 884831 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 884831 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp884857 : Nat.Prime 884857 := by norm_num
theorem hc1884857 : (K28Cubic.c1 : ZMod 884857) ≠ 0 := by decide
theorem hpExp884857 : ¬ 884857 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 884857 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp884881 : Nat.Prime 884881 := by norm_num
theorem hc1884881 : (K28Cubic.c1 : ZMod 884881) ≠ 0 := by decide
theorem hpExp884881 : ¬ 884881 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 884881 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp884899 : Nat.Prime 884899 := by norm_num
theorem hc1884899 : (K28Cubic.c1 : ZMod 884899) ≠ 0 := by decide
theorem hpExp884899 : ¬ 884899 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 884899 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp884921 : Nat.Prime 884921 := by norm_num
theorem hc1884921 : (K28Cubic.c1 : ZMod 884921) ≠ 0 := by decide
theorem hpExp884921 : ¬ 884921 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 884921 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp884951 : Nat.Prime 884951 := by norm_num
theorem hc1884951 : (K28Cubic.c1 : ZMod 884951) ≠ 0 := by decide
theorem hpExp884951 : ¬ 884951 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 884951 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp884959 : Nat.Prime 884959 := by norm_num
theorem hc1884959 : (K28Cubic.c1 : ZMod 884959) ≠ 0 := by decide
theorem hpExp884959 : ¬ 884959 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 884959 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp884977 : Nat.Prime 884977 := by norm_num
theorem hc1884977 : (K28Cubic.c1 : ZMod 884977) ≠ 0 := by decide
theorem hpExp884977 : ¬ 884977 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 884977 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp884981 : Nat.Prime 884981 := by norm_num
theorem hc1884981 : (K28Cubic.c1 : ZMod 884981) ≠ 0 := by decide
theorem hpExp884981 : ¬ 884981 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 884981 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp884999 : Nat.Prime 884999 := by norm_num
theorem hc1884999 : (K28Cubic.c1 : ZMod 884999) ≠ 0 := by decide
theorem hpExp884999 : ¬ 884999 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 884999 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp885023 : Nat.Prime 885023 := by norm_num
theorem hc1885023 : (K28Cubic.c1 : ZMod 885023) ≠ 0 := by decide
theorem hpExp885023 : ¬ 885023 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 885023 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp885041 : Nat.Prime 885041 := by norm_num
theorem hc1885041 : (K28Cubic.c1 : ZMod 885041) ≠ 0 := by decide
theorem hpExp885041 : ¬ 885041 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 885041 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp885061 : Nat.Prime 885061 := by norm_num
theorem hc1885061 : (K28Cubic.c1 : ZMod 885061) ≠ 0 := by decide
theorem hpExp885061 : ¬ 885061 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 885061 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp885083 : Nat.Prime 885083 := by norm_num
theorem hc1885083 : (K28Cubic.c1 : ZMod 885083) ≠ 0 := by decide
theorem hpExp885083 : ¬ 885083 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 885083 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp885091 : Nat.Prime 885091 := by norm_num
theorem hc1885091 : (K28Cubic.c1 : ZMod 885091) ≠ 0 := by decide
theorem hpExp885091 : ¬ 885091 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 885091 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp885097 : Nat.Prime 885097 := by norm_num
theorem hc1885097 : (K28Cubic.c1 : ZMod 885097) ≠ 0 := by decide
theorem hpExp885097 : ¬ 885097 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 885097 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp885107 : Nat.Prime 885107 := by norm_num
theorem hc1885107 : (K28Cubic.c1 : ZMod 885107) ≠ 0 := by decide
theorem hpExp885107 : ¬ 885107 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 885107 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp885127 : Nat.Prime 885127 := by norm_num
theorem hc1885127 : (K28Cubic.c1 : ZMod 885127) ≠ 0 := by decide
theorem hpExp885127 : ¬ 885127 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 885127 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp885133 : Nat.Prime 885133 := by norm_num
theorem hc1885133 : (K28Cubic.c1 : ZMod 885133) ≠ 0 := by decide
theorem hpExp885133 : ¬ 885133 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 885133 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp885161 : Nat.Prime 885161 := by norm_num
theorem hc1885161 : (K28Cubic.c1 : ZMod 885161) ≠ 0 := by decide
theorem hpExp885161 : ¬ 885161 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 885161 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp885163 : Nat.Prime 885163 := by norm_num
theorem hc1885163 : (K28Cubic.c1 : ZMod 885163) ≠ 0 := by decide
theorem hpExp885163 : ¬ 885163 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 885163 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp885217 : Nat.Prime 885217 := by norm_num
theorem hc1885217 : (K28Cubic.c1 : ZMod 885217) ≠ 0 := by decide
theorem hpExp885217 : ¬ 885217 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 885217 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp885223 : Nat.Prime 885223 := by norm_num
theorem hc1885223 : (K28Cubic.c1 : ZMod 885223) ≠ 0 := by decide
theorem hpExp885223 : ¬ 885223 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 885223 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp885233 : Nat.Prime 885233 := by norm_num
theorem hc1885233 : (K28Cubic.c1 : ZMod 885233) ≠ 0 := by decide
theorem hpExp885233 : ¬ 885233 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 885233 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp885239 : Nat.Prime 885239 := by norm_num
theorem hc1885239 : (K28Cubic.c1 : ZMod 885239) ≠ 0 := by decide
theorem hpExp885239 : ¬ 885239 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 885239 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp885251 : Nat.Prime 885251 := by norm_num
theorem hc1885251 : (K28Cubic.c1 : ZMod 885251) ≠ 0 := by decide
theorem hpExp885251 : ¬ 885251 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 885251 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp885257 : Nat.Prime 885257 := by norm_num
theorem hc1885257 : (K28Cubic.c1 : ZMod 885257) ≠ 0 := by decide
theorem hpExp885257 : ¬ 885257 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 885257 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp885289 : Nat.Prime 885289 := by norm_num
theorem hc1885289 : (K28Cubic.c1 : ZMod 885289) ≠ 0 := by decide
theorem hpExp885289 : ¬ 885289 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 885289 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp885301 : Nat.Prime 885301 := by norm_num
theorem hc1885301 : (K28Cubic.c1 : ZMod 885301) ≠ 0 := by decide
theorem hpExp885301 : ¬ 885301 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 885301 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp885331 : Nat.Prime 885331 := by norm_num
theorem hc1885331 : (K28Cubic.c1 : ZMod 885331) ≠ 0 := by decide
theorem hpExp885331 : ¬ 885331 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 885331 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp885359 : Nat.Prime 885359 := by norm_num
theorem hc1885359 : (K28Cubic.c1 : ZMod 885359) ≠ 0 := by decide
theorem hpExp885359 : ¬ 885359 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 885359 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp885383 : Nat.Prime 885383 := by norm_num
theorem hc1885383 : (K28Cubic.c1 : ZMod 885383) ≠ 0 := by decide
theorem hpExp885383 : ¬ 885383 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 885383 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp885389 : Nat.Prime 885389 := by norm_num
theorem hc1885389 : (K28Cubic.c1 : ZMod 885389) ≠ 0 := by decide
theorem hpExp885389 : ¬ 885389 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 885389 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp885397 : Nat.Prime 885397 := by norm_num
theorem hc1885397 : (K28Cubic.c1 : ZMod 885397) ≠ 0 := by decide
theorem hpExp885397 : ¬ 885397 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 885397 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp885421 : Nat.Prime 885421 := by norm_num
theorem hc1885421 : (K28Cubic.c1 : ZMod 885421) ≠ 0 := by decide
theorem hpExp885421 : ¬ 885421 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 885421 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp885427 : Nat.Prime 885427 := by norm_num
theorem hc1885427 : (K28Cubic.c1 : ZMod 885427) ≠ 0 := by decide
theorem hpExp885427 : ¬ 885427 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 885427 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp885473 : Nat.Prime 885473 := by norm_num
theorem hc1885473 : (K28Cubic.c1 : ZMod 885473) ≠ 0 := by decide
theorem hpExp885473 : ¬ 885473 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 885473 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp885487 : Nat.Prime 885487 := by norm_num
theorem hc1885487 : (K28Cubic.c1 : ZMod 885487) ≠ 0 := by decide
theorem hpExp885487 : ¬ 885487 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 885487 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp885497 : Nat.Prime 885497 := by norm_num
theorem hc1885497 : (K28Cubic.c1 : ZMod 885497) ≠ 0 := by decide
theorem hpExp885497 : ¬ 885497 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 885497 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp885503 : Nat.Prime 885503 := by norm_num
theorem hc1885503 : (K28Cubic.c1 : ZMod 885503) ≠ 0 := by decide
theorem hpExp885503 : ¬ 885503 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 885503 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp885509 : Nat.Prime 885509 := by norm_num
theorem hc1885509 : (K28Cubic.c1 : ZMod 885509) ≠ 0 := by decide
theorem hpExp885509 : ¬ 885509 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 885509 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp885517 : Nat.Prime 885517 := by norm_num
theorem hc1885517 : (K28Cubic.c1 : ZMod 885517) ≠ 0 := by decide
theorem hpExp885517 : ¬ 885517 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 885517 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp885529 : Nat.Prime 885529 := by norm_num
theorem hc1885529 : (K28Cubic.c1 : ZMod 885529) ≠ 0 := by decide
theorem hpExp885529 : ¬ 885529 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 885529 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp885553 : Nat.Prime 885553 := by norm_num
theorem hc1885553 : (K28Cubic.c1 : ZMod 885553) ≠ 0 := by decide
theorem hpExp885553 : ¬ 885553 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 885553 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp885589 : Nat.Prime 885589 := by norm_num
theorem hc1885589 : (K28Cubic.c1 : ZMod 885589) ≠ 0 := by decide
theorem hpExp885589 : ¬ 885589 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 885589 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp885607 : Nat.Prime 885607 := by norm_num
theorem hc1885607 : (K28Cubic.c1 : ZMod 885607) ≠ 0 := by decide
theorem hpExp885607 : ¬ 885607 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 885607 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp885713 : Nat.Prime 885713 := by norm_num
theorem hc1885713 : (K28Cubic.c1 : ZMod 885713) ≠ 0 := by decide
theorem hpExp885713 : ¬ 885713 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 885713 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp885727 : Nat.Prime 885727 := by norm_num
theorem hc1885727 : (K28Cubic.c1 : ZMod 885727) ≠ 0 := by decide
theorem hpExp885727 : ¬ 885727 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 885727 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp885737 : Nat.Prime 885737 := by norm_num
theorem hc1885737 : (K28Cubic.c1 : ZMod 885737) ≠ 0 := by decide
theorem hpExp885737 : ¬ 885737 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 885737 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp885793 : Nat.Prime 885793 := by norm_num
theorem hc1885793 : (K28Cubic.c1 : ZMod 885793) ≠ 0 := by decide
theorem hpExp885793 : ¬ 885793 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 885793 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp885803 : Nat.Prime 885803 := by norm_num
theorem hc1885803 : (K28Cubic.c1 : ZMod 885803) ≠ 0 := by decide
theorem hpExp885803 : ¬ 885803 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 885803 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp885811 : Nat.Prime 885811 := by norm_num
theorem hc1885811 : (K28Cubic.c1 : ZMod 885811) ≠ 0 := by decide
theorem hpExp885811 : ¬ 885811 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 885811 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp885821 : Nat.Prime 885821 := by norm_num
theorem hc1885821 : (K28Cubic.c1 : ZMod 885821) ≠ 0 := by decide
theorem hpExp885821 : ¬ 885821 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 885821 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp885823 : Nat.Prime 885823 := by norm_num
theorem hc1885823 : (K28Cubic.c1 : ZMod 885823) ≠ 0 := by decide
theorem hpExp885823 : ¬ 885823 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 885823 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp885839 : Nat.Prime 885839 := by norm_num
theorem hc1885839 : (K28Cubic.c1 : ZMod 885839) ≠ 0 := by decide
theorem hpExp885839 : ¬ 885839 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 885839 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp885881 : Nat.Prime 885881 := by norm_num
theorem hc1885881 : (K28Cubic.c1 : ZMod 885881) ≠ 0 := by decide
theorem hpExp885881 : ¬ 885881 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 885881 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp885889 : Nat.Prime 885889 := by norm_num
theorem hc1885889 : (K28Cubic.c1 : ZMod 885889) ≠ 0 := by decide
theorem hpExp885889 : ¬ 885889 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 885889 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp885893 : Nat.Prime 885893 := by norm_num
theorem hc1885893 : (K28Cubic.c1 : ZMod 885893) ≠ 0 := by decide
theorem hpExp885893 : ¬ 885893 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 885893 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp885919 : Nat.Prime 885919 := by norm_num
theorem hc1885919 : (K28Cubic.c1 : ZMod 885919) ≠ 0 := by decide
theorem hpExp885919 : ¬ 885919 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 885919 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp885923 : Nat.Prime 885923 := by norm_num
theorem hc1885923 : (K28Cubic.c1 : ZMod 885923) ≠ 0 := by decide
theorem hpExp885923 : ¬ 885923 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 885923 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp885931 : Nat.Prime 885931 := by norm_num
theorem hc1885931 : (K28Cubic.c1 : ZMod 885931) ≠ 0 := by decide
theorem hpExp885931 : ¬ 885931 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 885931 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp885943 : Nat.Prime 885943 := by norm_num
theorem hc1885943 : (K28Cubic.c1 : ZMod 885943) ≠ 0 := by decide
theorem hpExp885943 : ¬ 885943 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 885943 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp885947 : Nat.Prime 885947 := by norm_num
theorem hc1885947 : (K28Cubic.c1 : ZMod 885947) ≠ 0 := by decide
theorem hpExp885947 : ¬ 885947 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 885947 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp885967 : Nat.Prime 885967 := by norm_num
theorem hc1885967 : (K28Cubic.c1 : ZMod 885967) ≠ 0 := by decide
theorem hpExp885967 : ¬ 885967 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 885967 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp885977 : Nat.Prime 885977 := by norm_num
theorem hc1885977 : (K28Cubic.c1 : ZMod 885977) ≠ 0 := by decide
theorem hpExp885977 : ¬ 885977 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 885977 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp885991 : Nat.Prime 885991 := by norm_num
theorem hc1885991 : (K28Cubic.c1 : ZMod 885991) ≠ 0 := by decide
theorem hpExp885991 : ¬ 885991 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 885991 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp886007 : Nat.Prime 886007 := by norm_num
theorem hc1886007 : (K28Cubic.c1 : ZMod 886007) ≠ 0 := by decide
theorem hpExp886007 : ¬ 886007 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 886007 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp886019 : Nat.Prime 886019 := by norm_num
theorem hc1886019 : (K28Cubic.c1 : ZMod 886019) ≠ 0 := by decide
theorem hpExp886019 : ¬ 886019 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 886019 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp886021 : Nat.Prime 886021 := by norm_num
theorem hc1886021 : (K28Cubic.c1 : ZMod 886021) ≠ 0 := by decide
theorem hpExp886021 : ¬ 886021 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 886021 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp886031 : Nat.Prime 886031 := by norm_num
theorem hc1886031 : (K28Cubic.c1 : ZMod 886031) ≠ 0 := by decide
theorem hpExp886031 : ¬ 886031 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 886031 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp886043 : Nat.Prime 886043 := by norm_num
theorem hc1886043 : (K28Cubic.c1 : ZMod 886043) ≠ 0 := by decide
theorem hpExp886043 : ¬ 886043 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 886043 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp886069 : Nat.Prime 886069 := by norm_num
theorem hc1886069 : (K28Cubic.c1 : ZMod 886069) ≠ 0 := by decide
theorem hpExp886069 : ¬ 886069 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 886069 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp886097 : Nat.Prime 886097 := by norm_num
theorem hc1886097 : (K28Cubic.c1 : ZMod 886097) ≠ 0 := by decide
theorem hpExp886097 : ¬ 886097 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 886097 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp886117 : Nat.Prime 886117 := by norm_num
theorem hc1886117 : (K28Cubic.c1 : ZMod 886117) ≠ 0 := by decide
theorem hpExp886117 : ¬ 886117 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 886117 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp886129 : Nat.Prime 886129 := by norm_num
theorem hc1886129 : (K28Cubic.c1 : ZMod 886129) ≠ 0 := by decide
theorem hpExp886129 : ¬ 886129 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 886129 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp886163 : Nat.Prime 886163 := by norm_num
theorem hc1886163 : (K28Cubic.c1 : ZMod 886163) ≠ 0 := by decide
theorem hpExp886163 : ¬ 886163 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 886163 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp886177 : Nat.Prime 886177 := by norm_num
theorem hc1886177 : (K28Cubic.c1 : ZMod 886177) ≠ 0 := by decide
theorem hpExp886177 : ¬ 886177 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 886177 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp886181 : Nat.Prime 886181 := by norm_num
theorem hc1886181 : (K28Cubic.c1 : ZMod 886181) ≠ 0 := by decide
theorem hpExp886181 : ¬ 886181 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 886181 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp886183 : Nat.Prime 886183 := by norm_num
theorem hc1886183 : (K28Cubic.c1 : ZMod 886183) ≠ 0 := by decide
theorem hpExp886183 : ¬ 886183 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 886183 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp886199 : Nat.Prime 886199 := by norm_num
theorem hc1886199 : (K28Cubic.c1 : ZMod 886199) ≠ 0 := by decide
theorem hpExp886199 : ¬ 886199 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 886199 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp886241 : Nat.Prime 886241 := by norm_num
theorem hc1886241 : (K28Cubic.c1 : ZMod 886241) ≠ 0 := by decide
theorem hpExp886241 : ¬ 886241 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 886241 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp886243 : Nat.Prime 886243 := by norm_num
theorem hc1886243 : (K28Cubic.c1 : ZMod 886243) ≠ 0 := by decide
theorem hpExp886243 : ¬ 886243 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 886243 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp886271 : Nat.Prime 886271 := by norm_num
theorem hc1886271 : (K28Cubic.c1 : ZMod 886271) ≠ 0 := by decide
theorem hpExp886271 : ¬ 886271 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 886271 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp886283 : Nat.Prime 886283 := by norm_num
theorem hc1886283 : (K28Cubic.c1 : ZMod 886283) ≠ 0 := by decide
theorem hpExp886283 : ¬ 886283 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 886283 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp886337 : Nat.Prime 886337 := by norm_num
theorem hc1886337 : (K28Cubic.c1 : ZMod 886337) ≠ 0 := by decide
theorem hpExp886337 : ¬ 886337 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 886337 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp886339 : Nat.Prime 886339 := by norm_num
theorem hc1886339 : (K28Cubic.c1 : ZMod 886339) ≠ 0 := by decide
theorem hpExp886339 : ¬ 886339 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 886339 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp886349 : Nat.Prime 886349 := by norm_num
theorem hc1886349 : (K28Cubic.c1 : ZMod 886349) ≠ 0 := by decide
theorem hpExp886349 : ¬ 886349 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 886349 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp886367 : Nat.Prime 886367 := by norm_num
theorem hc1886367 : (K28Cubic.c1 : ZMod 886367) ≠ 0 := by decide
theorem hpExp886367 : ¬ 886367 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 886367 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp886381 : Nat.Prime 886381 := by norm_num
theorem hc1886381 : (K28Cubic.c1 : ZMod 886381) ≠ 0 := by decide
theorem hpExp886381 : ¬ 886381 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 886381 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp886421 : Nat.Prime 886421 := by norm_num
theorem hc1886421 : (K28Cubic.c1 : ZMod 886421) ≠ 0 := by decide
theorem hpExp886421 : ¬ 886421 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 886421 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block69888

/-- Raw-root certificates 69888 through 70143; original columns are stored explicitly. -/
def cert69888 : Fin 256 → RootCert := ![
  { original := ⟨69905, by norm_num⟩, p := 883241, hp := Block69888.hp883241, r := 627837, t := 686434, hrt := by decide, hc1 := Block69888.hc1883241, hpExp := Block69888.hpExp883241, ht := by decide },
  { original := ⟨69906, by norm_num⟩, p := 883241, hp := Block69888.hp883241, r := 847975, t := 651001, hrt := by decide, hc1 := Block69888.hc1883241, hpExp := Block69888.hpExp883241, ht := by decide },
  { original := ⟨69907, by norm_num⟩, p := 883249, hp := Block69888.hp883249, r := 270193, t := 125636, hrt := by decide, hc1 := Block69888.hc1883249, hpExp := Block69888.hpExp883249, ht := by decide },
  { original := ⟨69908, by norm_num⟩, p := 883249, hp := Block69888.hp883249, r := 364154, t := 388369, hrt := by decide, hc1 := Block69888.hc1883249, hpExp := Block69888.hpExp883249, ht := by decide },
  { original := ⟨69909, by norm_num⟩, p := 883249, hp := Block69888.hp883249, r := 374177, t := 369244, hrt := by decide, hc1 := Block69888.hc1883249, hpExp := Block69888.hpExp883249, ht := by decide },
  { original := ⟨69910, by norm_num⟩, p := 883273, hp := Block69888.hp883273, r := 281354, t := 474218, hrt := by decide, hc1 := Block69888.hc1883273, hpExp := Block69888.hpExp883273, ht := by decide },
  { original := ⟨69911, by norm_num⟩, p := 883273, hp := Block69888.hp883273, r := 345628, t := 466566, hrt := by decide, hc1 := Block69888.hc1883273, hpExp := Block69888.hpExp883273, ht := by decide },
  { original := ⟨69912, by norm_num⟩, p := 883273, hp := Block69888.hp883273, r := 729091, t := 825762, hrt := by decide, hc1 := Block69888.hc1883273, hpExp := Block69888.hpExp883273, ht := by decide },
  { original := ⟨69913, by norm_num⟩, p := 883307, hp := Block69888.hp883307, r := 371468, t := 399601, hrt := by decide, hc1 := Block69888.hc1883307, hpExp := Block69888.hpExp883307, ht := by decide },
  { original := ⟨69914, by norm_num⟩, p := 883339, hp := Block69888.hp883339, r := 523925, t := 299161, hrt := by decide, hc1 := Block69888.hc1883339, hpExp := Block69888.hpExp883339, ht := by decide },
  { original := ⟨69915, by norm_num⟩, p := 883397, hp := Block69888.hp883397, r := 238298, t := 390075, hrt := by decide, hc1 := Block69888.hc1883397, hpExp := Block69888.hpExp883397, ht := by decide },
  { original := ⟨69916, by norm_num⟩, p := 883409, hp := Block69888.hp883409, r := 726487, t := 582885, hrt := by decide, hc1 := Block69888.hc1883409, hpExp := Block69888.hpExp883409, ht := by decide },
  { original := ⟨69917, by norm_num⟩, p := 883411, hp := Block69888.hp883411, r := 832329, t := 157834, hrt := by decide, hc1 := Block69888.hc1883411, hpExp := Block69888.hpExp883411, ht := by decide },
  { original := ⟨69918, by norm_num⟩, p := 883423, hp := Block69888.hp883423, r := 194063, t := 505987, hrt := by decide, hc1 := Block69888.hc1883423, hpExp := Block69888.hpExp883423, ht := by decide },
  { original := ⟨69919, by norm_num⟩, p := 883423, hp := Block69888.hp883423, r := 505355, t := 872873, hrt := by decide, hc1 := Block69888.hc1883423, hpExp := Block69888.hpExp883423, ht := by decide },
  { original := ⟨69920, by norm_num⟩, p := 883423, hp := Block69888.hp883423, r := 730200, t := 387986, hrt := by decide, hc1 := Block69888.hc1883423, hpExp := Block69888.hpExp883423, ht := by decide },
  { original := ⟨69921, by norm_num⟩, p := 883429, hp := Block69888.hp883429, r := 248810, t := 368012, hrt := by decide, hc1 := Block69888.hc1883429, hpExp := Block69888.hpExp883429, ht := by decide },
  { original := ⟨69922, by norm_num⟩, p := 883433, hp := Block69888.hp883433, r := 198590, t := 415563, hrt := by decide, hc1 := Block69888.hc1883433, hpExp := Block69888.hpExp883433, ht := by decide },
  { original := ⟨69923, by norm_num⟩, p := 883433, hp := Block69888.hp883433, r := 254318, t := 114783, hrt := by decide, hc1 := Block69888.hc1883433, hpExp := Block69888.hpExp883433, ht := by decide },
  { original := ⟨69924, by norm_num⟩, p := 883433, hp := Block69888.hp883433, r := 721827, t := 353087, hrt := by decide, hc1 := Block69888.hc1883433, hpExp := Block69888.hpExp883433, ht := by decide },
  { original := ⟨69925, by norm_num⟩, p := 883483, hp := Block69888.hp883483, r := 176060, t := 838922, hrt := by decide, hc1 := Block69888.hc1883483, hpExp := Block69888.hpExp883483, ht := by decide },
  { original := ⟨69926, by norm_num⟩, p := 883517, hp := Block69888.hp883517, r := 460684, t := 370947, hrt := by decide, hc1 := Block69888.hc1883517, hpExp := Block69888.hpExp883517, ht := by decide },
  { original := ⟨69927, by norm_num⟩, p := 883537, hp := Block69888.hp883537, r := 419269, t := 841524, hrt := by decide, hc1 := Block69888.hc1883537, hpExp := Block69888.hpExp883537, ht := by decide },
  { original := ⟨69928, by norm_num⟩, p := 883549, hp := Block69888.hp883549, r := 20900, t := 550487, hrt := by decide, hc1 := Block69888.hc1883549, hpExp := Block69888.hpExp883549, ht := by decide },
  { original := ⟨69929, by norm_num⟩, p := 883577, hp := Block69888.hp883577, r := 505486, t := 549256, hrt := by decide, hc1 := Block69888.hc1883577, hpExp := Block69888.hpExp883577, ht := by decide },
  { original := ⟨69930, by norm_num⟩, p := 883579, hp := Block69888.hp883579, r := 58253, t := 143422, hrt := by decide, hc1 := Block69888.hc1883579, hpExp := Block69888.hpExp883579, ht := by decide },
  { original := ⟨69931, by norm_num⟩, p := 883579, hp := Block69888.hp883579, r := 439379, t := 168631, hrt := by decide, hc1 := Block69888.hc1883579, hpExp := Block69888.hpExp883579, ht := by decide },
  { original := ⟨69932, by norm_num⟩, p := 883579, hp := Block69888.hp883579, r := 724621, t := 571526, hrt := by decide, hc1 := Block69888.hc1883579, hpExp := Block69888.hpExp883579, ht := by decide },
  { original := ⟨69933, by norm_num⟩, p := 883613, hp := Block69888.hp883613, r := 775037, t := 416175, hrt := by decide, hc1 := Block69888.hc1883613, hpExp := Block69888.hpExp883613, ht := by decide },
  { original := ⟨69934, by norm_num⟩, p := 883627, hp := Block69888.hp883627, r := 723119, t := 22530, hrt := by decide, hc1 := Block69888.hc1883627, hpExp := Block69888.hpExp883627, ht := by decide },
  { original := ⟨69935, by norm_num⟩, p := 883639, hp := Block69888.hp883639, r := 53502, t := 324395, hrt := by decide, hc1 := Block69888.hc1883639, hpExp := Block69888.hpExp883639, ht := by decide },
  { original := ⟨69936, by norm_num⟩, p := 883639, hp := Block69888.hp883639, r := 742168, t := 186662, hrt := by decide, hc1 := Block69888.hc1883639, hpExp := Block69888.hpExp883639, ht := by decide },
  { original := ⟨69937, by norm_num⟩, p := 883639, hp := Block69888.hp883639, r := 835655, t := 372582, hrt := by decide, hc1 := Block69888.hc1883639, hpExp := Block69888.hpExp883639, ht := by decide },
  { original := ⟨69938, by norm_num⟩, p := 883667, hp := Block69888.hp883667, r := 747595, t := 467296, hrt := by decide, hc1 := Block69888.hc1883667, hpExp := Block69888.hpExp883667, ht := by decide },
  { original := ⟨69939, by norm_num⟩, p := 883691, hp := Block69888.hp883691, r := 22560, t := 269029, hrt := by decide, hc1 := Block69888.hc1883691, hpExp := Block69888.hpExp883691, ht := by decide },
  { original := ⟨69940, by norm_num⟩, p := 883697, hp := Block69888.hp883697, r := 348474, t := 584348, hrt := by decide, hc1 := Block69888.hc1883697, hpExp := Block69888.hpExp883697, ht := by decide },
  { original := ⟨69941, by norm_num⟩, p := 883699, hp := Block69888.hp883699, r := 852263, t := 674254, hrt := by decide, hc1 := Block69888.hc1883699, hpExp := Block69888.hpExp883699, ht := by decide },
  { original := ⟨69942, by norm_num⟩, p := 883703, hp := Block69888.hp883703, r := 263022, t := 410959, hrt := by decide, hc1 := Block69888.hc1883703, hpExp := Block69888.hpExp883703, ht := by decide },
  { original := ⟨69943, by norm_num⟩, p := 883703, hp := Block69888.hp883703, r := 309209, t := 92466, hrt := by decide, hc1 := Block69888.hc1883703, hpExp := Block69888.hpExp883703, ht := by decide },
  { original := ⟨69944, by norm_num⟩, p := 883703, hp := Block69888.hp883703, r := 546242, t := 380278, hrt := by decide, hc1 := Block69888.hc1883703, hpExp := Block69888.hpExp883703, ht := by decide },
  { original := ⟨69945, by norm_num⟩, p := 883721, hp := Block69888.hp883721, r := 386310, t := 520679, hrt := by decide, hc1 := Block69888.hc1883721, hpExp := Block69888.hpExp883721, ht := by decide },
  { original := ⟨69946, by norm_num⟩, p := 883733, hp := Block69888.hp883733, r := 489166, t := 516304, hrt := by decide, hc1 := Block69888.hc1883733, hpExp := Block69888.hpExp883733, ht := by decide },
  { original := ⟨69947, by norm_num⟩, p := 883763, hp := Block69888.hp883763, r := 665593, t := 403894, hrt := by decide, hc1 := Block69888.hc1883763, hpExp := Block69888.hpExp883763, ht := by decide },
  { original := ⟨69948, by norm_num⟩, p := 883777, hp := Block69888.hp883777, r := 467123, t := 864155, hrt := by decide, hc1 := Block69888.hc1883777, hpExp := Block69888.hpExp883777, ht := by decide },
  { original := ⟨69949, by norm_num⟩, p := 883781, hp := Block69888.hp883781, r := 339479, t := 821250, hrt := by decide, hc1 := Block69888.hc1883781, hpExp := Block69888.hpExp883781, ht := by decide },
  { original := ⟨69950, by norm_num⟩, p := 883807, hp := Block69888.hp883807, r := 270774, t := 496105, hrt := by decide, hc1 := Block69888.hc1883807, hpExp := Block69888.hpExp883807, ht := by decide },
  { original := ⟨69951, by norm_num⟩, p := 883871, hp := Block69888.hp883871, r := 489232, t := 90971, hrt := by decide, hc1 := Block69888.hc1883871, hpExp := Block69888.hpExp883871, ht := by decide },
  { original := ⟨69952, by norm_num⟩, p := 883877, hp := Block69888.hp883877, r := 159308, t := 13840, hrt := by decide, hc1 := Block69888.hc1883877, hpExp := Block69888.hpExp883877, ht := by decide },
  { original := ⟨69953, by norm_num⟩, p := 883877, hp := Block69888.hp883877, r := 272015, t := 540762, hrt := by decide, hc1 := Block69888.hc1883877, hpExp := Block69888.hpExp883877, ht := by decide },
  { original := ⟨69954, by norm_num⟩, p := 883877, hp := Block69888.hp883877, r := 401532, t := 329275, hrt := by decide, hc1 := Block69888.hc1883877, hpExp := Block69888.hpExp883877, ht := by decide },
  { original := ⟨69955, by norm_num⟩, p := 883921, hp := Block69888.hp883921, r := 275129, t := 474239, hrt := by decide, hc1 := Block69888.hc1883921, hpExp := Block69888.hpExp883921, ht := by decide },
  { original := ⟨69956, by norm_num⟩, p := 883963, hp := Block69888.hp883963, r := 630985, t := 531951, hrt := by decide, hc1 := Block69888.hc1883963, hpExp := Block69888.hpExp883963, ht := by decide },
  { original := ⟨69957, by norm_num⟩, p := 883969, hp := Block69888.hp883969, r := 304695, t := 20547, hrt := by decide, hc1 := Block69888.hc1883969, hpExp := Block69888.hpExp883969, ht := by decide },
  { original := ⟨69958, by norm_num⟩, p := 883973, hp := Block69888.hp883973, r := 248601, t := 626556, hrt := by decide, hc1 := Block69888.hc1883973, hpExp := Block69888.hpExp883973, ht := by decide },
  { original := ⟨69959, by norm_num⟩, p := 883973, hp := Block69888.hp883973, r := 569579, t := 94725, hrt := by decide, hc1 := Block69888.hc1883973, hpExp := Block69888.hpExp883973, ht := by decide },
  { original := ⟨69960, by norm_num⟩, p := 883973, hp := Block69888.hp883973, r := 727544, t := 162692, hrt := by decide, hc1 := Block69888.hc1883973, hpExp := Block69888.hpExp883973, ht := by decide },
  { original := ⟨69961, by norm_num⟩, p := 883979, hp := Block69888.hp883979, r := 872806, t := 850809, hrt := by decide, hc1 := Block69888.hc1883979, hpExp := Block69888.hpExp883979, ht := by decide },
  { original := ⟨69962, by norm_num⟩, p := 884003, hp := Block69888.hp884003, r := 543322, t := 654216, hrt := by decide, hc1 := Block69888.hc1884003, hpExp := Block69888.hpExp884003, ht := by decide },
  { original := ⟨69963, by norm_num⟩, p := 884011, hp := Block69888.hp884011, r := 881796, t := 664911, hrt := by decide, hc1 := Block69888.hc1884011, hpExp := Block69888.hpExp884011, ht := by decide },
  { original := ⟨69964, by norm_num⟩, p := 884069, hp := Block69888.hp884069, r := 57182, t := 142729, hrt := by decide, hc1 := Block69888.hc1884069, hpExp := Block69888.hpExp884069, ht := by decide },
  { original := ⟨69965, by norm_num⟩, p := 884087, hp := Block69888.hp884087, r := 864095, t := 244798, hrt := by decide, hc1 := Block69888.hc1884087, hpExp := Block69888.hpExp884087, ht := by decide },
  { original := ⟨69966, by norm_num⟩, p := 884111, hp := Block69888.hp884111, r := 222262, t := 786569, hrt := by decide, hc1 := Block69888.hc1884111, hpExp := Block69888.hpExp884111, ht := by decide },
  { original := ⟨69967, by norm_num⟩, p := 884131, hp := Block69888.hp884131, r := 219503, t := 213055, hrt := by decide, hc1 := Block69888.hc1884131, hpExp := Block69888.hpExp884131, ht := by decide },
  { original := ⟨69968, by norm_num⟩, p := 884159, hp := Block69888.hp884159, r := 856162, t := 583346, hrt := by decide, hc1 := Block69888.hc1884159, hpExp := Block69888.hpExp884159, ht := by decide },
  { original := ⟨69969, by norm_num⟩, p := 884183, hp := Block69888.hp884183, r := 202969, t := 64269, hrt := by decide, hc1 := Block69888.hc1884183, hpExp := Block69888.hpExp884183, ht := by decide },
  { original := ⟨69970, by norm_num⟩, p := 884183, hp := Block69888.hp884183, r := 666785, t := 258525, hrt := by decide, hc1 := Block69888.hc1884183, hpExp := Block69888.hpExp884183, ht := by decide },
  { original := ⟨69971, by norm_num⟩, p := 884183, hp := Block69888.hp884183, r := 765653, t := 561389, hrt := by decide, hc1 := Block69888.hc1884183, hpExp := Block69888.hpExp884183, ht := by decide },
  { original := ⟨69972, by norm_num⟩, p := 884231, hp := Block69888.hp884231, r := 849320, t := 470814, hrt := by decide, hc1 := Block69888.hc1884231, hpExp := Block69888.hpExp884231, ht := by decide },
  { original := ⟨69973, by norm_num⟩, p := 884243, hp := Block69888.hp884243, r := 282867, t := 423927, hrt := by decide, hc1 := Block69888.hc1884243, hpExp := Block69888.hpExp884243, ht := by decide },
  { original := ⟨69974, by norm_num⟩, p := 884293, hp := Block69888.hp884293, r := 195722, t := 819844, hrt := by decide, hc1 := Block69888.hc1884293, hpExp := Block69888.hpExp884293, ht := by decide },
  { original := ⟨69975, by norm_num⟩, p := 884293, hp := Block69888.hp884293, r := 277666, t := 6979, hrt := by decide, hc1 := Block69888.hc1884293, hpExp := Block69888.hpExp884293, ht := by decide },
  { original := ⟨69976, by norm_num⟩, p := 884293, hp := Block69888.hp884293, r := 838920, t := 57470, hrt := by decide, hc1 := Block69888.hc1884293, hpExp := Block69888.hpExp884293, ht := by decide },
  { original := ⟨69977, by norm_num⟩, p := 884309, hp := Block69888.hp884309, r := 453000, t := 39195, hrt := by decide, hc1 := Block69888.hc1884309, hpExp := Block69888.hpExp884309, ht := by decide },
  { original := ⟨69978, by norm_num⟩, p := 884311, hp := Block69888.hp884311, r := 710921, t := 468362, hrt := by decide, hc1 := Block69888.hc1884311, hpExp := Block69888.hpExp884311, ht := by decide },
  { original := ⟨69979, by norm_num⟩, p := 884321, hp := Block69888.hp884321, r := 663079, t := 575009, hrt := by decide, hc1 := Block69888.hc1884321, hpExp := Block69888.hpExp884321, ht := by decide },
  { original := ⟨69980, by norm_num⟩, p := 884341, hp := Block69888.hp884341, r := 281417, t := 91565, hrt := by decide, hc1 := Block69888.hc1884341, hpExp := Block69888.hpExp884341, ht := by decide },
  { original := ⟨69981, by norm_num⟩, p := 884341, hp := Block69888.hp884341, r := 333091, t := 598290, hrt := by decide, hc1 := Block69888.hc1884341, hpExp := Block69888.hpExp884341, ht := by decide },
  { original := ⟨69982, by norm_num⟩, p := 884341, hp := Block69888.hp884341, r := 616750, t := 194486, hrt := by decide, hc1 := Block69888.hc1884341, hpExp := Block69888.hpExp884341, ht := by decide },
  { original := ⟨69983, by norm_num⟩, p := 884353, hp := Block69888.hp884353, r := 744434, t := 619170, hrt := by decide, hc1 := Block69888.hc1884353, hpExp := Block69888.hpExp884353, ht := by decide },
  { original := ⟨69984, by norm_num⟩, p := 884363, hp := Block69888.hp884363, r := 83814, t := 126821, hrt := by decide, hc1 := Block69888.hc1884363, hpExp := Block69888.hpExp884363, ht := by decide },
  { original := ⟨69985, by norm_num⟩, p := 884369, hp := Block69888.hp884369, r := 70598, t := 235119, hrt := by decide, hc1 := Block69888.hc1884369, hpExp := Block69888.hpExp884369, ht := by decide },
  { original := ⟨69986, by norm_num⟩, p := 884371, hp := Block69888.hp884371, r := 806545, t := 207726, hrt := by decide, hc1 := Block69888.hc1884371, hpExp := Block69888.hpExp884371, ht := by decide },
  { original := ⟨69987, by norm_num⟩, p := 884417, hp := Block69888.hp884417, r := 26696, t := 709271, hrt := by decide, hc1 := Block69888.hc1884417, hpExp := Block69888.hpExp884417, ht := by decide },
  { original := ⟨69988, by norm_num⟩, p := 884423, hp := Block69888.hp884423, r := 354055, t := 680690, hrt := by decide, hc1 := Block69888.hc1884423, hpExp := Block69888.hpExp884423, ht := by decide },
  { original := ⟨69989, by norm_num⟩, p := 884423, hp := Block69888.hp884423, r := 462682, t := 275658, hrt := by decide, hc1 := Block69888.hc1884423, hpExp := Block69888.hpExp884423, ht := by decide },
  { original := ⟨69990, by norm_num⟩, p := 884423, hp := Block69888.hp884423, r := 482771, t := 812498, hrt := by decide, hc1 := Block69888.hc1884423, hpExp := Block69888.hpExp884423, ht := by decide },
  { original := ⟨69991, by norm_num⟩, p := 884437, hp := Block69888.hp884437, r := 225187, t := 210335, hrt := by decide, hc1 := Block69888.hc1884437, hpExp := Block69888.hpExp884437, ht := by decide },
  { original := ⟨69992, by norm_num⟩, p := 884453, hp := Block69888.hp884453, r := 567775, t := 849861, hrt := by decide, hc1 := Block69888.hc1884453, hpExp := Block69888.hpExp884453, ht := by decide },
  { original := ⟨69993, by norm_num⟩, p := 884483, hp := Block69888.hp884483, r := 332860, t := 646975, hrt := by decide, hc1 := Block69888.hc1884483, hpExp := Block69888.hpExp884483, ht := by decide },
  { original := ⟨69994, by norm_num⟩, p := 884483, hp := Block69888.hp884483, r := 388496, t := 66509, hrt := by decide, hc1 := Block69888.hc1884483, hpExp := Block69888.hpExp884483, ht := by decide },
  { original := ⟨69995, by norm_num⟩, p := 884483, hp := Block69888.hp884483, r := 771382, t := 170999, hrt := by decide, hc1 := Block69888.hc1884483, hpExp := Block69888.hpExp884483, ht := by decide },
  { original := ⟨69996, by norm_num⟩, p := 884497, hp := Block69888.hp884497, r := 163642, t := 405873, hrt := by decide, hc1 := Block69888.hc1884497, hpExp := Block69888.hpExp884497, ht := by decide },
  { original := ⟨69997, by norm_num⟩, p := 884501, hp := Block69888.hp884501, r := 179913, t := 818880, hrt := by decide, hc1 := Block69888.hc1884501, hpExp := Block69888.hpExp884501, ht := by decide },
  { original := ⟨69998, by norm_num⟩, p := 884537, hp := Block69888.hp884537, r := 737766, t := 662155, hrt := by decide, hc1 := Block69888.hc1884537, hpExp := Block69888.hpExp884537, ht := by decide },
  { original := ⟨69999, by norm_num⟩, p := 884579, hp := Block69888.hp884579, r := 161440, t := 872052, hrt := by decide, hc1 := Block69888.hc1884579, hpExp := Block69888.hpExp884579, ht := by decide },
  { original := ⟨70000, by norm_num⟩, p := 884579, hp := Block69888.hp884579, r := 213187, t := 59674, hrt := by decide, hc1 := Block69888.hc1884579, hpExp := Block69888.hpExp884579, ht := by decide },
  { original := ⟨70001, by norm_num⟩, p := 884579, hp := Block69888.hp884579, r := 410635, t := 837432, hrt := by decide, hc1 := Block69888.hc1884579, hpExp := Block69888.hpExp884579, ht := by decide },
  { original := ⟨70002, by norm_num⟩, p := 884591, hp := Block69888.hp884591, r := 88204, t := 122508, hrt := by decide, hc1 := Block69888.hc1884591, hpExp := Block69888.hpExp884591, ht := by decide },
  { original := ⟨70003, by norm_num⟩, p := 884593, hp := Block69888.hp884593, r := 82855, t := 406447, hrt := by decide, hc1 := Block69888.hc1884593, hpExp := Block69888.hpExp884593, ht := by decide },
  { original := ⟨70004, by norm_num⟩, p := 884593, hp := Block69888.hp884593, r := 215676, t := 422348, hrt := by decide, hc1 := Block69888.hc1884593, hpExp := Block69888.hpExp884593, ht := by decide },
  { original := ⟨70005, by norm_num⟩, p := 884593, hp := Block69888.hp884593, r := 518910, t := 55798, hrt := by decide, hc1 := Block69888.hc1884593, hpExp := Block69888.hpExp884593, ht := by decide },
  { original := ⟨70006, by norm_num⟩, p := 884669, hp := Block69888.hp884669, r := 726246, t := 267215, hrt := by decide, hc1 := Block69888.hc1884669, hpExp := Block69888.hpExp884669, ht := by decide },
  { original := ⟨70007, by norm_num⟩, p := 884693, hp := Block69888.hp884693, r := 186576, t := 869866, hrt := by decide, hc1 := Block69888.hc1884693, hpExp := Block69888.hpExp884693, ht := by decide },
  { original := ⟨70008, by norm_num⟩, p := 884699, hp := Block69888.hp884699, r := 30628, t := 306908, hrt := by decide, hc1 := Block69888.hc1884699, hpExp := Block69888.hpExp884699, ht := by decide },
  { original := ⟨70009, by norm_num⟩, p := 884789, hp := Block69888.hp884789, r := 243544, t := 277466, hrt := by decide, hc1 := Block69888.hc1884789, hpExp := Block69888.hpExp884789, ht := by decide },
  { original := ⟨70010, by norm_num⟩, p := 884803, hp := Block69888.hp884803, r := 3794, t := 210370, hrt := by decide, hc1 := Block69888.hc1884803, hpExp := Block69888.hpExp884803, ht := by decide },
  { original := ⟨70011, by norm_num⟩, p := 884813, hp := Block69888.hp884813, r := 553521, t := 443589, hrt := by decide, hc1 := Block69888.hc1884813, hpExp := Block69888.hpExp884813, ht := by decide },
  { original := ⟨70012, by norm_num⟩, p := 884827, hp := Block69888.hp884827, r := 6896, t := 23644, hrt := by decide, hc1 := Block69888.hc1884827, hpExp := Block69888.hpExp884827, ht := by decide },
  { original := ⟨70013, by norm_num⟩, p := 884827, hp := Block69888.hp884827, r := 91337, t := 38764, hrt := by decide, hc1 := Block69888.hc1884827, hpExp := Block69888.hpExp884827, ht := by decide },
  { original := ⟨70014, by norm_num⟩, p := 884827, hp := Block69888.hp884827, r := 602859, t := 822419, hrt := by decide, hc1 := Block69888.hc1884827, hpExp := Block69888.hpExp884827, ht := by decide },
  { original := ⟨70015, by norm_num⟩, p := 884831, hp := Block69888.hp884831, r := 110142, t := 521994, hrt := by decide, hc1 := Block69888.hc1884831, hpExp := Block69888.hpExp884831, ht := by decide },
  { original := ⟨70016, by norm_num⟩, p := 884831, hp := Block69888.hp884831, r := 406939, t := 375115, hrt := by decide, hc1 := Block69888.hc1884831, hpExp := Block69888.hpExp884831, ht := by decide },
  { original := ⟨70017, by norm_num⟩, p := 884831, hp := Block69888.hp884831, r := 701092, t := 872553, hrt := by decide, hc1 := Block69888.hc1884831, hpExp := Block69888.hpExp884831, ht := by decide },
  { original := ⟨70018, by norm_num⟩, p := 884857, hp := Block69888.hp884857, r := 410017, t := 413718, hrt := by decide, hc1 := Block69888.hc1884857, hpExp := Block69888.hpExp884857, ht := by decide },
  { original := ⟨70019, by norm_num⟩, p := 884881, hp := Block69888.hp884881, r := 431383, t := 504491, hrt := by decide, hc1 := Block69888.hc1884881, hpExp := Block69888.hpExp884881, ht := by decide },
  { original := ⟨70020, by norm_num⟩, p := 884899, hp := Block69888.hp884899, r := 89237, t := 315147, hrt := by decide, hc1 := Block69888.hc1884899, hpExp := Block69888.hpExp884899, ht := by decide },
  { original := ⟨70021, by norm_num⟩, p := 884899, hp := Block69888.hp884899, r := 495619, t := 394640, hrt := by decide, hc1 := Block69888.hc1884899, hpExp := Block69888.hpExp884899, ht := by decide },
  { original := ⟨70022, by norm_num⟩, p := 884899, hp := Block69888.hp884899, r := 875655, t := 175112, hrt := by decide, hc1 := Block69888.hc1884899, hpExp := Block69888.hpExp884899, ht := by decide },
  { original := ⟨70023, by norm_num⟩, p := 884921, hp := Block69888.hp884921, r := 764183, t := 442464, hrt := by decide, hc1 := Block69888.hc1884921, hpExp := Block69888.hpExp884921, ht := by decide },
  { original := ⟨70024, by norm_num⟩, p := 884951, hp := Block69888.hp884951, r := 8319, t := 707293, hrt := by decide, hc1 := Block69888.hc1884951, hpExp := Block69888.hpExp884951, ht := by decide },
  { original := ⟨70025, by norm_num⟩, p := 884951, hp := Block69888.hp884951, r := 220720, t := 459086, hrt := by decide, hc1 := Block69888.hc1884951, hpExp := Block69888.hpExp884951, ht := by decide },
  { original := ⟨70026, by norm_num⟩, p := 884951, hp := Block69888.hp884951, r := 818170, t := 603523, hrt := by decide, hc1 := Block69888.hc1884951, hpExp := Block69888.hpExp884951, ht := by decide },
  { original := ⟨70027, by norm_num⟩, p := 884959, hp := Block69888.hp884959, r := 333340, t := 353607, hrt := by decide, hc1 := Block69888.hc1884959, hpExp := Block69888.hpExp884959, ht := by decide },
  { original := ⟨70028, by norm_num⟩, p := 884959, hp := Block69888.hp884959, r := 355066, t := 456020, hrt := by decide, hc1 := Block69888.hc1884959, hpExp := Block69888.hpExp884959, ht := by decide },
  { original := ⟨70029, by norm_num⟩, p := 884959, hp := Block69888.hp884959, r := 508955, t := 75332, hrt := by decide, hc1 := Block69888.hc1884959, hpExp := Block69888.hpExp884959, ht := by decide },
  { original := ⟨70030, by norm_num⟩, p := 884977, hp := Block69888.hp884977, r := 144885, t := 292674, hrt := by decide, hc1 := Block69888.hc1884977, hpExp := Block69888.hpExp884977, ht := by decide },
  { original := ⟨70031, by norm_num⟩, p := 884981, hp := Block69888.hp884981, r := 309778, t := 335352, hrt := by decide, hc1 := Block69888.hc1884981, hpExp := Block69888.hpExp884981, ht := by decide },
  { original := ⟨70032, by norm_num⟩, p := 884999, hp := Block69888.hp884999, r := 281626, t := 485934, hrt := by decide, hc1 := Block69888.hc1884999, hpExp := Block69888.hpExp884999, ht := by decide },
  { original := ⟨70033, by norm_num⟩, p := 885023, hp := Block69888.hp885023, r := 215619, t := 611463, hrt := by decide, hc1 := Block69888.hc1885023, hpExp := Block69888.hpExp885023, ht := by decide },
  { original := ⟨70034, by norm_num⟩, p := 885023, hp := Block69888.hp885023, r := 686986, t := 670699, hrt := by decide, hc1 := Block69888.hc1885023, hpExp := Block69888.hpExp885023, ht := by decide },
  { original := ⟨70035, by norm_num⟩, p := 885023, hp := Block69888.hp885023, r := 722051, t := 487884, hrt := by decide, hc1 := Block69888.hc1885023, hpExp := Block69888.hpExp885023, ht := by decide },
  { original := ⟨70036, by norm_num⟩, p := 885041, hp := Block69888.hp885041, r := 240323, t := 343297, hrt := by decide, hc1 := Block69888.hc1885041, hpExp := Block69888.hpExp885041, ht := by decide },
  { original := ⟨70037, by norm_num⟩, p := 885061, hp := Block69888.hp885061, r := 410595, t := 317508, hrt := by decide, hc1 := Block69888.hc1885061, hpExp := Block69888.hpExp885061, ht := by decide },
  { original := ⟨70038, by norm_num⟩, p := 885083, hp := Block69888.hp885083, r := 7062, t := 349946, hrt := by decide, hc1 := Block69888.hc1885083, hpExp := Block69888.hpExp885083, ht := by decide },
  { original := ⟨70039, by norm_num⟩, p := 885083, hp := Block69888.hp885083, r := 223480, t := 400065, hrt := by decide, hc1 := Block69888.hc1885083, hpExp := Block69888.hpExp885083, ht := by decide },
  { original := ⟨70040, by norm_num⟩, p := 885083, hp := Block69888.hp885083, r := 630811, t := 135072, hrt := by decide, hc1 := Block69888.hc1885083, hpExp := Block69888.hpExp885083, ht := by decide },
  { original := ⟨70041, by norm_num⟩, p := 885091, hp := Block69888.hp885091, r := 477236, t := 251716, hrt := by decide, hc1 := Block69888.hc1885091, hpExp := Block69888.hpExp885091, ht := by decide },
  { original := ⟨70042, by norm_num⟩, p := 885097, hp := Block69888.hp885097, r := 28211, t := 385927, hrt := by decide, hc1 := Block69888.hc1885097, hpExp := Block69888.hpExp885097, ht := by decide },
  { original := ⟨70043, by norm_num⟩, p := 885107, hp := Block69888.hp885107, r := 43800, t := 476139, hrt := by decide, hc1 := Block69888.hc1885107, hpExp := Block69888.hpExp885107, ht := by decide },
  { original := ⟨70044, by norm_num⟩, p := 885107, hp := Block69888.hp885107, r := 227359, t := 231743, hrt := by decide, hc1 := Block69888.hc1885107, hpExp := Block69888.hpExp885107, ht := by decide },
  { original := ⟨70045, by norm_num⟩, p := 885107, hp := Block69888.hp885107, r := 461881, t := 177225, hrt := by decide, hc1 := Block69888.hc1885107, hpExp := Block69888.hpExp885107, ht := by decide },
  { original := ⟨70046, by norm_num⟩, p := 885127, hp := Block69888.hp885127, r := 245148, t := 590210, hrt := by decide, hc1 := Block69888.hc1885127, hpExp := Block69888.hpExp885127, ht := by decide },
  { original := ⟨70047, by norm_num⟩, p := 885127, hp := Block69888.hp885127, r := 646492, t := 688384, hrt := by decide, hc1 := Block69888.hc1885127, hpExp := Block69888.hpExp885127, ht := by decide },
  { original := ⟨70048, by norm_num⟩, p := 885127, hp := Block69888.hp885127, r := 845971, t := 491660, hrt := by decide, hc1 := Block69888.hc1885127, hpExp := Block69888.hpExp885127, ht := by decide },
  { original := ⟨70049, by norm_num⟩, p := 885133, hp := Block69888.hp885133, r := 450049, t := 344174, hrt := by decide, hc1 := Block69888.hc1885133, hpExp := Block69888.hpExp885133, ht := by decide },
  { original := ⟨70050, by norm_num⟩, p := 885161, hp := Block69888.hp885161, r := 104175, t := 566097, hrt := by decide, hc1 := Block69888.hc1885161, hpExp := Block69888.hpExp885161, ht := by decide },
  { original := ⟨70051, by norm_num⟩, p := 885161, hp := Block69888.hp885161, r := 678204, t := 572558, hrt := by decide, hc1 := Block69888.hc1885161, hpExp := Block69888.hpExp885161, ht := by decide },
  { original := ⟨70052, by norm_num⟩, p := 885161, hp := Block69888.hp885161, r := 747982, t := 631667, hrt := by decide, hc1 := Block69888.hc1885161, hpExp := Block69888.hpExp885161, ht := by decide },
  { original := ⟨70053, by norm_num⟩, p := 885163, hp := Block69888.hp885163, r := 106737, t := 249996, hrt := by decide, hc1 := Block69888.hc1885163, hpExp := Block69888.hpExp885163, ht := by decide },
  { original := ⟨70054, by norm_num⟩, p := 885217, hp := Block69888.hp885217, r := 160679, t := 400158, hrt := by decide, hc1 := Block69888.hc1885217, hpExp := Block69888.hpExp885217, ht := by decide },
  { original := ⟨70055, by norm_num⟩, p := 885223, hp := Block69888.hp885223, r := 752844, t := 240849, hrt := by decide, hc1 := Block69888.hc1885223, hpExp := Block69888.hpExp885223, ht := by decide },
  { original := ⟨70056, by norm_num⟩, p := 885223, hp := Block69888.hp885223, r := 753156, t := 358937, hrt := by decide, hc1 := Block69888.hc1885223, hpExp := Block69888.hpExp885223, ht := by decide },
  { original := ⟨70057, by norm_num⟩, p := 885223, hp := Block69888.hp885223, r := 774851, t := 285437, hrt := by decide, hc1 := Block69888.hc1885223, hpExp := Block69888.hpExp885223, ht := by decide },
  { original := ⟨70058, by norm_num⟩, p := 885233, hp := Block69888.hp885233, r := 555259, t := 488086, hrt := by decide, hc1 := Block69888.hc1885233, hpExp := Block69888.hpExp885233, ht := by decide },
  { original := ⟨70059, by norm_num⟩, p := 885233, hp := Block69888.hp885233, r := 581630, t := 657874, hrt := by decide, hc1 := Block69888.hc1885233, hpExp := Block69888.hpExp885233, ht := by decide },
  { original := ⟨70060, by norm_num⟩, p := 885233, hp := Block69888.hp885233, r := 717615, t := 624506, hrt := by decide, hc1 := Block69888.hc1885233, hpExp := Block69888.hpExp885233, ht := by decide },
  { original := ⟨70061, by norm_num⟩, p := 885239, hp := Block69888.hp885239, r := 110244, t := 173371, hrt := by decide, hc1 := Block69888.hc1885239, hpExp := Block69888.hpExp885239, ht := by decide },
  { original := ⟨70062, by norm_num⟩, p := 885239, hp := Block69888.hp885239, r := 436100, t := 81019, hrt := by decide, hc1 := Block69888.hc1885239, hpExp := Block69888.hpExp885239, ht := by decide },
  { original := ⟨70063, by norm_num⟩, p := 885239, hp := Block69888.hp885239, r := 803338, t := 630849, hrt := by decide, hc1 := Block69888.hc1885239, hpExp := Block69888.hpExp885239, ht := by decide },
  { original := ⟨70064, by norm_num⟩, p := 885251, hp := Block69888.hp885251, r := 786171, t := 654362, hrt := by decide, hc1 := Block69888.hc1885251, hpExp := Block69888.hpExp885251, ht := by decide },
  { original := ⟨70065, by norm_num⟩, p := 885257, hp := Block69888.hp885257, r := 537545, t := 745588, hrt := by decide, hc1 := Block69888.hc1885257, hpExp := Block69888.hpExp885257, ht := by decide },
  { original := ⟨70066, by norm_num⟩, p := 885289, hp := Block69888.hp885289, r := 510761, t := 434577, hrt := by decide, hc1 := Block69888.hc1885289, hpExp := Block69888.hpExp885289, ht := by decide },
  { original := ⟨70067, by norm_num⟩, p := 885301, hp := Block69888.hp885301, r := 671586, t := 95504, hrt := by decide, hc1 := Block69888.hc1885301, hpExp := Block69888.hpExp885301, ht := by decide },
  { original := ⟨70068, by norm_num⟩, p := 885331, hp := Block69888.hp885331, r := 303401, t := 174105, hrt := by decide, hc1 := Block69888.hc1885331, hpExp := Block69888.hpExp885331, ht := by decide },
  { original := ⟨70069, by norm_num⟩, p := 885359, hp := Block69888.hp885359, r := 357207, t := 674817, hrt := by decide, hc1 := Block69888.hc1885359, hpExp := Block69888.hpExp885359, ht := by decide },
  { original := ⟨70070, by norm_num⟩, p := 885359, hp := Block69888.hp885359, r := 523471, t := 235203, hrt := by decide, hc1 := Block69888.hc1885359, hpExp := Block69888.hpExp885359, ht := by decide },
  { original := ⟨70071, by norm_num⟩, p := 885359, hp := Block69888.hp885359, r := 544244, t := 860698, hrt := by decide, hc1 := Block69888.hc1885359, hpExp := Block69888.hpExp885359, ht := by decide },
  { original := ⟨70072, by norm_num⟩, p := 885383, hp := Block69888.hp885383, r := 413958, t := 518827, hrt := by decide, hc1 := Block69888.hc1885383, hpExp := Block69888.hpExp885383, ht := by decide },
  { original := ⟨70073, by norm_num⟩, p := 885383, hp := Block69888.hp885383, r := 493585, t := 335724, hrt := by decide, hc1 := Block69888.hc1885383, hpExp := Block69888.hpExp885383, ht := by decide },
  { original := ⟨70074, by norm_num⟩, p := 885383, hp := Block69888.hp885383, r := 563237, t := 30832, hrt := by decide, hc1 := Block69888.hc1885383, hpExp := Block69888.hpExp885383, ht := by decide },
  { original := ⟨70075, by norm_num⟩, p := 885389, hp := Block69888.hp885389, r := 186102, t := 840415, hrt := by decide, hc1 := Block69888.hc1885389, hpExp := Block69888.hpExp885389, ht := by decide },
  { original := ⟨70076, by norm_num⟩, p := 885397, hp := Block69888.hp885397, r := 451724, t := 523647, hrt := by decide, hc1 := Block69888.hc1885397, hpExp := Block69888.hpExp885397, ht := by decide },
  { original := ⟨70077, by norm_num⟩, p := 885421, hp := Block69888.hp885421, r := 604223, t := 295772, hrt := by decide, hc1 := Block69888.hc1885421, hpExp := Block69888.hpExp885421, ht := by decide },
  { original := ⟨70078, by norm_num⟩, p := 885427, hp := Block69888.hp885427, r := 39886, t := 167281, hrt := by decide, hc1 := Block69888.hc1885427, hpExp := Block69888.hpExp885427, ht := by decide },
  { original := ⟨70079, by norm_num⟩, p := 885427, hp := Block69888.hp885427, r := 196688, t := 6951, hrt := by decide, hc1 := Block69888.hc1885427, hpExp := Block69888.hpExp885427, ht := by decide },
  { original := ⟨70080, by norm_num⟩, p := 885427, hp := Block69888.hp885427, r := 280454, t := 711195, hrt := by decide, hc1 := Block69888.hc1885427, hpExp := Block69888.hpExp885427, ht := by decide },
  { original := ⟨70081, by norm_num⟩, p := 885473, hp := Block69888.hp885473, r := 389129, t := 353959, hrt := by decide, hc1 := Block69888.hc1885473, hpExp := Block69888.hpExp885473, ht := by decide },
  { original := ⟨70082, by norm_num⟩, p := 885487, hp := Block69888.hp885487, r := 131394, t := 779770, hrt := by decide, hc1 := Block69888.hc1885487, hpExp := Block69888.hpExp885487, ht := by decide },
  { original := ⟨70083, by norm_num⟩, p := 885487, hp := Block69888.hp885487, r := 154660, t := 660335, hrt := by decide, hc1 := Block69888.hc1885487, hpExp := Block69888.hpExp885487, ht := by decide },
  { original := ⟨70084, by norm_num⟩, p := 885487, hp := Block69888.hp885487, r := 570833, t := 330869, hrt := by decide, hc1 := Block69888.hc1885487, hpExp := Block69888.hpExp885487, ht := by decide },
  { original := ⟨70085, by norm_num⟩, p := 885497, hp := Block69888.hp885497, r := 21151, t := 523847, hrt := by decide, hc1 := Block69888.hc1885497, hpExp := Block69888.hpExp885497, ht := by decide },
  { original := ⟨70086, by norm_num⟩, p := 885503, hp := Block69888.hp885503, r := 582690, t := 524628, hrt := by decide, hc1 := Block69888.hc1885503, hpExp := Block69888.hpExp885503, ht := by decide },
  { original := ⟨70087, by norm_num⟩, p := 885509, hp := Block69888.hp885509, r := 224064, t := 185574, hrt := by decide, hc1 := Block69888.hc1885509, hpExp := Block69888.hpExp885509, ht := by decide },
  { original := ⟨70088, by norm_num⟩, p := 885509, hp := Block69888.hp885509, r := 298738, t := 708816, hrt := by decide, hc1 := Block69888.hc1885509, hpExp := Block69888.hpExp885509, ht := by decide },
  { original := ⟨70089, by norm_num⟩, p := 885509, hp := Block69888.hp885509, r := 574272, t := 876628, hrt := by decide, hc1 := Block69888.hc1885509, hpExp := Block69888.hpExp885509, ht := by decide },
  { original := ⟨70090, by norm_num⟩, p := 885517, hp := Block69888.hp885517, r := 858890, t := 561654, hrt := by decide, hc1 := Block69888.hc1885517, hpExp := Block69888.hpExp885517, ht := by decide },
  { original := ⟨70091, by norm_num⟩, p := 885529, hp := Block69888.hp885529, r := 254003, t := 703850, hrt := by decide, hc1 := Block69888.hc1885529, hpExp := Block69888.hpExp885529, ht := by decide },
  { original := ⟨70092, by norm_num⟩, p := 885529, hp := Block69888.hp885529, r := 321366, t := 4236, hrt := by decide, hc1 := Block69888.hc1885529, hpExp := Block69888.hpExp885529, ht := by decide },
  { original := ⟨70093, by norm_num⟩, p := 885529, hp := Block69888.hp885529, r := 814474, t := 177443, hrt := by decide, hc1 := Block69888.hc1885529, hpExp := Block69888.hpExp885529, ht := by decide },
  { original := ⟨70094, by norm_num⟩, p := 885553, hp := Block69888.hp885553, r := 370389, t := 192809, hrt := by decide, hc1 := Block69888.hc1885553, hpExp := Block69888.hpExp885553, ht := by decide },
  { original := ⟨70095, by norm_num⟩, p := 885589, hp := Block69888.hp885589, r := 43234, t := 697022, hrt := by decide, hc1 := Block69888.hc1885589, hpExp := Block69888.hpExp885589, ht := by decide },
  { original := ⟨70096, by norm_num⟩, p := 885607, hp := Block69888.hp885607, r := 21769, t := 688925, hrt := by decide, hc1 := Block69888.hc1885607, hpExp := Block69888.hpExp885607, ht := by decide },
  { original := ⟨70097, by norm_num⟩, p := 885713, hp := Block69888.hp885713, r := 315206, t := 427977, hrt := by decide, hc1 := Block69888.hc1885713, hpExp := Block69888.hpExp885713, ht := by decide },
  { original := ⟨70098, by norm_num⟩, p := 885727, hp := Block69888.hp885727, r := 167966, t := 36770, hrt := by decide, hc1 := Block69888.hc1885727, hpExp := Block69888.hpExp885727, ht := by decide },
  { original := ⟨70099, by norm_num⟩, p := 885737, hp := Block69888.hp885737, r := 682441, t := 564759, hrt := by decide, hc1 := Block69888.hc1885737, hpExp := Block69888.hpExp885737, ht := by decide },
  { original := ⟨70100, by norm_num⟩, p := 885737, hp := Block69888.hp885737, r := 747225, t := 577977, hrt := by decide, hc1 := Block69888.hc1885737, hpExp := Block69888.hpExp885737, ht := by decide },
  { original := ⟨70101, by norm_num⟩, p := 885737, hp := Block69888.hp885737, r := 843366, t := 628738, hrt := by decide, hc1 := Block69888.hc1885737, hpExp := Block69888.hpExp885737, ht := by decide },
  { original := ⟨70102, by norm_num⟩, p := 885793, hp := Block69888.hp885793, r := 196263, t := 552175, hrt := by decide, hc1 := Block69888.hc1885793, hpExp := Block69888.hpExp885793, ht := by decide },
  { original := ⟨70103, by norm_num⟩, p := 885793, hp := Block69888.hp885793, r := 280218, t := 613466, hrt := by decide, hc1 := Block69888.hc1885793, hpExp := Block69888.hpExp885793, ht := by decide },
  { original := ⟨70104, by norm_num⟩, p := 885793, hp := Block69888.hp885793, r := 794735, t := 605945, hrt := by decide, hc1 := Block69888.hc1885793, hpExp := Block69888.hpExp885793, ht := by decide },
  { original := ⟨70105, by norm_num⟩, p := 885803, hp := Block69888.hp885803, r := 636391, t := 344464, hrt := by decide, hc1 := Block69888.hc1885803, hpExp := Block69888.hpExp885803, ht := by decide },
  { original := ⟨70106, by norm_num⟩, p := 885803, hp := Block69888.hp885803, r := 677822, t := 470223, hrt := by decide, hc1 := Block69888.hc1885803, hpExp := Block69888.hpExp885803, ht := by decide },
  { original := ⟨70107, by norm_num⟩, p := 885803, hp := Block69888.hp885803, r := 775749, t := 71116, hrt := by decide, hc1 := Block69888.hc1885803, hpExp := Block69888.hpExp885803, ht := by decide },
  { original := ⟨70108, by norm_num⟩, p := 885811, hp := Block69888.hp885811, r := 836817, t := 296159, hrt := by decide, hc1 := Block69888.hc1885811, hpExp := Block69888.hpExp885811, ht := by decide },
  { original := ⟨70109, by norm_num⟩, p := 885821, hp := Block69888.hp885821, r := 4556, t := 187149, hrt := by decide, hc1 := Block69888.hc1885821, hpExp := Block69888.hpExp885821, ht := by decide },
  { original := ⟨70110, by norm_num⟩, p := 885823, hp := Block69888.hp885823, r := 222803, t := 41870, hrt := by decide, hc1 := Block69888.hc1885823, hpExp := Block69888.hpExp885823, ht := by decide },
  { original := ⟨70111, by norm_num⟩, p := 885839, hp := Block69888.hp885839, r := 108455, t := 255496, hrt := by decide, hc1 := Block69888.hc1885839, hpExp := Block69888.hpExp885839, ht := by decide },
  { original := ⟨70112, by norm_num⟩, p := 885839, hp := Block69888.hp885839, r := 503525, t := 694272, hrt := by decide, hc1 := Block69888.hc1885839, hpExp := Block69888.hpExp885839, ht := by decide },
  { original := ⟨70113, by norm_num⟩, p := 885839, hp := Block69888.hp885839, r := 795134, t := 821910, hrt := by decide, hc1 := Block69888.hc1885839, hpExp := Block69888.hpExp885839, ht := by decide },
  { original := ⟨70114, by norm_num⟩, p := 885881, hp := Block69888.hp885881, r := 87657, t := 343682, hrt := by decide, hc1 := Block69888.hc1885881, hpExp := Block69888.hpExp885881, ht := by decide },
  { original := ⟨70115, by norm_num⟩, p := 885889, hp := Block69888.hp885889, r := 746979, t := 686747, hrt := by decide, hc1 := Block69888.hc1885889, hpExp := Block69888.hpExp885889, ht := by decide },
  { original := ⟨70116, by norm_num⟩, p := 885893, hp := Block69888.hp885893, r := 346132, t := 560263, hrt := by decide, hc1 := Block69888.hc1885893, hpExp := Block69888.hpExp885893, ht := by decide },
  { original := ⟨70117, by norm_num⟩, p := 885919, hp := Block69888.hp885919, r := 74301, t := 98980, hrt := by decide, hc1 := Block69888.hc1885919, hpExp := Block69888.hpExp885919, ht := by decide },
  { original := ⟨70118, by norm_num⟩, p := 885923, hp := Block69888.hp885923, r := 179911, t := 690455, hrt := by decide, hc1 := Block69888.hc1885923, hpExp := Block69888.hpExp885923, ht := by decide },
  { original := ⟨70119, by norm_num⟩, p := 885923, hp := Block69888.hp885923, r := 302534, t := 557850, hrt := by decide, hc1 := Block69888.hc1885923, hpExp := Block69888.hpExp885923, ht := by decide },
  { original := ⟨70120, by norm_num⟩, p := 885923, hp := Block69888.hp885923, r := 807610, t := 523541, hrt := by decide, hc1 := Block69888.hc1885923, hpExp := Block69888.hpExp885923, ht := by decide },
  { original := ⟨70121, by norm_num⟩, p := 885931, hp := Block69888.hp885931, r := 279291, t := 341422, hrt := by decide, hc1 := Block69888.hc1885931, hpExp := Block69888.hpExp885931, ht := by decide },
  { original := ⟨70122, by norm_num⟩, p := 885931, hp := Block69888.hp885931, r := 405914, t := 605302, hrt := by decide, hc1 := Block69888.hc1885931, hpExp := Block69888.hpExp885931, ht := by decide },
  { original := ⟨70123, by norm_num⟩, p := 885931, hp := Block69888.hp885931, r := 566100, t := 825138, hrt := by decide, hc1 := Block69888.hc1885931, hpExp := Block69888.hpExp885931, ht := by decide },
  { original := ⟨70124, by norm_num⟩, p := 885943, hp := Block69888.hp885943, r := 50538, t := 54839, hrt := by decide, hc1 := Block69888.hc1885943, hpExp := Block69888.hpExp885943, ht := by decide },
  { original := ⟨70125, by norm_num⟩, p := 885947, hp := Block69888.hp885947, r := 124584, t := 176925, hrt := by decide, hc1 := Block69888.hc1885947, hpExp := Block69888.hpExp885947, ht := by decide },
  { original := ⟨70126, by norm_num⟩, p := 885947, hp := Block69888.hp885947, r := 333534, t := 340056, hrt := by decide, hc1 := Block69888.hc1885947, hpExp := Block69888.hpExp885947, ht := by decide },
  { original := ⟨70127, by norm_num⟩, p := 885947, hp := Block69888.hp885947, r := 557327, t := 368966, hrt := by decide, hc1 := Block69888.hc1885947, hpExp := Block69888.hpExp885947, ht := by decide },
  { original := ⟨70128, by norm_num⟩, p := 885967, hp := Block69888.hp885967, r := 713312, t := 270229, hrt := by decide, hc1 := Block69888.hc1885967, hpExp := Block69888.hpExp885967, ht := by decide },
  { original := ⟨70129, by norm_num⟩, p := 885977, hp := Block69888.hp885977, r := 411860, t := 264305, hrt := by decide, hc1 := Block69888.hc1885977, hpExp := Block69888.hpExp885977, ht := by decide },
  { original := ⟨70130, by norm_num⟩, p := 885991, hp := Block69888.hp885991, r := 265414, t := 509858, hrt := by decide, hc1 := Block69888.hc1885991, hpExp := Block69888.hpExp885991, ht := by decide },
  { original := ⟨70131, by norm_num⟩, p := 886007, hp := Block69888.hp886007, r := 502790, t := 789855, hrt := by decide, hc1 := Block69888.hc1886007, hpExp := Block69888.hpExp886007, ht := by decide },
  { original := ⟨70132, by norm_num⟩, p := 886019, hp := Block69888.hp886019, r := 290862, t := 745560, hrt := by decide, hc1 := Block69888.hc1886019, hpExp := Block69888.hpExp886019, ht := by decide },
  { original := ⟨70133, by norm_num⟩, p := 886019, hp := Block69888.hp886019, r := 347991, t := 309710, hrt := by decide, hc1 := Block69888.hc1886019, hpExp := Block69888.hpExp886019, ht := by decide },
  { original := ⟨70134, by norm_num⟩, p := 886019, hp := Block69888.hp886019, r := 422356, t := 716768, hrt := by decide, hc1 := Block69888.hc1886019, hpExp := Block69888.hpExp886019, ht := by decide },
  { original := ⟨70135, by norm_num⟩, p := 886021, hp := Block69888.hp886021, r := 535504, t := 612339, hrt := by decide, hc1 := Block69888.hc1886021, hpExp := Block69888.hpExp886021, ht := by decide },
  { original := ⟨70136, by norm_num⟩, p := 886031, hp := Block69888.hp886031, r := 459418, t := 561497, hrt := by decide, hc1 := Block69888.hc1886031, hpExp := Block69888.hpExp886031, ht := by decide },
  { original := ⟨70137, by norm_num⟩, p := 886043, hp := Block69888.hp886043, r := 420017, t := 287952, hrt := by decide, hc1 := Block69888.hc1886043, hpExp := Block69888.hpExp886043, ht := by decide },
  { original := ⟨70138, by norm_num⟩, p := 886069, hp := Block69888.hp886069, r := 230542, t := 451213, hrt := by decide, hc1 := Block69888.hc1886069, hpExp := Block69888.hpExp886069, ht := by decide },
  { original := ⟨70139, by norm_num⟩, p := 886097, hp := Block69888.hp886097, r := 97278, t := 118674, hrt := by decide, hc1 := Block69888.hc1886097, hpExp := Block69888.hpExp886097, ht := by decide },
  { original := ⟨70140, by norm_num⟩, p := 886117, hp := Block69888.hp886117, r := 830337, t := 705058, hrt := by decide, hc1 := Block69888.hc1886117, hpExp := Block69888.hpExp886117, ht := by decide },
  { original := ⟨70141, by norm_num⟩, p := 886129, hp := Block69888.hp886129, r := 97704, t := 423377, hrt := by decide, hc1 := Block69888.hc1886129, hpExp := Block69888.hpExp886129, ht := by decide },
  { original := ⟨70142, by norm_num⟩, p := 886163, hp := Block69888.hp886163, r := 589163, t := 807631, hrt := by decide, hc1 := Block69888.hc1886163, hpExp := Block69888.hpExp886163, ht := by decide },
  { original := ⟨70143, by norm_num⟩, p := 886177, hp := Block69888.hp886177, r := 52166, t := 354798, hrt := by decide, hc1 := Block69888.hc1886177, hpExp := Block69888.hpExp886177, ht := by decide },
  { original := ⟨70144, by norm_num⟩, p := 886181, hp := Block69888.hp886181, r := 477518, t := 583109, hrt := by decide, hc1 := Block69888.hc1886181, hpExp := Block69888.hpExp886181, ht := by decide },
  { original := ⟨70145, by norm_num⟩, p := 886183, hp := Block69888.hp886183, r := 624914, t := 111119, hrt := by decide, hc1 := Block69888.hc1886183, hpExp := Block69888.hpExp886183, ht := by decide },
  { original := ⟨70146, by norm_num⟩, p := 886199, hp := Block69888.hp886199, r := 209774, t := 509022, hrt := by decide, hc1 := Block69888.hc1886199, hpExp := Block69888.hpExp886199, ht := by decide },
  { original := ⟨70147, by norm_num⟩, p := 886241, hp := Block69888.hp886241, r := 276830, t := 683632, hrt := by decide, hc1 := Block69888.hc1886241, hpExp := Block69888.hpExp886241, ht := by decide },
  { original := ⟨70148, by norm_num⟩, p := 886243, hp := Block69888.hp886243, r := 455107, t := 161494, hrt := by decide, hc1 := Block69888.hc1886243, hpExp := Block69888.hpExp886243, ht := by decide },
  { original := ⟨70149, by norm_num⟩, p := 886243, hp := Block69888.hp886243, r := 672070, t := 695218, hrt := by decide, hc1 := Block69888.hc1886243, hpExp := Block69888.hpExp886243, ht := by decide },
  { original := ⟨70150, by norm_num⟩, p := 886243, hp := Block69888.hp886243, r := 764079, t := 29531, hrt := by decide, hc1 := Block69888.hc1886243, hpExp := Block69888.hpExp886243, ht := by decide },
  { original := ⟨70151, by norm_num⟩, p := 886271, hp := Block69888.hp886271, r := 763362, t := 183037, hrt := by decide, hc1 := Block69888.hc1886271, hpExp := Block69888.hpExp886271, ht := by decide },
  { original := ⟨70152, by norm_num⟩, p := 886283, hp := Block69888.hp886283, r := 142213, t := 47547, hrt := by decide, hc1 := Block69888.hc1886283, hpExp := Block69888.hpExp886283, ht := by decide },
  { original := ⟨70153, by norm_num⟩, p := 886337, hp := Block69888.hp886337, r := 643458, t := 491293, hrt := by decide, hc1 := Block69888.hc1886337, hpExp := Block69888.hpExp886337, ht := by decide },
  { original := ⟨70154, by norm_num⟩, p := 886339, hp := Block69888.hp886339, r := 325652, t := 692679, hrt := by decide, hc1 := Block69888.hc1886339, hpExp := Block69888.hpExp886339, ht := by decide },
  { original := ⟨70155, by norm_num⟩, p := 886339, hp := Block69888.hp886339, r := 330247, t := 538563, hrt := by decide, hc1 := Block69888.hc1886339, hpExp := Block69888.hpExp886339, ht := by decide },
  { original := ⟨70156, by norm_num⟩, p := 886339, hp := Block69888.hp886339, r := 875925, t := 541436, hrt := by decide, hc1 := Block69888.hc1886339, hpExp := Block69888.hpExp886339, ht := by decide },
  { original := ⟨70157, by norm_num⟩, p := 886349, hp := Block69888.hp886349, r := 87921, t := 708541, hrt := by decide, hc1 := Block69888.hc1886349, hpExp := Block69888.hpExp886349, ht := by decide },
  { original := ⟨70158, by norm_num⟩, p := 886367, hp := Block69888.hp886367, r := 703363, t := 803661, hrt := by decide, hc1 := Block69888.hc1886367, hpExp := Block69888.hpExp886367, ht := by decide },
  { original := ⟨70159, by norm_num⟩, p := 886381, hp := Block69888.hp886381, r := 214982, t := 263582, hrt := by decide, hc1 := Block69888.hc1886381, hpExp := Block69888.hpExp886381, ht := by decide },
  { original := ⟨70160, by norm_num⟩, p := 886421, hp := Block69888.hp886421, r := 185923, t := 760144, hrt := by decide, hc1 := Block69888.hc1886421, hpExp := Block69888.hpExp886421, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime69888 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert69888 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert69888_original : CertSeq 69888 cert69888 := by intro i; fin_cases i <;> rfl

theorem cert69888_rawRoot (i : Fin 256) : rawEval (cert69888 i).p (cert69888 i).r = 0 := by
  exact cert_rawRoot (cert69888 i)

@[simp] theorem prime69888_absNorm (i : Fin 256) :
    (prime69888 i).asIdeal.absNorm = (cert69888 i).p := by
  simp [prime69888]

@[simp] theorem prime69888_inertiaDeg (i : Fin 256) :
    (prime69888 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime69888]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert69888_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert69888_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime69888_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime69888_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
