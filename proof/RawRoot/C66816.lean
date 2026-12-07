import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block66816
theorem hp841459 : Nat.Prime 841459 := by norm_num
theorem hc1841459 : (K28Cubic.c1 : ZMod 841459) ≠ 0 := by decide
theorem hpExp841459 : ¬ 841459 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 841459 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp841541 : Nat.Prime 841541 := by norm_num
theorem hc1841541 : (K28Cubic.c1 : ZMod 841541) ≠ 0 := by decide
theorem hpExp841541 : ¬ 841541 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 841541 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp841549 : Nat.Prime 841549 := by norm_num
theorem hc1841549 : (K28Cubic.c1 : ZMod 841549) ≠ 0 := by decide
theorem hpExp841549 : ¬ 841549 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 841549 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp841597 : Nat.Prime 841597 := by norm_num
theorem hc1841597 : (K28Cubic.c1 : ZMod 841597) ≠ 0 := by decide
theorem hpExp841597 : ¬ 841597 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 841597 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp841651 : Nat.Prime 841651 := by norm_num
theorem hc1841651 : (K28Cubic.c1 : ZMod 841651) ≠ 0 := by decide
theorem hpExp841651 : ¬ 841651 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 841651 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp841661 : Nat.Prime 841661 := by norm_num
theorem hc1841661 : (K28Cubic.c1 : ZMod 841661) ≠ 0 := by decide
theorem hpExp841661 : ¬ 841661 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 841661 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp841663 : Nat.Prime 841663 := by norm_num
theorem hc1841663 : (K28Cubic.c1 : ZMod 841663) ≠ 0 := by decide
theorem hpExp841663 : ¬ 841663 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 841663 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp841691 : Nat.Prime 841691 := by norm_num
theorem hc1841691 : (K28Cubic.c1 : ZMod 841691) ≠ 0 := by decide
theorem hpExp841691 : ¬ 841691 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 841691 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp841697 : Nat.Prime 841697 := by norm_num
theorem hc1841697 : (K28Cubic.c1 : ZMod 841697) ≠ 0 := by decide
theorem hpExp841697 : ¬ 841697 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 841697 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp841727 : Nat.Prime 841727 := by norm_num
theorem hc1841727 : (K28Cubic.c1 : ZMod 841727) ≠ 0 := by decide
theorem hpExp841727 : ¬ 841727 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 841727 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp841741 : Nat.Prime 841741 := by norm_num
theorem hc1841741 : (K28Cubic.c1 : ZMod 841741) ≠ 0 := by decide
theorem hpExp841741 : ¬ 841741 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 841741 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp841751 : Nat.Prime 841751 := by norm_num
theorem hc1841751 : (K28Cubic.c1 : ZMod 841751) ≠ 0 := by decide
theorem hpExp841751 : ¬ 841751 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 841751 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp841801 : Nat.Prime 841801 := by norm_num
theorem hc1841801 : (K28Cubic.c1 : ZMod 841801) ≠ 0 := by decide
theorem hpExp841801 : ¬ 841801 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 841801 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp841849 : Nat.Prime 841849 := by norm_num
theorem hc1841849 : (K28Cubic.c1 : ZMod 841849) ≠ 0 := by decide
theorem hpExp841849 : ¬ 841849 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 841849 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp841859 : Nat.Prime 841859 := by norm_num
theorem hc1841859 : (K28Cubic.c1 : ZMod 841859) ≠ 0 := by decide
theorem hpExp841859 : ¬ 841859 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 841859 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp841873 : Nat.Prime 841873 := by norm_num
theorem hc1841873 : (K28Cubic.c1 : ZMod 841873) ≠ 0 := by decide
theorem hpExp841873 : ¬ 841873 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 841873 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp841889 : Nat.Prime 841889 := by norm_num
theorem hc1841889 : (K28Cubic.c1 : ZMod 841889) ≠ 0 := by decide
theorem hpExp841889 : ¬ 841889 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 841889 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp841927 : Nat.Prime 841927 := by norm_num
theorem hc1841927 : (K28Cubic.c1 : ZMod 841927) ≠ 0 := by decide
theorem hpExp841927 : ¬ 841927 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 841927 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp841931 : Nat.Prime 841931 := by norm_num
theorem hc1841931 : (K28Cubic.c1 : ZMod 841931) ≠ 0 := by decide
theorem hpExp841931 : ¬ 841931 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 841931 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp841979 : Nat.Prime 841979 := by norm_num
theorem hc1841979 : (K28Cubic.c1 : ZMod 841979) ≠ 0 := by decide
theorem hpExp841979 : ¬ 841979 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 841979 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp841987 : Nat.Prime 841987 := by norm_num
theorem hc1841987 : (K28Cubic.c1 : ZMod 841987) ≠ 0 := by decide
theorem hpExp841987 : ¬ 841987 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 841987 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp842021 : Nat.Prime 842021 := by norm_num
theorem hc1842021 : (K28Cubic.c1 : ZMod 842021) ≠ 0 := by decide
theorem hpExp842021 : ¬ 842021 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 842021 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp842041 : Nat.Prime 842041 := by norm_num
theorem hc1842041 : (K28Cubic.c1 : ZMod 842041) ≠ 0 := by decide
theorem hpExp842041 : ¬ 842041 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 842041 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp842047 : Nat.Prime 842047 := by norm_num
theorem hc1842047 : (K28Cubic.c1 : ZMod 842047) ≠ 0 := by decide
theorem hpExp842047 : ¬ 842047 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 842047 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp842063 : Nat.Prime 842063 := by norm_num
theorem hc1842063 : (K28Cubic.c1 : ZMod 842063) ≠ 0 := by decide
theorem hpExp842063 : ¬ 842063 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 842063 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp842071 : Nat.Prime 842071 := by norm_num
theorem hc1842071 : (K28Cubic.c1 : ZMod 842071) ≠ 0 := by decide
theorem hpExp842071 : ¬ 842071 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 842071 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp842077 : Nat.Prime 842077 := by norm_num
theorem hc1842077 : (K28Cubic.c1 : ZMod 842077) ≠ 0 := by decide
theorem hpExp842077 : ¬ 842077 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 842077 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp842081 : Nat.Prime 842081 := by norm_num
theorem hc1842081 : (K28Cubic.c1 : ZMod 842081) ≠ 0 := by decide
theorem hpExp842081 : ¬ 842081 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 842081 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp842087 : Nat.Prime 842087 := by norm_num
theorem hc1842087 : (K28Cubic.c1 : ZMod 842087) ≠ 0 := by decide
theorem hpExp842087 : ¬ 842087 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 842087 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp842089 : Nat.Prime 842089 := by norm_num
theorem hc1842089 : (K28Cubic.c1 : ZMod 842089) ≠ 0 := by decide
theorem hpExp842089 : ¬ 842089 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 842089 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp842111 : Nat.Prime 842111 := by norm_num
theorem hc1842111 : (K28Cubic.c1 : ZMod 842111) ≠ 0 := by decide
theorem hpExp842111 : ¬ 842111 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 842111 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp842141 : Nat.Prime 842141 := by norm_num
theorem hc1842141 : (K28Cubic.c1 : ZMod 842141) ≠ 0 := by decide
theorem hpExp842141 : ¬ 842141 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 842141 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp842147 : Nat.Prime 842147 := by norm_num
theorem hc1842147 : (K28Cubic.c1 : ZMod 842147) ≠ 0 := by decide
theorem hpExp842147 : ¬ 842147 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 842147 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp842159 : Nat.Prime 842159 := by norm_num
theorem hc1842159 : (K28Cubic.c1 : ZMod 842159) ≠ 0 := by decide
theorem hpExp842159 : ¬ 842159 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 842159 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp842161 : Nat.Prime 842161 := by norm_num
theorem hc1842161 : (K28Cubic.c1 : ZMod 842161) ≠ 0 := by decide
theorem hpExp842161 : ¬ 842161 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 842161 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp842167 : Nat.Prime 842167 := by norm_num
theorem hc1842167 : (K28Cubic.c1 : ZMod 842167) ≠ 0 := by decide
theorem hpExp842167 : ¬ 842167 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 842167 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp842183 : Nat.Prime 842183 := by norm_num
theorem hc1842183 : (K28Cubic.c1 : ZMod 842183) ≠ 0 := by decide
theorem hpExp842183 : ¬ 842183 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 842183 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp842209 : Nat.Prime 842209 := by norm_num
theorem hc1842209 : (K28Cubic.c1 : ZMod 842209) ≠ 0 := by decide
theorem hpExp842209 : ¬ 842209 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 842209 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp842249 : Nat.Prime 842249 := by norm_num
theorem hc1842249 : (K28Cubic.c1 : ZMod 842249) ≠ 0 := by decide
theorem hpExp842249 : ¬ 842249 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 842249 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp842267 : Nat.Prime 842267 := by norm_num
theorem hc1842267 : (K28Cubic.c1 : ZMod 842267) ≠ 0 := by decide
theorem hpExp842267 : ¬ 842267 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 842267 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp842291 : Nat.Prime 842291 := by norm_num
theorem hc1842291 : (K28Cubic.c1 : ZMod 842291) ≠ 0 := by decide
theorem hpExp842291 : ¬ 842291 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 842291 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp842293 : Nat.Prime 842293 := by norm_num
theorem hc1842293 : (K28Cubic.c1 : ZMod 842293) ≠ 0 := by decide
theorem hpExp842293 : ¬ 842293 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 842293 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp842311 : Nat.Prime 842311 := by norm_num
theorem hc1842311 : (K28Cubic.c1 : ZMod 842311) ≠ 0 := by decide
theorem hpExp842311 : ¬ 842311 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 842311 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp842323 : Nat.Prime 842323 := by norm_num
theorem hc1842323 : (K28Cubic.c1 : ZMod 842323) ≠ 0 := by decide
theorem hpExp842323 : ¬ 842323 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 842323 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp842339 : Nat.Prime 842339 := by norm_num
theorem hc1842339 : (K28Cubic.c1 : ZMod 842339) ≠ 0 := by decide
theorem hpExp842339 : ¬ 842339 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 842339 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp842341 : Nat.Prime 842341 := by norm_num
theorem hc1842341 : (K28Cubic.c1 : ZMod 842341) ≠ 0 := by decide
theorem hpExp842341 : ¬ 842341 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 842341 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp842353 : Nat.Prime 842353 := by norm_num
theorem hc1842353 : (K28Cubic.c1 : ZMod 842353) ≠ 0 := by decide
theorem hpExp842353 : ¬ 842353 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 842353 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp842371 : Nat.Prime 842371 := by norm_num
theorem hc1842371 : (K28Cubic.c1 : ZMod 842371) ≠ 0 := by decide
theorem hpExp842371 : ¬ 842371 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 842371 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp842393 : Nat.Prime 842393 := by norm_num
theorem hc1842393 : (K28Cubic.c1 : ZMod 842393) ≠ 0 := by decide
theorem hpExp842393 : ¬ 842393 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 842393 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp842399 : Nat.Prime 842399 := by norm_num
theorem hc1842399 : (K28Cubic.c1 : ZMod 842399) ≠ 0 := by decide
theorem hpExp842399 : ¬ 842399 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 842399 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp842407 : Nat.Prime 842407 := by norm_num
theorem hc1842407 : (K28Cubic.c1 : ZMod 842407) ≠ 0 := by decide
theorem hpExp842407 : ¬ 842407 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 842407 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp842423 : Nat.Prime 842423 := by norm_num
theorem hc1842423 : (K28Cubic.c1 : ZMod 842423) ≠ 0 := by decide
theorem hpExp842423 : ¬ 842423 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 842423 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp842447 : Nat.Prime 842447 := by norm_num
theorem hc1842447 : (K28Cubic.c1 : ZMod 842447) ≠ 0 := by decide
theorem hpExp842447 : ¬ 842447 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 842447 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp842449 : Nat.Prime 842449 := by norm_num
theorem hc1842449 : (K28Cubic.c1 : ZMod 842449) ≠ 0 := by decide
theorem hpExp842449 : ¬ 842449 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 842449 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp842473 : Nat.Prime 842473 := by norm_num
theorem hc1842473 : (K28Cubic.c1 : ZMod 842473) ≠ 0 := by decide
theorem hpExp842473 : ¬ 842473 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 842473 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp842477 : Nat.Prime 842477 := by norm_num
theorem hc1842477 : (K28Cubic.c1 : ZMod 842477) ≠ 0 := by decide
theorem hpExp842477 : ¬ 842477 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 842477 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp842489 : Nat.Prime 842489 := by norm_num
theorem hc1842489 : (K28Cubic.c1 : ZMod 842489) ≠ 0 := by decide
theorem hpExp842489 : ¬ 842489 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 842489 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp842497 : Nat.Prime 842497 := by norm_num
theorem hc1842497 : (K28Cubic.c1 : ZMod 842497) ≠ 0 := by decide
theorem hpExp842497 : ¬ 842497 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 842497 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp842507 : Nat.Prime 842507 := by norm_num
theorem hc1842507 : (K28Cubic.c1 : ZMod 842507) ≠ 0 := by decide
theorem hpExp842507 : ¬ 842507 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 842507 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp842551 : Nat.Prime 842551 := by norm_num
theorem hc1842551 : (K28Cubic.c1 : ZMod 842551) ≠ 0 := by decide
theorem hpExp842551 : ¬ 842551 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 842551 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp842581 : Nat.Prime 842581 := by norm_num
theorem hc1842581 : (K28Cubic.c1 : ZMod 842581) ≠ 0 := by decide
theorem hpExp842581 : ¬ 842581 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 842581 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp842587 : Nat.Prime 842587 := by norm_num
theorem hc1842587 : (K28Cubic.c1 : ZMod 842587) ≠ 0 := by decide
theorem hpExp842587 : ¬ 842587 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 842587 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp842599 : Nat.Prime 842599 := by norm_num
theorem hc1842599 : (K28Cubic.c1 : ZMod 842599) ≠ 0 := by decide
theorem hpExp842599 : ¬ 842599 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 842599 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp842617 : Nat.Prime 842617 := by norm_num
theorem hc1842617 : (K28Cubic.c1 : ZMod 842617) ≠ 0 := by decide
theorem hpExp842617 : ¬ 842617 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 842617 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp842627 : Nat.Prime 842627 := by norm_num
theorem hc1842627 : (K28Cubic.c1 : ZMod 842627) ≠ 0 := by decide
theorem hpExp842627 : ¬ 842627 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 842627 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp842701 : Nat.Prime 842701 := by norm_num
theorem hc1842701 : (K28Cubic.c1 : ZMod 842701) ≠ 0 := by decide
theorem hpExp842701 : ¬ 842701 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 842701 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp842747 : Nat.Prime 842747 := by norm_num
theorem hc1842747 : (K28Cubic.c1 : ZMod 842747) ≠ 0 := by decide
theorem hpExp842747 : ¬ 842747 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 842747 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp842767 : Nat.Prime 842767 := by norm_num
theorem hc1842767 : (K28Cubic.c1 : ZMod 842767) ≠ 0 := by decide
theorem hpExp842767 : ¬ 842767 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 842767 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp842771 : Nat.Prime 842771 := by norm_num
theorem hc1842771 : (K28Cubic.c1 : ZMod 842771) ≠ 0 := by decide
theorem hpExp842771 : ¬ 842771 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 842771 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp842801 : Nat.Prime 842801 := by norm_num
theorem hc1842801 : (K28Cubic.c1 : ZMod 842801) ≠ 0 := by decide
theorem hpExp842801 : ¬ 842801 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 842801 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp842813 : Nat.Prime 842813 := by norm_num
theorem hc1842813 : (K28Cubic.c1 : ZMod 842813) ≠ 0 := by decide
theorem hpExp842813 : ¬ 842813 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 842813 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp842819 : Nat.Prime 842819 := by norm_num
theorem hc1842819 : (K28Cubic.c1 : ZMod 842819) ≠ 0 := by decide
theorem hpExp842819 : ¬ 842819 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 842819 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp842857 : Nat.Prime 842857 := by norm_num
theorem hc1842857 : (K28Cubic.c1 : ZMod 842857) ≠ 0 := by decide
theorem hpExp842857 : ¬ 842857 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 842857 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp842869 : Nat.Prime 842869 := by norm_num
theorem hc1842869 : (K28Cubic.c1 : ZMod 842869) ≠ 0 := by decide
theorem hpExp842869 : ¬ 842869 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 842869 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp842879 : Nat.Prime 842879 := by norm_num
theorem hc1842879 : (K28Cubic.c1 : ZMod 842879) ≠ 0 := by decide
theorem hpExp842879 : ¬ 842879 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 842879 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp842939 : Nat.Prime 842939 := by norm_num
theorem hc1842939 : (K28Cubic.c1 : ZMod 842939) ≠ 0 := by decide
theorem hpExp842939 : ¬ 842939 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 842939 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp842951 : Nat.Prime 842951 := by norm_num
theorem hc1842951 : (K28Cubic.c1 : ZMod 842951) ≠ 0 := by decide
theorem hpExp842951 : ¬ 842951 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 842951 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp842957 : Nat.Prime 842957 := by norm_num
theorem hc1842957 : (K28Cubic.c1 : ZMod 842957) ≠ 0 := by decide
theorem hpExp842957 : ¬ 842957 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 842957 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp842969 : Nat.Prime 842969 := by norm_num
theorem hc1842969 : (K28Cubic.c1 : ZMod 842969) ≠ 0 := by decide
theorem hpExp842969 : ¬ 842969 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 842969 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp842977 : Nat.Prime 842977 := by norm_num
theorem hc1842977 : (K28Cubic.c1 : ZMod 842977) ≠ 0 := by decide
theorem hpExp842977 : ¬ 842977 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 842977 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp842981 : Nat.Prime 842981 := by norm_num
theorem hc1842981 : (K28Cubic.c1 : ZMod 842981) ≠ 0 := by decide
theorem hpExp842981 : ¬ 842981 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 842981 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp842987 : Nat.Prime 842987 := by norm_num
theorem hc1842987 : (K28Cubic.c1 : ZMod 842987) ≠ 0 := by decide
theorem hpExp842987 : ¬ 842987 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 842987 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp842993 : Nat.Prime 842993 := by norm_num
theorem hc1842993 : (K28Cubic.c1 : ZMod 842993) ≠ 0 := by decide
theorem hpExp842993 : ¬ 842993 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 842993 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp843067 : Nat.Prime 843067 := by norm_num
theorem hc1843067 : (K28Cubic.c1 : ZMod 843067) ≠ 0 := by decide
theorem hpExp843067 : ¬ 843067 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 843067 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp843079 : Nat.Prime 843079 := by norm_num
theorem hc1843079 : (K28Cubic.c1 : ZMod 843079) ≠ 0 := by decide
theorem hpExp843079 : ¬ 843079 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 843079 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp843103 : Nat.Prime 843103 := by norm_num
theorem hc1843103 : (K28Cubic.c1 : ZMod 843103) ≠ 0 := by decide
theorem hpExp843103 : ¬ 843103 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 843103 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp843131 : Nat.Prime 843131 := by norm_num
theorem hc1843131 : (K28Cubic.c1 : ZMod 843131) ≠ 0 := by decide
theorem hpExp843131 : ¬ 843131 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 843131 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp843137 : Nat.Prime 843137 := by norm_num
theorem hc1843137 : (K28Cubic.c1 : ZMod 843137) ≠ 0 := by decide
theorem hpExp843137 : ¬ 843137 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 843137 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp843173 : Nat.Prime 843173 := by norm_num
theorem hc1843173 : (K28Cubic.c1 : ZMod 843173) ≠ 0 := by decide
theorem hpExp843173 : ¬ 843173 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 843173 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp843179 : Nat.Prime 843179 := by norm_num
theorem hc1843179 : (K28Cubic.c1 : ZMod 843179) ≠ 0 := by decide
theorem hpExp843179 : ¬ 843179 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 843179 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp843253 : Nat.Prime 843253 := by norm_num
theorem hc1843253 : (K28Cubic.c1 : ZMod 843253) ≠ 0 := by decide
theorem hpExp843253 : ¬ 843253 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 843253 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp843299 : Nat.Prime 843299 := by norm_num
theorem hc1843299 : (K28Cubic.c1 : ZMod 843299) ≠ 0 := by decide
theorem hpExp843299 : ¬ 843299 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 843299 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp843301 : Nat.Prime 843301 := by norm_num
theorem hc1843301 : (K28Cubic.c1 : ZMod 843301) ≠ 0 := by decide
theorem hpExp843301 : ¬ 843301 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 843301 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp843307 : Nat.Prime 843307 := by norm_num
theorem hc1843307 : (K28Cubic.c1 : ZMod 843307) ≠ 0 := by decide
theorem hpExp843307 : ¬ 843307 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 843307 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp843331 : Nat.Prime 843331 := by norm_num
theorem hc1843331 : (K28Cubic.c1 : ZMod 843331) ≠ 0 := by decide
theorem hpExp843331 : ¬ 843331 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 843331 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp843347 : Nat.Prime 843347 := by norm_num
theorem hc1843347 : (K28Cubic.c1 : ZMod 843347) ≠ 0 := by decide
theorem hpExp843347 : ¬ 843347 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 843347 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp843371 : Nat.Prime 843371 := by norm_num
theorem hc1843371 : (K28Cubic.c1 : ZMod 843371) ≠ 0 := by decide
theorem hpExp843371 : ¬ 843371 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 843371 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp843377 : Nat.Prime 843377 := by norm_num
theorem hc1843377 : (K28Cubic.c1 : ZMod 843377) ≠ 0 := by decide
theorem hpExp843377 : ¬ 843377 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 843377 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp843397 : Nat.Prime 843397 := by norm_num
theorem hc1843397 : (K28Cubic.c1 : ZMod 843397) ≠ 0 := by decide
theorem hpExp843397 : ¬ 843397 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 843397 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp843443 : Nat.Prime 843443 := by norm_num
theorem hc1843443 : (K28Cubic.c1 : ZMod 843443) ≠ 0 := by decide
theorem hpExp843443 : ¬ 843443 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 843443 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp843449 : Nat.Prime 843449 := by norm_num
theorem hc1843449 : (K28Cubic.c1 : ZMod 843449) ≠ 0 := by decide
theorem hpExp843449 : ¬ 843449 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 843449 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp843457 : Nat.Prime 843457 := by norm_num
theorem hc1843457 : (K28Cubic.c1 : ZMod 843457) ≠ 0 := by decide
theorem hpExp843457 : ¬ 843457 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 843457 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp843487 : Nat.Prime 843487 := by norm_num
theorem hc1843487 : (K28Cubic.c1 : ZMod 843487) ≠ 0 := by decide
theorem hpExp843487 : ¬ 843487 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 843487 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp843497 : Nat.Prime 843497 := by norm_num
theorem hc1843497 : (K28Cubic.c1 : ZMod 843497) ≠ 0 := by decide
theorem hpExp843497 : ¬ 843497 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 843497 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp843503 : Nat.Prime 843503 := by norm_num
theorem hc1843503 : (K28Cubic.c1 : ZMod 843503) ≠ 0 := by decide
theorem hpExp843503 : ¬ 843503 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 843503 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp843527 : Nat.Prime 843527 := by norm_num
theorem hc1843527 : (K28Cubic.c1 : ZMod 843527) ≠ 0 := by decide
theorem hpExp843527 : ¬ 843527 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 843527 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp843539 : Nat.Prime 843539 := by norm_num
theorem hc1843539 : (K28Cubic.c1 : ZMod 843539) ≠ 0 := by decide
theorem hpExp843539 : ¬ 843539 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 843539 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp843553 : Nat.Prime 843553 := by norm_num
theorem hc1843553 : (K28Cubic.c1 : ZMod 843553) ≠ 0 := by decide
theorem hpExp843553 : ¬ 843553 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 843553 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp843559 : Nat.Prime 843559 := by norm_num
theorem hc1843559 : (K28Cubic.c1 : ZMod 843559) ≠ 0 := by decide
theorem hpExp843559 : ¬ 843559 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 843559 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp843607 : Nat.Prime 843607 := by norm_num
theorem hc1843607 : (K28Cubic.c1 : ZMod 843607) ≠ 0 := by decide
theorem hpExp843607 : ¬ 843607 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 843607 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp843613 : Nat.Prime 843613 := by norm_num
theorem hc1843613 : (K28Cubic.c1 : ZMod 843613) ≠ 0 := by decide
theorem hpExp843613 : ¬ 843613 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 843613 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp843629 : Nat.Prime 843629 := by norm_num
theorem hc1843629 : (K28Cubic.c1 : ZMod 843629) ≠ 0 := by decide
theorem hpExp843629 : ¬ 843629 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 843629 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp843643 : Nat.Prime 843643 := by norm_num
theorem hc1843643 : (K28Cubic.c1 : ZMod 843643) ≠ 0 := by decide
theorem hpExp843643 : ¬ 843643 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 843643 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp843677 : Nat.Prime 843677 := by norm_num
theorem hc1843677 : (K28Cubic.c1 : ZMod 843677) ≠ 0 := by decide
theorem hpExp843677 : ¬ 843677 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 843677 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp843757 : Nat.Prime 843757 := by norm_num
theorem hc1843757 : (K28Cubic.c1 : ZMod 843757) ≠ 0 := by decide
theorem hpExp843757 : ¬ 843757 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 843757 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp843763 : Nat.Prime 843763 := by norm_num
theorem hc1843763 : (K28Cubic.c1 : ZMod 843763) ≠ 0 := by decide
theorem hpExp843763 : ¬ 843763 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 843763 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp843779 : Nat.Prime 843779 := by norm_num
theorem hc1843779 : (K28Cubic.c1 : ZMod 843779) ≠ 0 := by decide
theorem hpExp843779 : ¬ 843779 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 843779 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp843781 : Nat.Prime 843781 := by norm_num
theorem hc1843781 : (K28Cubic.c1 : ZMod 843781) ≠ 0 := by decide
theorem hpExp843781 : ¬ 843781 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 843781 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp843793 : Nat.Prime 843793 := by norm_num
theorem hc1843793 : (K28Cubic.c1 : ZMod 843793) ≠ 0 := by decide
theorem hpExp843793 : ¬ 843793 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 843793 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp843797 : Nat.Prime 843797 := by norm_num
theorem hc1843797 : (K28Cubic.c1 : ZMod 843797) ≠ 0 := by decide
theorem hpExp843797 : ¬ 843797 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 843797 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp843811 : Nat.Prime 843811 := by norm_num
theorem hc1843811 : (K28Cubic.c1 : ZMod 843811) ≠ 0 := by decide
theorem hpExp843811 : ¬ 843811 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 843811 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp843881 : Nat.Prime 843881 := by norm_num
theorem hc1843881 : (K28Cubic.c1 : ZMod 843881) ≠ 0 := by decide
theorem hpExp843881 : ¬ 843881 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 843881 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp843883 : Nat.Prime 843883 := by norm_num
theorem hc1843883 : (K28Cubic.c1 : ZMod 843883) ≠ 0 := by decide
theorem hpExp843883 : ¬ 843883 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 843883 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp843889 : Nat.Prime 843889 := by norm_num
theorem hc1843889 : (K28Cubic.c1 : ZMod 843889) ≠ 0 := by decide
theorem hpExp843889 : ¬ 843889 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 843889 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp843907 : Nat.Prime 843907 := by norm_num
theorem hc1843907 : (K28Cubic.c1 : ZMod 843907) ≠ 0 := by decide
theorem hpExp843907 : ¬ 843907 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 843907 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp843911 : Nat.Prime 843911 := by norm_num
theorem hc1843911 : (K28Cubic.c1 : ZMod 843911) ≠ 0 := by decide
theorem hpExp843911 : ¬ 843911 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 843911 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp844001 : Nat.Prime 844001 := by norm_num
theorem hc1844001 : (K28Cubic.c1 : ZMod 844001) ≠ 0 := by decide
theorem hpExp844001 : ¬ 844001 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 844001 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp844043 : Nat.Prime 844043 := by norm_num
theorem hc1844043 : (K28Cubic.c1 : ZMod 844043) ≠ 0 := by decide
theorem hpExp844043 : ¬ 844043 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 844043 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp844061 : Nat.Prime 844061 := by norm_num
theorem hc1844061 : (K28Cubic.c1 : ZMod 844061) ≠ 0 := by decide
theorem hpExp844061 : ¬ 844061 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 844061 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp844069 : Nat.Prime 844069 := by norm_num
theorem hc1844069 : (K28Cubic.c1 : ZMod 844069) ≠ 0 := by decide
theorem hpExp844069 : ¬ 844069 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 844069 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp844087 : Nat.Prime 844087 := by norm_num
theorem hc1844087 : (K28Cubic.c1 : ZMod 844087) ≠ 0 := by decide
theorem hpExp844087 : ¬ 844087 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 844087 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp844093 : Nat.Prime 844093 := by norm_num
theorem hc1844093 : (K28Cubic.c1 : ZMod 844093) ≠ 0 := by decide
theorem hpExp844093 : ¬ 844093 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 844093 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp844117 : Nat.Prime 844117 := by norm_num
theorem hc1844117 : (K28Cubic.c1 : ZMod 844117) ≠ 0 := by decide
theorem hpExp844117 : ¬ 844117 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 844117 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp844121 : Nat.Prime 844121 := by norm_num
theorem hc1844121 : (K28Cubic.c1 : ZMod 844121) ≠ 0 := by decide
theorem hpExp844121 : ¬ 844121 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 844121 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp844139 : Nat.Prime 844139 := by norm_num
theorem hc1844139 : (K28Cubic.c1 : ZMod 844139) ≠ 0 := by decide
theorem hpExp844139 : ¬ 844139 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 844139 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp844141 : Nat.Prime 844141 := by norm_num
theorem hc1844141 : (K28Cubic.c1 : ZMod 844141) ≠ 0 := by decide
theorem hpExp844141 : ¬ 844141 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 844141 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp844157 : Nat.Prime 844157 := by norm_num
theorem hc1844157 : (K28Cubic.c1 : ZMod 844157) ≠ 0 := by decide
theorem hpExp844157 : ¬ 844157 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 844157 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp844163 : Nat.Prime 844163 := by norm_num
theorem hc1844163 : (K28Cubic.c1 : ZMod 844163) ≠ 0 := by decide
theorem hpExp844163 : ¬ 844163 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 844163 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp844183 : Nat.Prime 844183 := by norm_num
theorem hc1844183 : (K28Cubic.c1 : ZMod 844183) ≠ 0 := by decide
theorem hpExp844183 : ¬ 844183 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 844183 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp844199 : Nat.Prime 844199 := by norm_num
theorem hc1844199 : (K28Cubic.c1 : ZMod 844199) ≠ 0 := by decide
theorem hpExp844199 : ¬ 844199 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 844199 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp844201 : Nat.Prime 844201 := by norm_num
theorem hc1844201 : (K28Cubic.c1 : ZMod 844201) ≠ 0 := by decide
theorem hpExp844201 : ¬ 844201 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 844201 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp844243 : Nat.Prime 844243 := by norm_num
theorem hc1844243 : (K28Cubic.c1 : ZMod 844243) ≠ 0 := by decide
theorem hpExp844243 : ¬ 844243 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 844243 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp844247 : Nat.Prime 844247 := by norm_num
theorem hc1844247 : (K28Cubic.c1 : ZMod 844247) ≠ 0 := by decide
theorem hpExp844247 : ¬ 844247 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 844247 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp844253 : Nat.Prime 844253 := by norm_num
theorem hc1844253 : (K28Cubic.c1 : ZMod 844253) ≠ 0 := by decide
theorem hpExp844253 : ¬ 844253 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 844253 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp844279 : Nat.Prime 844279 := by norm_num
theorem hc1844279 : (K28Cubic.c1 : ZMod 844279) ≠ 0 := by decide
theorem hpExp844279 : ¬ 844279 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 844279 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp844289 : Nat.Prime 844289 := by norm_num
theorem hc1844289 : (K28Cubic.c1 : ZMod 844289) ≠ 0 := by decide
theorem hpExp844289 : ¬ 844289 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 844289 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp844297 : Nat.Prime 844297 := by norm_num
theorem hc1844297 : (K28Cubic.c1 : ZMod 844297) ≠ 0 := by decide
theorem hpExp844297 : ¬ 844297 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 844297 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp844321 : Nat.Prime 844321 := by norm_num
theorem hc1844321 : (K28Cubic.c1 : ZMod 844321) ≠ 0 := by decide
theorem hpExp844321 : ¬ 844321 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 844321 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp844421 : Nat.Prime 844421 := by norm_num
theorem hc1844421 : (K28Cubic.c1 : ZMod 844421) ≠ 0 := by decide
theorem hpExp844421 : ¬ 844421 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 844421 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp844429 : Nat.Prime 844429 := by norm_num
theorem hc1844429 : (K28Cubic.c1 : ZMod 844429) ≠ 0 := by decide
theorem hpExp844429 : ¬ 844429 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 844429 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp844433 : Nat.Prime 844433 := by norm_num
theorem hc1844433 : (K28Cubic.c1 : ZMod 844433) ≠ 0 := by decide
theorem hpExp844433 : ¬ 844433 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 844433 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp844439 : Nat.Prime 844439 := by norm_num
theorem hc1844439 : (K28Cubic.c1 : ZMod 844439) ≠ 0 := by decide
theorem hpExp844439 : ¬ 844439 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 844439 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp844457 : Nat.Prime 844457 := by norm_num
theorem hc1844457 : (K28Cubic.c1 : ZMod 844457) ≠ 0 := by decide
theorem hpExp844457 : ¬ 844457 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 844457 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp844463 : Nat.Prime 844463 := by norm_num
theorem hc1844463 : (K28Cubic.c1 : ZMod 844463) ≠ 0 := by decide
theorem hpExp844463 : ¬ 844463 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 844463 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp844469 : Nat.Prime 844469 := by norm_num
theorem hc1844469 : (K28Cubic.c1 : ZMod 844469) ≠ 0 := by decide
theorem hpExp844469 : ¬ 844469 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 844469 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp844489 : Nat.Prime 844489 := by norm_num
theorem hc1844489 : (K28Cubic.c1 : ZMod 844489) ≠ 0 := by decide
theorem hpExp844489 : ¬ 844489 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 844489 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp844499 : Nat.Prime 844499 := by norm_num
theorem hc1844499 : (K28Cubic.c1 : ZMod 844499) ≠ 0 := by decide
theorem hpExp844499 : ¬ 844499 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 844499 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp844507 : Nat.Prime 844507 := by norm_num
theorem hc1844507 : (K28Cubic.c1 : ZMod 844507) ≠ 0 := by decide
theorem hpExp844507 : ¬ 844507 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 844507 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp844511 : Nat.Prime 844511 := by norm_num
theorem hc1844511 : (K28Cubic.c1 : ZMod 844511) ≠ 0 := by decide
theorem hpExp844511 : ¬ 844511 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 844511 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp844517 : Nat.Prime 844517 := by norm_num
theorem hc1844517 : (K28Cubic.c1 : ZMod 844517) ≠ 0 := by decide
theorem hpExp844517 : ¬ 844517 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 844517 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp844549 : Nat.Prime 844549 := by norm_num
theorem hc1844549 : (K28Cubic.c1 : ZMod 844549) ≠ 0 := by decide
theorem hpExp844549 : ¬ 844549 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 844549 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp844553 : Nat.Prime 844553 := by norm_num
theorem hc1844553 : (K28Cubic.c1 : ZMod 844553) ≠ 0 := by decide
theorem hpExp844553 : ¬ 844553 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 844553 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp844601 : Nat.Prime 844601 := by norm_num
theorem hc1844601 : (K28Cubic.c1 : ZMod 844601) ≠ 0 := by decide
theorem hpExp844601 : ¬ 844601 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 844601 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp844603 : Nat.Prime 844603 := by norm_num
theorem hc1844603 : (K28Cubic.c1 : ZMod 844603) ≠ 0 := by decide
theorem hpExp844603 : ¬ 844603 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 844603 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp844609 : Nat.Prime 844609 := by norm_num
theorem hc1844609 : (K28Cubic.c1 : ZMod 844609) ≠ 0 := by decide
theorem hpExp844609 : ¬ 844609 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 844609 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp844621 : Nat.Prime 844621 := by norm_num
theorem hc1844621 : (K28Cubic.c1 : ZMod 844621) ≠ 0 := by decide
theorem hpExp844621 : ¬ 844621 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 844621 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp844631 : Nat.Prime 844631 := by norm_num
theorem hc1844631 : (K28Cubic.c1 : ZMod 844631) ≠ 0 := by decide
theorem hpExp844631 : ¬ 844631 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 844631 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp844643 : Nat.Prime 844643 := by norm_num
theorem hc1844643 : (K28Cubic.c1 : ZMod 844643) ≠ 0 := by decide
theorem hpExp844643 : ¬ 844643 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 844643 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp844709 : Nat.Prime 844709 := by norm_num
theorem hc1844709 : (K28Cubic.c1 : ZMod 844709) ≠ 0 := by decide
theorem hpExp844709 : ¬ 844709 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 844709 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp844717 : Nat.Prime 844717 := by norm_num
theorem hc1844717 : (K28Cubic.c1 : ZMod 844717) ≠ 0 := by decide
theorem hpExp844717 : ¬ 844717 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 844717 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block66816

/-- Raw-root certificates 66816 through 67071; original columns are stored explicitly. -/
def cert66816 : Fin 256 → RootCert := ![
  { original := ⟨66833, by norm_num⟩, p := 841459, hp := Block66816.hp841459, r := 442691, t := 646665, hrt := by decide, hc1 := Block66816.hc1841459, hpExp := Block66816.hpExp841459, ht := by decide },
  { original := ⟨66834, by norm_num⟩, p := 841541, hp := Block66816.hp841541, r := 153965, t := 326250, hrt := by decide, hc1 := Block66816.hc1841541, hpExp := Block66816.hpExp841541, ht := by decide },
  { original := ⟨66835, by norm_num⟩, p := 841549, hp := Block66816.hp841549, r := 791602, t := 706839, hrt := by decide, hc1 := Block66816.hc1841549, hpExp := Block66816.hpExp841549, ht := by decide },
  { original := ⟨66836, by norm_num⟩, p := 841597, hp := Block66816.hp841597, r := 430072, t := 438141, hrt := by decide, hc1 := Block66816.hc1841597, hpExp := Block66816.hpExp841597, ht := by decide },
  { original := ⟨66837, by norm_num⟩, p := 841651, hp := Block66816.hp841651, r := 630455, t := 297779, hrt := by decide, hc1 := Block66816.hc1841651, hpExp := Block66816.hpExp841651, ht := by decide },
  { original := ⟨66838, by norm_num⟩, p := 841661, hp := Block66816.hp841661, r := 800076, t := 827082, hrt := by decide, hc1 := Block66816.hc1841661, hpExp := Block66816.hpExp841661, ht := by decide },
  { original := ⟨66839, by norm_num⟩, p := 841663, hp := Block66816.hp841663, r := 342589, t := 55419, hrt := by decide, hc1 := Block66816.hc1841663, hpExp := Block66816.hpExp841663, ht := by decide },
  { original := ⟨66840, by norm_num⟩, p := 841663, hp := Block66816.hp841663, r := 362805, t := 35644, hrt := by decide, hc1 := Block66816.hc1841663, hpExp := Block66816.hpExp841663, ht := by decide },
  { original := ⟨66841, by norm_num⟩, p := 841663, hp := Block66816.hp841663, r := 400872, t := 750600, hrt := by decide, hc1 := Block66816.hc1841663, hpExp := Block66816.hpExp841663, ht := by decide },
  { original := ⟨66842, by norm_num⟩, p := 841691, hp := Block66816.hp841691, r := 411286, t := 370796, hrt := by decide, hc1 := Block66816.hc1841691, hpExp := Block66816.hpExp841691, ht := by decide },
  { original := ⟨66843, by norm_num⟩, p := 841697, hp := Block66816.hp841697, r := 414993, t := 195432, hrt := by decide, hc1 := Block66816.hc1841697, hpExp := Block66816.hpExp841697, ht := by decide },
  { original := ⟨66844, by norm_num⟩, p := 841727, hp := Block66816.hp841727, r := 142889, t := 505476, hrt := by decide, hc1 := Block66816.hc1841727, hpExp := Block66816.hpExp841727, ht := by decide },
  { original := ⟨66845, by norm_num⟩, p := 841727, hp := Block66816.hp841727, r := 528599, t := 512849, hrt := by decide, hc1 := Block66816.hc1841727, hpExp := Block66816.hpExp841727, ht := by decide },
  { original := ⟨66846, by norm_num⟩, p := 841727, hp := Block66816.hp841727, r := 704439, t := 665129, hrt := by decide, hc1 := Block66816.hc1841727, hpExp := Block66816.hpExp841727, ht := by decide },
  { original := ⟨66847, by norm_num⟩, p := 841741, hp := Block66816.hp841741, r := 526477, t := 390589, hrt := by decide, hc1 := Block66816.hc1841741, hpExp := Block66816.hpExp841741, ht := by decide },
  { original := ⟨66848, by norm_num⟩, p := 841751, hp := Block66816.hp841751, r := 79577, t := 21702, hrt := by decide, hc1 := Block66816.hc1841751, hpExp := Block66816.hpExp841751, ht := by decide },
  { original := ⟨66849, by norm_num⟩, p := 841751, hp := Block66816.hp841751, r := 92939, t := 586847, hrt := by decide, hc1 := Block66816.hc1841751, hpExp := Block66816.hpExp841751, ht := by decide },
  { original := ⟨66850, by norm_num⟩, p := 841751, hp := Block66816.hp841751, r := 106882, t := 233202, hrt := by decide, hc1 := Block66816.hc1841751, hpExp := Block66816.hpExp841751, ht := by decide },
  { original := ⟨66851, by norm_num⟩, p := 841801, hp := Block66816.hp841801, r := 242825, t := 23476, hrt := by decide, hc1 := Block66816.hc1841801, hpExp := Block66816.hpExp841801, ht := by decide },
  { original := ⟨66852, by norm_num⟩, p := 841801, hp := Block66816.hp841801, r := 481764, t := 416305, hrt := by decide, hc1 := Block66816.hc1841801, hpExp := Block66816.hpExp841801, ht := by decide },
  { original := ⟨66853, by norm_num⟩, p := 841801, hp := Block66816.hp841801, r := 831097, t := 402020, hrt := by decide, hc1 := Block66816.hc1841801, hpExp := Block66816.hpExp841801, ht := by decide },
  { original := ⟨66854, by norm_num⟩, p := 841849, hp := Block66816.hp841849, r := 466082, t := 521425, hrt := by decide, hc1 := Block66816.hc1841849, hpExp := Block66816.hpExp841849, ht := by decide },
  { original := ⟨66855, by norm_num⟩, p := 841859, hp := Block66816.hp841859, r := 449565, t := 734571, hrt := by decide, hc1 := Block66816.hc1841859, hpExp := Block66816.hpExp841859, ht := by decide },
  { original := ⟨66856, by norm_num⟩, p := 841873, hp := Block66816.hp841873, r := 126960, t := 587147, hrt := by decide, hc1 := Block66816.hc1841873, hpExp := Block66816.hpExp841873, ht := by decide },
  { original := ⟨66857, by norm_num⟩, p := 841873, hp := Block66816.hp841873, r := 406946, t := 611496, hrt := by decide, hc1 := Block66816.hc1841873, hpExp := Block66816.hpExp841873, ht := by decide },
  { original := ⟨66858, by norm_num⟩, p := 841873, hp := Block66816.hp841873, r := 707261, t := 485103, hrt := by decide, hc1 := Block66816.hc1841873, hpExp := Block66816.hpExp841873, ht := by decide },
  { original := ⟨66859, by norm_num⟩, p := 841889, hp := Block66816.hp841889, r := 331308, t := 664709, hrt := by decide, hc1 := Block66816.hc1841889, hpExp := Block66816.hpExp841889, ht := by decide },
  { original := ⟨66860, by norm_num⟩, p := 841927, hp := Block66816.hp841927, r := 589641, t := 723863, hrt := by decide, hc1 := Block66816.hc1841927, hpExp := Block66816.hpExp841927, ht := by decide },
  { original := ⟨66861, by norm_num⟩, p := 841931, hp := Block66816.hp841931, r := 16155, t := 141732, hrt := by decide, hc1 := Block66816.hc1841931, hpExp := Block66816.hpExp841931, ht := by decide },
  { original := ⟨66862, by norm_num⟩, p := 841979, hp := Block66816.hp841979, r := 650905, t := 383852, hrt := by decide, hc1 := Block66816.hc1841979, hpExp := Block66816.hpExp841979, ht := by decide },
  { original := ⟨66863, by norm_num⟩, p := 841987, hp := Block66816.hp841987, r := 223077, t := 499835, hrt := by decide, hc1 := Block66816.hc1841987, hpExp := Block66816.hpExp841987, ht := by decide },
  { original := ⟨66864, by norm_num⟩, p := 841987, hp := Block66816.hp841987, r := 237795, t := 233722, hrt := by decide, hc1 := Block66816.hc1841987, hpExp := Block66816.hpExp841987, ht := by decide },
  { original := ⟨66865, by norm_num⟩, p := 841987, hp := Block66816.hp841987, r := 734053, t := 108430, hrt := by decide, hc1 := Block66816.hc1841987, hpExp := Block66816.hpExp841987, ht := by decide },
  { original := ⟨66866, by norm_num⟩, p := 842021, hp := Block66816.hp842021, r := 254285, t := 433234, hrt := by decide, hc1 := Block66816.hc1842021, hpExp := Block66816.hpExp842021, ht := by decide },
  { original := ⟨66867, by norm_num⟩, p := 842041, hp := Block66816.hp842041, r := 243884, t := 261607, hrt := by decide, hc1 := Block66816.hc1842041, hpExp := Block66816.hpExp842041, ht := by decide },
  { original := ⟨66868, by norm_num⟩, p := 842041, hp := Block66816.hp842041, r := 326267, t := 654098, hrt := by decide, hc1 := Block66816.hc1842041, hpExp := Block66816.hpExp842041, ht := by decide },
  { original := ⟨66869, by norm_num⟩, p := 842041, hp := Block66816.hp842041, r := 749575, t := 768377, hrt := by decide, hc1 := Block66816.hc1842041, hpExp := Block66816.hpExp842041, ht := by decide },
  { original := ⟨66870, by norm_num⟩, p := 842047, hp := Block66816.hp842047, r := 522276, t := 122664, hrt := by decide, hc1 := Block66816.hc1842047, hpExp := Block66816.hpExp842047, ht := by decide },
  { original := ⟨66871, by norm_num⟩, p := 842063, hp := Block66816.hp842063, r := 638386, t := 157810, hrt := by decide, hc1 := Block66816.hc1842063, hpExp := Block66816.hpExp842063, ht := by decide },
  { original := ⟨66872, by norm_num⟩, p := 842071, hp := Block66816.hp842071, r := 80859, t := 402646, hrt := by decide, hc1 := Block66816.hc1842071, hpExp := Block66816.hpExp842071, ht := by decide },
  { original := ⟨66873, by norm_num⟩, p := 842077, hp := Block66816.hp842077, r := 335726, t := 339186, hrt := by decide, hc1 := Block66816.hc1842077, hpExp := Block66816.hpExp842077, ht := by decide },
  { original := ⟨66874, by norm_num⟩, p := 842081, hp := Block66816.hp842081, r := 202894, t := 28263, hrt := by decide, hc1 := Block66816.hc1842081, hpExp := Block66816.hpExp842081, ht := by decide },
  { original := ⟨66875, by norm_num⟩, p := 842081, hp := Block66816.hp842081, r := 264760, t := 219109, hrt := by decide, hc1 := Block66816.hc1842081, hpExp := Block66816.hpExp842081, ht := by decide },
  { original := ⟨66876, by norm_num⟩, p := 842081, hp := Block66816.hp842081, r := 324047, t := 594709, hrt := by decide, hc1 := Block66816.hc1842081, hpExp := Block66816.hpExp842081, ht := by decide },
  { original := ⟨66877, by norm_num⟩, p := 842087, hp := Block66816.hp842087, r := 807205, t := 324062, hrt := by decide, hc1 := Block66816.hc1842087, hpExp := Block66816.hpExp842087, ht := by decide },
  { original := ⟨66878, by norm_num⟩, p := 842089, hp := Block66816.hp842089, r := 506411, t := 14907, hrt := by decide, hc1 := Block66816.hc1842089, hpExp := Block66816.hpExp842089, ht := by decide },
  { original := ⟨66879, by norm_num⟩, p := 842089, hp := Block66816.hp842089, r := 542547, t := 461382, hrt := by decide, hc1 := Block66816.hc1842089, hpExp := Block66816.hpExp842089, ht := by decide },
  { original := ⟨66880, by norm_num⟩, p := 842089, hp := Block66816.hp842089, r := 836241, t := 365800, hrt := by decide, hc1 := Block66816.hc1842089, hpExp := Block66816.hpExp842089, ht := by decide },
  { original := ⟨66881, by norm_num⟩, p := 842111, hp := Block66816.hp842111, r := 731122, t := 543810, hrt := by decide, hc1 := Block66816.hc1842111, hpExp := Block66816.hpExp842111, ht := by decide },
  { original := ⟨66882, by norm_num⟩, p := 842141, hp := Block66816.hp842141, r := 478353, t := 224592, hrt := by decide, hc1 := Block66816.hc1842141, hpExp := Block66816.hpExp842141, ht := by decide },
  { original := ⟨66883, by norm_num⟩, p := 842147, hp := Block66816.hp842147, r := 751388, t := 591557, hrt := by decide, hc1 := Block66816.hc1842147, hpExp := Block66816.hpExp842147, ht := by decide },
  { original := ⟨66884, by norm_num⟩, p := 842159, hp := Block66816.hp842159, r := 22050, t := 346120, hrt := by decide, hc1 := Block66816.hc1842159, hpExp := Block66816.hpExp842159, ht := by decide },
  { original := ⟨66885, by norm_num⟩, p := 842161, hp := Block66816.hp842161, r := 605318, t := 652691, hrt := by decide, hc1 := Block66816.hc1842161, hpExp := Block66816.hpExp842161, ht := by decide },
  { original := ⟨66886, by norm_num⟩, p := 842167, hp := Block66816.hp842167, r := 112683, t := 546471, hrt := by decide, hc1 := Block66816.hc1842167, hpExp := Block66816.hpExp842167, ht := by decide },
  { original := ⟨66887, by norm_num⟩, p := 842167, hp := Block66816.hp842167, r := 243160, t := 466817, hrt := by decide, hc1 := Block66816.hc1842167, hpExp := Block66816.hpExp842167, ht := by decide },
  { original := ⟨66888, by norm_num⟩, p := 842167, hp := Block66816.hp842167, r := 699565, t := 671046, hrt := by decide, hc1 := Block66816.hc1842167, hpExp := Block66816.hpExp842167, ht := by decide },
  { original := ⟨66889, by norm_num⟩, p := 842183, hp := Block66816.hp842183, r := 236715, t := 370417, hrt := by decide, hc1 := Block66816.hc1842183, hpExp := Block66816.hpExp842183, ht := by decide },
  { original := ⟨66890, by norm_num⟩, p := 842209, hp := Block66816.hp842209, r := 346180, t := 52363, hrt := by decide, hc1 := Block66816.hc1842209, hpExp := Block66816.hpExp842209, ht := by decide },
  { original := ⟨66891, by norm_num⟩, p := 842209, hp := Block66816.hp842209, r := 455364, t := 608576, hrt := by decide, hc1 := Block66816.hc1842209, hpExp := Block66816.hpExp842209, ht := by decide },
  { original := ⟨66892, by norm_num⟩, p := 842209, hp := Block66816.hp842209, r := 646495, t := 181270, hrt := by decide, hc1 := Block66816.hc1842209, hpExp := Block66816.hpExp842209, ht := by decide },
  { original := ⟨66893, by norm_num⟩, p := 842249, hp := Block66816.hp842249, r := 1362, t := 90609, hrt := by decide, hc1 := Block66816.hc1842249, hpExp := Block66816.hpExp842249, ht := by decide },
  { original := ⟨66894, by norm_num⟩, p := 842249, hp := Block66816.hp842249, r := 99735, t := 199724, hrt := by decide, hc1 := Block66816.hc1842249, hpExp := Block66816.hpExp842249, ht := by decide },
  { original := ⟨66895, by norm_num⟩, p := 842249, hp := Block66816.hp842249, r := 710890, t := 551916, hrt := by decide, hc1 := Block66816.hc1842249, hpExp := Block66816.hpExp842249, ht := by decide },
  { original := ⟨66896, by norm_num⟩, p := 842267, hp := Block66816.hp842267, r := 39781, t := 744001, hrt := by decide, hc1 := Block66816.hc1842267, hpExp := Block66816.hpExp842267, ht := by decide },
  { original := ⟨66897, by norm_num⟩, p := 842267, hp := Block66816.hp842267, r := 393421, t := 424787, hrt := by decide, hc1 := Block66816.hc1842267, hpExp := Block66816.hpExp842267, ht := by decide },
  { original := ⟨66898, by norm_num⟩, p := 842267, hp := Block66816.hp842267, r := 840693, t := 515746, hrt := by decide, hc1 := Block66816.hc1842267, hpExp := Block66816.hpExp842267, ht := by decide },
  { original := ⟨66899, by norm_num⟩, p := 842291, hp := Block66816.hp842291, r := 70248, t := 185406, hrt := by decide, hc1 := Block66816.hc1842291, hpExp := Block66816.hpExp842291, ht := by decide },
  { original := ⟨66900, by norm_num⟩, p := 842293, hp := Block66816.hp842293, r := 363430, t := 642118, hrt := by decide, hc1 := Block66816.hc1842293, hpExp := Block66816.hpExp842293, ht := by decide },
  { original := ⟨66901, by norm_num⟩, p := 842311, hp := Block66816.hp842311, r := 803959, t := 413810, hrt := by decide, hc1 := Block66816.hc1842311, hpExp := Block66816.hpExp842311, ht := by decide },
  { original := ⟨66902, by norm_num⟩, p := 842323, hp := Block66816.hp842323, r := 693267, t := 525615, hrt := by decide, hc1 := Block66816.hc1842323, hpExp := Block66816.hpExp842323, ht := by decide },
  { original := ⟨66903, by norm_num⟩, p := 842339, hp := Block66816.hp842339, r := 198123, t := 727353, hrt := by decide, hc1 := Block66816.hc1842339, hpExp := Block66816.hpExp842339, ht := by decide },
  { original := ⟨66904, by norm_num⟩, p := 842339, hp := Block66816.hp842339, r := 281014, t := 107871, hrt := by decide, hc1 := Block66816.hc1842339, hpExp := Block66816.hpExp842339, ht := by decide },
  { original := ⟨66905, by norm_num⟩, p := 842339, hp := Block66816.hp842339, r := 400480, t := 7115, hrt := by decide, hc1 := Block66816.hc1842339, hpExp := Block66816.hpExp842339, ht := by decide },
  { original := ⟨66906, by norm_num⟩, p := 842341, hp := Block66816.hp842341, r := 40090, t := 269099, hrt := by decide, hc1 := Block66816.hc1842341, hpExp := Block66816.hpExp842341, ht := by decide },
  { original := ⟨66907, by norm_num⟩, p := 842353, hp := Block66816.hp842353, r := 335716, t := 91773, hrt := by decide, hc1 := Block66816.hc1842353, hpExp := Block66816.hpExp842353, ht := by decide },
  { original := ⟨66908, by norm_num⟩, p := 842371, hp := Block66816.hp842371, r := 20914, t := 585359, hrt := by decide, hc1 := Block66816.hc1842371, hpExp := Block66816.hpExp842371, ht := by decide },
  { original := ⟨66909, by norm_num⟩, p := 842371, hp := Block66816.hp842371, r := 505682, t := 578302, hrt := by decide, hc1 := Block66816.hc1842371, hpExp := Block66816.hpExp842371, ht := by decide },
  { original := ⟨66910, by norm_num⟩, p := 842371, hp := Block66816.hp842371, r := 598736, t := 521081, hrt := by decide, hc1 := Block66816.hc1842371, hpExp := Block66816.hpExp842371, ht := by decide },
  { original := ⟨66911, by norm_num⟩, p := 842393, hp := Block66816.hp842393, r := 659328, t := 116185, hrt := by decide, hc1 := Block66816.hc1842393, hpExp := Block66816.hpExp842393, ht := by decide },
  { original := ⟨66912, by norm_num⟩, p := 842393, hp := Block66816.hp842393, r := 680181, t := 57049, hrt := by decide, hc1 := Block66816.hc1842393, hpExp := Block66816.hpExp842393, ht := by decide },
  { original := ⟨66913, by norm_num⟩, p := 842393, hp := Block66816.hp842393, r := 808351, t := 669159, hrt := by decide, hc1 := Block66816.hc1842393, hpExp := Block66816.hpExp842393, ht := by decide },
  { original := ⟨66914, by norm_num⟩, p := 842399, hp := Block66816.hp842399, r := 127323, t := 524820, hrt := by decide, hc1 := Block66816.hc1842399, hpExp := Block66816.hpExp842399, ht := by decide },
  { original := ⟨66915, by norm_num⟩, p := 842407, hp := Block66816.hp842407, r := 25361, t := 230262, hrt := by decide, hc1 := Block66816.hc1842407, hpExp := Block66816.hpExp842407, ht := by decide },
  { original := ⟨66916, by norm_num⟩, p := 842423, hp := Block66816.hp842423, r := 103403, t := 54115, hrt := by decide, hc1 := Block66816.hc1842423, hpExp := Block66816.hpExp842423, ht := by decide },
  { original := ⟨66917, by norm_num⟩, p := 842423, hp := Block66816.hp842423, r := 585698, t := 284062, hrt := by decide, hc1 := Block66816.hc1842423, hpExp := Block66816.hpExp842423, ht := by decide },
  { original := ⟨66918, by norm_num⟩, p := 842423, hp := Block66816.hp842423, r := 659139, t := 504246, hrt := by decide, hc1 := Block66816.hc1842423, hpExp := Block66816.hpExp842423, ht := by decide },
  { original := ⟨66919, by norm_num⟩, p := 842447, hp := Block66816.hp842447, r := 490560, t := 604127, hrt := by decide, hc1 := Block66816.hc1842447, hpExp := Block66816.hpExp842447, ht := by decide },
  { original := ⟨66920, by norm_num⟩, p := 842449, hp := Block66816.hp842449, r := 40679, t := 761245, hrt := by decide, hc1 := Block66816.hc1842449, hpExp := Block66816.hpExp842449, ht := by decide },
  { original := ⟨66921, by norm_num⟩, p := 842449, hp := Block66816.hp842449, r := 229941, t := 277101, hrt := by decide, hc1 := Block66816.hc1842449, hpExp := Block66816.hpExp842449, ht := by decide },
  { original := ⟨66922, by norm_num⟩, p := 842449, hp := Block66816.hp842449, r := 720007, t := 646552, hrt := by decide, hc1 := Block66816.hc1842449, hpExp := Block66816.hpExp842449, ht := by decide },
  { original := ⟨66923, by norm_num⟩, p := 842473, hp := Block66816.hp842473, r := 784448, t := 441574, hrt := by decide, hc1 := Block66816.hc1842473, hpExp := Block66816.hpExp842473, ht := by decide },
  { original := ⟨66924, by norm_num⟩, p := 842477, hp := Block66816.hp842477, r := 516651, t := 773796, hrt := by decide, hc1 := Block66816.hc1842477, hpExp := Block66816.hpExp842477, ht := by decide },
  { original := ⟨66925, by norm_num⟩, p := 842489, hp := Block66816.hp842489, r := 45892, t := 699436, hrt := by decide, hc1 := Block66816.hc1842489, hpExp := Block66816.hpExp842489, ht := by decide },
  { original := ⟨66926, by norm_num⟩, p := 842497, hp := Block66816.hp842497, r := 79409, t := 245524, hrt := by decide, hc1 := Block66816.hc1842497, hpExp := Block66816.hpExp842497, ht := by decide },
  { original := ⟨66927, by norm_num⟩, p := 842507, hp := Block66816.hp842507, r := 153651, t := 378381, hrt := by decide, hc1 := Block66816.hc1842507, hpExp := Block66816.hpExp842507, ht := by decide },
  { original := ⟨66928, by norm_num⟩, p := 842551, hp := Block66816.hp842551, r := 306280, t := 652525, hrt := by decide, hc1 := Block66816.hc1842551, hpExp := Block66816.hpExp842551, ht := by decide },
  { original := ⟨66929, by norm_num⟩, p := 842581, hp := Block66816.hp842581, r := 530128, t := 787880, hrt := by decide, hc1 := Block66816.hc1842581, hpExp := Block66816.hpExp842581, ht := by decide },
  { original := ⟨66930, by norm_num⟩, p := 842587, hp := Block66816.hp842587, r := 437979, t := 202252, hrt := by decide, hc1 := Block66816.hc1842587, hpExp := Block66816.hpExp842587, ht := by decide },
  { original := ⟨66931, by norm_num⟩, p := 842599, hp := Block66816.hp842599, r := 178882, t := 289004, hrt := by decide, hc1 := Block66816.hc1842599, hpExp := Block66816.hpExp842599, ht := by decide },
  { original := ⟨66932, by norm_num⟩, p := 842617, hp := Block66816.hp842617, r := 435938, t := 709560, hrt := by decide, hc1 := Block66816.hc1842617, hpExp := Block66816.hpExp842617, ht := by decide },
  { original := ⟨66933, by norm_num⟩, p := 842627, hp := Block66816.hp842627, r := 188869, t := 278808, hrt := by decide, hc1 := Block66816.hc1842627, hpExp := Block66816.hpExp842627, ht := by decide },
  { original := ⟨66934, by norm_num⟩, p := 842701, hp := Block66816.hp842701, r := 556621, t := 257999, hrt := by decide, hc1 := Block66816.hc1842701, hpExp := Block66816.hpExp842701, ht := by decide },
  { original := ⟨66935, by norm_num⟩, p := 842747, hp := Block66816.hp842747, r := 673556, t := 667032, hrt := by decide, hc1 := Block66816.hc1842747, hpExp := Block66816.hpExp842747, ht := by decide },
  { original := ⟨66936, by norm_num⟩, p := 842767, hp := Block66816.hp842767, r := 332061, t := 342765, hrt := by decide, hc1 := Block66816.hc1842767, hpExp := Block66816.hpExp842767, ht := by decide },
  { original := ⟨66937, by norm_num⟩, p := 842771, hp := Block66816.hp842771, r := 241016, t := 441010, hrt := by decide, hc1 := Block66816.hc1842771, hpExp := Block66816.hpExp842771, ht := by decide },
  { original := ⟨66938, by norm_num⟩, p := 842771, hp := Block66816.hp842771, r := 463450, t := 706391, hrt := by decide, hc1 := Block66816.hc1842771, hpExp := Block66816.hpExp842771, ht := by decide },
  { original := ⟨66939, by norm_num⟩, p := 842771, hp := Block66816.hp842771, r := 696167, t := 538141, hrt := by decide, hc1 := Block66816.hc1842771, hpExp := Block66816.hpExp842771, ht := by decide },
  { original := ⟨66940, by norm_num⟩, p := 842801, hp := Block66816.hp842801, r := 10515, t := 109265, hrt := by decide, hc1 := Block66816.hc1842801, hpExp := Block66816.hpExp842801, ht := by decide },
  { original := ⟨66941, by norm_num⟩, p := 842813, hp := Block66816.hp842813, r := 110828, t := 629546, hrt := by decide, hc1 := Block66816.hc1842813, hpExp := Block66816.hpExp842813, ht := by decide },
  { original := ⟨66942, by norm_num⟩, p := 842819, hp := Block66816.hp842819, r := 222165, t := 141156, hrt := by decide, hc1 := Block66816.hc1842819, hpExp := Block66816.hpExp842819, ht := by decide },
  { original := ⟨66943, by norm_num⟩, p := 842857, hp := Block66816.hp842857, r := 19222, t := 87319, hrt := by decide, hc1 := Block66816.hc1842857, hpExp := Block66816.hpExp842857, ht := by decide },
  { original := ⟨66944, by norm_num⟩, p := 842869, hp := Block66816.hp842869, r := 118942, t := 600608, hrt := by decide, hc1 := Block66816.hc1842869, hpExp := Block66816.hpExp842869, ht := by decide },
  { original := ⟨66945, by norm_num⟩, p := 842869, hp := Block66816.hp842869, r := 184987, t := 759201, hrt := by decide, hc1 := Block66816.hc1842869, hpExp := Block66816.hpExp842869, ht := by decide },
  { original := ⟨66946, by norm_num⟩, p := 842869, hp := Block66816.hp842869, r := 327643, t := 325929, hrt := by decide, hc1 := Block66816.hc1842869, hpExp := Block66816.hpExp842869, ht := by decide },
  { original := ⟨66947, by norm_num⟩, p := 842879, hp := Block66816.hp842879, r := 516874, t := 453447, hrt := by decide, hc1 := Block66816.hc1842879, hpExp := Block66816.hpExp842879, ht := by decide },
  { original := ⟨66948, by norm_num⟩, p := 842939, hp := Block66816.hp842939, r := 837706, t := 502315, hrt := by decide, hc1 := Block66816.hc1842939, hpExp := Block66816.hpExp842939, ht := by decide },
  { original := ⟨66949, by norm_num⟩, p := 842951, hp := Block66816.hp842951, r := 205667, t := 134614, hrt := by decide, hc1 := Block66816.hc1842951, hpExp := Block66816.hpExp842951, ht := by decide },
  { original := ⟨66950, by norm_num⟩, p := 842957, hp := Block66816.hp842957, r := 12740, t := 595420, hrt := by decide, hc1 := Block66816.hc1842957, hpExp := Block66816.hpExp842957, ht := by decide },
  { original := ⟨66951, by norm_num⟩, p := 842957, hp := Block66816.hp842957, r := 179952, t := 678775, hrt := by decide, hc1 := Block66816.hc1842957, hpExp := Block66816.hpExp842957, ht := by decide },
  { original := ⟨66952, by norm_num⟩, p := 842957, hp := Block66816.hp842957, r := 254502, t := 411719, hrt := by decide, hc1 := Block66816.hc1842957, hpExp := Block66816.hpExp842957, ht := by decide },
  { original := ⟨66953, by norm_num⟩, p := 842969, hp := Block66816.hp842969, r := 12757, t := 647843, hrt := by decide, hc1 := Block66816.hc1842969, hpExp := Block66816.hpExp842969, ht := by decide },
  { original := ⟨66954, by norm_num⟩, p := 842977, hp := Block66816.hp842977, r := 652981, t := 482948, hrt := by decide, hc1 := Block66816.hc1842977, hpExp := Block66816.hpExp842977, ht := by decide },
  { original := ⟨66955, by norm_num⟩, p := 842977, hp := Block66816.hp842977, r := 759282, t := 479157, hrt := by decide, hc1 := Block66816.hc1842977, hpExp := Block66816.hpExp842977, ht := by decide },
  { original := ⟨66956, by norm_num⟩, p := 842977, hp := Block66816.hp842977, r := 834635, t := 723849, hrt := by decide, hc1 := Block66816.hc1842977, hpExp := Block66816.hpExp842977, ht := by decide },
  { original := ⟨66957, by norm_num⟩, p := 842981, hp := Block66816.hp842981, r := 724033, t := 517194, hrt := by decide, hc1 := Block66816.hc1842981, hpExp := Block66816.hpExp842981, ht := by decide },
  { original := ⟨66958, by norm_num⟩, p := 842987, hp := Block66816.hp842987, r := 240102, t := 509659, hrt := by decide, hc1 := Block66816.hc1842987, hpExp := Block66816.hpExp842987, ht := by decide },
  { original := ⟨66959, by norm_num⟩, p := 842987, hp := Block66816.hp842987, r := 333989, t := 284541, hrt := by decide, hc1 := Block66816.hc1842987, hpExp := Block66816.hpExp842987, ht := by decide },
  { original := ⟨66960, by norm_num⟩, p := 842987, hp := Block66816.hp842987, r := 453162, t := 48787, hrt := by decide, hc1 := Block66816.hc1842987, hpExp := Block66816.hpExp842987, ht := by decide },
  { original := ⟨66961, by norm_num⟩, p := 842993, hp := Block66816.hp842993, r := 46210, t := 363912, hrt := by decide, hc1 := Block66816.hc1842993, hpExp := Block66816.hpExp842993, ht := by decide },
  { original := ⟨66962, by norm_num⟩, p := 842993, hp := Block66816.hp842993, r := 570371, t := 306483, hrt := by decide, hc1 := Block66816.hc1842993, hpExp := Block66816.hpExp842993, ht := by decide },
  { original := ⟨66963, by norm_num⟩, p := 842993, hp := Block66816.hp842993, r := 696518, t := 172598, hrt := by decide, hc1 := Block66816.hc1842993, hpExp := Block66816.hpExp842993, ht := by decide },
  { original := ⟨66964, by norm_num⟩, p := 843067, hp := Block66816.hp843067, r := 791625, t := 169838, hrt := by decide, hc1 := Block66816.hc1843067, hpExp := Block66816.hpExp843067, ht := by decide },
  { original := ⟨66965, by norm_num⟩, p := 843079, hp := Block66816.hp843079, r := 725412, t := 425407, hrt := by decide, hc1 := Block66816.hc1843079, hpExp := Block66816.hpExp843079, ht := by decide },
  { original := ⟨66966, by norm_num⟩, p := 843103, hp := Block66816.hp843103, r := 264450, t := 335095, hrt := by decide, hc1 := Block66816.hc1843103, hpExp := Block66816.hpExp843103, ht := by decide },
  { original := ⟨66967, by norm_num⟩, p := 843131, hp := Block66816.hp843131, r := 53355, t := 23427, hrt := by decide, hc1 := Block66816.hc1843131, hpExp := Block66816.hpExp843131, ht := by decide },
  { original := ⟨66968, by norm_num⟩, p := 843131, hp := Block66816.hp843131, r := 770329, t := 69649, hrt := by decide, hc1 := Block66816.hc1843131, hpExp := Block66816.hpExp843131, ht := by decide },
  { original := ⟨66969, by norm_num⟩, p := 843131, hp := Block66816.hp843131, r := 788778, t := 750055, hrt := by decide, hc1 := Block66816.hc1843131, hpExp := Block66816.hpExp843131, ht := by decide },
  { original := ⟨66970, by norm_num⟩, p := 843137, hp := Block66816.hp843137, r := 171346, t := 165418, hrt := by decide, hc1 := Block66816.hc1843137, hpExp := Block66816.hpExp843137, ht := by decide },
  { original := ⟨66971, by norm_num⟩, p := 843137, hp := Block66816.hp843137, r := 332656, t := 734438, hrt := by decide, hc1 := Block66816.hc1843137, hpExp := Block66816.hpExp843137, ht := by decide },
  { original := ⟨66972, by norm_num⟩, p := 843137, hp := Block66816.hp843137, r := 682738, t := 786418, hrt := by decide, hc1 := Block66816.hc1843137, hpExp := Block66816.hpExp843137, ht := by decide },
  { original := ⟨66973, by norm_num⟩, p := 843173, hp := Block66816.hp843173, r := 657466, t := 570946, hrt := by decide, hc1 := Block66816.hc1843173, hpExp := Block66816.hpExp843173, ht := by decide },
  { original := ⟨66974, by norm_num⟩, p := 843179, hp := Block66816.hp843179, r := 535249, t := 224105, hrt := by decide, hc1 := Block66816.hc1843179, hpExp := Block66816.hpExp843179, ht := by decide },
  { original := ⟨66975, by norm_num⟩, p := 843253, hp := Block66816.hp843253, r := 620614, t := 373989, hrt := by decide, hc1 := Block66816.hc1843253, hpExp := Block66816.hpExp843253, ht := by decide },
  { original := ⟨66976, by norm_num⟩, p := 843299, hp := Block66816.hp843299, r := 29206, t := 415472, hrt := by decide, hc1 := Block66816.hc1843299, hpExp := Block66816.hpExp843299, ht := by decide },
  { original := ⟨66977, by norm_num⟩, p := 843301, hp := Block66816.hp843301, r := 371933, t := 291071, hrt := by decide, hc1 := Block66816.hc1843301, hpExp := Block66816.hpExp843301, ht := by decide },
  { original := ⟨66978, by norm_num⟩, p := 843307, hp := Block66816.hp843307, r := 157731, t := 71176, hrt := by decide, hc1 := Block66816.hc1843307, hpExp := Block66816.hpExp843307, ht := by decide },
  { original := ⟨66979, by norm_num⟩, p := 843307, hp := Block66816.hp843307, r := 553043, t := 648104, hrt := by decide, hc1 := Block66816.hc1843307, hpExp := Block66816.hpExp843307, ht := by decide },
  { original := ⟨66980, by norm_num⟩, p := 843307, hp := Block66816.hp843307, r := 630379, t := 124027, hrt := by decide, hc1 := Block66816.hc1843307, hpExp := Block66816.hpExp843307, ht := by decide },
  { original := ⟨66981, by norm_num⟩, p := 843331, hp := Block66816.hp843331, r := 681658, t := 374989, hrt := by decide, hc1 := Block66816.hc1843331, hpExp := Block66816.hpExp843331, ht := by decide },
  { original := ⟨66982, by norm_num⟩, p := 843347, hp := Block66816.hp843347, r := 748085, t := 430040, hrt := by decide, hc1 := Block66816.hc1843347, hpExp := Block66816.hpExp843347, ht := by decide },
  { original := ⟨66983, by norm_num⟩, p := 843371, hp := Block66816.hp843371, r := 339270, t := 658529, hrt := by decide, hc1 := Block66816.hc1843371, hpExp := Block66816.hpExp843371, ht := by decide },
  { original := ⟨66984, by norm_num⟩, p := 843371, hp := Block66816.hp843371, r := 419533, t := 206926, hrt := by decide, hc1 := Block66816.hc1843371, hpExp := Block66816.hpExp843371, ht := by decide },
  { original := ⟨66985, by norm_num⟩, p := 843371, hp := Block66816.hp843371, r := 516921, t := 821287, hrt := by decide, hc1 := Block66816.hc1843371, hpExp := Block66816.hpExp843371, ht := by decide },
  { original := ⟨66986, by norm_num⟩, p := 843377, hp := Block66816.hp843377, r := 738216, t := 547773, hrt := by decide, hc1 := Block66816.hc1843377, hpExp := Block66816.hpExp843377, ht := by decide },
  { original := ⟨66987, by norm_num⟩, p := 843397, hp := Block66816.hp843397, r := 103890, t := 668515, hrt := by decide, hc1 := Block66816.hc1843397, hpExp := Block66816.hpExp843397, ht := by decide },
  { original := ⟨66988, by norm_num⟩, p := 843443, hp := Block66816.hp843443, r := 506779, t := 253870, hrt := by decide, hc1 := Block66816.hc1843443, hpExp := Block66816.hpExp843443, ht := by decide },
  { original := ⟨66989, by norm_num⟩, p := 843449, hp := Block66816.hp843449, r := 554482, t := 247795, hrt := by decide, hc1 := Block66816.hc1843449, hpExp := Block66816.hpExp843449, ht := by decide },
  { original := ⟨66990, by norm_num⟩, p := 843457, hp := Block66816.hp843457, r := 679016, t := 26907, hrt := by decide, hc1 := Block66816.hc1843457, hpExp := Block66816.hpExp843457, ht := by decide },
  { original := ⟨66991, by norm_num⟩, p := 843487, hp := Block66816.hp843487, r := 352209, t := 480273, hrt := by decide, hc1 := Block66816.hc1843487, hpExp := Block66816.hpExp843487, ht := by decide },
  { original := ⟨66992, by norm_num⟩, p := 843497, hp := Block66816.hp843497, r := 784600, t := 738223, hrt := by decide, hc1 := Block66816.hc1843497, hpExp := Block66816.hpExp843497, ht := by decide },
  { original := ⟨66993, by norm_num⟩, p := 843503, hp := Block66816.hp843503, r := 324646, t := 361833, hrt := by decide, hc1 := Block66816.hc1843503, hpExp := Block66816.hpExp843503, ht := by decide },
  { original := ⟨66994, by norm_num⟩, p := 843503, hp := Block66816.hp843503, r := 428293, t := 825448, hrt := by decide, hc1 := Block66816.hc1843503, hpExp := Block66816.hpExp843503, ht := by decide },
  { original := ⟨66995, by norm_num⟩, p := 843503, hp := Block66816.hp843503, r := 617535, t := 499725, hrt := by decide, hc1 := Block66816.hc1843503, hpExp := Block66816.hpExp843503, ht := by decide },
  { original := ⟨66996, by norm_num⟩, p := 843527, hp := Block66816.hp843527, r := 494351, t := 197471, hrt := by decide, hc1 := Block66816.hc1843527, hpExp := Block66816.hpExp843527, ht := by decide },
  { original := ⟨66997, by norm_num⟩, p := 843539, hp := Block66816.hp843539, r := 361050, t := 552298, hrt := by decide, hc1 := Block66816.hc1843539, hpExp := Block66816.hpExp843539, ht := by decide },
  { original := ⟨66998, by norm_num⟩, p := 843553, hp := Block66816.hp843553, r := 671681, t := 438918, hrt := by decide, hc1 := Block66816.hc1843553, hpExp := Block66816.hpExp843553, ht := by decide },
  { original := ⟨66999, by norm_num⟩, p := 843559, hp := Block66816.hp843559, r := 324903, t := 699263, hrt := by decide, hc1 := Block66816.hc1843559, hpExp := Block66816.hpExp843559, ht := by decide },
  { original := ⟨67000, by norm_num⟩, p := 843559, hp := Block66816.hp843559, r := 401259, t := 803175, hrt := by decide, hc1 := Block66816.hc1843559, hpExp := Block66816.hpExp843559, ht := by decide },
  { original := ⟨67001, by norm_num⟩, p := 843559, hp := Block66816.hp843559, r := 604047, t := 184680, hrt := by decide, hc1 := Block66816.hc1843559, hpExp := Block66816.hpExp843559, ht := by decide },
  { original := ⟨67002, by norm_num⟩, p := 843607, hp := Block66816.hp843607, r := 2997, t := 785441, hrt := by decide, hc1 := Block66816.hc1843607, hpExp := Block66816.hpExp843607, ht := by decide },
  { original := ⟨67003, by norm_num⟩, p := 843613, hp := Block66816.hp843613, r := 178841, t := 107747, hrt := by decide, hc1 := Block66816.hc1843613, hpExp := Block66816.hpExp843613, ht := by decide },
  { original := ⟨67004, by norm_num⟩, p := 843629, hp := Block66816.hp843629, r := 71291, t := 508049, hrt := by decide, hc1 := Block66816.hc1843629, hpExp := Block66816.hpExp843629, ht := by decide },
  { original := ⟨67005, by norm_num⟩, p := 843629, hp := Block66816.hp843629, r := 74155, t := 559101, hrt := by decide, hc1 := Block66816.hc1843629, hpExp := Block66816.hpExp843629, ht := by decide },
  { original := ⟨67006, by norm_num⟩, p := 843629, hp := Block66816.hp843629, r := 741680, t := 620108, hrt := by decide, hc1 := Block66816.hc1843629, hpExp := Block66816.hpExp843629, ht := by decide },
  { original := ⟨67007, by norm_num⟩, p := 843643, hp := Block66816.hp843643, r := 307816, t := 527929, hrt := by decide, hc1 := Block66816.hc1843643, hpExp := Block66816.hpExp843643, ht := by decide },
  { original := ⟨67008, by norm_num⟩, p := 843677, hp := Block66816.hp843677, r := 659606, t := 764976, hrt := by decide, hc1 := Block66816.hc1843677, hpExp := Block66816.hpExp843677, ht := by decide },
  { original := ⟨67009, by norm_num⟩, p := 843757, hp := Block66816.hp843757, r := 513919, t := 688946, hrt := by decide, hc1 := Block66816.hc1843757, hpExp := Block66816.hpExp843757, ht := by decide },
  { original := ⟨67010, by norm_num⟩, p := 843757, hp := Block66816.hp843757, r := 546497, t := 451585, hrt := by decide, hc1 := Block66816.hc1843757, hpExp := Block66816.hpExp843757, ht := by decide },
  { original := ⟨67011, by norm_num⟩, p := 843757, hp := Block66816.hp843757, r := 674541, t := 546983, hrt := by decide, hc1 := Block66816.hc1843757, hpExp := Block66816.hpExp843757, ht := by decide },
  { original := ⟨67012, by norm_num⟩, p := 843763, hp := Block66816.hp843763, r := 9887, t := 798704, hrt := by decide, hc1 := Block66816.hc1843763, hpExp := Block66816.hpExp843763, ht := by decide },
  { original := ⟨67013, by norm_num⟩, p := 843779, hp := Block66816.hp843779, r := 734022, t := 720033, hrt := by decide, hc1 := Block66816.hc1843779, hpExp := Block66816.hpExp843779, ht := by decide },
  { original := ⟨67014, by norm_num⟩, p := 843781, hp := Block66816.hp843781, r := 646057, t := 248677, hrt := by decide, hc1 := Block66816.hc1843781, hpExp := Block66816.hpExp843781, ht := by decide },
  { original := ⟨67015, by norm_num⟩, p := 843793, hp := Block66816.hp843793, r := 337277, t := 545482, hrt := by decide, hc1 := Block66816.hc1843793, hpExp := Block66816.hpExp843793, ht := by decide },
  { original := ⟨67016, by norm_num⟩, p := 843793, hp := Block66816.hp843793, r := 539801, t := 110821, hrt := by decide, hc1 := Block66816.hc1843793, hpExp := Block66816.hpExp843793, ht := by decide },
  { original := ⟨67017, by norm_num⟩, p := 843793, hp := Block66816.hp843793, r := 786748, t := 187490, hrt := by decide, hc1 := Block66816.hc1843793, hpExp := Block66816.hpExp843793, ht := by decide },
  { original := ⟨67018, by norm_num⟩, p := 843797, hp := Block66816.hp843797, r := 433501, t := 733371, hrt := by decide, hc1 := Block66816.hc1843797, hpExp := Block66816.hpExp843797, ht := by decide },
  { original := ⟨67019, by norm_num⟩, p := 843811, hp := Block66816.hp843811, r := 637539, t := 183894, hrt := by decide, hc1 := Block66816.hc1843811, hpExp := Block66816.hpExp843811, ht := by decide },
  { original := ⟨67020, by norm_num⟩, p := 843881, hp := Block66816.hp843881, r := 609915, t := 17903, hrt := by decide, hc1 := Block66816.hc1843881, hpExp := Block66816.hpExp843881, ht := by decide },
  { original := ⟨67021, by norm_num⟩, p := 843883, hp := Block66816.hp843883, r := 252731, t := 692684, hrt := by decide, hc1 := Block66816.hc1843883, hpExp := Block66816.hpExp843883, ht := by decide },
  { original := ⟨67022, by norm_num⟩, p := 843883, hp := Block66816.hp843883, r := 664446, t := 110949, hrt := by decide, hc1 := Block66816.hc1843883, hpExp := Block66816.hpExp843883, ht := by decide },
  { original := ⟨67023, by norm_num⟩, p := 843883, hp := Block66816.hp843883, r := 747223, t := 40250, hrt := by decide, hc1 := Block66816.hc1843883, hpExp := Block66816.hpExp843883, ht := by decide },
  { original := ⟨67024, by norm_num⟩, p := 843889, hp := Block66816.hp843889, r := 46564, t := 544987, hrt := by decide, hc1 := Block66816.hc1843889, hpExp := Block66816.hpExp843889, ht := by decide },
  { original := ⟨67025, by norm_num⟩, p := 843889, hp := Block66816.hp843889, r := 766679, t := 585519, hrt := by decide, hc1 := Block66816.hc1843889, hpExp := Block66816.hpExp843889, ht := by decide },
  { original := ⟨67026, by norm_num⟩, p := 843889, hp := Block66816.hp843889, r := 832992, t := 557272, hrt := by decide, hc1 := Block66816.hc1843889, hpExp := Block66816.hpExp843889, ht := by decide },
  { original := ⟨67027, by norm_num⟩, p := 843907, hp := Block66816.hp843907, r := 728075, t := 29550, hrt := by decide, hc1 := Block66816.hc1843907, hpExp := Block66816.hpExp843907, ht := by decide },
  { original := ⟨67028, by norm_num⟩, p := 843911, hp := Block66816.hp843911, r := 419449, t := 433985, hrt := by decide, hc1 := Block66816.hc1843911, hpExp := Block66816.hpExp843911, ht := by decide },
  { original := ⟨67029, by norm_num⟩, p := 844001, hp := Block66816.hp844001, r := 655216, t := 131578, hrt := by decide, hc1 := Block66816.hc1844001, hpExp := Block66816.hpExp844001, ht := by decide },
  { original := ⟨67030, by norm_num⟩, p := 844043, hp := Block66816.hp844043, r := 59867, t := 278720, hrt := by decide, hc1 := Block66816.hc1844043, hpExp := Block66816.hpExp844043, ht := by decide },
  { original := ⟨67031, by norm_num⟩, p := 844043, hp := Block66816.hp844043, r := 94879, t := 3311, hrt := by decide, hc1 := Block66816.hc1844043, hpExp := Block66816.hpExp844043, ht := by decide },
  { original := ⟨67032, by norm_num⟩, p := 844043, hp := Block66816.hp844043, r := 534663, t := 562012, hrt := by decide, hc1 := Block66816.hc1844043, hpExp := Block66816.hpExp844043, ht := by decide },
  { original := ⟨67033, by norm_num⟩, p := 844061, hp := Block66816.hp844061, r := 502200, t := 90363, hrt := by decide, hc1 := Block66816.hc1844061, hpExp := Block66816.hpExp844061, ht := by decide },
  { original := ⟨67034, by norm_num⟩, p := 844069, hp := Block66816.hp844069, r := 248559, t := 709367, hrt := by decide, hc1 := Block66816.hc1844069, hpExp := Block66816.hpExp844069, ht := by decide },
  { original := ⟨67035, by norm_num⟩, p := 844087, hp := Block66816.hp844087, r := 547519, t := 228430, hrt := by decide, hc1 := Block66816.hc1844087, hpExp := Block66816.hpExp844087, ht := by decide },
  { original := ⟨67036, by norm_num⟩, p := 844093, hp := Block66816.hp844093, r := 664793, t := 401191, hrt := by decide, hc1 := Block66816.hc1844093, hpExp := Block66816.hpExp844093, ht := by decide },
  { original := ⟨67037, by norm_num⟩, p := 844117, hp := Block66816.hp844117, r := 6739, t := 397703, hrt := by decide, hc1 := Block66816.hc1844117, hpExp := Block66816.hpExp844117, ht := by decide },
  { original := ⟨67038, by norm_num⟩, p := 844117, hp := Block66816.hp844117, r := 574673, t := 153360, hrt := by decide, hc1 := Block66816.hc1844117, hpExp := Block66816.hpExp844117, ht := by decide },
  { original := ⟨67039, by norm_num⟩, p := 844117, hp := Block66816.hp844117, r := 733700, t := 293054, hrt := by decide, hc1 := Block66816.hc1844117, hpExp := Block66816.hpExp844117, ht := by decide },
  { original := ⟨67040, by norm_num⟩, p := 844121, hp := Block66816.hp844121, r := 290155, t := 622348, hrt := by decide, hc1 := Block66816.hc1844121, hpExp := Block66816.hpExp844121, ht := by decide },
  { original := ⟨67041, by norm_num⟩, p := 844139, hp := Block66816.hp844139, r := 225066, t := 269542, hrt := by decide, hc1 := Block66816.hc1844139, hpExp := Block66816.hpExp844139, ht := by decide },
  { original := ⟨67042, by norm_num⟩, p := 844139, hp := Block66816.hp844139, r := 740901, t := 508492, hrt := by decide, hc1 := Block66816.hc1844139, hpExp := Block66816.hpExp844139, ht := by decide },
  { original := ⟨67043, by norm_num⟩, p := 844139, hp := Block66816.hp844139, r := 836538, t := 66105, hrt := by decide, hc1 := Block66816.hc1844139, hpExp := Block66816.hpExp844139, ht := by decide },
  { original := ⟨67044, by norm_num⟩, p := 844141, hp := Block66816.hp844141, r := 6388, t := 767288, hrt := by decide, hc1 := Block66816.hc1844141, hpExp := Block66816.hpExp844141, ht := by decide },
  { original := ⟨67045, by norm_num⟩, p := 844157, hp := Block66816.hp844157, r := 14571, t := 165851, hrt := by decide, hc1 := Block66816.hc1844157, hpExp := Block66816.hpExp844157, ht := by decide },
  { original := ⟨67046, by norm_num⟩, p := 844157, hp := Block66816.hp844157, r := 555253, t := 521984, hrt := by decide, hc1 := Block66816.hc1844157, hpExp := Block66816.hpExp844157, ht := by decide },
  { original := ⟨67047, by norm_num⟩, p := 844157, hp := Block66816.hp844157, r := 613321, t := 156322, hrt := by decide, hc1 := Block66816.hc1844157, hpExp := Block66816.hpExp844157, ht := by decide },
  { original := ⟨67048, by norm_num⟩, p := 844163, hp := Block66816.hp844163, r := 408645, t := 304984, hrt := by decide, hc1 := Block66816.hc1844163, hpExp := Block66816.hpExp844163, ht := by decide },
  { original := ⟨67049, by norm_num⟩, p := 844183, hp := Block66816.hp844183, r := 557073, t := 538773, hrt := by decide, hc1 := Block66816.hc1844183, hpExp := Block66816.hpExp844183, ht := by decide },
  { original := ⟨67050, by norm_num⟩, p := 844183, hp := Block66816.hp844183, r := 573001, t := 81816, hrt := by decide, hc1 := Block66816.hc1844183, hpExp := Block66816.hpExp844183, ht := by decide },
  { original := ⟨67051, by norm_num⟩, p := 844183, hp := Block66816.hp844183, r := 812716, t := 223594, hrt := by decide, hc1 := Block66816.hc1844183, hpExp := Block66816.hpExp844183, ht := by decide },
  { original := ⟨67052, by norm_num⟩, p := 844199, hp := Block66816.hp844199, r := 453519, t := 205899, hrt := by decide, hc1 := Block66816.hc1844199, hpExp := Block66816.hpExp844199, ht := by decide },
  { original := ⟨67053, by norm_num⟩, p := 844201, hp := Block66816.hp844201, r := 116214, t := 652881, hrt := by decide, hc1 := Block66816.hc1844201, hpExp := Block66816.hpExp844201, ht := by decide },
  { original := ⟨67054, by norm_num⟩, p := 844243, hp := Block66816.hp844243, r := 586322, t := 45455, hrt := by decide, hc1 := Block66816.hc1844243, hpExp := Block66816.hpExp844243, ht := by decide },
  { original := ⟨67055, by norm_num⟩, p := 844247, hp := Block66816.hp844247, r := 413461, t := 51337, hrt := by decide, hc1 := Block66816.hc1844247, hpExp := Block66816.hpExp844247, ht := by decide },
  { original := ⟨67056, by norm_num⟩, p := 844253, hp := Block66816.hp844253, r := 611879, t := 373242, hrt := by decide, hc1 := Block66816.hc1844253, hpExp := Block66816.hpExp844253, ht := by decide },
  { original := ⟨67057, by norm_num⟩, p := 844279, hp := Block66816.hp844279, r := 294360, t := 270859, hrt := by decide, hc1 := Block66816.hc1844279, hpExp := Block66816.hpExp844279, ht := by decide },
  { original := ⟨67058, by norm_num⟩, p := 844289, hp := Block66816.hp844289, r := 144873, t := 717294, hrt := by decide, hc1 := Block66816.hc1844289, hpExp := Block66816.hpExp844289, ht := by decide },
  { original := ⟨67059, by norm_num⟩, p := 844297, hp := Block66816.hp844297, r := 567181, t := 686364, hrt := by decide, hc1 := Block66816.hc1844297, hpExp := Block66816.hpExp844297, ht := by decide },
  { original := ⟨67060, by norm_num⟩, p := 844321, hp := Block66816.hp844321, r := 53373, t := 357256, hrt := by decide, hc1 := Block66816.hc1844321, hpExp := Block66816.hpExp844321, ht := by decide },
  { original := ⟨67061, by norm_num⟩, p := 844421, hp := Block66816.hp844421, r := 428869, t := 511281, hrt := by decide, hc1 := Block66816.hc1844421, hpExp := Block66816.hpExp844421, ht := by decide },
  { original := ⟨67062, by norm_num⟩, p := 844429, hp := Block66816.hp844429, r := 370712, t := 17258, hrt := by decide, hc1 := Block66816.hc1844429, hpExp := Block66816.hpExp844429, ht := by decide },
  { original := ⟨67063, by norm_num⟩, p := 844433, hp := Block66816.hp844433, r := 361303, t := 715460, hrt := by decide, hc1 := Block66816.hc1844433, hpExp := Block66816.hpExp844433, ht := by decide },
  { original := ⟨67064, by norm_num⟩, p := 844439, hp := Block66816.hp844439, r := 623814, t := 251532, hrt := by decide, hc1 := Block66816.hc1844439, hpExp := Block66816.hpExp844439, ht := by decide },
  { original := ⟨67065, by norm_num⟩, p := 844457, hp := Block66816.hp844457, r := 470216, t := 792233, hrt := by decide, hc1 := Block66816.hc1844457, hpExp := Block66816.hpExp844457, ht := by decide },
  { original := ⟨67066, by norm_num⟩, p := 844463, hp := Block66816.hp844463, r := 172742, t := 207324, hrt := by decide, hc1 := Block66816.hc1844463, hpExp := Block66816.hpExp844463, ht := by decide },
  { original := ⟨67067, by norm_num⟩, p := 844469, hp := Block66816.hp844469, r := 332161, t := 83154, hrt := by decide, hc1 := Block66816.hc1844469, hpExp := Block66816.hpExp844469, ht := by decide },
  { original := ⟨67068, by norm_num⟩, p := 844489, hp := Block66816.hp844489, r := 40563, t := 421973, hrt := by decide, hc1 := Block66816.hc1844489, hpExp := Block66816.hpExp844489, ht := by decide },
  { original := ⟨67069, by norm_num⟩, p := 844499, hp := Block66816.hp844499, r := 359636, t := 392385, hrt := by decide, hc1 := Block66816.hc1844499, hpExp := Block66816.hpExp844499, ht := by decide },
  { original := ⟨67070, by norm_num⟩, p := 844507, hp := Block66816.hp844507, r := 537554, t := 119683, hrt := by decide, hc1 := Block66816.hc1844507, hpExp := Block66816.hpExp844507, ht := by decide },
  { original := ⟨67071, by norm_num⟩, p := 844511, hp := Block66816.hp844511, r := 72669, t := 449679, hrt := by decide, hc1 := Block66816.hc1844511, hpExp := Block66816.hpExp844511, ht := by decide },
  { original := ⟨67072, by norm_num⟩, p := 844511, hp := Block66816.hp844511, r := 264477, t := 217044, hrt := by decide, hc1 := Block66816.hc1844511, hpExp := Block66816.hpExp844511, ht := by decide },
  { original := ⟨67073, by norm_num⟩, p := 844511, hp := Block66816.hp844511, r := 466726, t := 177788, hrt := by decide, hc1 := Block66816.hc1844511, hpExp := Block66816.hpExp844511, ht := by decide },
  { original := ⟨67074, by norm_num⟩, p := 844517, hp := Block66816.hp844517, r := 117579, t := 540286, hrt := by decide, hc1 := Block66816.hc1844517, hpExp := Block66816.hpExp844517, ht := by decide },
  { original := ⟨67075, by norm_num⟩, p := 844517, hp := Block66816.hp844517, r := 366676, t := 74993, hrt := by decide, hc1 := Block66816.hc1844517, hpExp := Block66816.hpExp844517, ht := by decide },
  { original := ⟨67076, by norm_num⟩, p := 844517, hp := Block66816.hp844517, r := 368829, t := 229238, hrt := by decide, hc1 := Block66816.hc1844517, hpExp := Block66816.hpExp844517, ht := by decide },
  { original := ⟨67077, by norm_num⟩, p := 844549, hp := Block66816.hp844549, r := 576824, t := 303367, hrt := by decide, hc1 := Block66816.hc1844549, hpExp := Block66816.hpExp844549, ht := by decide },
  { original := ⟨67078, by norm_num⟩, p := 844553, hp := Block66816.hp844553, r := 725472, t := 696055, hrt := by decide, hc1 := Block66816.hc1844553, hpExp := Block66816.hpExp844553, ht := by decide },
  { original := ⟨67079, by norm_num⟩, p := 844601, hp := Block66816.hp844601, r := 108972, t := 63041, hrt := by decide, hc1 := Block66816.hc1844601, hpExp := Block66816.hpExp844601, ht := by decide },
  { original := ⟨67080, by norm_num⟩, p := 844603, hp := Block66816.hp844603, r := 671209, t := 671861, hrt := by decide, hc1 := Block66816.hc1844603, hpExp := Block66816.hpExp844603, ht := by decide },
  { original := ⟨67081, by norm_num⟩, p := 844609, hp := Block66816.hp844609, r := 44350, t := 96889, hrt := by decide, hc1 := Block66816.hc1844609, hpExp := Block66816.hpExp844609, ht := by decide },
  { original := ⟨67082, by norm_num⟩, p := 844609, hp := Block66816.hp844609, r := 302700, t := 431389, hrt := by decide, hc1 := Block66816.hc1844609, hpExp := Block66816.hpExp844609, ht := by decide },
  { original := ⟨67083, by norm_num⟩, p := 844609, hp := Block66816.hp844609, r := 412552, t := 316331, hrt := by decide, hc1 := Block66816.hc1844609, hpExp := Block66816.hpExp844609, ht := by decide },
  { original := ⟨67084, by norm_num⟩, p := 844621, hp := Block66816.hp844621, r := 214996, t := 568966, hrt := by decide, hc1 := Block66816.hc1844621, hpExp := Block66816.hpExp844621, ht := by decide },
  { original := ⟨67085, by norm_num⟩, p := 844631, hp := Block66816.hp844631, r := 506667, t := 562392, hrt := by decide, hc1 := Block66816.hc1844631, hpExp := Block66816.hpExp844631, ht := by decide },
  { original := ⟨67086, by norm_num⟩, p := 844643, hp := Block66816.hp844643, r := 56630, t := 427471, hrt := by decide, hc1 := Block66816.hc1844643, hpExp := Block66816.hpExp844643, ht := by decide },
  { original := ⟨67087, by norm_num⟩, p := 844709, hp := Block66816.hp844709, r := 780358, t := 2292, hrt := by decide, hc1 := Block66816.hc1844709, hpExp := Block66816.hpExp844709, ht := by decide },
  { original := ⟨67088, by norm_num⟩, p := 844717, hp := Block66816.hp844717, r := 483755, t := 24561, hrt := by decide, hc1 := Block66816.hc1844717, hpExp := Block66816.hpExp844717, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime66816 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert66816 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert66816_original : CertSeq 66816 cert66816 := by intro i; fin_cases i <;> rfl

theorem cert66816_rawRoot (i : Fin 256) : rawEval (cert66816 i).p (cert66816 i).r = 0 := by
  exact cert_rawRoot (cert66816 i)

@[simp] theorem prime66816_absNorm (i : Fin 256) :
    (prime66816 i).asIdeal.absNorm = (cert66816 i).p := by
  simp [prime66816]

@[simp] theorem prime66816_inertiaDeg (i : Fin 256) :
    (prime66816 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime66816]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert66816_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert66816_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime66816_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime66816_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
