import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block53760
theorem hp665239 : Nat.Prime 665239 := by norm_num
theorem hc1665239 : (K28Cubic.c1 : ZMod 665239) ≠ 0 := by decide
theorem hpExp665239 : ¬ 665239 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 665239 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp665251 : Nat.Prime 665251 := by norm_num
theorem hc1665251 : (K28Cubic.c1 : ZMod 665251) ≠ 0 := by decide
theorem hpExp665251 : ¬ 665251 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 665251 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp665267 : Nat.Prime 665267 := by norm_num
theorem hc1665267 : (K28Cubic.c1 : ZMod 665267) ≠ 0 := by decide
theorem hpExp665267 : ¬ 665267 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 665267 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp665293 : Nat.Prime 665293 := by norm_num
theorem hc1665293 : (K28Cubic.c1 : ZMod 665293) ≠ 0 := by decide
theorem hpExp665293 : ¬ 665293 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 665293 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp665303 : Nat.Prime 665303 := by norm_num
theorem hc1665303 : (K28Cubic.c1 : ZMod 665303) ≠ 0 := by decide
theorem hpExp665303 : ¬ 665303 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 665303 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp665311 : Nat.Prime 665311 := by norm_num
theorem hc1665311 : (K28Cubic.c1 : ZMod 665311) ≠ 0 := by decide
theorem hpExp665311 : ¬ 665311 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 665311 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp665351 : Nat.Prime 665351 := by norm_num
theorem hc1665351 : (K28Cubic.c1 : ZMod 665351) ≠ 0 := by decide
theorem hpExp665351 : ¬ 665351 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 665351 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp665369 : Nat.Prime 665369 := by norm_num
theorem hc1665369 : (K28Cubic.c1 : ZMod 665369) ≠ 0 := by decide
theorem hpExp665369 : ¬ 665369 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 665369 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp665381 : Nat.Prime 665381 := by norm_num
theorem hc1665381 : (K28Cubic.c1 : ZMod 665381) ≠ 0 := by decide
theorem hpExp665381 : ¬ 665381 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 665381 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp665387 : Nat.Prime 665387 := by norm_num
theorem hc1665387 : (K28Cubic.c1 : ZMod 665387) ≠ 0 := by decide
theorem hpExp665387 : ¬ 665387 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 665387 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp665419 : Nat.Prime 665419 := by norm_num
theorem hc1665419 : (K28Cubic.c1 : ZMod 665419) ≠ 0 := by decide
theorem hpExp665419 : ¬ 665419 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 665419 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp665429 : Nat.Prime 665429 := by norm_num
theorem hc1665429 : (K28Cubic.c1 : ZMod 665429) ≠ 0 := by decide
theorem hpExp665429 : ¬ 665429 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 665429 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp665479 : Nat.Prime 665479 := by norm_num
theorem hc1665479 : (K28Cubic.c1 : ZMod 665479) ≠ 0 := by decide
theorem hpExp665479 : ¬ 665479 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 665479 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp665527 : Nat.Prime 665527 := by norm_num
theorem hc1665527 : (K28Cubic.c1 : ZMod 665527) ≠ 0 := by decide
theorem hpExp665527 : ¬ 665527 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 665527 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp665563 : Nat.Prime 665563 := by norm_num
theorem hc1665563 : (K28Cubic.c1 : ZMod 665563) ≠ 0 := by decide
theorem hpExp665563 : ¬ 665563 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 665563 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp665569 : Nat.Prime 665569 := by norm_num
theorem hc1665569 : (K28Cubic.c1 : ZMod 665569) ≠ 0 := by decide
theorem hpExp665569 : ¬ 665569 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 665569 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp665659 : Nat.Prime 665659 := by norm_num
theorem hc1665659 : (K28Cubic.c1 : ZMod 665659) ≠ 0 := by decide
theorem hpExp665659 : ¬ 665659 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 665659 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp665677 : Nat.Prime 665677 := by norm_num
theorem hc1665677 : (K28Cubic.c1 : ZMod 665677) ≠ 0 := by decide
theorem hpExp665677 : ¬ 665677 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 665677 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp665713 : Nat.Prime 665713 := by norm_num
theorem hc1665713 : (K28Cubic.c1 : ZMod 665713) ≠ 0 := by decide
theorem hpExp665713 : ¬ 665713 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 665713 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp665719 : Nat.Prime 665719 := by norm_num
theorem hc1665719 : (K28Cubic.c1 : ZMod 665719) ≠ 0 := by decide
theorem hpExp665719 : ¬ 665719 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 665719 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp665747 : Nat.Prime 665747 := by norm_num
theorem hc1665747 : (K28Cubic.c1 : ZMod 665747) ≠ 0 := by decide
theorem hpExp665747 : ¬ 665747 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 665747 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp665761 : Nat.Prime 665761 := by norm_num
theorem hc1665761 : (K28Cubic.c1 : ZMod 665761) ≠ 0 := by decide
theorem hpExp665761 : ¬ 665761 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 665761 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp665773 : Nat.Prime 665773 := by norm_num
theorem hc1665773 : (K28Cubic.c1 : ZMod 665773) ≠ 0 := by decide
theorem hpExp665773 : ¬ 665773 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 665773 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp665801 : Nat.Prime 665801 := by norm_num
theorem hc1665801 : (K28Cubic.c1 : ZMod 665801) ≠ 0 := by decide
theorem hpExp665801 : ¬ 665801 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 665801 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp665813 : Nat.Prime 665813 := by norm_num
theorem hc1665813 : (K28Cubic.c1 : ZMod 665813) ≠ 0 := by decide
theorem hpExp665813 : ¬ 665813 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 665813 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp665843 : Nat.Prime 665843 := by norm_num
theorem hc1665843 : (K28Cubic.c1 : ZMod 665843) ≠ 0 := by decide
theorem hpExp665843 : ¬ 665843 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 665843 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp665857 : Nat.Prime 665857 := by norm_num
theorem hc1665857 : (K28Cubic.c1 : ZMod 665857) ≠ 0 := by decide
theorem hpExp665857 : ¬ 665857 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 665857 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp665921 : Nat.Prime 665921 := by norm_num
theorem hc1665921 : (K28Cubic.c1 : ZMod 665921) ≠ 0 := by decide
theorem hpExp665921 : ¬ 665921 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 665921 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp665983 : Nat.Prime 665983 := by norm_num
theorem hc1665983 : (K28Cubic.c1 : ZMod 665983) ≠ 0 := by decide
theorem hpExp665983 : ¬ 665983 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 665983 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp665993 : Nat.Prime 665993 := by norm_num
theorem hc1665993 : (K28Cubic.c1 : ZMod 665993) ≠ 0 := by decide
theorem hpExp665993 : ¬ 665993 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 665993 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp666013 : Nat.Prime 666013 := by norm_num
theorem hc1666013 : (K28Cubic.c1 : ZMod 666013) ≠ 0 := by decide
theorem hpExp666013 : ¬ 666013 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 666013 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp666023 : Nat.Prime 666023 := by norm_num
theorem hc1666023 : (K28Cubic.c1 : ZMod 666023) ≠ 0 := by decide
theorem hpExp666023 : ¬ 666023 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 666023 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp666031 : Nat.Prime 666031 := by norm_num
theorem hc1666031 : (K28Cubic.c1 : ZMod 666031) ≠ 0 := by decide
theorem hpExp666031 : ¬ 666031 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 666031 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp666041 : Nat.Prime 666041 := by norm_num
theorem hc1666041 : (K28Cubic.c1 : ZMod 666041) ≠ 0 := by decide
theorem hpExp666041 : ¬ 666041 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 666041 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp666067 : Nat.Prime 666067 := by norm_num
theorem hc1666067 : (K28Cubic.c1 : ZMod 666067) ≠ 0 := by decide
theorem hpExp666067 : ¬ 666067 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 666067 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp666079 : Nat.Prime 666079 := by norm_num
theorem hc1666079 : (K28Cubic.c1 : ZMod 666079) ≠ 0 := by decide
theorem hpExp666079 : ¬ 666079 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 666079 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp666089 : Nat.Prime 666089 := by norm_num
theorem hc1666089 : (K28Cubic.c1 : ZMod 666089) ≠ 0 := by decide
theorem hpExp666089 : ¬ 666089 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 666089 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp666091 : Nat.Prime 666091 := by norm_num
theorem hc1666091 : (K28Cubic.c1 : ZMod 666091) ≠ 0 := by decide
theorem hpExp666091 : ¬ 666091 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 666091 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp666109 : Nat.Prime 666109 := by norm_num
theorem hc1666109 : (K28Cubic.c1 : ZMod 666109) ≠ 0 := by decide
theorem hpExp666109 : ¬ 666109 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 666109 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp666143 : Nat.Prime 666143 := by norm_num
theorem hc1666143 : (K28Cubic.c1 : ZMod 666143) ≠ 0 := by decide
theorem hpExp666143 : ¬ 666143 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 666143 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp666173 : Nat.Prime 666173 := by norm_num
theorem hc1666173 : (K28Cubic.c1 : ZMod 666173) ≠ 0 := by decide
theorem hpExp666173 : ¬ 666173 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 666173 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp666187 : Nat.Prime 666187 := by norm_num
theorem hc1666187 : (K28Cubic.c1 : ZMod 666187) ≠ 0 := by decide
theorem hpExp666187 : ¬ 666187 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 666187 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp666191 : Nat.Prime 666191 := by norm_num
theorem hc1666191 : (K28Cubic.c1 : ZMod 666191) ≠ 0 := by decide
theorem hpExp666191 : ¬ 666191 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 666191 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp666203 : Nat.Prime 666203 := by norm_num
theorem hc1666203 : (K28Cubic.c1 : ZMod 666203) ≠ 0 := by decide
theorem hpExp666203 : ¬ 666203 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 666203 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp666229 : Nat.Prime 666229 := by norm_num
theorem hc1666229 : (K28Cubic.c1 : ZMod 666229) ≠ 0 := by decide
theorem hpExp666229 : ¬ 666229 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 666229 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp666269 : Nat.Prime 666269 := by norm_num
theorem hc1666269 : (K28Cubic.c1 : ZMod 666269) ≠ 0 := by decide
theorem hpExp666269 : ¬ 666269 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 666269 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp666277 : Nat.Prime 666277 := by norm_num
theorem hc1666277 : (K28Cubic.c1 : ZMod 666277) ≠ 0 := by decide
theorem hpExp666277 : ¬ 666277 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 666277 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp666301 : Nat.Prime 666301 := by norm_num
theorem hc1666301 : (K28Cubic.c1 : ZMod 666301) ≠ 0 := by decide
theorem hpExp666301 : ¬ 666301 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 666301 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp666329 : Nat.Prime 666329 := by norm_num
theorem hc1666329 : (K28Cubic.c1 : ZMod 666329) ≠ 0 := by decide
theorem hpExp666329 : ¬ 666329 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 666329 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp666353 : Nat.Prime 666353 := by norm_num
theorem hc1666353 : (K28Cubic.c1 : ZMod 666353) ≠ 0 := by decide
theorem hpExp666353 : ¬ 666353 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 666353 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp666403 : Nat.Prime 666403 := by norm_num
theorem hc1666403 : (K28Cubic.c1 : ZMod 666403) ≠ 0 := by decide
theorem hpExp666403 : ¬ 666403 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 666403 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp666431 : Nat.Prime 666431 := by norm_num
theorem hc1666431 : (K28Cubic.c1 : ZMod 666431) ≠ 0 := by decide
theorem hpExp666431 : ¬ 666431 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 666431 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp666433 : Nat.Prime 666433 := by norm_num
theorem hc1666433 : (K28Cubic.c1 : ZMod 666433) ≠ 0 := by decide
theorem hpExp666433 : ¬ 666433 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 666433 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp666437 : Nat.Prime 666437 := by norm_num
theorem hc1666437 : (K28Cubic.c1 : ZMod 666437) ≠ 0 := by decide
theorem hpExp666437 : ¬ 666437 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 666437 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp666439 : Nat.Prime 666439 := by norm_num
theorem hc1666439 : (K28Cubic.c1 : ZMod 666439) ≠ 0 := by decide
theorem hpExp666439 : ¬ 666439 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 666439 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp666461 : Nat.Prime 666461 := by norm_num
theorem hc1666461 : (K28Cubic.c1 : ZMod 666461) ≠ 0 := by decide
theorem hpExp666461 : ¬ 666461 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 666461 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp666493 : Nat.Prime 666493 := by norm_num
theorem hc1666493 : (K28Cubic.c1 : ZMod 666493) ≠ 0 := by decide
theorem hpExp666493 : ¬ 666493 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 666493 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp666511 : Nat.Prime 666511 := by norm_num
theorem hc1666511 : (K28Cubic.c1 : ZMod 666511) ≠ 0 := by decide
theorem hpExp666511 : ¬ 666511 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 666511 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp666527 : Nat.Prime 666527 := by norm_num
theorem hc1666527 : (K28Cubic.c1 : ZMod 666527) ≠ 0 := by decide
theorem hpExp666527 : ¬ 666527 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 666527 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp666529 : Nat.Prime 666529 := by norm_num
theorem hc1666529 : (K28Cubic.c1 : ZMod 666529) ≠ 0 := by decide
theorem hpExp666529 : ¬ 666529 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 666529 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp666557 : Nat.Prime 666557 := by norm_num
theorem hc1666557 : (K28Cubic.c1 : ZMod 666557) ≠ 0 := by decide
theorem hpExp666557 : ¬ 666557 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 666557 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp666559 : Nat.Prime 666559 := by norm_num
theorem hc1666559 : (K28Cubic.c1 : ZMod 666559) ≠ 0 := by decide
theorem hpExp666559 : ¬ 666559 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 666559 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp666599 : Nat.Prime 666599 := by norm_num
theorem hc1666599 : (K28Cubic.c1 : ZMod 666599) ≠ 0 := by decide
theorem hpExp666599 : ¬ 666599 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 666599 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp666607 : Nat.Prime 666607 := by norm_num
theorem hc1666607 : (K28Cubic.c1 : ZMod 666607) ≠ 0 := by decide
theorem hpExp666607 : ¬ 666607 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 666607 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp666637 : Nat.Prime 666637 := by norm_num
theorem hc1666637 : (K28Cubic.c1 : ZMod 666637) ≠ 0 := by decide
theorem hpExp666637 : ¬ 666637 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 666637 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp666643 : Nat.Prime 666643 := by norm_num
theorem hc1666643 : (K28Cubic.c1 : ZMod 666643) ≠ 0 := by decide
theorem hpExp666643 : ¬ 666643 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 666643 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp666649 : Nat.Prime 666649 := by norm_num
theorem hc1666649 : (K28Cubic.c1 : ZMod 666649) ≠ 0 := by decide
theorem hpExp666649 : ¬ 666649 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 666649 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp666671 : Nat.Prime 666671 := by norm_num
theorem hc1666671 : (K28Cubic.c1 : ZMod 666671) ≠ 0 := by decide
theorem hpExp666671 : ¬ 666671 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 666671 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp666683 : Nat.Prime 666683 := by norm_num
theorem hc1666683 : (K28Cubic.c1 : ZMod 666683) ≠ 0 := by decide
theorem hpExp666683 : ¬ 666683 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 666683 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp666697 : Nat.Prime 666697 := by norm_num
theorem hc1666697 : (K28Cubic.c1 : ZMod 666697) ≠ 0 := by decide
theorem hpExp666697 : ¬ 666697 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 666697 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp666707 : Nat.Prime 666707 := by norm_num
theorem hc1666707 : (K28Cubic.c1 : ZMod 666707) ≠ 0 := by decide
theorem hpExp666707 : ¬ 666707 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 666707 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp666727 : Nat.Prime 666727 := by norm_num
theorem hc1666727 : (K28Cubic.c1 : ZMod 666727) ≠ 0 := by decide
theorem hpExp666727 : ¬ 666727 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 666727 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp666733 : Nat.Prime 666733 := by norm_num
theorem hc1666733 : (K28Cubic.c1 : ZMod 666733) ≠ 0 := by decide
theorem hpExp666733 : ¬ 666733 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 666733 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp666737 : Nat.Prime 666737 := by norm_num
theorem hc1666737 : (K28Cubic.c1 : ZMod 666737) ≠ 0 := by decide
theorem hpExp666737 : ¬ 666737 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 666737 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp666749 : Nat.Prime 666749 := by norm_num
theorem hc1666749 : (K28Cubic.c1 : ZMod 666749) ≠ 0 := by decide
theorem hpExp666749 : ¬ 666749 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 666749 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp666751 : Nat.Prime 666751 := by norm_num
theorem hc1666751 : (K28Cubic.c1 : ZMod 666751) ≠ 0 := by decide
theorem hpExp666751 : ¬ 666751 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 666751 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp666773 : Nat.Prime 666773 := by norm_num
theorem hc1666773 : (K28Cubic.c1 : ZMod 666773) ≠ 0 := by decide
theorem hpExp666773 : ¬ 666773 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 666773 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp666821 : Nat.Prime 666821 := by norm_num
theorem hc1666821 : (K28Cubic.c1 : ZMod 666821) ≠ 0 := by decide
theorem hpExp666821 : ¬ 666821 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 666821 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp666829 : Nat.Prime 666829 := by norm_num
theorem hc1666829 : (K28Cubic.c1 : ZMod 666829) ≠ 0 := by decide
theorem hpExp666829 : ¬ 666829 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 666829 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp666937 : Nat.Prime 666937 := by norm_num
theorem hc1666937 : (K28Cubic.c1 : ZMod 666937) ≠ 0 := by decide
theorem hpExp666937 : ¬ 666937 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 666937 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp666959 : Nat.Prime 666959 := by norm_num
theorem hc1666959 : (K28Cubic.c1 : ZMod 666959) ≠ 0 := by decide
theorem hpExp666959 : ¬ 666959 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 666959 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp666979 : Nat.Prime 666979 := by norm_num
theorem hc1666979 : (K28Cubic.c1 : ZMod 666979) ≠ 0 := by decide
theorem hpExp666979 : ¬ 666979 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 666979 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp666983 : Nat.Prime 666983 := by norm_num
theorem hc1666983 : (K28Cubic.c1 : ZMod 666983) ≠ 0 := by decide
theorem hpExp666983 : ¬ 666983 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 666983 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp667013 : Nat.Prime 667013 := by norm_num
theorem hc1667013 : (K28Cubic.c1 : ZMod 667013) ≠ 0 := by decide
theorem hpExp667013 : ¬ 667013 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 667013 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp667021 : Nat.Prime 667021 := by norm_num
theorem hc1667021 : (K28Cubic.c1 : ZMod 667021) ≠ 0 := by decide
theorem hpExp667021 : ¬ 667021 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 667021 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp667091 : Nat.Prime 667091 := by norm_num
theorem hc1667091 : (K28Cubic.c1 : ZMod 667091) ≠ 0 := by decide
theorem hpExp667091 : ¬ 667091 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 667091 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp667103 : Nat.Prime 667103 := by norm_num
theorem hc1667103 : (K28Cubic.c1 : ZMod 667103) ≠ 0 := by decide
theorem hpExp667103 : ¬ 667103 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 667103 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp667123 : Nat.Prime 667123 := by norm_num
theorem hc1667123 : (K28Cubic.c1 : ZMod 667123) ≠ 0 := by decide
theorem hpExp667123 : ¬ 667123 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 667123 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp667127 : Nat.Prime 667127 := by norm_num
theorem hc1667127 : (K28Cubic.c1 : ZMod 667127) ≠ 0 := by decide
theorem hpExp667127 : ¬ 667127 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 667127 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp667129 : Nat.Prime 667129 := by norm_num
theorem hc1667129 : (K28Cubic.c1 : ZMod 667129) ≠ 0 := by decide
theorem hpExp667129 : ¬ 667129 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 667129 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp667141 : Nat.Prime 667141 := by norm_num
theorem hc1667141 : (K28Cubic.c1 : ZMod 667141) ≠ 0 := by decide
theorem hpExp667141 : ¬ 667141 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 667141 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp667171 : Nat.Prime 667171 := by norm_num
theorem hc1667171 : (K28Cubic.c1 : ZMod 667171) ≠ 0 := by decide
theorem hpExp667171 : ¬ 667171 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 667171 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp667181 : Nat.Prime 667181 := by norm_num
theorem hc1667181 : (K28Cubic.c1 : ZMod 667181) ≠ 0 := by decide
theorem hpExp667181 : ¬ 667181 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 667181 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp667211 : Nat.Prime 667211 := by norm_num
theorem hc1667211 : (K28Cubic.c1 : ZMod 667211) ≠ 0 := by decide
theorem hpExp667211 : ¬ 667211 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 667211 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp667241 : Nat.Prime 667241 := by norm_num
theorem hc1667241 : (K28Cubic.c1 : ZMod 667241) ≠ 0 := by decide
theorem hpExp667241 : ¬ 667241 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 667241 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp667243 : Nat.Prime 667243 := by norm_num
theorem hc1667243 : (K28Cubic.c1 : ZMod 667243) ≠ 0 := by decide
theorem hpExp667243 : ¬ 667243 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 667243 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp667273 : Nat.Prime 667273 := by norm_num
theorem hc1667273 : (K28Cubic.c1 : ZMod 667273) ≠ 0 := by decide
theorem hpExp667273 : ¬ 667273 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 667273 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp667283 : Nat.Prime 667283 := by norm_num
theorem hc1667283 : (K28Cubic.c1 : ZMod 667283) ≠ 0 := by decide
theorem hpExp667283 : ¬ 667283 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 667283 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp667309 : Nat.Prime 667309 := by norm_num
theorem hc1667309 : (K28Cubic.c1 : ZMod 667309) ≠ 0 := by decide
theorem hpExp667309 : ¬ 667309 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 667309 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp667333 : Nat.Prime 667333 := by norm_num
theorem hc1667333 : (K28Cubic.c1 : ZMod 667333) ≠ 0 := by decide
theorem hpExp667333 : ¬ 667333 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 667333 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp667361 : Nat.Prime 667361 := by norm_num
theorem hc1667361 : (K28Cubic.c1 : ZMod 667361) ≠ 0 := by decide
theorem hpExp667361 : ¬ 667361 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 667361 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp667363 : Nat.Prime 667363 := by norm_num
theorem hc1667363 : (K28Cubic.c1 : ZMod 667363) ≠ 0 := by decide
theorem hpExp667363 : ¬ 667363 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 667363 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp667367 : Nat.Prime 667367 := by norm_num
theorem hc1667367 : (K28Cubic.c1 : ZMod 667367) ≠ 0 := by decide
theorem hpExp667367 : ¬ 667367 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 667367 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp667379 : Nat.Prime 667379 := by norm_num
theorem hc1667379 : (K28Cubic.c1 : ZMod 667379) ≠ 0 := by decide
theorem hpExp667379 : ¬ 667379 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 667379 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp667417 : Nat.Prime 667417 := by norm_num
theorem hc1667417 : (K28Cubic.c1 : ZMod 667417) ≠ 0 := by decide
theorem hpExp667417 : ¬ 667417 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 667417 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp667421 : Nat.Prime 667421 := by norm_num
theorem hc1667421 : (K28Cubic.c1 : ZMod 667421) ≠ 0 := by decide
theorem hpExp667421 : ¬ 667421 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 667421 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp667423 : Nat.Prime 667423 := by norm_num
theorem hc1667423 : (K28Cubic.c1 : ZMod 667423) ≠ 0 := by decide
theorem hpExp667423 : ¬ 667423 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 667423 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp667427 : Nat.Prime 667427 := by norm_num
theorem hc1667427 : (K28Cubic.c1 : ZMod 667427) ≠ 0 := by decide
theorem hpExp667427 : ¬ 667427 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 667427 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp667441 : Nat.Prime 667441 := by norm_num
theorem hc1667441 : (K28Cubic.c1 : ZMod 667441) ≠ 0 := by decide
theorem hpExp667441 : ¬ 667441 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 667441 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp667463 : Nat.Prime 667463 := by norm_num
theorem hc1667463 : (K28Cubic.c1 : ZMod 667463) ≠ 0 := by decide
theorem hpExp667463 : ¬ 667463 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 667463 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp667477 : Nat.Prime 667477 := by norm_num
theorem hc1667477 : (K28Cubic.c1 : ZMod 667477) ≠ 0 := by decide
theorem hpExp667477 : ¬ 667477 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 667477 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp667501 : Nat.Prime 667501 := by norm_num
theorem hc1667501 : (K28Cubic.c1 : ZMod 667501) ≠ 0 := by decide
theorem hpExp667501 : ¬ 667501 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 667501 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp667507 : Nat.Prime 667507 := by norm_num
theorem hc1667507 : (K28Cubic.c1 : ZMod 667507) ≠ 0 := by decide
theorem hpExp667507 : ¬ 667507 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 667507 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp667531 : Nat.Prime 667531 := by norm_num
theorem hc1667531 : (K28Cubic.c1 : ZMod 667531) ≠ 0 := by decide
theorem hpExp667531 : ¬ 667531 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 667531 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp667547 : Nat.Prime 667547 := by norm_num
theorem hc1667547 : (K28Cubic.c1 : ZMod 667547) ≠ 0 := by decide
theorem hpExp667547 : ¬ 667547 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 667547 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp667549 : Nat.Prime 667549 := by norm_num
theorem hc1667549 : (K28Cubic.c1 : ZMod 667549) ≠ 0 := by decide
theorem hpExp667549 : ¬ 667549 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 667549 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp667553 : Nat.Prime 667553 := by norm_num
theorem hc1667553 : (K28Cubic.c1 : ZMod 667553) ≠ 0 := by decide
theorem hpExp667553 : ¬ 667553 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 667553 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp667559 : Nat.Prime 667559 := by norm_num
theorem hc1667559 : (K28Cubic.c1 : ZMod 667559) ≠ 0 := by decide
theorem hpExp667559 : ¬ 667559 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 667559 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp667561 : Nat.Prime 667561 := by norm_num
theorem hc1667561 : (K28Cubic.c1 : ZMod 667561) ≠ 0 := by decide
theorem hpExp667561 : ¬ 667561 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 667561 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp667577 : Nat.Prime 667577 := by norm_num
theorem hc1667577 : (K28Cubic.c1 : ZMod 667577) ≠ 0 := by decide
theorem hpExp667577 : ¬ 667577 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 667577 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp667631 : Nat.Prime 667631 := by norm_num
theorem hc1667631 : (K28Cubic.c1 : ZMod 667631) ≠ 0 := by decide
theorem hpExp667631 : ¬ 667631 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 667631 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp667649 : Nat.Prime 667649 := by norm_num
theorem hc1667649 : (K28Cubic.c1 : ZMod 667649) ≠ 0 := by decide
theorem hpExp667649 : ¬ 667649 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 667649 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp667657 : Nat.Prime 667657 := by norm_num
theorem hc1667657 : (K28Cubic.c1 : ZMod 667657) ≠ 0 := by decide
theorem hpExp667657 : ¬ 667657 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 667657 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp667673 : Nat.Prime 667673 := by norm_num
theorem hc1667673 : (K28Cubic.c1 : ZMod 667673) ≠ 0 := by decide
theorem hpExp667673 : ¬ 667673 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 667673 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp667687 : Nat.Prime 667687 := by norm_num
theorem hc1667687 : (K28Cubic.c1 : ZMod 667687) ≠ 0 := by decide
theorem hpExp667687 : ¬ 667687 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 667687 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp667727 : Nat.Prime 667727 := by norm_num
theorem hc1667727 : (K28Cubic.c1 : ZMod 667727) ≠ 0 := by decide
theorem hpExp667727 : ¬ 667727 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 667727 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp667741 : Nat.Prime 667741 := by norm_num
theorem hc1667741 : (K28Cubic.c1 : ZMod 667741) ≠ 0 := by decide
theorem hpExp667741 : ¬ 667741 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 667741 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp667753 : Nat.Prime 667753 := by norm_num
theorem hc1667753 : (K28Cubic.c1 : ZMod 667753) ≠ 0 := by decide
theorem hpExp667753 : ¬ 667753 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 667753 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp667769 : Nat.Prime 667769 := by norm_num
theorem hc1667769 : (K28Cubic.c1 : ZMod 667769) ≠ 0 := by decide
theorem hpExp667769 : ¬ 667769 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 667769 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp667781 : Nat.Prime 667781 := by norm_num
theorem hc1667781 : (K28Cubic.c1 : ZMod 667781) ≠ 0 := by decide
theorem hpExp667781 : ¬ 667781 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 667781 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp667817 : Nat.Prime 667817 := by norm_num
theorem hc1667817 : (K28Cubic.c1 : ZMod 667817) ≠ 0 := by decide
theorem hpExp667817 : ¬ 667817 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 667817 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp667837 : Nat.Prime 667837 := by norm_num
theorem hc1667837 : (K28Cubic.c1 : ZMod 667837) ≠ 0 := by decide
theorem hpExp667837 : ¬ 667837 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 667837 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp667859 : Nat.Prime 667859 := by norm_num
theorem hc1667859 : (K28Cubic.c1 : ZMod 667859) ≠ 0 := by decide
theorem hpExp667859 : ¬ 667859 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 667859 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp667903 : Nat.Prime 667903 := by norm_num
theorem hc1667903 : (K28Cubic.c1 : ZMod 667903) ≠ 0 := by decide
theorem hpExp667903 : ¬ 667903 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 667903 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp667963 : Nat.Prime 667963 := by norm_num
theorem hc1667963 : (K28Cubic.c1 : ZMod 667963) ≠ 0 := by decide
theorem hpExp667963 : ¬ 667963 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 667963 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp667987 : Nat.Prime 667987 := by norm_num
theorem hc1667987 : (K28Cubic.c1 : ZMod 667987) ≠ 0 := by decide
theorem hpExp667987 : ¬ 667987 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 667987 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp668009 : Nat.Prime 668009 := by norm_num
theorem hc1668009 : (K28Cubic.c1 : ZMod 668009) ≠ 0 := by decide
theorem hpExp668009 : ¬ 668009 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 668009 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp668033 : Nat.Prime 668033 := by norm_num
theorem hc1668033 : (K28Cubic.c1 : ZMod 668033) ≠ 0 := by decide
theorem hpExp668033 : ¬ 668033 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 668033 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp668047 : Nat.Prime 668047 := by norm_num
theorem hc1668047 : (K28Cubic.c1 : ZMod 668047) ≠ 0 := by decide
theorem hpExp668047 : ¬ 668047 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 668047 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp668051 : Nat.Prime 668051 := by norm_num
theorem hc1668051 : (K28Cubic.c1 : ZMod 668051) ≠ 0 := by decide
theorem hpExp668051 : ¬ 668051 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 668051 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp668093 : Nat.Prime 668093 := by norm_num
theorem hc1668093 : (K28Cubic.c1 : ZMod 668093) ≠ 0 := by decide
theorem hpExp668093 : ¬ 668093 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 668093 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp668111 : Nat.Prime 668111 := by norm_num
theorem hc1668111 : (K28Cubic.c1 : ZMod 668111) ≠ 0 := by decide
theorem hpExp668111 : ¬ 668111 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 668111 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp668141 : Nat.Prime 668141 := by norm_num
theorem hc1668141 : (K28Cubic.c1 : ZMod 668141) ≠ 0 := by decide
theorem hpExp668141 : ¬ 668141 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 668141 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp668153 : Nat.Prime 668153 := by norm_num
theorem hc1668153 : (K28Cubic.c1 : ZMod 668153) ≠ 0 := by decide
theorem hpExp668153 : ¬ 668153 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 668153 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp668159 : Nat.Prime 668159 := by norm_num
theorem hc1668159 : (K28Cubic.c1 : ZMod 668159) ≠ 0 := by decide
theorem hpExp668159 : ¬ 668159 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 668159 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp668209 : Nat.Prime 668209 := by norm_num
theorem hc1668209 : (K28Cubic.c1 : ZMod 668209) ≠ 0 := by decide
theorem hpExp668209 : ¬ 668209 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 668209 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp668273 : Nat.Prime 668273 := by norm_num
theorem hc1668273 : (K28Cubic.c1 : ZMod 668273) ≠ 0 := by decide
theorem hpExp668273 : ¬ 668273 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 668273 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp668347 : Nat.Prime 668347 := by norm_num
theorem hc1668347 : (K28Cubic.c1 : ZMod 668347) ≠ 0 := by decide
theorem hpExp668347 : ¬ 668347 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 668347 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp668471 : Nat.Prime 668471 := by norm_num
theorem hc1668471 : (K28Cubic.c1 : ZMod 668471) ≠ 0 := by decide
theorem hpExp668471 : ¬ 668471 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 668471 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp668509 : Nat.Prime 668509 := by norm_num
theorem hc1668509 : (K28Cubic.c1 : ZMod 668509) ≠ 0 := by decide
theorem hpExp668509 : ¬ 668509 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 668509 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp668543 : Nat.Prime 668543 := by norm_num
theorem hc1668543 : (K28Cubic.c1 : ZMod 668543) ≠ 0 := by decide
theorem hpExp668543 : ¬ 668543 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 668543 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp668567 : Nat.Prime 668567 := by norm_num
theorem hc1668567 : (K28Cubic.c1 : ZMod 668567) ≠ 0 := by decide
theorem hpExp668567 : ¬ 668567 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 668567 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp668579 : Nat.Prime 668579 := by norm_num
theorem hc1668579 : (K28Cubic.c1 : ZMod 668579) ≠ 0 := by decide
theorem hpExp668579 : ¬ 668579 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 668579 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp668599 : Nat.Prime 668599 := by norm_num
theorem hc1668599 : (K28Cubic.c1 : ZMod 668599) ≠ 0 := by decide
theorem hpExp668599 : ¬ 668599 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 668599 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp668611 : Nat.Prime 668611 := by norm_num
theorem hc1668611 : (K28Cubic.c1 : ZMod 668611) ≠ 0 := by decide
theorem hpExp668611 : ¬ 668611 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 668611 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp668623 : Nat.Prime 668623 := by norm_num
theorem hc1668623 : (K28Cubic.c1 : ZMod 668623) ≠ 0 := by decide
theorem hpExp668623 : ¬ 668623 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 668623 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp668671 : Nat.Prime 668671 := by norm_num
theorem hc1668671 : (K28Cubic.c1 : ZMod 668671) ≠ 0 := by decide
theorem hpExp668671 : ¬ 668671 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 668671 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp668687 : Nat.Prime 668687 := by norm_num
theorem hc1668687 : (K28Cubic.c1 : ZMod 668687) ≠ 0 := by decide
theorem hpExp668687 : ¬ 668687 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 668687 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp668699 : Nat.Prime 668699 := by norm_num
theorem hc1668699 : (K28Cubic.c1 : ZMod 668699) ≠ 0 := by decide
theorem hpExp668699 : ¬ 668699 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 668699 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp668713 : Nat.Prime 668713 := by norm_num
theorem hc1668713 : (K28Cubic.c1 : ZMod 668713) ≠ 0 := by decide
theorem hpExp668713 : ¬ 668713 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 668713 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp668719 : Nat.Prime 668719 := by norm_num
theorem hc1668719 : (K28Cubic.c1 : ZMod 668719) ≠ 0 := by decide
theorem hpExp668719 : ¬ 668719 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 668719 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp668741 : Nat.Prime 668741 := by norm_num
theorem hc1668741 : (K28Cubic.c1 : ZMod 668741) ≠ 0 := by decide
theorem hpExp668741 : ¬ 668741 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 668741 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp668747 : Nat.Prime 668747 := by norm_num
theorem hc1668747 : (K28Cubic.c1 : ZMod 668747) ≠ 0 := by decide
theorem hpExp668747 : ¬ 668747 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 668747 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp668761 : Nat.Prime 668761 := by norm_num
theorem hc1668761 : (K28Cubic.c1 : ZMod 668761) ≠ 0 := by decide
theorem hpExp668761 : ¬ 668761 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 668761 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp668803 : Nat.Prime 668803 := by norm_num
theorem hc1668803 : (K28Cubic.c1 : ZMod 668803) ≠ 0 := by decide
theorem hpExp668803 : ¬ 668803 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 668803 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp668813 : Nat.Prime 668813 := by norm_num
theorem hc1668813 : (K28Cubic.c1 : ZMod 668813) ≠ 0 := by decide
theorem hpExp668813 : ¬ 668813 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 668813 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp668821 : Nat.Prime 668821 := by norm_num
theorem hc1668821 : (K28Cubic.c1 : ZMod 668821) ≠ 0 := by decide
theorem hpExp668821 : ¬ 668821 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 668821 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp668851 : Nat.Prime 668851 := by norm_num
theorem hc1668851 : (K28Cubic.c1 : ZMod 668851) ≠ 0 := by decide
theorem hpExp668851 : ¬ 668851 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 668851 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp668867 : Nat.Prime 668867 := by norm_num
theorem hc1668867 : (K28Cubic.c1 : ZMod 668867) ≠ 0 := by decide
theorem hpExp668867 : ¬ 668867 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 668867 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp668869 : Nat.Prime 668869 := by norm_num
theorem hc1668869 : (K28Cubic.c1 : ZMod 668869) ≠ 0 := by decide
theorem hpExp668869 : ¬ 668869 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 668869 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block53760

/-- Raw-root certificates 53760 through 54015; original columns are stored explicitly. -/
def cert53760 : Fin 256 → RootCert := ![
  { original := ⟨53777, by norm_num⟩, p := 665239, hp := Block53760.hp665239, r := 366856, t := 615455, hrt := by decide, hc1 := Block53760.hc1665239, hpExp := Block53760.hpExp665239, ht := by decide },
  { original := ⟨53778, by norm_num⟩, p := 665251, hp := Block53760.hp665251, r := 112935, t := 133393, hrt := by decide, hc1 := Block53760.hc1665251, hpExp := Block53760.hpExp665251, ht := by decide },
  { original := ⟨53779, by norm_num⟩, p := 665267, hp := Block53760.hp665267, r := 519289, t := 69437, hrt := by decide, hc1 := Block53760.hc1665267, hpExp := Block53760.hpExp665267, ht := by decide },
  { original := ⟨53780, by norm_num⟩, p := 665293, hp := Block53760.hp665293, r := 398537, t := 206601, hrt := by decide, hc1 := Block53760.hc1665293, hpExp := Block53760.hpExp665293, ht := by decide },
  { original := ⟨53781, by norm_num⟩, p := 665303, hp := Block53760.hp665303, r := 19301, t := 415764, hrt := by decide, hc1 := Block53760.hc1665303, hpExp := Block53760.hpExp665303, ht := by decide },
  { original := ⟨53782, by norm_num⟩, p := 665303, hp := Block53760.hp665303, r := 197204, t := 61009, hrt := by decide, hc1 := Block53760.hc1665303, hpExp := Block53760.hpExp665303, ht := by decide },
  { original := ⟨53783, by norm_num⟩, p := 665303, hp := Block53760.hp665303, r := 363404, t := 188530, hrt := by decide, hc1 := Block53760.hc1665303, hpExp := Block53760.hpExp665303, ht := by decide },
  { original := ⟨53784, by norm_num⟩, p := 665311, hp := Block53760.hp665311, r := 567207, t := 5682, hrt := by decide, hc1 := Block53760.hc1665311, hpExp := Block53760.hpExp665311, ht := by decide },
  { original := ⟨53785, by norm_num⟩, p := 665351, hp := Block53760.hp665351, r := 80451, t := 659348, hrt := by decide, hc1 := Block53760.hc1665351, hpExp := Block53760.hpExp665351, ht := by decide },
  { original := ⟨53786, by norm_num⟩, p := 665351, hp := Block53760.hp665351, r := 334863, t := 165322, hrt := by decide, hc1 := Block53760.hc1665351, hpExp := Block53760.hpExp665351, ht := by decide },
  { original := ⟨53787, by norm_num⟩, p := 665351, hp := Block53760.hp665351, r := 540238, t := 506032, hrt := by decide, hc1 := Block53760.hc1665351, hpExp := Block53760.hpExp665351, ht := by decide },
  { original := ⟨53788, by norm_num⟩, p := 665369, hp := Block53760.hp665369, r := 398042, t := 341375, hrt := by decide, hc1 := Block53760.hc1665369, hpExp := Block53760.hpExp665369, ht := by decide },
  { original := ⟨53789, by norm_num⟩, p := 665381, hp := Block53760.hp665381, r := 254971, t := 479950, hrt := by decide, hc1 := Block53760.hc1665381, hpExp := Block53760.hpExp665381, ht := by decide },
  { original := ⟨53790, by norm_num⟩, p := 665381, hp := Block53760.hp665381, r := 410250, t := 270510, hrt := by decide, hc1 := Block53760.hc1665381, hpExp := Block53760.hpExp665381, ht := by decide },
  { original := ⟨53791, by norm_num⟩, p := 665381, hp := Block53760.hp665381, r := 463090, t := 580302, hrt := by decide, hc1 := Block53760.hc1665381, hpExp := Block53760.hpExp665381, ht := by decide },
  { original := ⟨53792, by norm_num⟩, p := 665387, hp := Block53760.hp665387, r := 535521, t := 474369, hrt := by decide, hc1 := Block53760.hc1665387, hpExp := Block53760.hpExp665387, ht := by decide },
  { original := ⟨53793, by norm_num⟩, p := 665419, hp := Block53760.hp665419, r := 658740, t := 195818, hrt := by decide, hc1 := Block53760.hc1665419, hpExp := Block53760.hpExp665419, ht := by decide },
  { original := ⟨53794, by norm_num⟩, p := 665429, hp := Block53760.hp665429, r := 636149, t := 405965, hrt := by decide, hc1 := Block53760.hc1665429, hpExp := Block53760.hpExp665429, ht := by decide },
  { original := ⟨53795, by norm_num⟩, p := 665479, hp := Block53760.hp665479, r := 442393, t := 579244, hrt := by decide, hc1 := Block53760.hc1665479, hpExp := Block53760.hpExp665479, ht := by decide },
  { original := ⟨53796, by norm_num⟩, p := 665479, hp := Block53760.hp665479, r := 464905, t := 262567, hrt := by decide, hc1 := Block53760.hc1665479, hpExp := Block53760.hpExp665479, ht := by decide },
  { original := ⟨53797, by norm_num⟩, p := 665479, hp := Block53760.hp665479, r := 469558, t := 489147, hrt := by decide, hc1 := Block53760.hc1665479, hpExp := Block53760.hpExp665479, ht := by decide },
  { original := ⟨53798, by norm_num⟩, p := 665527, hp := Block53760.hp665527, r := 244445, t := 253165, hrt := by decide, hc1 := Block53760.hc1665527, hpExp := Block53760.hpExp665527, ht := by decide },
  { original := ⟨53799, by norm_num⟩, p := 665527, hp := Block53760.hp665527, r := 331136, t := 4461, hrt := by decide, hc1 := Block53760.hc1665527, hpExp := Block53760.hpExp665527, ht := by decide },
  { original := ⟨53800, by norm_num⟩, p := 665527, hp := Block53760.hp665527, r := 412936, t := 407901, hrt := by decide, hc1 := Block53760.hc1665527, hpExp := Block53760.hpExp665527, ht := by decide },
  { original := ⟨53801, by norm_num⟩, p := 665563, hp := Block53760.hp665563, r := 321641, t := 216439, hrt := by decide, hc1 := Block53760.hc1665563, hpExp := Block53760.hpExp665563, ht := by decide },
  { original := ⟨53802, by norm_num⟩, p := 665569, hp := Block53760.hp665569, r := 375350, t := 230540, hrt := by decide, hc1 := Block53760.hc1665569, hpExp := Block53760.hpExp665569, ht := by decide },
  { original := ⟨53803, by norm_num⟩, p := 665659, hp := Block53760.hp665659, r := 172895, t := 238848, hrt := by decide, hc1 := Block53760.hc1665659, hpExp := Block53760.hpExp665659, ht := by decide },
  { original := ⟨53804, by norm_num⟩, p := 665659, hp := Block53760.hp665659, r := 214458, t := 196141, hrt := by decide, hc1 := Block53760.hc1665659, hpExp := Block53760.hpExp665659, ht := by decide },
  { original := ⟨53805, by norm_num⟩, p := 665659, hp := Block53760.hp665659, r := 663853, t := 230670, hrt := by decide, hc1 := Block53760.hc1665659, hpExp := Block53760.hpExp665659, ht := by decide },
  { original := ⟨53806, by norm_num⟩, p := 665677, hp := Block53760.hp665677, r := 323141, t := 86131, hrt := by decide, hc1 := Block53760.hc1665677, hpExp := Block53760.hpExp665677, ht := by decide },
  { original := ⟨53807, by norm_num⟩, p := 665713, hp := Block53760.hp665713, r := 46550, t := 33529, hrt := by decide, hc1 := Block53760.hc1665713, hpExp := Block53760.hpExp665713, ht := by decide },
  { original := ⟨53808, by norm_num⟩, p := 665719, hp := Block53760.hp665719, r := 664927, t := 197105, hrt := by decide, hc1 := Block53760.hc1665719, hpExp := Block53760.hpExp665719, ht := by decide },
  { original := ⟨53809, by norm_num⟩, p := 665747, hp := Block53760.hp665747, r := 77461, t := 591452, hrt := by decide, hc1 := Block53760.hc1665747, hpExp := Block53760.hpExp665747, ht := by decide },
  { original := ⟨53810, by norm_num⟩, p := 665747, hp := Block53760.hp665747, r := 226076, t := 284388, hrt := by decide, hc1 := Block53760.hc1665747, hpExp := Block53760.hpExp665747, ht := by decide },
  { original := ⟨53811, by norm_num⟩, p := 665747, hp := Block53760.hp665747, r := 452986, t := 455654, hrt := by decide, hc1 := Block53760.hc1665747, hpExp := Block53760.hpExp665747, ht := by decide },
  { original := ⟨53812, by norm_num⟩, p := 665761, hp := Block53760.hp665761, r := 445216, t := 51431, hrt := by decide, hc1 := Block53760.hc1665761, hpExp := Block53760.hpExp665761, ht := by decide },
  { original := ⟨53813, by norm_num⟩, p := 665773, hp := Block53760.hp665773, r := 354501, t := 213013, hrt := by decide, hc1 := Block53760.hc1665773, hpExp := Block53760.hpExp665773, ht := by decide },
  { original := ⟨53814, by norm_num⟩, p := 665801, hp := Block53760.hp665801, r := 334675, t := 179516, hrt := by decide, hc1 := Block53760.hc1665801, hpExp := Block53760.hpExp665801, ht := by decide },
  { original := ⟨53815, by norm_num⟩, p := 665813, hp := Block53760.hp665813, r := 527358, t := 45839, hrt := by decide, hc1 := Block53760.hc1665813, hpExp := Block53760.hpExp665813, ht := by decide },
  { original := ⟨53816, by norm_num⟩, p := 665843, hp := Block53760.hp665843, r := 105321, t := 203180, hrt := by decide, hc1 := Block53760.hc1665843, hpExp := Block53760.hpExp665843, ht := by decide },
  { original := ⟨53817, by norm_num⟩, p := 665857, hp := Block53760.hp665857, r := 146575, t := 253653, hrt := by decide, hc1 := Block53760.hc1665857, hpExp := Block53760.hpExp665857, ht := by decide },
  { original := ⟨53818, by norm_num⟩, p := 665857, hp := Block53760.hp665857, r := 395202, t := 391326, hrt := by decide, hc1 := Block53760.hc1665857, hpExp := Block53760.hpExp665857, ht := by decide },
  { original := ⟨53819, by norm_num⟩, p := 665857, hp := Block53760.hp665857, r := 396880, t := 20878, hrt := by decide, hc1 := Block53760.hc1665857, hpExp := Block53760.hpExp665857, ht := by decide },
  { original := ⟨53820, by norm_num⟩, p := 665921, hp := Block53760.hp665921, r := 102800, t := 207503, hrt := by decide, hc1 := Block53760.hc1665921, hpExp := Block53760.hpExp665921, ht := by decide },
  { original := ⟨53821, by norm_num⟩, p := 665921, hp := Block53760.hp665921, r := 301890, t := 355355, hrt := by decide, hc1 := Block53760.hc1665921, hpExp := Block53760.hpExp665921, ht := by decide },
  { original := ⟨53822, by norm_num⟩, p := 665921, hp := Block53760.hp665921, r := 518731, t := 103063, hrt := by decide, hc1 := Block53760.hc1665921, hpExp := Block53760.hpExp665921, ht := by decide },
  { original := ⟨53823, by norm_num⟩, p := 665983, hp := Block53760.hp665983, r := 520580, t := 68851, hrt := by decide, hc1 := Block53760.hc1665983, hpExp := Block53760.hpExp665983, ht := by decide },
  { original := ⟨53824, by norm_num⟩, p := 665993, hp := Block53760.hp665993, r := 140849, t := 205394, hrt := by decide, hc1 := Block53760.hc1665993, hpExp := Block53760.hpExp665993, ht := by decide },
  { original := ⟨53825, by norm_num⟩, p := 666013, hp := Block53760.hp666013, r := 17945, t := 665650, hrt := by decide, hc1 := Block53760.hc1666013, hpExp := Block53760.hpExp666013, ht := by decide },
  { original := ⟨53826, by norm_num⟩, p := 666023, hp := Block53760.hp666023, r := 60322, t := 307303, hrt := by decide, hc1 := Block53760.hc1666023, hpExp := Block53760.hpExp666023, ht := by decide },
  { original := ⟨53827, by norm_num⟩, p := 666023, hp := Block53760.hp666023, r := 210005, t := 235167, hrt := by decide, hc1 := Block53760.hc1666023, hpExp := Block53760.hpExp666023, ht := by decide },
  { original := ⟨53828, by norm_num⟩, p := 666023, hp := Block53760.hp666023, r := 663139, t := 123553, hrt := by decide, hc1 := Block53760.hc1666023, hpExp := Block53760.hpExp666023, ht := by decide },
  { original := ⟨53829, by norm_num⟩, p := 666031, hp := Block53760.hp666031, r := 539184, t := 6200, hrt := by decide, hc1 := Block53760.hc1666031, hpExp := Block53760.hpExp666031, ht := by decide },
  { original := ⟨53830, by norm_num⟩, p := 666041, hp := Block53760.hp666041, r := 173488, t := 432096, hrt := by decide, hc1 := Block53760.hc1666041, hpExp := Block53760.hpExp666041, ht := by decide },
  { original := ⟨53831, by norm_num⟩, p := 666067, hp := Block53760.hp666067, r := 359563, t := 632252, hrt := by decide, hc1 := Block53760.hc1666067, hpExp := Block53760.hpExp666067, ht := by decide },
  { original := ⟨53832, by norm_num⟩, p := 666079, hp := Block53760.hp666079, r := 398643, t := 88991, hrt := by decide, hc1 := Block53760.hc1666079, hpExp := Block53760.hpExp666079, ht := by decide },
  { original := ⟨53833, by norm_num⟩, p := 666089, hp := Block53760.hp666089, r := 75980, t := 159534, hrt := by decide, hc1 := Block53760.hc1666089, hpExp := Block53760.hpExp666089, ht := by decide },
  { original := ⟨53834, by norm_num⟩, p := 666089, hp := Block53760.hp666089, r := 105954, t := 82864, hrt := by decide, hc1 := Block53760.hc1666089, hpExp := Block53760.hpExp666089, ht := by decide },
  { original := ⟨53835, by norm_num⟩, p := 666089, hp := Block53760.hp666089, r := 474182, t := 423691, hrt := by decide, hc1 := Block53760.hc1666089, hpExp := Block53760.hpExp666089, ht := by decide },
  { original := ⟨53836, by norm_num⟩, p := 666091, hp := Block53760.hp666091, r := 362194, t := 49633, hrt := by decide, hc1 := Block53760.hc1666091, hpExp := Block53760.hpExp666091, ht := by decide },
  { original := ⟨53837, by norm_num⟩, p := 666109, hp := Block53760.hp666109, r := 225889, t := 144695, hrt := by decide, hc1 := Block53760.hc1666109, hpExp := Block53760.hpExp666109, ht := by decide },
  { original := ⟨53838, by norm_num⟩, p := 666109, hp := Block53760.hp666109, r := 383383, t := 403932, hrt := by decide, hc1 := Block53760.hc1666109, hpExp := Block53760.hpExp666109, ht := by decide },
  { original := ⟨53839, by norm_num⟩, p := 666109, hp := Block53760.hp666109, r := 606814, t := 117482, hrt := by decide, hc1 := Block53760.hc1666109, hpExp := Block53760.hpExp666109, ht := by decide },
  { original := ⟨53840, by norm_num⟩, p := 666143, hp := Block53760.hp666143, r := 131097, t := 220743, hrt := by decide, hc1 := Block53760.hc1666143, hpExp := Block53760.hpExp666143, ht := by decide },
  { original := ⟨53841, by norm_num⟩, p := 666173, hp := Block53760.hp666173, r := 244655, t := 230302, hrt := by decide, hc1 := Block53760.hc1666173, hpExp := Block53760.hpExp666173, ht := by decide },
  { original := ⟨53842, by norm_num⟩, p := 666187, hp := Block53760.hp666187, r := 575083, t := 40395, hrt := by decide, hc1 := Block53760.hc1666187, hpExp := Block53760.hpExp666187, ht := by decide },
  { original := ⟨53843, by norm_num⟩, p := 666191, hp := Block53760.hp666191, r := 121645, t := 9209, hrt := by decide, hc1 := Block53760.hc1666191, hpExp := Block53760.hpExp666191, ht := by decide },
  { original := ⟨53844, by norm_num⟩, p := 666191, hp := Block53760.hp666191, r := 293754, t := 29096, hrt := by decide, hc1 := Block53760.hc1666191, hpExp := Block53760.hpExp666191, ht := by decide },
  { original := ⟨53845, by norm_num⟩, p := 666191, hp := Block53760.hp666191, r := 457533, t := 627886, hrt := by decide, hc1 := Block53760.hc1666191, hpExp := Block53760.hpExp666191, ht := by decide },
  { original := ⟨53846, by norm_num⟩, p := 666203, hp := Block53760.hp666203, r := 245614, t := 205135, hrt := by decide, hc1 := Block53760.hc1666203, hpExp := Block53760.hpExp666203, ht := by decide },
  { original := ⟨53847, by norm_num⟩, p := 666229, hp := Block53760.hp666229, r := 624030, t := 584742, hrt := by decide, hc1 := Block53760.hc1666229, hpExp := Block53760.hpExp666229, ht := by decide },
  { original := ⟨53848, by norm_num⟩, p := 666269, hp := Block53760.hp666269, r := 396471, t := 620193, hrt := by decide, hc1 := Block53760.hc1666269, hpExp := Block53760.hpExp666269, ht := by decide },
  { original := ⟨53849, by norm_num⟩, p := 666277, hp := Block53760.hp666277, r := 44938, t := 74325, hrt := by decide, hc1 := Block53760.hc1666277, hpExp := Block53760.hpExp666277, ht := by decide },
  { original := ⟨53850, by norm_num⟩, p := 666277, hp := Block53760.hp666277, r := 399063, t := 642698, hrt := by decide, hc1 := Block53760.hc1666277, hpExp := Block53760.hpExp666277, ht := by decide },
  { original := ⟨53851, by norm_num⟩, p := 666277, hp := Block53760.hp666277, r := 545408, t := 615531, hrt := by decide, hc1 := Block53760.hc1666277, hpExp := Block53760.hpExp666277, ht := by decide },
  { original := ⟨53852, by norm_num⟩, p := 666301, hp := Block53760.hp666301, r := 158859, t := 37821, hrt := by decide, hc1 := Block53760.hc1666301, hpExp := Block53760.hpExp666301, ht := by decide },
  { original := ⟨53853, by norm_num⟩, p := 666329, hp := Block53760.hp666329, r := 1295, t := 656950, hrt := by decide, hc1 := Block53760.hc1666329, hpExp := Block53760.hpExp666329, ht := by decide },
  { original := ⟨53854, by norm_num⟩, p := 666329, hp := Block53760.hp666329, r := 326413, t := 433088, hrt := by decide, hc1 := Block53760.hc1666329, hpExp := Block53760.hpExp666329, ht := by decide },
  { original := ⟨53855, by norm_num⟩, p := 666329, hp := Block53760.hp666329, r := 505867, t := 242620, hrt := by decide, hc1 := Block53760.hc1666329, hpExp := Block53760.hpExp666329, ht := by decide },
  { original := ⟨53856, by norm_num⟩, p := 666353, hp := Block53760.hp666353, r := 617133, t := 235243, hrt := by decide, hc1 := Block53760.hc1666353, hpExp := Block53760.hpExp666353, ht := by decide },
  { original := ⟨53857, by norm_num⟩, p := 666403, hp := Block53760.hp666403, r := 55156, t := 373346, hrt := by decide, hc1 := Block53760.hc1666403, hpExp := Block53760.hpExp666403, ht := by decide },
  { original := ⟨53858, by norm_num⟩, p := 666431, hp := Block53760.hp666431, r := 554793, t := 641052, hrt := by decide, hc1 := Block53760.hc1666431, hpExp := Block53760.hpExp666431, ht := by decide },
  { original := ⟨53859, by norm_num⟩, p := 666433, hp := Block53760.hp666433, r := 540721, t := 595841, hrt := by decide, hc1 := Block53760.hc1666433, hpExp := Block53760.hpExp666433, ht := by decide },
  { original := ⟨53860, by norm_num⟩, p := 666437, hp := Block53760.hp666437, r := 62975, t := 114706, hrt := by decide, hc1 := Block53760.hc1666437, hpExp := Block53760.hpExp666437, ht := by decide },
  { original := ⟨53861, by norm_num⟩, p := 666439, hp := Block53760.hp666439, r := 658696, t := 11684, hrt := by decide, hc1 := Block53760.hc1666439, hpExp := Block53760.hpExp666439, ht := by decide },
  { original := ⟨53862, by norm_num⟩, p := 666461, hp := Block53760.hp666461, r := 6192, t := 268944, hrt := by decide, hc1 := Block53760.hc1666461, hpExp := Block53760.hpExp666461, ht := by decide },
  { original := ⟨53863, by norm_num⟩, p := 666461, hp := Block53760.hp666461, r := 119278, t := 504125, hrt := by decide, hc1 := Block53760.hc1666461, hpExp := Block53760.hpExp666461, ht := by decide },
  { original := ⟨53864, by norm_num⟩, p := 666461, hp := Block53760.hp666461, r := 154066, t := 559853, hrt := by decide, hc1 := Block53760.hc1666461, hpExp := Block53760.hpExp666461, ht := by decide },
  { original := ⟨53865, by norm_num⟩, p := 666493, hp := Block53760.hp666493, r := 276956, t := 221305, hrt := by decide, hc1 := Block53760.hc1666493, hpExp := Block53760.hpExp666493, ht := by decide },
  { original := ⟨53866, by norm_num⟩, p := 666511, hp := Block53760.hp666511, r := 256439, t := 3722, hrt := by decide, hc1 := Block53760.hc1666511, hpExp := Block53760.hpExp666511, ht := by decide },
  { original := ⟨53867, by norm_num⟩, p := 666527, hp := Block53760.hp666527, r := 22848, t := 264493, hrt := by decide, hc1 := Block53760.hc1666527, hpExp := Block53760.hpExp666527, ht := by decide },
  { original := ⟨53868, by norm_num⟩, p := 666527, hp := Block53760.hp666527, r := 254231, t := 429837, hrt := by decide, hc1 := Block53760.hc1666527, hpExp := Block53760.hpExp666527, ht := by decide },
  { original := ⟨53869, by norm_num⟩, p := 666527, hp := Block53760.hp666527, r := 286817, t := 638724, hrt := by decide, hc1 := Block53760.hc1666527, hpExp := Block53760.hpExp666527, ht := by decide },
  { original := ⟨53870, by norm_num⟩, p := 666529, hp := Block53760.hp666529, r := 76504, t := 6308, hrt := by decide, hc1 := Block53760.hc1666529, hpExp := Block53760.hpExp666529, ht := by decide },
  { original := ⟨53871, by norm_num⟩, p := 666557, hp := Block53760.hp666557, r := 96147, t := 130974, hrt := by decide, hc1 := Block53760.hc1666557, hpExp := Block53760.hpExp666557, ht := by decide },
  { original := ⟨53872, by norm_num⟩, p := 666559, hp := Block53760.hp666559, r := 324232, t := 517221, hrt := by decide, hc1 := Block53760.hc1666559, hpExp := Block53760.hpExp666559, ht := by decide },
  { original := ⟨53873, by norm_num⟩, p := 666599, hp := Block53760.hp666599, r := 235947, t := 356002, hrt := by decide, hc1 := Block53760.hc1666599, hpExp := Block53760.hpExp666599, ht := by decide },
  { original := ⟨53874, by norm_num⟩, p := 666599, hp := Block53760.hp666599, r := 363475, t := 383123, hrt := by decide, hc1 := Block53760.hc1666599, hpExp := Block53760.hpExp666599, ht := by decide },
  { original := ⟨53875, by norm_num⟩, p := 666599, hp := Block53760.hp666599, r := 448570, t := 594073, hrt := by decide, hc1 := Block53760.hc1666599, hpExp := Block53760.hpExp666599, ht := by decide },
  { original := ⟨53876, by norm_num⟩, p := 666607, hp := Block53760.hp666607, r := 44072, t := 617483, hrt := by decide, hc1 := Block53760.hc1666607, hpExp := Block53760.hpExp666607, ht := by decide },
  { original := ⟨53877, by norm_num⟩, p := 666607, hp := Block53760.hp666607, r := 409126, t := 169444, hrt := by decide, hc1 := Block53760.hc1666607, hpExp := Block53760.hpExp666607, ht := by decide },
  { original := ⟨53878, by norm_num⟩, p := 666607, hp := Block53760.hp666607, r := 578079, t := 546287, hrt := by decide, hc1 := Block53760.hc1666607, hpExp := Block53760.hpExp666607, ht := by decide },
  { original := ⟨53879, by norm_num⟩, p := 666637, hp := Block53760.hp666637, r := 444792, t := 41774, hrt := by decide, hc1 := Block53760.hc1666637, hpExp := Block53760.hpExp666637, ht := by decide },
  { original := ⟨53880, by norm_num⟩, p := 666643, hp := Block53760.hp666643, r := 379209, t := 132269, hrt := by decide, hc1 := Block53760.hc1666643, hpExp := Block53760.hpExp666643, ht := by decide },
  { original := ⟨53881, by norm_num⟩, p := 666649, hp := Block53760.hp666649, r := 627001, t := 326371, hrt := by decide, hc1 := Block53760.hc1666649, hpExp := Block53760.hpExp666649, ht := by decide },
  { original := ⟨53882, by norm_num⟩, p := 666671, hp := Block53760.hp666671, r := 512596, t := 227373, hrt := by decide, hc1 := Block53760.hc1666671, hpExp := Block53760.hpExp666671, ht := by decide },
  { original := ⟨53883, by norm_num⟩, p := 666683, hp := Block53760.hp666683, r := 404640, t := 593893, hrt := by decide, hc1 := Block53760.hc1666683, hpExp := Block53760.hpExp666683, ht := by decide },
  { original := ⟨53884, by norm_num⟩, p := 666697, hp := Block53760.hp666697, r := 370812, t := 6842, hrt := by decide, hc1 := Block53760.hc1666697, hpExp := Block53760.hpExp666697, ht := by decide },
  { original := ⟨53885, by norm_num⟩, p := 666707, hp := Block53760.hp666707, r := 291868, t := 71141, hrt := by decide, hc1 := Block53760.hc1666707, hpExp := Block53760.hpExp666707, ht := by decide },
  { original := ⟨53886, by norm_num⟩, p := 666727, hp := Block53760.hp666727, r := 441635, t := 635442, hrt := by decide, hc1 := Block53760.hc1666727, hpExp := Block53760.hpExp666727, ht := by decide },
  { original := ⟨53887, by norm_num⟩, p := 666733, hp := Block53760.hp666733, r := 222257, t := 158199, hrt := by decide, hc1 := Block53760.hc1666733, hpExp := Block53760.hpExp666733, ht := by decide },
  { original := ⟨53888, by norm_num⟩, p := 666733, hp := Block53760.hp666733, r := 390172, t := 92140, hrt := by decide, hc1 := Block53760.hc1666733, hpExp := Block53760.hpExp666733, ht := by decide },
  { original := ⟨53889, by norm_num⟩, p := 666733, hp := Block53760.hp666733, r := 647336, t := 416394, hrt := by decide, hc1 := Block53760.hc1666733, hpExp := Block53760.hpExp666733, ht := by decide },
  { original := ⟨53890, by norm_num⟩, p := 666737, hp := Block53760.hp666737, r := 216769, t := 452623, hrt := by decide, hc1 := Block53760.hc1666737, hpExp := Block53760.hpExp666737, ht := by decide },
  { original := ⟨53891, by norm_num⟩, p := 666737, hp := Block53760.hp666737, r := 284753, t := 565146, hrt := by decide, hc1 := Block53760.hc1666737, hpExp := Block53760.hpExp666737, ht := by decide },
  { original := ⟨53892, by norm_num⟩, p := 666737, hp := Block53760.hp666737, r := 417301, t := 315705, hrt := by decide, hc1 := Block53760.hc1666737, hpExp := Block53760.hpExp666737, ht := by decide },
  { original := ⟨53893, by norm_num⟩, p := 666749, hp := Block53760.hp666749, r := 30286, t := 31439, hrt := by decide, hc1 := Block53760.hc1666749, hpExp := Block53760.hpExp666749, ht := by decide },
  { original := ⟨53894, by norm_num⟩, p := 666751, hp := Block53760.hp666751, r := 630605, t := 427118, hrt := by decide, hc1 := Block53760.hc1666751, hpExp := Block53760.hpExp666751, ht := by decide },
  { original := ⟨53895, by norm_num⟩, p := 666773, hp := Block53760.hp666773, r := 420273, t := 455894, hrt := by decide, hc1 := Block53760.hc1666773, hpExp := Block53760.hpExp666773, ht := by decide },
  { original := ⟨53896, by norm_num⟩, p := 666821, hp := Block53760.hp666821, r := 269349, t := 442774, hrt := by decide, hc1 := Block53760.hc1666821, hpExp := Block53760.hpExp666821, ht := by decide },
  { original := ⟨53897, by norm_num⟩, p := 666829, hp := Block53760.hp666829, r := 493302, t := 174765, hrt := by decide, hc1 := Block53760.hc1666829, hpExp := Block53760.hpExp666829, ht := by decide },
  { original := ⟨53898, by norm_num⟩, p := 666937, hp := Block53760.hp666937, r := 262269, t := 171477, hrt := by decide, hc1 := Block53760.hc1666937, hpExp := Block53760.hpExp666937, ht := by decide },
  { original := ⟨53899, by norm_num⟩, p := 666959, hp := Block53760.hp666959, r := 277871, t := 322360, hrt := by decide, hc1 := Block53760.hc1666959, hpExp := Block53760.hpExp666959, ht := by decide },
  { original := ⟨53900, by norm_num⟩, p := 666979, hp := Block53760.hp666979, r := 323945, t := 254166, hrt := by decide, hc1 := Block53760.hc1666979, hpExp := Block53760.hpExp666979, ht := by decide },
  { original := ⟨53901, by norm_num⟩, p := 666983, hp := Block53760.hp666983, r := 145853, t := 648642, hrt := by decide, hc1 := Block53760.hc1666983, hpExp := Block53760.hpExp666983, ht := by decide },
  { original := ⟨53902, by norm_num⟩, p := 667013, hp := Block53760.hp667013, r := 350939, t := 2019, hrt := by decide, hc1 := Block53760.hc1667013, hpExp := Block53760.hpExp667013, ht := by decide },
  { original := ⟨53903, by norm_num⟩, p := 667013, hp := Block53760.hp667013, r := 370417, t := 652476, hrt := by decide, hc1 := Block53760.hc1667013, hpExp := Block53760.hpExp667013, ht := by decide },
  { original := ⟨53904, by norm_num⟩, p := 667013, hp := Block53760.hp667013, r := 443256, t := 12518, hrt := by decide, hc1 := Block53760.hc1667013, hpExp := Block53760.hpExp667013, ht := by decide },
  { original := ⟨53905, by norm_num⟩, p := 667021, hp := Block53760.hp667021, r := 272650, t := 242200, hrt := by decide, hc1 := Block53760.hc1667021, hpExp := Block53760.hpExp667021, ht := by decide },
  { original := ⟨53906, by norm_num⟩, p := 667021, hp := Block53760.hp667021, r := 381216, t := 516212, hrt := by decide, hc1 := Block53760.hc1667021, hpExp := Block53760.hpExp667021, ht := by decide },
  { original := ⟨53907, by norm_num⟩, p := 667021, hp := Block53760.hp667021, r := 424349, t := 575630, hrt := by decide, hc1 := Block53760.hc1667021, hpExp := Block53760.hpExp667021, ht := by decide },
  { original := ⟨53908, by norm_num⟩, p := 667091, hp := Block53760.hp667091, r := 186876, t := 42410, hrt := by decide, hc1 := Block53760.hc1667091, hpExp := Block53760.hpExp667091, ht := by decide },
  { original := ⟨53909, by norm_num⟩, p := 667103, hp := Block53760.hp667103, r := 379224, t := 366177, hrt := by decide, hc1 := Block53760.hc1667103, hpExp := Block53760.hpExp667103, ht := by decide },
  { original := ⟨53910, by norm_num⟩, p := 667123, hp := Block53760.hp667123, r := 400315, t := 539326, hrt := by decide, hc1 := Block53760.hc1667123, hpExp := Block53760.hpExp667123, ht := by decide },
  { original := ⟨53911, by norm_num⟩, p := 667123, hp := Block53760.hp667123, r := 419021, t := 376767, hrt := by decide, hc1 := Block53760.hc1667123, hpExp := Block53760.hpExp667123, ht := by decide },
  { original := ⟨53912, by norm_num⟩, p := 667123, hp := Block53760.hp667123, r := 658415, t := 418153, hrt := by decide, hc1 := Block53760.hc1667123, hpExp := Block53760.hpExp667123, ht := by decide },
  { original := ⟨53913, by norm_num⟩, p := 667127, hp := Block53760.hp667127, r := 666777, t := 437123, hrt := by decide, hc1 := Block53760.hc1667127, hpExp := Block53760.hpExp667127, ht := by decide },
  { original := ⟨53914, by norm_num⟩, p := 667129, hp := Block53760.hp667129, r := 476993, t := 62603, hrt := by decide, hc1 := Block53760.hc1667129, hpExp := Block53760.hpExp667129, ht := by decide },
  { original := ⟨53915, by norm_num⟩, p := 667129, hp := Block53760.hp667129, r := 557197, t := 177608, hrt := by decide, hc1 := Block53760.hc1667129, hpExp := Block53760.hpExp667129, ht := by decide },
  { original := ⟨53916, by norm_num⟩, p := 667129, hp := Block53760.hp667129, r := 599385, t := 426918, hrt := by decide, hc1 := Block53760.hc1667129, hpExp := Block53760.hpExp667129, ht := by decide },
  { original := ⟨53917, by norm_num⟩, p := 667141, hp := Block53760.hp667141, r := 368032, t := 414501, hrt := by decide, hc1 := Block53760.hc1667141, hpExp := Block53760.hpExp667141, ht := by decide },
  { original := ⟨53918, by norm_num⟩, p := 667141, hp := Block53760.hp667141, r := 526746, t := 45295, hrt := by decide, hc1 := Block53760.hc1667141, hpExp := Block53760.hpExp667141, ht := by decide },
  { original := ⟨53919, by norm_num⟩, p := 667141, hp := Block53760.hp667141, r := 543970, t := 207345, hrt := by decide, hc1 := Block53760.hc1667141, hpExp := Block53760.hpExp667141, ht := by decide },
  { original := ⟨53920, by norm_num⟩, p := 667171, hp := Block53760.hp667171, r := 35453, t := 652040, hrt := by decide, hc1 := Block53760.hc1667171, hpExp := Block53760.hpExp667171, ht := by decide },
  { original := ⟨53921, by norm_num⟩, p := 667181, hp := Block53760.hp667181, r := 87343, t := 185513, hrt := by decide, hc1 := Block53760.hc1667181, hpExp := Block53760.hpExp667181, ht := by decide },
  { original := ⟨53922, by norm_num⟩, p := 667211, hp := Block53760.hp667211, r := 212826, t := 556970, hrt := by decide, hc1 := Block53760.hc1667211, hpExp := Block53760.hpExp667211, ht := by decide },
  { original := ⟨53923, by norm_num⟩, p := 667241, hp := Block53760.hp667241, r := 655362, t := 361837, hrt := by decide, hc1 := Block53760.hc1667241, hpExp := Block53760.hpExp667241, ht := by decide },
  { original := ⟨53924, by norm_num⟩, p := 667243, hp := Block53760.hp667243, r := 444899, t := 349667, hrt := by decide, hc1 := Block53760.hc1667243, hpExp := Block53760.hpExp667243, ht := by decide },
  { original := ⟨53925, by norm_num⟩, p := 667273, hp := Block53760.hp667273, r := 79201, t := 162601, hrt := by decide, hc1 := Block53760.hc1667273, hpExp := Block53760.hpExp667273, ht := by decide },
  { original := ⟨53926, by norm_num⟩, p := 667283, hp := Block53760.hp667283, r := 505970, t := 606965, hrt := by decide, hc1 := Block53760.hc1667283, hpExp := Block53760.hpExp667283, ht := by decide },
  { original := ⟨53927, by norm_num⟩, p := 667309, hp := Block53760.hp667309, r := 351836, t := 541913, hrt := by decide, hc1 := Block53760.hc1667309, hpExp := Block53760.hpExp667309, ht := by decide },
  { original := ⟨53928, by norm_num⟩, p := 667333, hp := Block53760.hp667333, r := 170040, t := 358885, hrt := by decide, hc1 := Block53760.hc1667333, hpExp := Block53760.hpExp667333, ht := by decide },
  { original := ⟨53929, by norm_num⟩, p := 667361, hp := Block53760.hp667361, r := 165019, t := 330417, hrt := by decide, hc1 := Block53760.hc1667361, hpExp := Block53760.hpExp667361, ht := by decide },
  { original := ⟨53930, by norm_num⟩, p := 667363, hp := Block53760.hp667363, r := 105430, t := 109127, hrt := by decide, hc1 := Block53760.hc1667363, hpExp := Block53760.hpExp667363, ht := by decide },
  { original := ⟨53931, by norm_num⟩, p := 667363, hp := Block53760.hp667363, r := 130438, t := 142690, hrt := by decide, hc1 := Block53760.hc1667363, hpExp := Block53760.hpExp667363, ht := by decide },
  { original := ⟨53932, by norm_num⟩, p := 667363, hp := Block53760.hp667363, r := 442609, t := 415546, hrt := by decide, hc1 := Block53760.hc1667363, hpExp := Block53760.hpExp667363, ht := by decide },
  { original := ⟨53933, by norm_num⟩, p := 667367, hp := Block53760.hp667367, r := 328014, t := 94480, hrt := by decide, hc1 := Block53760.hc1667367, hpExp := Block53760.hpExp667367, ht := by decide },
  { original := ⟨53934, by norm_num⟩, p := 667379, hp := Block53760.hp667379, r := 50112, t := 134023, hrt := by decide, hc1 := Block53760.hc1667379, hpExp := Block53760.hpExp667379, ht := by decide },
  { original := ⟨53935, by norm_num⟩, p := 667417, hp := Block53760.hp667417, r := 66360, t := 119326, hrt := by decide, hc1 := Block53760.hc1667417, hpExp := Block53760.hpExp667417, ht := by decide },
  { original := ⟨53936, by norm_num⟩, p := 667421, hp := Block53760.hp667421, r := 209320, t := 543948, hrt := by decide, hc1 := Block53760.hc1667421, hpExp := Block53760.hpExp667421, ht := by decide },
  { original := ⟨53937, by norm_num⟩, p := 667423, hp := Block53760.hp667423, r := 27141, t := 243382, hrt := by decide, hc1 := Block53760.hc1667423, hpExp := Block53760.hpExp667423, ht := by decide },
  { original := ⟨53938, by norm_num⟩, p := 667427, hp := Block53760.hp667427, r := 120644, t := 197684, hrt := by decide, hc1 := Block53760.hc1667427, hpExp := Block53760.hpExp667427, ht := by decide },
  { original := ⟨53939, by norm_num⟩, p := 667427, hp := Block53760.hp667427, r := 225682, t := 223196, hrt := by decide, hc1 := Block53760.hc1667427, hpExp := Block53760.hpExp667427, ht := by decide },
  { original := ⟨53940, by norm_num⟩, p := 667427, hp := Block53760.hp667427, r := 499144, t := 246547, hrt := by decide, hc1 := Block53760.hc1667427, hpExp := Block53760.hpExp667427, ht := by decide },
  { original := ⟨53941, by norm_num⟩, p := 667441, hp := Block53760.hp667441, r := 429404, t := 604947, hrt := by decide, hc1 := Block53760.hc1667441, hpExp := Block53760.hpExp667441, ht := by decide },
  { original := ⟨53942, by norm_num⟩, p := 667463, hp := Block53760.hp667463, r := 51935, t := 635422, hrt := by decide, hc1 := Block53760.hc1667463, hpExp := Block53760.hpExp667463, ht := by decide },
  { original := ⟨53943, by norm_num⟩, p := 667477, hp := Block53760.hp667477, r := 390847, t := 261284, hrt := by decide, hc1 := Block53760.hc1667477, hpExp := Block53760.hpExp667477, ht := by decide },
  { original := ⟨53944, by norm_num⟩, p := 667501, hp := Block53760.hp667501, r := 53876, t := 139545, hrt := by decide, hc1 := Block53760.hc1667501, hpExp := Block53760.hpExp667501, ht := by decide },
  { original := ⟨53945, by norm_num⟩, p := 667501, hp := Block53760.hp667501, r := 207456, t := 373761, hrt := by decide, hc1 := Block53760.hc1667501, hpExp := Block53760.hpExp667501, ht := by decide },
  { original := ⟨53946, by norm_num⟩, p := 667501, hp := Block53760.hp667501, r := 396811, t := 154195, hrt := by decide, hc1 := Block53760.hc1667501, hpExp := Block53760.hpExp667501, ht := by decide },
  { original := ⟨53947, by norm_num⟩, p := 667507, hp := Block53760.hp667507, r := 360258, t := 145277, hrt := by decide, hc1 := Block53760.hc1667507, hpExp := Block53760.hpExp667507, ht := by decide },
  { original := ⟨53948, by norm_num⟩, p := 667531, hp := Block53760.hp667531, r := 580459, t := 574676, hrt := by decide, hc1 := Block53760.hc1667531, hpExp := Block53760.hpExp667531, ht := by decide },
  { original := ⟨53949, by norm_num⟩, p := 667547, hp := Block53760.hp667547, r := 19621, t := 528793, hrt := by decide, hc1 := Block53760.hc1667547, hpExp := Block53760.hpExp667547, ht := by decide },
  { original := ⟨53950, by norm_num⟩, p := 667549, hp := Block53760.hp667549, r := 453312, t := 138583, hrt := by decide, hc1 := Block53760.hc1667549, hpExp := Block53760.hpExp667549, ht := by decide },
  { original := ⟨53951, by norm_num⟩, p := 667553, hp := Block53760.hp667553, r := 424105, t := 394085, hrt := by decide, hc1 := Block53760.hc1667553, hpExp := Block53760.hpExp667553, ht := by decide },
  { original := ⟨53952, by norm_num⟩, p := 667559, hp := Block53760.hp667559, r := 112680, t := 222046, hrt := by decide, hc1 := Block53760.hc1667559, hpExp := Block53760.hpExp667559, ht := by decide },
  { original := ⟨53953, by norm_num⟩, p := 667559, hp := Block53760.hp667559, r := 208511, t := 295471, hrt := by decide, hc1 := Block53760.hc1667559, hpExp := Block53760.hpExp667559, ht := by decide },
  { original := ⟨53954, by norm_num⟩, p := 667559, hp := Block53760.hp667559, r := 519757, t := 150042, hrt := by decide, hc1 := Block53760.hc1667559, hpExp := Block53760.hpExp667559, ht := by decide },
  { original := ⟨53955, by norm_num⟩, p := 667561, hp := Block53760.hp667561, r := 264364, t := 12905, hrt := by decide, hc1 := Block53760.hc1667561, hpExp := Block53760.hpExp667561, ht := by decide },
  { original := ⟨53956, by norm_num⟩, p := 667577, hp := Block53760.hp667577, r := 67752, t := 78460, hrt := by decide, hc1 := Block53760.hc1667577, hpExp := Block53760.hpExp667577, ht := by decide },
  { original := ⟨53957, by norm_num⟩, p := 667631, hp := Block53760.hp667631, r := 268247, t := 304732, hrt := by decide, hc1 := Block53760.hc1667631, hpExp := Block53760.hpExp667631, ht := by decide },
  { original := ⟨53958, by norm_num⟩, p := 667649, hp := Block53760.hp667649, r := 7488, t := 149570, hrt := by decide, hc1 := Block53760.hc1667649, hpExp := Block53760.hpExp667649, ht := by decide },
  { original := ⟨53959, by norm_num⟩, p := 667649, hp := Block53760.hp667649, r := 61703, t := 39712, hrt := by decide, hc1 := Block53760.hc1667649, hpExp := Block53760.hpExp667649, ht := by decide },
  { original := ⟨53960, by norm_num⟩, p := 667649, hp := Block53760.hp667649, r := 579283, t := 478367, hrt := by decide, hc1 := Block53760.hc1667649, hpExp := Block53760.hpExp667649, ht := by decide },
  { original := ⟨53961, by norm_num⟩, p := 667657, hp := Block53760.hp667657, r := 616981, t := 226253, hrt := by decide, hc1 := Block53760.hc1667657, hpExp := Block53760.hpExp667657, ht := by decide },
  { original := ⟨53962, by norm_num⟩, p := 667673, hp := Block53760.hp667673, r := 79131, t := 66766, hrt := by decide, hc1 := Block53760.hc1667673, hpExp := Block53760.hpExp667673, ht := by decide },
  { original := ⟨53963, by norm_num⟩, p := 667673, hp := Block53760.hp667673, r := 149926, t := 70128, hrt := by decide, hc1 := Block53760.hc1667673, hpExp := Block53760.hpExp667673, ht := by decide },
  { original := ⟨53964, by norm_num⟩, p := 667673, hp := Block53760.hp667673, r := 458730, t := 530779, hrt := by decide, hc1 := Block53760.hc1667673, hpExp := Block53760.hpExp667673, ht := by decide },
  { original := ⟨53965, by norm_num⟩, p := 667687, hp := Block53760.hp667687, r := 441784, t := 356464, hrt := by decide, hc1 := Block53760.hc1667687, hpExp := Block53760.hpExp667687, ht := by decide },
  { original := ⟨53966, by norm_num⟩, p := 667687, hp := Block53760.hp667687, r := 560302, t := 249266, hrt := by decide, hc1 := Block53760.hc1667687, hpExp := Block53760.hpExp667687, ht := by decide },
  { original := ⟨53967, by norm_num⟩, p := 667687, hp := Block53760.hp667687, r := 595757, t := 61957, hrt := by decide, hc1 := Block53760.hc1667687, hpExp := Block53760.hpExp667687, ht := by decide },
  { original := ⟨53968, by norm_num⟩, p := 667727, hp := Block53760.hp667727, r := 518865, t := 480691, hrt := by decide, hc1 := Block53760.hc1667727, hpExp := Block53760.hpExp667727, ht := by decide },
  { original := ⟨53969, by norm_num⟩, p := 667741, hp := Block53760.hp667741, r := 497412, t := 1869, hrt := by decide, hc1 := Block53760.hc1667741, hpExp := Block53760.hpExp667741, ht := by decide },
  { original := ⟨53970, by norm_num⟩, p := 667753, hp := Block53760.hp667753, r := 34694, t := 398611, hrt := by decide, hc1 := Block53760.hc1667753, hpExp := Block53760.hpExp667753, ht := by decide },
  { original := ⟨53971, by norm_num⟩, p := 667753, hp := Block53760.hp667753, r := 79774, t := 370390, hrt := by decide, hc1 := Block53760.hc1667753, hpExp := Block53760.hpExp667753, ht := by decide },
  { original := ⟨53972, by norm_num⟩, p := 667753, hp := Block53760.hp667753, r := 629628, t := 566505, hrt := by decide, hc1 := Block53760.hc1667753, hpExp := Block53760.hpExp667753, ht := by decide },
  { original := ⟨53973, by norm_num⟩, p := 667769, hp := Block53760.hp667769, r := 466295, t := 543407, hrt := by decide, hc1 := Block53760.hc1667769, hpExp := Block53760.hpExp667769, ht := by decide },
  { original := ⟨53974, by norm_num⟩, p := 667781, hp := Block53760.hp667781, r := 209961, t := 301006, hrt := by decide, hc1 := Block53760.hc1667781, hpExp := Block53760.hpExp667781, ht := by decide },
  { original := ⟨53975, by norm_num⟩, p := 667817, hp := Block53760.hp667817, r := 274162, t := 28102, hrt := by decide, hc1 := Block53760.hc1667817, hpExp := Block53760.hpExp667817, ht := by decide },
  { original := ⟨53976, by norm_num⟩, p := 667837, hp := Block53760.hp667837, r := 447549, t := 298338, hrt := by decide, hc1 := Block53760.hc1667837, hpExp := Block53760.hpExp667837, ht := by decide },
  { original := ⟨53977, by norm_num⟩, p := 667859, hp := Block53760.hp667859, r := 510987, t := 628218, hrt := by decide, hc1 := Block53760.hc1667859, hpExp := Block53760.hpExp667859, ht := by decide },
  { original := ⟨53978, by norm_num⟩, p := 667903, hp := Block53760.hp667903, r := 561340, t := 483075, hrt := by decide, hc1 := Block53760.hc1667903, hpExp := Block53760.hpExp667903, ht := by decide },
  { original := ⟨53979, by norm_num⟩, p := 667963, hp := Block53760.hp667963, r := 649054, t := 167009, hrt := by decide, hc1 := Block53760.hc1667963, hpExp := Block53760.hpExp667963, ht := by decide },
  { original := ⟨53980, by norm_num⟩, p := 667987, hp := Block53760.hp667987, r := 137742, t := 458889, hrt := by decide, hc1 := Block53760.hc1667987, hpExp := Block53760.hpExp667987, ht := by decide },
  { original := ⟨53981, by norm_num⟩, p := 668009, hp := Block53760.hp668009, r := 87981, t := 341569, hrt := by decide, hc1 := Block53760.hc1668009, hpExp := Block53760.hpExp668009, ht := by decide },
  { original := ⟨53982, by norm_num⟩, p := 668009, hp := Block53760.hp668009, r := 262604, t := 266354, hrt := by decide, hc1 := Block53760.hc1668009, hpExp := Block53760.hpExp668009, ht := by decide },
  { original := ⟨53983, by norm_num⟩, p := 668009, hp := Block53760.hp668009, r := 552172, t := 60086, hrt := by decide, hc1 := Block53760.hc1668009, hpExp := Block53760.hpExp668009, ht := by decide },
  { original := ⟨53984, by norm_num⟩, p := 668033, hp := Block53760.hp668033, r := 641981, t := 177706, hrt := by decide, hc1 := Block53760.hc1668033, hpExp := Block53760.hpExp668033, ht := by decide },
  { original := ⟨53985, by norm_num⟩, p := 668047, hp := Block53760.hp668047, r := 197806, t := 85669, hrt := by decide, hc1 := Block53760.hc1668047, hpExp := Block53760.hpExp668047, ht := by decide },
  { original := ⟨53986, by norm_num⟩, p := 668047, hp := Block53760.hp668047, r := 578815, t := 515652, hrt := by decide, hc1 := Block53760.hc1668047, hpExp := Block53760.hpExp668047, ht := by decide },
  { original := ⟨53987, by norm_num⟩, p := 668047, hp := Block53760.hp668047, r := 586277, t := 66726, hrt := by decide, hc1 := Block53760.hc1668047, hpExp := Block53760.hpExp668047, ht := by decide },
  { original := ⟨53988, by norm_num⟩, p := 668051, hp := Block53760.hp668051, r := 476976, t := 494578, hrt := by decide, hc1 := Block53760.hc1668051, hpExp := Block53760.hpExp668051, ht := by decide },
  { original := ⟨53989, by norm_num⟩, p := 668093, hp := Block53760.hp668093, r := 275665, t := 659011, hrt := by decide, hc1 := Block53760.hc1668093, hpExp := Block53760.hpExp668093, ht := by decide },
  { original := ⟨53990, by norm_num⟩, p := 668111, hp := Block53760.hp668111, r := 347426, t := 253121, hrt := by decide, hc1 := Block53760.hc1668111, hpExp := Block53760.hpExp668111, ht := by decide },
  { original := ⟨53991, by norm_num⟩, p := 668141, hp := Block53760.hp668141, r := 99528, t := 463607, hrt := by decide, hc1 := Block53760.hc1668141, hpExp := Block53760.hpExp668141, ht := by decide },
  { original := ⟨53992, by norm_num⟩, p := 668153, hp := Block53760.hp668153, r := 178852, t := 420100, hrt := by decide, hc1 := Block53760.hc1668153, hpExp := Block53760.hpExp668153, ht := by decide },
  { original := ⟨53993, by norm_num⟩, p := 668153, hp := Block53760.hp668153, r := 342455, t := 519119, hrt := by decide, hc1 := Block53760.hc1668153, hpExp := Block53760.hpExp668153, ht := by decide },
  { original := ⟨53994, by norm_num⟩, p := 668153, hp := Block53760.hp668153, r := 566597, t := 397087, hrt := by decide, hc1 := Block53760.hc1668153, hpExp := Block53760.hpExp668153, ht := by decide },
  { original := ⟨53995, by norm_num⟩, p := 668159, hp := Block53760.hp668159, r := 151443, t := 414844, hrt := by decide, hc1 := Block53760.hc1668159, hpExp := Block53760.hpExp668159, ht := by decide },
  { original := ⟨53996, by norm_num⟩, p := 668159, hp := Block53760.hp668159, r := 177691, t := 384556, hrt := by decide, hc1 := Block53760.hc1668159, hpExp := Block53760.hpExp668159, ht := by decide },
  { original := ⟨53997, by norm_num⟩, p := 668159, hp := Block53760.hp668159, r := 599098, t := 536918, hrt := by decide, hc1 := Block53760.hc1668159, hpExp := Block53760.hpExp668159, ht := by decide },
  { original := ⟨53998, by norm_num⟩, p := 668209, hp := Block53760.hp668209, r := 356487, t := 371782, hrt := by decide, hc1 := Block53760.hc1668209, hpExp := Block53760.hpExp668209, ht := by decide },
  { original := ⟨53999, by norm_num⟩, p := 668209, hp := Block53760.hp668209, r := 491628, t := 294714, hrt := by decide, hc1 := Block53760.hc1668209, hpExp := Block53760.hpExp668209, ht := by decide },
  { original := ⟨54000, by norm_num⟩, p := 668209, hp := Block53760.hp668209, r := 576360, t := 1713, hrt := by decide, hc1 := Block53760.hc1668209, hpExp := Block53760.hpExp668209, ht := by decide },
  { original := ⟨54001, by norm_num⟩, p := 668273, hp := Block53760.hp668273, r := 425279, t := 237996, hrt := by decide, hc1 := Block53760.hc1668273, hpExp := Block53760.hpExp668273, ht := by decide },
  { original := ⟨54002, by norm_num⟩, p := 668347, hp := Block53760.hp668347, r := 584697, t := 501433, hrt := by decide, hc1 := Block53760.hc1668347, hpExp := Block53760.hpExp668347, ht := by decide },
  { original := ⟨54003, by norm_num⟩, p := 668471, hp := Block53760.hp668471, r := 197151, t := 607072, hrt := by decide, hc1 := Block53760.hc1668471, hpExp := Block53760.hpExp668471, ht := by decide },
  { original := ⟨54004, by norm_num⟩, p := 668509, hp := Block53760.hp668509, r := 3550, t := 303895, hrt := by decide, hc1 := Block53760.hc1668509, hpExp := Block53760.hpExp668509, ht := by decide },
  { original := ⟨54005, by norm_num⟩, p := 668509, hp := Block53760.hp668509, r := 99506, t := 586576, hrt := by decide, hc1 := Block53760.hc1668509, hpExp := Block53760.hpExp668509, ht := by decide },
  { original := ⟨54006, by norm_num⟩, p := 668509, hp := Block53760.hp668509, r := 234500, t := 446547, hrt := by decide, hc1 := Block53760.hc1668509, hpExp := Block53760.hpExp668509, ht := by decide },
  { original := ⟨54007, by norm_num⟩, p := 668543, hp := Block53760.hp668543, r := 189458, t := 36787, hrt := by decide, hc1 := Block53760.hc1668543, hpExp := Block53760.hpExp668543, ht := by decide },
  { original := ⟨54008, by norm_num⟩, p := 668543, hp := Block53760.hp668543, r := 460317, t := 127057, hrt := by decide, hc1 := Block53760.hc1668543, hpExp := Block53760.hpExp668543, ht := by decide },
  { original := ⟨54009, by norm_num⟩, p := 668543, hp := Block53760.hp668543, r := 617510, t := 504699, hrt := by decide, hc1 := Block53760.hc1668543, hpExp := Block53760.hpExp668543, ht := by decide },
  { original := ⟨54010, by norm_num⟩, p := 668567, hp := Block53760.hp668567, r := 572810, t := 149751, hrt := by decide, hc1 := Block53760.hc1668567, hpExp := Block53760.hpExp668567, ht := by decide },
  { original := ⟨54011, by norm_num⟩, p := 668579, hp := Block53760.hp668579, r := 560919, t := 71740, hrt := by decide, hc1 := Block53760.hc1668579, hpExp := Block53760.hpExp668579, ht := by decide },
  { original := ⟨54012, by norm_num⟩, p := 668599, hp := Block53760.hp668599, r := 19030, t := 236870, hrt := by decide, hc1 := Block53760.hc1668599, hpExp := Block53760.hpExp668599, ht := by decide },
  { original := ⟨54013, by norm_num⟩, p := 668599, hp := Block53760.hp668599, r := 513567, t := 227349, hrt := by decide, hc1 := Block53760.hc1668599, hpExp := Block53760.hpExp668599, ht := by decide },
  { original := ⟨54014, by norm_num⟩, p := 668599, hp := Block53760.hp668599, r := 578544, t := 204380, hrt := by decide, hc1 := Block53760.hc1668599, hpExp := Block53760.hpExp668599, ht := by decide },
  { original := ⟨54015, by norm_num⟩, p := 668611, hp := Block53760.hp668611, r := 187735, t := 475350, hrt := by decide, hc1 := Block53760.hc1668611, hpExp := Block53760.hpExp668611, ht := by decide },
  { original := ⟨54016, by norm_num⟩, p := 668623, hp := Block53760.hp668623, r := 88090, t := 38441, hrt := by decide, hc1 := Block53760.hc1668623, hpExp := Block53760.hpExp668623, ht := by decide },
  { original := ⟨54017, by norm_num⟩, p := 668671, hp := Block53760.hp668671, r := 406795, t := 247902, hrt := by decide, hc1 := Block53760.hc1668671, hpExp := Block53760.hpExp668671, ht := by decide },
  { original := ⟨54018, by norm_num⟩, p := 668687, hp := Block53760.hp668687, r := 468881, t := 82241, hrt := by decide, hc1 := Block53760.hc1668687, hpExp := Block53760.hpExp668687, ht := by decide },
  { original := ⟨54019, by norm_num⟩, p := 668687, hp := Block53760.hp668687, r := 540031, t := 413918, hrt := by decide, hc1 := Block53760.hc1668687, hpExp := Block53760.hpExp668687, ht := by decide },
  { original := ⟨54020, by norm_num⟩, p := 668687, hp := Block53760.hp668687, r := 623792, t := 172528, hrt := by decide, hc1 := Block53760.hc1668687, hpExp := Block53760.hpExp668687, ht := by decide },
  { original := ⟨54021, by norm_num⟩, p := 668699, hp := Block53760.hp668699, r := 549400, t := 290306, hrt := by decide, hc1 := Block53760.hc1668699, hpExp := Block53760.hpExp668699, ht := by decide },
  { original := ⟨54022, by norm_num⟩, p := 668713, hp := Block53760.hp668713, r := 138383, t := 597945, hrt := by decide, hc1 := Block53760.hc1668713, hpExp := Block53760.hpExp668713, ht := by decide },
  { original := ⟨54023, by norm_num⟩, p := 668719, hp := Block53760.hp668719, r := 469774, t := 549447, hrt := by decide, hc1 := Block53760.hc1668719, hpExp := Block53760.hpExp668719, ht := by decide },
  { original := ⟨54024, by norm_num⟩, p := 668741, hp := Block53760.hp668741, r := 216923, t := 49119, hrt := by decide, hc1 := Block53760.hc1668741, hpExp := Block53760.hpExp668741, ht := by decide },
  { original := ⟨54025, by norm_num⟩, p := 668747, hp := Block53760.hp668747, r := 263699, t := 623388, hrt := by decide, hc1 := Block53760.hc1668747, hpExp := Block53760.hpExp668747, ht := by decide },
  { original := ⟨54026, by norm_num⟩, p := 668761, hp := Block53760.hp668761, r := 563844, t := 220762, hrt := by decide, hc1 := Block53760.hc1668761, hpExp := Block53760.hpExp668761, ht := by decide },
  { original := ⟨54027, by norm_num⟩, p := 668803, hp := Block53760.hp668803, r := 293516, t := 390548, hrt := by decide, hc1 := Block53760.hc1668803, hpExp := Block53760.hpExp668803, ht := by decide },
  { original := ⟨54028, by norm_num⟩, p := 668813, hp := Block53760.hp668813, r := 71172, t := 371985, hrt := by decide, hc1 := Block53760.hc1668813, hpExp := Block53760.hpExp668813, ht := by decide },
  { original := ⟨54029, by norm_num⟩, p := 668821, hp := Block53760.hp668821, r := 249021, t := 550424, hrt := by decide, hc1 := Block53760.hc1668821, hpExp := Block53760.hpExp668821, ht := by decide },
  { original := ⟨54030, by norm_num⟩, p := 668851, hp := Block53760.hp668851, r := 384318, t := 141697, hrt := by decide, hc1 := Block53760.hc1668851, hpExp := Block53760.hpExp668851, ht := by decide },
  { original := ⟨54031, by norm_num⟩, p := 668867, hp := Block53760.hp668867, r := 456578, t := 562426, hrt := by decide, hc1 := Block53760.hc1668867, hpExp := Block53760.hpExp668867, ht := by decide },
  { original := ⟨54032, by norm_num⟩, p := 668869, hp := Block53760.hp668869, r := 190349, t := 404166, hrt := by decide, hc1 := Block53760.hc1668869, hpExp := Block53760.hpExp668869, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime53760 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert53760 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert53760_original : CertSeq 53760 cert53760 := by intro i; fin_cases i <;> rfl

theorem cert53760_rawRoot (i : Fin 256) : rawEval (cert53760 i).p (cert53760 i).r = 0 := by
  exact cert_rawRoot (cert53760 i)

@[simp] theorem prime53760_absNorm (i : Fin 256) :
    (prime53760 i).asIdeal.absNorm = (cert53760 i).p := by
  simp [prime53760]

@[simp] theorem prime53760_inertiaDeg (i : Fin 256) :
    (prime53760 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime53760]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert53760_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert53760_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime53760_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime53760_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
