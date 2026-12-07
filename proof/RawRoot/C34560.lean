import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block34560
theorem hp410519 : Nat.Prime 410519 := by norm_num
theorem hc1410519 : (K28Cubic.c1 : ZMod 410519) ≠ 0 := by decide
theorem hpExp410519 : ¬ 410519 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 410519 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp410551 : Nat.Prime 410551 := by norm_num
theorem hc1410551 : (K28Cubic.c1 : ZMod 410551) ≠ 0 := by decide
theorem hpExp410551 : ¬ 410551 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 410551 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp410587 : Nat.Prime 410587 := by norm_num
theorem hc1410587 : (K28Cubic.c1 : ZMod 410587) ≠ 0 := by decide
theorem hpExp410587 : ¬ 410587 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 410587 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp410617 : Nat.Prime 410617 := by norm_num
theorem hc1410617 : (K28Cubic.c1 : ZMod 410617) ≠ 0 := by decide
theorem hpExp410617 : ¬ 410617 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 410617 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp410621 : Nat.Prime 410621 := by norm_num
theorem hc1410621 : (K28Cubic.c1 : ZMod 410621) ≠ 0 := by decide
theorem hpExp410621 : ¬ 410621 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 410621 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp410623 : Nat.Prime 410623 := by norm_num
theorem hc1410623 : (K28Cubic.c1 : ZMod 410623) ≠ 0 := by decide
theorem hpExp410623 : ¬ 410623 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 410623 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp410629 : Nat.Prime 410629 := by norm_num
theorem hc1410629 : (K28Cubic.c1 : ZMod 410629) ≠ 0 := by decide
theorem hpExp410629 : ¬ 410629 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 410629 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp410651 : Nat.Prime 410651 := by norm_num
theorem hc1410651 : (K28Cubic.c1 : ZMod 410651) ≠ 0 := by decide
theorem hpExp410651 : ¬ 410651 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 410651 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp410687 : Nat.Prime 410687 := by norm_num
theorem hc1410687 : (K28Cubic.c1 : ZMod 410687) ≠ 0 := by decide
theorem hpExp410687 : ¬ 410687 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 410687 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp410731 : Nat.Prime 410731 := by norm_num
theorem hc1410731 : (K28Cubic.c1 : ZMod 410731) ≠ 0 := by decide
theorem hpExp410731 : ¬ 410731 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 410731 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp410749 : Nat.Prime 410749 := by norm_num
theorem hc1410749 : (K28Cubic.c1 : ZMod 410749) ≠ 0 := by decide
theorem hpExp410749 : ¬ 410749 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 410749 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp410759 : Nat.Prime 410759 := by norm_num
theorem hc1410759 : (K28Cubic.c1 : ZMod 410759) ≠ 0 := by decide
theorem hpExp410759 : ¬ 410759 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 410759 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp410783 : Nat.Prime 410783 := by norm_num
theorem hc1410783 : (K28Cubic.c1 : ZMod 410783) ≠ 0 := by decide
theorem hpExp410783 : ¬ 410783 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 410783 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp410789 : Nat.Prime 410789 := by norm_num
theorem hc1410789 : (K28Cubic.c1 : ZMod 410789) ≠ 0 := by decide
theorem hpExp410789 : ¬ 410789 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 410789 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp410801 : Nat.Prime 410801 := by norm_num
theorem hc1410801 : (K28Cubic.c1 : ZMod 410801) ≠ 0 := by decide
theorem hpExp410801 : ¬ 410801 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 410801 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp410807 : Nat.Prime 410807 := by norm_num
theorem hc1410807 : (K28Cubic.c1 : ZMod 410807) ≠ 0 := by decide
theorem hpExp410807 : ¬ 410807 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 410807 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp410833 : Nat.Prime 410833 := by norm_num
theorem hc1410833 : (K28Cubic.c1 : ZMod 410833) ≠ 0 := by decide
theorem hpExp410833 : ¬ 410833 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 410833 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp410857 : Nat.Prime 410857 := by norm_num
theorem hc1410857 : (K28Cubic.c1 : ZMod 410857) ≠ 0 := by decide
theorem hpExp410857 : ¬ 410857 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 410857 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp410899 : Nat.Prime 410899 := by norm_num
theorem hc1410899 : (K28Cubic.c1 : ZMod 410899) ≠ 0 := by decide
theorem hpExp410899 : ¬ 410899 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 410899 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp410929 : Nat.Prime 410929 := by norm_num
theorem hc1410929 : (K28Cubic.c1 : ZMod 410929) ≠ 0 := by decide
theorem hpExp410929 : ¬ 410929 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 410929 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp410953 : Nat.Prime 410953 := by norm_num
theorem hc1410953 : (K28Cubic.c1 : ZMod 410953) ≠ 0 := by decide
theorem hpExp410953 : ¬ 410953 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 410953 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp410983 : Nat.Prime 410983 := by norm_num
theorem hc1410983 : (K28Cubic.c1 : ZMod 410983) ≠ 0 := by decide
theorem hpExp410983 : ¬ 410983 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 410983 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp410999 : Nat.Prime 410999 := by norm_num
theorem hc1410999 : (K28Cubic.c1 : ZMod 410999) ≠ 0 := by decide
theorem hpExp410999 : ¬ 410999 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 410999 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp411001 : Nat.Prime 411001 := by norm_num
theorem hc1411001 : (K28Cubic.c1 : ZMod 411001) ≠ 0 := by decide
theorem hpExp411001 : ¬ 411001 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 411001 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp411011 : Nat.Prime 411011 := by norm_num
theorem hc1411011 : (K28Cubic.c1 : ZMod 411011) ≠ 0 := by decide
theorem hpExp411011 : ¬ 411011 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 411011 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp411013 : Nat.Prime 411013 := by norm_num
theorem hc1411013 : (K28Cubic.c1 : ZMod 411013) ≠ 0 := by decide
theorem hpExp411013 : ¬ 411013 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 411013 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp411031 : Nat.Prime 411031 := by norm_num
theorem hc1411031 : (K28Cubic.c1 : ZMod 411031) ≠ 0 := by decide
theorem hpExp411031 : ¬ 411031 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 411031 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp411041 : Nat.Prime 411041 := by norm_num
theorem hc1411041 : (K28Cubic.c1 : ZMod 411041) ≠ 0 := by decide
theorem hpExp411041 : ¬ 411041 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 411041 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp411067 : Nat.Prime 411067 := by norm_num
theorem hc1411067 : (K28Cubic.c1 : ZMod 411067) ≠ 0 := by decide
theorem hpExp411067 : ¬ 411067 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 411067 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp411071 : Nat.Prime 411071 := by norm_num
theorem hc1411071 : (K28Cubic.c1 : ZMod 411071) ≠ 0 := by decide
theorem hpExp411071 : ¬ 411071 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 411071 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp411083 : Nat.Prime 411083 := by norm_num
theorem hc1411083 : (K28Cubic.c1 : ZMod 411083) ≠ 0 := by decide
theorem hpExp411083 : ¬ 411083 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 411083 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp411113 : Nat.Prime 411113 := by norm_num
theorem hc1411113 : (K28Cubic.c1 : ZMod 411113) ≠ 0 := by decide
theorem hpExp411113 : ¬ 411113 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 411113 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp411127 : Nat.Prime 411127 := by norm_num
theorem hc1411127 : (K28Cubic.c1 : ZMod 411127) ≠ 0 := by decide
theorem hpExp411127 : ¬ 411127 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 411127 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp411157 : Nat.Prime 411157 := by norm_num
theorem hc1411157 : (K28Cubic.c1 : ZMod 411157) ≠ 0 := by decide
theorem hpExp411157 : ¬ 411157 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 411157 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp411167 : Nat.Prime 411167 := by norm_num
theorem hc1411167 : (K28Cubic.c1 : ZMod 411167) ≠ 0 := by decide
theorem hpExp411167 : ¬ 411167 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 411167 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp411193 : Nat.Prime 411193 := by norm_num
theorem hc1411193 : (K28Cubic.c1 : ZMod 411193) ≠ 0 := by decide
theorem hpExp411193 : ¬ 411193 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 411193 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp411197 : Nat.Prime 411197 := by norm_num
theorem hc1411197 : (K28Cubic.c1 : ZMod 411197) ≠ 0 := by decide
theorem hpExp411197 : ¬ 411197 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 411197 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp411241 : Nat.Prime 411241 := by norm_num
theorem hc1411241 : (K28Cubic.c1 : ZMod 411241) ≠ 0 := by decide
theorem hpExp411241 : ¬ 411241 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 411241 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp411251 : Nat.Prime 411251 := by norm_num
theorem hc1411251 : (K28Cubic.c1 : ZMod 411251) ≠ 0 := by decide
theorem hpExp411251 : ¬ 411251 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 411251 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp411259 : Nat.Prime 411259 := by norm_num
theorem hc1411259 : (K28Cubic.c1 : ZMod 411259) ≠ 0 := by decide
theorem hpExp411259 : ¬ 411259 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 411259 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp411287 : Nat.Prime 411287 := by norm_num
theorem hc1411287 : (K28Cubic.c1 : ZMod 411287) ≠ 0 := by decide
theorem hpExp411287 : ¬ 411287 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 411287 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp411311 : Nat.Prime 411311 := by norm_num
theorem hc1411311 : (K28Cubic.c1 : ZMod 411311) ≠ 0 := by decide
theorem hpExp411311 : ¬ 411311 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 411311 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp411347 : Nat.Prime 411347 := by norm_num
theorem hc1411347 : (K28Cubic.c1 : ZMod 411347) ≠ 0 := by decide
theorem hpExp411347 : ¬ 411347 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 411347 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp411361 : Nat.Prime 411361 := by norm_num
theorem hc1411361 : (K28Cubic.c1 : ZMod 411361) ≠ 0 := by decide
theorem hpExp411361 : ¬ 411361 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 411361 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp411371 : Nat.Prime 411371 := by norm_num
theorem hc1411371 : (K28Cubic.c1 : ZMod 411371) ≠ 0 := by decide
theorem hpExp411371 : ¬ 411371 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 411371 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp411379 : Nat.Prime 411379 := by norm_num
theorem hc1411379 : (K28Cubic.c1 : ZMod 411379) ≠ 0 := by decide
theorem hpExp411379 : ¬ 411379 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 411379 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp411409 : Nat.Prime 411409 := by norm_num
theorem hc1411409 : (K28Cubic.c1 : ZMod 411409) ≠ 0 := by decide
theorem hpExp411409 : ¬ 411409 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 411409 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp411421 : Nat.Prime 411421 := by norm_num
theorem hc1411421 : (K28Cubic.c1 : ZMod 411421) ≠ 0 := by decide
theorem hpExp411421 : ¬ 411421 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 411421 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp411443 : Nat.Prime 411443 := by norm_num
theorem hc1411443 : (K28Cubic.c1 : ZMod 411443) ≠ 0 := by decide
theorem hpExp411443 : ¬ 411443 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 411443 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp411449 : Nat.Prime 411449 := by norm_num
theorem hc1411449 : (K28Cubic.c1 : ZMod 411449) ≠ 0 := by decide
theorem hpExp411449 : ¬ 411449 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 411449 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp411473 : Nat.Prime 411473 := by norm_num
theorem hc1411473 : (K28Cubic.c1 : ZMod 411473) ≠ 0 := by decide
theorem hpExp411473 : ¬ 411473 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 411473 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp411479 : Nat.Prime 411479 := by norm_num
theorem hc1411479 : (K28Cubic.c1 : ZMod 411479) ≠ 0 := by decide
theorem hpExp411479 : ¬ 411479 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 411479 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp411491 : Nat.Prime 411491 := by norm_num
theorem hc1411491 : (K28Cubic.c1 : ZMod 411491) ≠ 0 := by decide
theorem hpExp411491 : ¬ 411491 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 411491 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp411529 : Nat.Prime 411529 := by norm_num
theorem hc1411529 : (K28Cubic.c1 : ZMod 411529) ≠ 0 := by decide
theorem hpExp411529 : ¬ 411529 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 411529 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp411557 : Nat.Prime 411557 := by norm_num
theorem hc1411557 : (K28Cubic.c1 : ZMod 411557) ≠ 0 := by decide
theorem hpExp411557 : ¬ 411557 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 411557 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp411563 : Nat.Prime 411563 := by norm_num
theorem hc1411563 : (K28Cubic.c1 : ZMod 411563) ≠ 0 := by decide
theorem hpExp411563 : ¬ 411563 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 411563 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp411569 : Nat.Prime 411569 := by norm_num
theorem hc1411569 : (K28Cubic.c1 : ZMod 411569) ≠ 0 := by decide
theorem hpExp411569 : ¬ 411569 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 411569 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp411577 : Nat.Prime 411577 := by norm_num
theorem hc1411577 : (K28Cubic.c1 : ZMod 411577) ≠ 0 := by decide
theorem hpExp411577 : ¬ 411577 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 411577 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp411583 : Nat.Prime 411583 := by norm_num
theorem hc1411583 : (K28Cubic.c1 : ZMod 411583) ≠ 0 := by decide
theorem hpExp411583 : ¬ 411583 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 411583 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp411611 : Nat.Prime 411611 := by norm_num
theorem hc1411611 : (K28Cubic.c1 : ZMod 411611) ≠ 0 := by decide
theorem hpExp411611 : ¬ 411611 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 411611 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp411613 : Nat.Prime 411613 := by norm_num
theorem hc1411613 : (K28Cubic.c1 : ZMod 411613) ≠ 0 := by decide
theorem hpExp411613 : ¬ 411613 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 411613 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp411617 : Nat.Prime 411617 := by norm_num
theorem hc1411617 : (K28Cubic.c1 : ZMod 411617) ≠ 0 := by decide
theorem hpExp411617 : ¬ 411617 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 411617 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp411641 : Nat.Prime 411641 := by norm_num
theorem hc1411641 : (K28Cubic.c1 : ZMod 411641) ≠ 0 := by decide
theorem hpExp411641 : ¬ 411641 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 411641 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp411667 : Nat.Prime 411667 := by norm_num
theorem hc1411667 : (K28Cubic.c1 : ZMod 411667) ≠ 0 := by decide
theorem hpExp411667 : ¬ 411667 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 411667 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp411679 : Nat.Prime 411679 := by norm_num
theorem hc1411679 : (K28Cubic.c1 : ZMod 411679) ≠ 0 := by decide
theorem hpExp411679 : ¬ 411679 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 411679 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp411683 : Nat.Prime 411683 := by norm_num
theorem hc1411683 : (K28Cubic.c1 : ZMod 411683) ≠ 0 := by decide
theorem hpExp411683 : ¬ 411683 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 411683 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp411703 : Nat.Prime 411703 := by norm_num
theorem hc1411703 : (K28Cubic.c1 : ZMod 411703) ≠ 0 := by decide
theorem hpExp411703 : ¬ 411703 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 411703 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp411709 : Nat.Prime 411709 := by norm_num
theorem hc1411709 : (K28Cubic.c1 : ZMod 411709) ≠ 0 := by decide
theorem hpExp411709 : ¬ 411709 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 411709 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp411737 : Nat.Prime 411737 := by norm_num
theorem hc1411737 : (K28Cubic.c1 : ZMod 411737) ≠ 0 := by decide
theorem hpExp411737 : ¬ 411737 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 411737 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp411739 : Nat.Prime 411739 := by norm_num
theorem hc1411739 : (K28Cubic.c1 : ZMod 411739) ≠ 0 := by decide
theorem hpExp411739 : ¬ 411739 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 411739 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp411743 : Nat.Prime 411743 := by norm_num
theorem hc1411743 : (K28Cubic.c1 : ZMod 411743) ≠ 0 := by decide
theorem hpExp411743 : ¬ 411743 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 411743 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp411751 : Nat.Prime 411751 := by norm_num
theorem hc1411751 : (K28Cubic.c1 : ZMod 411751) ≠ 0 := by decide
theorem hpExp411751 : ¬ 411751 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 411751 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp411799 : Nat.Prime 411799 := by norm_num
theorem hc1411799 : (K28Cubic.c1 : ZMod 411799) ≠ 0 := by decide
theorem hpExp411799 : ¬ 411799 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 411799 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp411809 : Nat.Prime 411809 := by norm_num
theorem hc1411809 : (K28Cubic.c1 : ZMod 411809) ≠ 0 := by decide
theorem hpExp411809 : ¬ 411809 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 411809 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp411821 : Nat.Prime 411821 := by norm_num
theorem hc1411821 : (K28Cubic.c1 : ZMod 411821) ≠ 0 := by decide
theorem hpExp411821 : ¬ 411821 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 411821 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp411823 : Nat.Prime 411823 := by norm_num
theorem hc1411823 : (K28Cubic.c1 : ZMod 411823) ≠ 0 := by decide
theorem hpExp411823 : ¬ 411823 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 411823 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp411833 : Nat.Prime 411833 := by norm_num
theorem hc1411833 : (K28Cubic.c1 : ZMod 411833) ≠ 0 := by decide
theorem hpExp411833 : ¬ 411833 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 411833 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp411883 : Nat.Prime 411883 := by norm_num
theorem hc1411883 : (K28Cubic.c1 : ZMod 411883) ≠ 0 := by decide
theorem hpExp411883 : ¬ 411883 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 411883 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp411919 : Nat.Prime 411919 := by norm_num
theorem hc1411919 : (K28Cubic.c1 : ZMod 411919) ≠ 0 := by decide
theorem hpExp411919 : ¬ 411919 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 411919 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp411923 : Nat.Prime 411923 := by norm_num
theorem hc1411923 : (K28Cubic.c1 : ZMod 411923) ≠ 0 := by decide
theorem hpExp411923 : ¬ 411923 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 411923 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp411937 : Nat.Prime 411937 := by norm_num
theorem hc1411937 : (K28Cubic.c1 : ZMod 411937) ≠ 0 := by decide
theorem hpExp411937 : ¬ 411937 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 411937 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp411941 : Nat.Prime 411941 := by norm_num
theorem hc1411941 : (K28Cubic.c1 : ZMod 411941) ≠ 0 := by decide
theorem hpExp411941 : ¬ 411941 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 411941 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp411947 : Nat.Prime 411947 := by norm_num
theorem hc1411947 : (K28Cubic.c1 : ZMod 411947) ≠ 0 := by decide
theorem hpExp411947 : ¬ 411947 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 411947 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp411991 : Nat.Prime 411991 := by norm_num
theorem hc1411991 : (K28Cubic.c1 : ZMod 411991) ≠ 0 := by decide
theorem hpExp411991 : ¬ 411991 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 411991 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp412001 : Nat.Prime 412001 := by norm_num
theorem hc1412001 : (K28Cubic.c1 : ZMod 412001) ≠ 0 := by decide
theorem hpExp412001 : ¬ 412001 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 412001 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp412007 : Nat.Prime 412007 := by norm_num
theorem hc1412007 : (K28Cubic.c1 : ZMod 412007) ≠ 0 := by decide
theorem hpExp412007 : ¬ 412007 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 412007 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp412039 : Nat.Prime 412039 := by norm_num
theorem hc1412039 : (K28Cubic.c1 : ZMod 412039) ≠ 0 := by decide
theorem hpExp412039 : ¬ 412039 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 412039 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp412067 : Nat.Prime 412067 := by norm_num
theorem hc1412067 : (K28Cubic.c1 : ZMod 412067) ≠ 0 := by decide
theorem hpExp412067 : ¬ 412067 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 412067 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp412081 : Nat.Prime 412081 := by norm_num
theorem hc1412081 : (K28Cubic.c1 : ZMod 412081) ≠ 0 := by decide
theorem hpExp412081 : ¬ 412081 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 412081 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp412109 : Nat.Prime 412109 := by norm_num
theorem hc1412109 : (K28Cubic.c1 : ZMod 412109) ≠ 0 := by decide
theorem hpExp412109 : ¬ 412109 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 412109 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp412123 : Nat.Prime 412123 := by norm_num
theorem hc1412123 : (K28Cubic.c1 : ZMod 412123) ≠ 0 := by decide
theorem hpExp412123 : ¬ 412123 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 412123 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp412127 : Nat.Prime 412127 := by norm_num
theorem hc1412127 : (K28Cubic.c1 : ZMod 412127) ≠ 0 := by decide
theorem hpExp412127 : ¬ 412127 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 412127 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp412147 : Nat.Prime 412147 := by norm_num
theorem hc1412147 : (K28Cubic.c1 : ZMod 412147) ≠ 0 := by decide
theorem hpExp412147 : ¬ 412147 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 412147 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp412171 : Nat.Prime 412171 := by norm_num
theorem hc1412171 : (K28Cubic.c1 : ZMod 412171) ≠ 0 := by decide
theorem hpExp412171 : ¬ 412171 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 412171 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp412189 : Nat.Prime 412189 := by norm_num
theorem hc1412189 : (K28Cubic.c1 : ZMod 412189) ≠ 0 := by decide
theorem hpExp412189 : ¬ 412189 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 412189 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp412193 : Nat.Prime 412193 := by norm_num
theorem hc1412193 : (K28Cubic.c1 : ZMod 412193) ≠ 0 := by decide
theorem hpExp412193 : ¬ 412193 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 412193 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp412201 : Nat.Prime 412201 := by norm_num
theorem hc1412201 : (K28Cubic.c1 : ZMod 412201) ≠ 0 := by decide
theorem hpExp412201 : ¬ 412201 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 412201 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp412213 : Nat.Prime 412213 := by norm_num
theorem hc1412213 : (K28Cubic.c1 : ZMod 412213) ≠ 0 := by decide
theorem hpExp412213 : ¬ 412213 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 412213 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp412249 : Nat.Prime 412249 := by norm_num
theorem hc1412249 : (K28Cubic.c1 : ZMod 412249) ≠ 0 := by decide
theorem hpExp412249 : ¬ 412249 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 412249 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp412253 : Nat.Prime 412253 := by norm_num
theorem hc1412253 : (K28Cubic.c1 : ZMod 412253) ≠ 0 := by decide
theorem hpExp412253 : ¬ 412253 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 412253 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp412273 : Nat.Prime 412273 := by norm_num
theorem hc1412273 : (K28Cubic.c1 : ZMod 412273) ≠ 0 := by decide
theorem hpExp412273 : ¬ 412273 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 412273 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp412289 : Nat.Prime 412289 := by norm_num
theorem hc1412289 : (K28Cubic.c1 : ZMod 412289) ≠ 0 := by decide
theorem hpExp412289 : ¬ 412289 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 412289 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp412303 : Nat.Prime 412303 := by norm_num
theorem hc1412303 : (K28Cubic.c1 : ZMod 412303) ≠ 0 := by decide
theorem hpExp412303 : ¬ 412303 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 412303 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp412333 : Nat.Prime 412333 := by norm_num
theorem hc1412333 : (K28Cubic.c1 : ZMod 412333) ≠ 0 := by decide
theorem hpExp412333 : ¬ 412333 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 412333 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp412339 : Nat.Prime 412339 := by norm_num
theorem hc1412339 : (K28Cubic.c1 : ZMod 412339) ≠ 0 := by decide
theorem hpExp412339 : ¬ 412339 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 412339 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp412343 : Nat.Prime 412343 := by norm_num
theorem hc1412343 : (K28Cubic.c1 : ZMod 412343) ≠ 0 := by decide
theorem hpExp412343 : ¬ 412343 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 412343 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp412397 : Nat.Prime 412397 := by norm_num
theorem hc1412397 : (K28Cubic.c1 : ZMod 412397) ≠ 0 := by decide
theorem hpExp412397 : ¬ 412397 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 412397 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp412457 : Nat.Prime 412457 := by norm_num
theorem hc1412457 : (K28Cubic.c1 : ZMod 412457) ≠ 0 := by decide
theorem hpExp412457 : ¬ 412457 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 412457 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp412463 : Nat.Prime 412463 := by norm_num
theorem hc1412463 : (K28Cubic.c1 : ZMod 412463) ≠ 0 := by decide
theorem hpExp412463 : ¬ 412463 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 412463 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp412487 : Nat.Prime 412487 := by norm_num
theorem hc1412487 : (K28Cubic.c1 : ZMod 412487) ≠ 0 := by decide
theorem hpExp412487 : ¬ 412487 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 412487 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp412493 : Nat.Prime 412493 := by norm_num
theorem hc1412493 : (K28Cubic.c1 : ZMod 412493) ≠ 0 := by decide
theorem hpExp412493 : ¬ 412493 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 412493 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp412537 : Nat.Prime 412537 := by norm_num
theorem hc1412537 : (K28Cubic.c1 : ZMod 412537) ≠ 0 := by decide
theorem hpExp412537 : ¬ 412537 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 412537 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp412561 : Nat.Prime 412561 := by norm_num
theorem hc1412561 : (K28Cubic.c1 : ZMod 412561) ≠ 0 := by decide
theorem hpExp412561 : ¬ 412561 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 412561 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp412567 : Nat.Prime 412567 := by norm_num
theorem hc1412567 : (K28Cubic.c1 : ZMod 412567) ≠ 0 := by decide
theorem hpExp412567 : ¬ 412567 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 412567 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp412571 : Nat.Prime 412571 := by norm_num
theorem hc1412571 : (K28Cubic.c1 : ZMod 412571) ≠ 0 := by decide
theorem hpExp412571 : ¬ 412571 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 412571 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp412589 : Nat.Prime 412589 := by norm_num
theorem hc1412589 : (K28Cubic.c1 : ZMod 412589) ≠ 0 := by decide
theorem hpExp412589 : ¬ 412589 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 412589 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp412591 : Nat.Prime 412591 := by norm_num
theorem hc1412591 : (K28Cubic.c1 : ZMod 412591) ≠ 0 := by decide
theorem hpExp412591 : ¬ 412591 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 412591 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp412603 : Nat.Prime 412603 := by norm_num
theorem hc1412603 : (K28Cubic.c1 : ZMod 412603) ≠ 0 := by decide
theorem hpExp412603 : ¬ 412603 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 412603 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp412619 : Nat.Prime 412619 := by norm_num
theorem hc1412619 : (K28Cubic.c1 : ZMod 412619) ≠ 0 := by decide
theorem hpExp412619 : ¬ 412619 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 412619 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp412627 : Nat.Prime 412627 := by norm_num
theorem hc1412627 : (K28Cubic.c1 : ZMod 412627) ≠ 0 := by decide
theorem hpExp412627 : ¬ 412627 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 412627 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp412639 : Nat.Prime 412639 := by norm_num
theorem hc1412639 : (K28Cubic.c1 : ZMod 412639) ≠ 0 := by decide
theorem hpExp412639 : ¬ 412639 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 412639 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp412651 : Nat.Prime 412651 := by norm_num
theorem hc1412651 : (K28Cubic.c1 : ZMod 412651) ≠ 0 := by decide
theorem hpExp412651 : ¬ 412651 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 412651 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp412663 : Nat.Prime 412663 := by norm_num
theorem hc1412663 : (K28Cubic.c1 : ZMod 412663) ≠ 0 := by decide
theorem hpExp412663 : ¬ 412663 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 412663 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp412667 : Nat.Prime 412667 := by norm_num
theorem hc1412667 : (K28Cubic.c1 : ZMod 412667) ≠ 0 := by decide
theorem hpExp412667 : ¬ 412667 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 412667 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp412739 : Nat.Prime 412739 := by norm_num
theorem hc1412739 : (K28Cubic.c1 : ZMod 412739) ≠ 0 := by decide
theorem hpExp412739 : ¬ 412739 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 412739 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp412771 : Nat.Prime 412771 := by norm_num
theorem hc1412771 : (K28Cubic.c1 : ZMod 412771) ≠ 0 := by decide
theorem hpExp412771 : ¬ 412771 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 412771 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp412849 : Nat.Prime 412849 := by norm_num
theorem hc1412849 : (K28Cubic.c1 : ZMod 412849) ≠ 0 := by decide
theorem hpExp412849 : ¬ 412849 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 412849 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp412859 : Nat.Prime 412859 := by norm_num
theorem hc1412859 : (K28Cubic.c1 : ZMod 412859) ≠ 0 := by decide
theorem hpExp412859 : ¬ 412859 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 412859 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp412891 : Nat.Prime 412891 := by norm_num
theorem hc1412891 : (K28Cubic.c1 : ZMod 412891) ≠ 0 := by decide
theorem hpExp412891 : ¬ 412891 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 412891 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp412901 : Nat.Prime 412901 := by norm_num
theorem hc1412901 : (K28Cubic.c1 : ZMod 412901) ≠ 0 := by decide
theorem hpExp412901 : ¬ 412901 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 412901 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp412903 : Nat.Prime 412903 := by norm_num
theorem hc1412903 : (K28Cubic.c1 : ZMod 412903) ≠ 0 := by decide
theorem hpExp412903 : ¬ 412903 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 412903 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp412939 : Nat.Prime 412939 := by norm_num
theorem hc1412939 : (K28Cubic.c1 : ZMod 412939) ≠ 0 := by decide
theorem hpExp412939 : ¬ 412939 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 412939 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp412943 : Nat.Prime 412943 := by norm_num
theorem hc1412943 : (K28Cubic.c1 : ZMod 412943) ≠ 0 := by decide
theorem hpExp412943 : ¬ 412943 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 412943 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp412949 : Nat.Prime 412949 := by norm_num
theorem hc1412949 : (K28Cubic.c1 : ZMod 412949) ≠ 0 := by decide
theorem hpExp412949 : ¬ 412949 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 412949 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp412967 : Nat.Prime 412967 := by norm_num
theorem hc1412967 : (K28Cubic.c1 : ZMod 412967) ≠ 0 := by decide
theorem hpExp412967 : ¬ 412967 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 412967 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp413009 : Nat.Prime 413009 := by norm_num
theorem hc1413009 : (K28Cubic.c1 : ZMod 413009) ≠ 0 := by decide
theorem hpExp413009 : ¬ 413009 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 413009 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp413053 : Nat.Prime 413053 := by norm_num
theorem hc1413053 : (K28Cubic.c1 : ZMod 413053) ≠ 0 := by decide
theorem hpExp413053 : ¬ 413053 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 413053 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp413069 : Nat.Prime 413069 := by norm_num
theorem hc1413069 : (K28Cubic.c1 : ZMod 413069) ≠ 0 := by decide
theorem hpExp413069 : ¬ 413069 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 413069 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp413071 : Nat.Prime 413071 := by norm_num
theorem hc1413071 : (K28Cubic.c1 : ZMod 413071) ≠ 0 := by decide
theorem hpExp413071 : ¬ 413071 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 413071 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp413087 : Nat.Prime 413087 := by norm_num
theorem hc1413087 : (K28Cubic.c1 : ZMod 413087) ≠ 0 := by decide
theorem hpExp413087 : ¬ 413087 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 413087 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp413089 : Nat.Prime 413089 := by norm_num
theorem hc1413089 : (K28Cubic.c1 : ZMod 413089) ≠ 0 := by decide
theorem hpExp413089 : ¬ 413089 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 413089 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp413093 : Nat.Prime 413093 := by norm_num
theorem hc1413093 : (K28Cubic.c1 : ZMod 413093) ≠ 0 := by decide
theorem hpExp413093 : ¬ 413093 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 413093 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp413111 : Nat.Prime 413111 := by norm_num
theorem hc1413111 : (K28Cubic.c1 : ZMod 413111) ≠ 0 := by decide
theorem hpExp413111 : ¬ 413111 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 413111 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp413113 : Nat.Prime 413113 := by norm_num
theorem hc1413113 : (K28Cubic.c1 : ZMod 413113) ≠ 0 := by decide
theorem hpExp413113 : ¬ 413113 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 413113 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp413141 : Nat.Prime 413141 := by norm_num
theorem hc1413141 : (K28Cubic.c1 : ZMod 413141) ≠ 0 := by decide
theorem hpExp413141 : ¬ 413141 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 413141 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp413159 : Nat.Prime 413159 := by norm_num
theorem hc1413159 : (K28Cubic.c1 : ZMod 413159) ≠ 0 := by decide
theorem hpExp413159 : ¬ 413159 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 413159 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp413167 : Nat.Prime 413167 := by norm_num
theorem hc1413167 : (K28Cubic.c1 : ZMod 413167) ≠ 0 := by decide
theorem hpExp413167 : ¬ 413167 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 413167 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp413183 : Nat.Prime 413183 := by norm_num
theorem hc1413183 : (K28Cubic.c1 : ZMod 413183) ≠ 0 := by decide
theorem hpExp413183 : ¬ 413183 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 413183 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp413201 : Nat.Prime 413201 := by norm_num
theorem hc1413201 : (K28Cubic.c1 : ZMod 413201) ≠ 0 := by decide
theorem hpExp413201 : ¬ 413201 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 413201 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp413207 : Nat.Prime 413207 := by norm_num
theorem hc1413207 : (K28Cubic.c1 : ZMod 413207) ≠ 0 := by decide
theorem hpExp413207 : ¬ 413207 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 413207 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp413233 : Nat.Prime 413233 := by norm_num
theorem hc1413233 : (K28Cubic.c1 : ZMod 413233) ≠ 0 := by decide
theorem hpExp413233 : ¬ 413233 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 413233 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp413251 : Nat.Prime 413251 := by norm_num
theorem hc1413251 : (K28Cubic.c1 : ZMod 413251) ≠ 0 := by decide
theorem hpExp413251 : ¬ 413251 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 413251 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp413267 : Nat.Prime 413267 := by norm_num
theorem hc1413267 : (K28Cubic.c1 : ZMod 413267) ≠ 0 := by decide
theorem hpExp413267 : ¬ 413267 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 413267 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp413293 : Nat.Prime 413293 := by norm_num
theorem hc1413293 : (K28Cubic.c1 : ZMod 413293) ≠ 0 := by decide
theorem hpExp413293 : ¬ 413293 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 413293 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp413299 : Nat.Prime 413299 := by norm_num
theorem hc1413299 : (K28Cubic.c1 : ZMod 413299) ≠ 0 := by decide
theorem hpExp413299 : ¬ 413299 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 413299 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp413353 : Nat.Prime 413353 := by norm_num
theorem hc1413353 : (K28Cubic.c1 : ZMod 413353) ≠ 0 := by decide
theorem hpExp413353 : ¬ 413353 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 413353 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp413411 : Nat.Prime 413411 := by norm_num
theorem hc1413411 : (K28Cubic.c1 : ZMod 413411) ≠ 0 := by decide
theorem hpExp413411 : ¬ 413411 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 413411 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp413417 : Nat.Prime 413417 := by norm_num
theorem hc1413417 : (K28Cubic.c1 : ZMod 413417) ≠ 0 := by decide
theorem hpExp413417 : ¬ 413417 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 413417 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp413443 : Nat.Prime 413443 := by norm_num
theorem hc1413443 : (K28Cubic.c1 : ZMod 413443) ≠ 0 := by decide
theorem hpExp413443 : ¬ 413443 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 413443 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp413477 : Nat.Prime 413477 := by norm_num
theorem hc1413477 : (K28Cubic.c1 : ZMod 413477) ≠ 0 := by decide
theorem hpExp413477 : ¬ 413477 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 413477 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp413533 : Nat.Prime 413533 := by norm_num
theorem hc1413533 : (K28Cubic.c1 : ZMod 413533) ≠ 0 := by decide
theorem hpExp413533 : ¬ 413533 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 413533 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp413537 : Nat.Prime 413537 := by norm_num
theorem hc1413537 : (K28Cubic.c1 : ZMod 413537) ≠ 0 := by decide
theorem hpExp413537 : ¬ 413537 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 413537 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp413551 : Nat.Prime 413551 := by norm_num
theorem hc1413551 : (K28Cubic.c1 : ZMod 413551) ≠ 0 := by decide
theorem hpExp413551 : ¬ 413551 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 413551 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp413579 : Nat.Prime 413579 := by norm_num
theorem hc1413579 : (K28Cubic.c1 : ZMod 413579) ≠ 0 := by decide
theorem hpExp413579 : ¬ 413579 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 413579 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp413587 : Nat.Prime 413587 := by norm_num
theorem hc1413587 : (K28Cubic.c1 : ZMod 413587) ≠ 0 := by decide
theorem hpExp413587 : ¬ 413587 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 413587 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp413629 : Nat.Prime 413629 := by norm_num
theorem hc1413629 : (K28Cubic.c1 : ZMod 413629) ≠ 0 := by decide
theorem hpExp413629 : ¬ 413629 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 413629 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp413653 : Nat.Prime 413653 := by norm_num
theorem hc1413653 : (K28Cubic.c1 : ZMod 413653) ≠ 0 := by decide
theorem hpExp413653 : ¬ 413653 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 413653 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp413683 : Nat.Prime 413683 := by norm_num
theorem hc1413683 : (K28Cubic.c1 : ZMod 413683) ≠ 0 := by decide
theorem hpExp413683 : ¬ 413683 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 413683 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp413689 : Nat.Prime 413689 := by norm_num
theorem hc1413689 : (K28Cubic.c1 : ZMod 413689) ≠ 0 := by decide
theorem hpExp413689 : ¬ 413689 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 413689 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp413711 : Nat.Prime 413711 := by norm_num
theorem hc1413711 : (K28Cubic.c1 : ZMod 413711) ≠ 0 := by decide
theorem hpExp413711 : ¬ 413711 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 413711 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp413713 : Nat.Prime 413713 := by norm_num
theorem hc1413713 : (K28Cubic.c1 : ZMod 413713) ≠ 0 := by decide
theorem hpExp413713 : ¬ 413713 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 413713 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp413719 : Nat.Prime 413719 := by norm_num
theorem hc1413719 : (K28Cubic.c1 : ZMod 413719) ≠ 0 := by decide
theorem hpExp413719 : ¬ 413719 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 413719 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp413737 : Nat.Prime 413737 := by norm_num
theorem hc1413737 : (K28Cubic.c1 : ZMod 413737) ≠ 0 := by decide
theorem hpExp413737 : ¬ 413737 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 413737 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp413759 : Nat.Prime 413759 := by norm_num
theorem hc1413759 : (K28Cubic.c1 : ZMod 413759) ≠ 0 := by decide
theorem hpExp413759 : ¬ 413759 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 413759 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block34560

/-- Raw-root certificates 34560 through 34815; original columns are stored explicitly. -/
def cert34560 : Fin 256 → RootCert := ![
  { original := ⟨34577, by norm_num⟩, p := 410519, hp := Block34560.hp410519, r := 155803, t := 136242, hrt := by decide, hc1 := Block34560.hc1410519, hpExp := Block34560.hpExp410519, ht := by decide },
  { original := ⟨34578, by norm_num⟩, p := 410519, hp := Block34560.hp410519, r := 176397, t := 247858, hrt := by decide, hc1 := Block34560.hc1410519, hpExp := Block34560.hpExp410519, ht := by decide },
  { original := ⟨34579, by norm_num⟩, p := 410551, hp := Block34560.hp410551, r := 266454, t := 152819, hrt := by decide, hc1 := Block34560.hc1410551, hpExp := Block34560.hpExp410551, ht := by decide },
  { original := ⟨34580, by norm_num⟩, p := 410587, hp := Block34560.hp410587, r := 10623, t := 98748, hrt := by decide, hc1 := Block34560.hc1410587, hpExp := Block34560.hpExp410587, ht := by decide },
  { original := ⟨34581, by norm_num⟩, p := 410587, hp := Block34560.hp410587, r := 70329, t := 248692, hrt := by decide, hc1 := Block34560.hc1410587, hpExp := Block34560.hpExp410587, ht := by decide },
  { original := ⟨34582, by norm_num⟩, p := 410587, hp := Block34560.hp410587, r := 299097, t := 63147, hrt := by decide, hc1 := Block34560.hc1410587, hpExp := Block34560.hpExp410587, ht := by decide },
  { original := ⟨34583, by norm_num⟩, p := 410617, hp := Block34560.hp410617, r := 182467, t := 16414, hrt := by decide, hc1 := Block34560.hc1410617, hpExp := Block34560.hpExp410617, ht := by decide },
  { original := ⟨34584, by norm_num⟩, p := 410621, hp := Block34560.hp410621, r := 401735, t := 113159, hrt := by decide, hc1 := Block34560.hc1410621, hpExp := Block34560.hpExp410621, ht := by decide },
  { original := ⟨34585, by norm_num⟩, p := 410623, hp := Block34560.hp410623, r := 159665, t := 125602, hrt := by decide, hc1 := Block34560.hc1410623, hpExp := Block34560.hpExp410623, ht := by decide },
  { original := ⟨34586, by norm_num⟩, p := 410629, hp := Block34560.hp410629, r := 151599, t := 260124, hrt := by decide, hc1 := Block34560.hc1410629, hpExp := Block34560.hpExp410629, ht := by decide },
  { original := ⟨34587, by norm_num⟩, p := 410651, hp := Block34560.hp410651, r := 246235, t := 402337, hrt := by decide, hc1 := Block34560.hc1410651, hpExp := Block34560.hpExp410651, ht := by decide },
  { original := ⟨34588, by norm_num⟩, p := 410687, hp := Block34560.hp410687, r := 297138, t := 36729, hrt := by decide, hc1 := Block34560.hc1410687, hpExp := Block34560.hpExp410687, ht := by decide },
  { original := ⟨34589, by norm_num⟩, p := 410731, hp := Block34560.hp410731, r := 2835, t := 208424, hrt := by decide, hc1 := Block34560.hc1410731, hpExp := Block34560.hpExp410731, ht := by decide },
  { original := ⟨34590, by norm_num⟩, p := 410749, hp := Block34560.hp410749, r := 349221, t := 256695, hrt := by decide, hc1 := Block34560.hc1410749, hpExp := Block34560.hpExp410749, ht := by decide },
  { original := ⟨34591, by norm_num⟩, p := 410759, hp := Block34560.hp410759, r := 797, t := 54800, hrt := by decide, hc1 := Block34560.hc1410759, hpExp := Block34560.hpExp410759, ht := by decide },
  { original := ⟨34592, by norm_num⟩, p := 410759, hp := Block34560.hp410759, r := 80184, t := 330857, hrt := by decide, hc1 := Block34560.hc1410759, hpExp := Block34560.hpExp410759, ht := by decide },
  { original := ⟨34593, by norm_num⟩, p := 410759, hp := Block34560.hp410759, r := 295971, t := 25102, hrt := by decide, hc1 := Block34560.hc1410759, hpExp := Block34560.hpExp410759, ht := by decide },
  { original := ⟨34594, by norm_num⟩, p := 410783, hp := Block34560.hp410783, r := 43803, t := 359260, hrt := by decide, hc1 := Block34560.hc1410783, hpExp := Block34560.hpExp410783, ht := by decide },
  { original := ⟨34595, by norm_num⟩, p := 410789, hp := Block34560.hp410789, r := 51405, t := 181629, hrt := by decide, hc1 := Block34560.hc1410789, hpExp := Block34560.hpExp410789, ht := by decide },
  { original := ⟨34596, by norm_num⟩, p := 410801, hp := Block34560.hp410801, r := 256962, t := 335, hrt := by decide, hc1 := Block34560.hc1410801, hpExp := Block34560.hpExp410801, ht := by decide },
  { original := ⟨34597, by norm_num⟩, p := 410807, hp := Block34560.hp410807, r := 39986, t := 225343, hrt := by decide, hc1 := Block34560.hc1410807, hpExp := Block34560.hpExp410807, ht := by decide },
  { original := ⟨34598, by norm_num⟩, p := 410807, hp := Block34560.hp410807, r := 155058, t := 242521, hrt := by decide, hc1 := Block34560.hc1410807, hpExp := Block34560.hpExp410807, ht := by decide },
  { original := ⟨34599, by norm_num⟩, p := 410807, hp := Block34560.hp410807, r := 379966, t := 353750, hrt := by decide, hc1 := Block34560.hc1410807, hpExp := Block34560.hpExp410807, ht := by decide },
  { original := ⟨34600, by norm_num⟩, p := 410833, hp := Block34560.hp410833, r := 130952, t := 354771, hrt := by decide, hc1 := Block34560.hc1410833, hpExp := Block34560.hpExp410833, ht := by decide },
  { original := ⟨34601, by norm_num⟩, p := 410857, hp := Block34560.hp410857, r := 363567, t := 155922, hrt := by decide, hc1 := Block34560.hc1410857, hpExp := Block34560.hpExp410857, ht := by decide },
  { original := ⟨34602, by norm_num⟩, p := 410899, hp := Block34560.hp410899, r := 105552, t := 382016, hrt := by decide, hc1 := Block34560.hc1410899, hpExp := Block34560.hpExp410899, ht := by decide },
  { original := ⟨34603, by norm_num⟩, p := 410929, hp := Block34560.hp410929, r := 283223, t := 322370, hrt := by decide, hc1 := Block34560.hc1410929, hpExp := Block34560.hpExp410929, ht := by decide },
  { original := ⟨34604, by norm_num⟩, p := 410953, hp := Block34560.hp410953, r := 323937, t := 149163, hrt := by decide, hc1 := Block34560.hc1410953, hpExp := Block34560.hpExp410953, ht := by decide },
  { original := ⟨34605, by norm_num⟩, p := 410983, hp := Block34560.hp410983, r := 205386, t := 251055, hrt := by decide, hc1 := Block34560.hc1410983, hpExp := Block34560.hpExp410983, ht := by decide },
  { original := ⟨34606, by norm_num⟩, p := 410999, hp := Block34560.hp410999, r := 100848, t := 201499, hrt := by decide, hc1 := Block34560.hc1410999, hpExp := Block34560.hpExp410999, ht := by decide },
  { original := ⟨34607, by norm_num⟩, p := 410999, hp := Block34560.hp410999, r := 283088, t := 285365, hrt := by decide, hc1 := Block34560.hc1410999, hpExp := Block34560.hpExp410999, ht := by decide },
  { original := ⟨34608, by norm_num⟩, p := 410999, hp := Block34560.hp410999, r := 332457, t := 335134, hrt := by decide, hc1 := Block34560.hc1410999, hpExp := Block34560.hpExp410999, ht := by decide },
  { original := ⟨34609, by norm_num⟩, p := 411001, hp := Block34560.hp411001, r := 28472, t := 371432, hrt := by decide, hc1 := Block34560.hc1411001, hpExp := Block34560.hpExp411001, ht := by decide },
  { original := ⟨34610, by norm_num⟩, p := 411011, hp := Block34560.hp411011, r := 274043, t := 188010, hrt := by decide, hc1 := Block34560.hc1411011, hpExp := Block34560.hpExp411011, ht := by decide },
  { original := ⟨34611, by norm_num⟩, p := 411013, hp := Block34560.hp411013, r := 407419, t := 232589, hrt := by decide, hc1 := Block34560.hc1411013, hpExp := Block34560.hpExp411013, ht := by decide },
  { original := ⟨34612, by norm_num⟩, p := 411031, hp := Block34560.hp411031, r := 44447, t := 195406, hrt := by decide, hc1 := Block34560.hc1411031, hpExp := Block34560.hpExp411031, ht := by decide },
  { original := ⟨34613, by norm_num⟩, p := 411031, hp := Block34560.hp411031, r := 342871, t := 90865, hrt := by decide, hc1 := Block34560.hc1411031, hpExp := Block34560.hpExp411031, ht := by decide },
  { original := ⟨34614, by norm_num⟩, p := 411031, hp := Block34560.hp411031, r := 349602, t := 124760, hrt := by decide, hc1 := Block34560.hc1411031, hpExp := Block34560.hpExp411031, ht := by decide },
  { original := ⟨34615, by norm_num⟩, p := 411041, hp := Block34560.hp411041, r := 84398, t := 394487, hrt := by decide, hc1 := Block34560.hc1411041, hpExp := Block34560.hpExp411041, ht := by decide },
  { original := ⟨34616, by norm_num⟩, p := 411067, hp := Block34560.hp411067, r := 225744, t := 157147, hrt := by decide, hc1 := Block34560.hc1411067, hpExp := Block34560.hpExp411067, ht := by decide },
  { original := ⟨34617, by norm_num⟩, p := 411067, hp := Block34560.hp411067, r := 283893, t := 384364, hrt := by decide, hc1 := Block34560.hc1411067, hpExp := Block34560.hpExp411067, ht := by decide },
  { original := ⟨34618, by norm_num⟩, p := 411067, hp := Block34560.hp411067, r := 289143, t := 280623, hrt := by decide, hc1 := Block34560.hc1411067, hpExp := Block34560.hpExp411067, ht := by decide },
  { original := ⟨34619, by norm_num⟩, p := 411071, hp := Block34560.hp411071, r := 97652, t := 242294, hrt := by decide, hc1 := Block34560.hc1411071, hpExp := Block34560.hpExp411071, ht := by decide },
  { original := ⟨34620, by norm_num⟩, p := 411083, hp := Block34560.hp411083, r := 93716, t := 354917, hrt := by decide, hc1 := Block34560.hc1411083, hpExp := Block34560.hpExp411083, ht := by decide },
  { original := ⟨34621, by norm_num⟩, p := 411113, hp := Block34560.hp411113, r := 248657, t := 2981, hrt := by decide, hc1 := Block34560.hc1411113, hpExp := Block34560.hpExp411113, ht := by decide },
  { original := ⟨34622, by norm_num⟩, p := 411127, hp := Block34560.hp411127, r := 242432, t := 368218, hrt := by decide, hc1 := Block34560.hc1411127, hpExp := Block34560.hpExp411127, ht := by decide },
  { original := ⟨34623, by norm_num⟩, p := 411157, hp := Block34560.hp411157, r := 408894, t := 206889, hrt := by decide, hc1 := Block34560.hc1411157, hpExp := Block34560.hpExp411157, ht := by decide },
  { original := ⟨34624, by norm_num⟩, p := 411167, hp := Block34560.hp411167, r := 9157, t := 252406, hrt := by decide, hc1 := Block34560.hc1411167, hpExp := Block34560.hpExp411167, ht := by decide },
  { original := ⟨34625, by norm_num⟩, p := 411167, hp := Block34560.hp411167, r := 216423, t := 25488, hrt := by decide, hc1 := Block34560.hc1411167, hpExp := Block34560.hpExp411167, ht := by decide },
  { original := ⟨34626, by norm_num⟩, p := 411167, hp := Block34560.hp411167, r := 236841, t := 133273, hrt := by decide, hc1 := Block34560.hc1411167, hpExp := Block34560.hpExp411167, ht := by decide },
  { original := ⟨34627, by norm_num⟩, p := 411193, hp := Block34560.hp411193, r := 385435, t := 317935, hrt := by decide, hc1 := Block34560.hc1411193, hpExp := Block34560.hpExp411193, ht := by decide },
  { original := ⟨34628, by norm_num⟩, p := 411197, hp := Block34560.hp411197, r := 105354, t := 34383, hrt := by decide, hc1 := Block34560.hc1411197, hpExp := Block34560.hpExp411197, ht := by decide },
  { original := ⟨34629, by norm_num⟩, p := 411241, hp := Block34560.hp411241, r := 171673, t := 262705, hrt := by decide, hc1 := Block34560.hc1411241, hpExp := Block34560.hpExp411241, ht := by decide },
  { original := ⟨34630, by norm_num⟩, p := 411251, hp := Block34560.hp411251, r := 167561, t := 345221, hrt := by decide, hc1 := Block34560.hc1411251, hpExp := Block34560.hpExp411251, ht := by decide },
  { original := ⟨34631, by norm_num⟩, p := 411251, hp := Block34560.hp411251, r := 244938, t := 85808, hrt := by decide, hc1 := Block34560.hc1411251, hpExp := Block34560.hpExp411251, ht := by decide },
  { original := ⟨34632, by norm_num⟩, p := 411251, hp := Block34560.hp411251, r := 286849, t := 391473, hrt := by decide, hc1 := Block34560.hc1411251, hpExp := Block34560.hpExp411251, ht := by decide },
  { original := ⟨34633, by norm_num⟩, p := 411259, hp := Block34560.hp411259, r := 237509, t := 158768, hrt := by decide, hc1 := Block34560.hc1411259, hpExp := Block34560.hpExp411259, ht := by decide },
  { original := ⟨34634, by norm_num⟩, p := 411287, hp := Block34560.hp411287, r := 305782, t := 12844, hrt := by decide, hc1 := Block34560.hc1411287, hpExp := Block34560.hpExp411287, ht := by decide },
  { original := ⟨34635, by norm_num⟩, p := 411311, hp := Block34560.hp411311, r := 8266, t := 350645, hrt := by decide, hc1 := Block34560.hc1411311, hpExp := Block34560.hpExp411311, ht := by decide },
  { original := ⟨34636, by norm_num⟩, p := 411347, hp := Block34560.hp411347, r := 62411, t := 102752, hrt := by decide, hc1 := Block34560.hc1411347, hpExp := Block34560.hpExp411347, ht := by decide },
  { original := ⟨34637, by norm_num⟩, p := 411347, hp := Block34560.hp411347, r := 200648, t := 132731, hrt := by decide, hc1 := Block34560.hc1411347, hpExp := Block34560.hpExp411347, ht := by decide },
  { original := ⟨34638, by norm_num⟩, p := 411347, hp := Block34560.hp411347, r := 372660, t := 175864, hrt := by decide, hc1 := Block34560.hc1411347, hpExp := Block34560.hpExp411347, ht := by decide },
  { original := ⟨34639, by norm_num⟩, p := 411361, hp := Block34560.hp411361, r := 226960, t := 387740, hrt := by decide, hc1 := Block34560.hc1411361, hpExp := Block34560.hpExp411361, ht := by decide },
  { original := ⟨34640, by norm_num⟩, p := 411371, hp := Block34560.hp411371, r := 149007, t := 127247, hrt := by decide, hc1 := Block34560.hc1411371, hpExp := Block34560.hpExp411371, ht := by decide },
  { original := ⟨34641, by norm_num⟩, p := 411371, hp := Block34560.hp411371, r := 208009, t := 218438, hrt := by decide, hc1 := Block34560.hc1411371, hpExp := Block34560.hpExp411371, ht := by decide },
  { original := ⟨34642, by norm_num⟩, p := 411371, hp := Block34560.hp411371, r := 258200, t := 65686, hrt := by decide, hc1 := Block34560.hc1411371, hpExp := Block34560.hpExp411371, ht := by decide },
  { original := ⟨34643, by norm_num⟩, p := 411379, hp := Block34560.hp411379, r := 268601, t := 360587, hrt := by decide, hc1 := Block34560.hc1411379, hpExp := Block34560.hpExp411379, ht := by decide },
  { original := ⟨34644, by norm_num⟩, p := 411409, hp := Block34560.hp411409, r := 296508, t := 120397, hrt := by decide, hc1 := Block34560.hc1411409, hpExp := Block34560.hpExp411409, ht := by decide },
  { original := ⟨34645, by norm_num⟩, p := 411421, hp := Block34560.hp411421, r := 405285, t := 245744, hrt := by decide, hc1 := Block34560.hc1411421, hpExp := Block34560.hpExp411421, ht := by decide },
  { original := ⟨34646, by norm_num⟩, p := 411443, hp := Block34560.hp411443, r := 77530, t := 296234, hrt := by decide, hc1 := Block34560.hc1411443, hpExp := Block34560.hpExp411443, ht := by decide },
  { original := ⟨34647, by norm_num⟩, p := 411443, hp := Block34560.hp411443, r := 143899, t := 315324, hrt := by decide, hc1 := Block34560.hc1411443, hpExp := Block34560.hpExp411443, ht := by decide },
  { original := ⟨34648, by norm_num⟩, p := 411443, hp := Block34560.hp411443, r := 170250, t := 211328, hrt := by decide, hc1 := Block34560.hc1411443, hpExp := Block34560.hpExp411443, ht := by decide },
  { original := ⟨34649, by norm_num⟩, p := 411449, hp := Block34560.hp411449, r := 160785, t := 334061, hrt := by decide, hc1 := Block34560.hc1411449, hpExp := Block34560.hpExp411449, ht := by decide },
  { original := ⟨34650, by norm_num⟩, p := 411473, hp := Block34560.hp411473, r := 18011, t := 123842, hrt := by decide, hc1 := Block34560.hc1411473, hpExp := Block34560.hpExp411473, ht := by decide },
  { original := ⟨34651, by norm_num⟩, p := 411479, hp := Block34560.hp411479, r := 263856, t := 371450, hrt := by decide, hc1 := Block34560.hc1411479, hpExp := Block34560.hpExp411479, ht := by decide },
  { original := ⟨34652, by norm_num⟩, p := 411491, hp := Block34560.hp411491, r := 316028, t := 244286, hrt := by decide, hc1 := Block34560.hc1411491, hpExp := Block34560.hpExp411491, ht := by decide },
  { original := ⟨34653, by norm_num⟩, p := 411529, hp := Block34560.hp411529, r := 407105, t := 174183, hrt := by decide, hc1 := Block34560.hc1411529, hpExp := Block34560.hpExp411529, ht := by decide },
  { original := ⟨34654, by norm_num⟩, p := 411557, hp := Block34560.hp411557, r := 388559, t := 10398, hrt := by decide, hc1 := Block34560.hc1411557, hpExp := Block34560.hpExp411557, ht := by decide },
  { original := ⟨34655, by norm_num⟩, p := 411563, hp := Block34560.hp411563, r := 260166, t := 56709, hrt := by decide, hc1 := Block34560.hc1411563, hpExp := Block34560.hpExp411563, ht := by decide },
  { original := ⟨34656, by norm_num⟩, p := 411569, hp := Block34560.hp411569, r := 36046, t := 405676, hrt := by decide, hc1 := Block34560.hc1411569, hpExp := Block34560.hpExp411569, ht := by decide },
  { original := ⟨34657, by norm_num⟩, p := 411577, hp := Block34560.hp411577, r := 223314, t := 123670, hrt := by decide, hc1 := Block34560.hc1411577, hpExp := Block34560.hpExp411577, ht := by decide },
  { original := ⟨34658, by norm_num⟩, p := 411583, hp := Block34560.hp411583, r := 69848, t := 243802, hrt := by decide, hc1 := Block34560.hc1411583, hpExp := Block34560.hpExp411583, ht := by decide },
  { original := ⟨34659, by norm_num⟩, p := 411611, hp := Block34560.hp411611, r := 217630, t := 140960, hrt := by decide, hc1 := Block34560.hc1411611, hpExp := Block34560.hpExp411611, ht := by decide },
  { original := ⟨34660, by norm_num⟩, p := 411613, hp := Block34560.hp411613, r := 289359, t := 401263, hrt := by decide, hc1 := Block34560.hc1411613, hpExp := Block34560.hpExp411613, ht := by decide },
  { original := ⟨34661, by norm_num⟩, p := 411617, hp := Block34560.hp411617, r := 327568, t := 295605, hrt := by decide, hc1 := Block34560.hc1411617, hpExp := Block34560.hpExp411617, ht := by decide },
  { original := ⟨34662, by norm_num⟩, p := 411641, hp := Block34560.hp411641, r := 244152, t := 129441, hrt := by decide, hc1 := Block34560.hc1411641, hpExp := Block34560.hpExp411641, ht := by decide },
  { original := ⟨34663, by norm_num⟩, p := 411667, hp := Block34560.hp411667, r := 67981, t := 410650, hrt := by decide, hc1 := Block34560.hc1411667, hpExp := Block34560.hpExp411667, ht := by decide },
  { original := ⟨34664, by norm_num⟩, p := 411667, hp := Block34560.hp411667, r := 146466, t := 286453, hrt := by decide, hc1 := Block34560.hc1411667, hpExp := Block34560.hpExp411667, ht := by decide },
  { original := ⟨34665, by norm_num⟩, p := 411667, hp := Block34560.hp411667, r := 334898, t := 126231, hrt := by decide, hc1 := Block34560.hc1411667, hpExp := Block34560.hpExp411667, ht := by decide },
  { original := ⟨34666, by norm_num⟩, p := 411679, hp := Block34560.hp411679, r := 159957, t := 369424, hrt := by decide, hc1 := Block34560.hc1411679, hpExp := Block34560.hpExp411679, ht := by decide },
  { original := ⟨34667, by norm_num⟩, p := 411683, hp := Block34560.hp411683, r := 376392, t := 88698, hrt := by decide, hc1 := Block34560.hc1411683, hpExp := Block34560.hpExp411683, ht := by decide },
  { original := ⟨34668, by norm_num⟩, p := 411703, hp := Block34560.hp411703, r := 158785, t := 98315, hrt := by decide, hc1 := Block34560.hc1411703, hpExp := Block34560.hpExp411703, ht := by decide },
  { original := ⟨34669, by norm_num⟩, p := 411709, hp := Block34560.hp411709, r := 288661, t := 370844, hrt := by decide, hc1 := Block34560.hc1411709, hpExp := Block34560.hpExp411709, ht := by decide },
  { original := ⟨34670, by norm_num⟩, p := 411709, hp := Block34560.hp411709, r := 288886, t := 157153, hrt := by decide, hc1 := Block34560.hc1411709, hpExp := Block34560.hpExp411709, ht := by decide },
  { original := ⟨34671, by norm_num⟩, p := 411709, hp := Block34560.hp411709, r := 389229, t := 295421, hrt := by decide, hc1 := Block34560.hc1411709, hpExp := Block34560.hpExp411709, ht := by decide },
  { original := ⟨34672, by norm_num⟩, p := 411737, hp := Block34560.hp411737, r := 244341, t := 118977, hrt := by decide, hc1 := Block34560.hc1411737, hpExp := Block34560.hpExp411737, ht := by decide },
  { original := ⟨34673, by norm_num⟩, p := 411739, hp := Block34560.hp411739, r := 233530, t := 205821, hrt := by decide, hc1 := Block34560.hc1411739, hpExp := Block34560.hpExp411739, ht := by decide },
  { original := ⟨34674, by norm_num⟩, p := 411739, hp := Block34560.hp411739, r := 263619, t := 165121, hrt := by decide, hc1 := Block34560.hc1411739, hpExp := Block34560.hpExp411739, ht := by decide },
  { original := ⟨34675, by norm_num⟩, p := 411739, hp := Block34560.hp411739, r := 327973, t := 40797, hrt := by decide, hc1 := Block34560.hc1411739, hpExp := Block34560.hpExp411739, ht := by decide },
  { original := ⟨34676, by norm_num⟩, p := 411743, hp := Block34560.hp411743, r := 96828, t := 328465, hrt := by decide, hc1 := Block34560.hc1411743, hpExp := Block34560.hpExp411743, ht := by decide },
  { original := ⟨34677, by norm_num⟩, p := 411751, hp := Block34560.hp411751, r := 310104, t := 364665, hrt := by decide, hc1 := Block34560.hc1411751, hpExp := Block34560.hpExp411751, ht := by decide },
  { original := ⟨34678, by norm_num⟩, p := 411799, hp := Block34560.hp411799, r := 325879, t := 187473, hrt := by decide, hc1 := Block34560.hc1411799, hpExp := Block34560.hpExp411799, ht := by decide },
  { original := ⟨34679, by norm_num⟩, p := 411809, hp := Block34560.hp411809, r := 274375, t := 316745, hrt := by decide, hc1 := Block34560.hc1411809, hpExp := Block34560.hpExp411809, ht := by decide },
  { original := ⟨34680, by norm_num⟩, p := 411821, hp := Block34560.hp411821, r := 21747, t := 267948, hrt := by decide, hc1 := Block34560.hc1411821, hpExp := Block34560.hpExp411821, ht := by decide },
  { original := ⟨34681, by norm_num⟩, p := 411821, hp := Block34560.hp411821, r := 26619, t := 58686, hrt := by decide, hc1 := Block34560.hc1411821, hpExp := Block34560.hpExp411821, ht := by decide },
  { original := ⟨34682, by norm_num⟩, p := 411821, hp := Block34560.hp411821, r := 340751, t := 85187, hrt := by decide, hc1 := Block34560.hc1411821, hpExp := Block34560.hpExp411821, ht := by decide },
  { original := ⟨34683, by norm_num⟩, p := 411823, hp := Block34560.hp411823, r := 326080, t := 235501, hrt := by decide, hc1 := Block34560.hc1411823, hpExp := Block34560.hpExp411823, ht := by decide },
  { original := ⟨34684, by norm_num⟩, p := 411833, hp := Block34560.hp411833, r := 172120, t := 32029, hrt := by decide, hc1 := Block34560.hc1411833, hpExp := Block34560.hpExp411833, ht := by decide },
  { original := ⟨34685, by norm_num⟩, p := 411833, hp := Block34560.hp411833, r := 206474, t := 254649, hrt := by decide, hc1 := Block34560.hc1411833, hpExp := Block34560.hpExp411833, ht := by decide },
  { original := ⟨34686, by norm_num⟩, p := 411833, hp := Block34560.hp411833, r := 218961, t := 125155, hrt := by decide, hc1 := Block34560.hc1411833, hpExp := Block34560.hpExp411833, ht := by decide },
  { original := ⟨34687, by norm_num⟩, p := 411883, hp := Block34560.hp411883, r := 88914, t := 73860, hrt := by decide, hc1 := Block34560.hc1411883, hpExp := Block34560.hpExp411883, ht := by decide },
  { original := ⟨34688, by norm_num⟩, p := 411919, hp := Block34560.hp411919, r := 96918, t := 156436, hrt := by decide, hc1 := Block34560.hc1411919, hpExp := Block34560.hpExp411919, ht := by decide },
  { original := ⟨34689, by norm_num⟩, p := 411919, hp := Block34560.hp411919, r := 107448, t := 401177, hrt := by decide, hc1 := Block34560.hc1411919, hpExp := Block34560.hpExp411919, ht := by decide },
  { original := ⟨34690, by norm_num⟩, p := 411919, hp := Block34560.hp411919, r := 407025, t := 266225, hrt := by decide, hc1 := Block34560.hc1411919, hpExp := Block34560.hpExp411919, ht := by decide },
  { original := ⟨34691, by norm_num⟩, p := 411923, hp := Block34560.hp411923, r := 177184, t := 315992, hrt := by decide, hc1 := Block34560.hc1411923, hpExp := Block34560.hpExp411923, ht := by decide },
  { original := ⟨34692, by norm_num⟩, p := 411937, hp := Block34560.hp411937, r := 90721, t := 356189, hrt := by decide, hc1 := Block34560.hc1411937, hpExp := Block34560.hpExp411937, ht := by decide },
  { original := ⟨34693, by norm_num⟩, p := 411937, hp := Block34560.hp411937, r := 216097, t := 136224, hrt := by decide, hc1 := Block34560.hc1411937, hpExp := Block34560.hpExp411937, ht := by decide },
  { original := ⟨34694, by norm_num⟩, p := 411937, hp := Block34560.hp411937, r := 323263, t := 331461, hrt := by decide, hc1 := Block34560.hc1411937, hpExp := Block34560.hpExp411937, ht := by decide },
  { original := ⟨34695, by norm_num⟩, p := 411941, hp := Block34560.hp411941, r := 355860, t := 301747, hrt := by decide, hc1 := Block34560.hc1411941, hpExp := Block34560.hpExp411941, ht := by decide },
  { original := ⟨34696, by norm_num⟩, p := 411947, hp := Block34560.hp411947, r := 299114, t := 72799, hrt := by decide, hc1 := Block34560.hc1411947, hpExp := Block34560.hpExp411947, ht := by decide },
  { original := ⟨34697, by norm_num⟩, p := 411991, hp := Block34560.hp411991, r := 291585, t := 260302, hrt := by decide, hc1 := Block34560.hc1411991, hpExp := Block34560.hpExp411991, ht := by decide },
  { original := ⟨34698, by norm_num⟩, p := 412001, hp := Block34560.hp412001, r := 219236, t := 31040, hrt := by decide, hc1 := Block34560.hc1412001, hpExp := Block34560.hpExp412001, ht := by decide },
  { original := ⟨34699, by norm_num⟩, p := 412007, hp := Block34560.hp412007, r := 247826, t := 305822, hrt := by decide, hc1 := Block34560.hc1412007, hpExp := Block34560.hpExp412007, ht := by decide },
  { original := ⟨34700, by norm_num⟩, p := 412039, hp := Block34560.hp412039, r := 50397, t := 356287, hrt := by decide, hc1 := Block34560.hc1412039, hpExp := Block34560.hpExp412039, ht := by decide },
  { original := ⟨34701, by norm_num⟩, p := 412067, hp := Block34560.hp412067, r := 196808, t := 304858, hrt := by decide, hc1 := Block34560.hc1412067, hpExp := Block34560.hpExp412067, ht := by decide },
  { original := ⟨34702, by norm_num⟩, p := 412081, hp := Block34560.hp412081, r := 200646, t := 2993, hrt := by decide, hc1 := Block34560.hc1412081, hpExp := Block34560.hpExp412081, ht := by decide },
  { original := ⟨34703, by norm_num⟩, p := 412109, hp := Block34560.hp412109, r := 177120, t := 411877, hrt := by decide, hc1 := Block34560.hc1412109, hpExp := Block34560.hpExp412109, ht := by decide },
  { original := ⟨34704, by norm_num⟩, p := 412123, hp := Block34560.hp412123, r := 322686, t := 72819, hrt := by decide, hc1 := Block34560.hc1412123, hpExp := Block34560.hpExp412123, ht := by decide },
  { original := ⟨34705, by norm_num⟩, p := 412127, hp := Block34560.hp412127, r := 279970, t := 266159, hrt := by decide, hc1 := Block34560.hc1412127, hpExp := Block34560.hpExp412127, ht := by decide },
  { original := ⟨34706, by norm_num⟩, p := 412147, hp := Block34560.hp412147, r := 126608, t := 172158, hrt := by decide, hc1 := Block34560.hc1412147, hpExp := Block34560.hpExp412147, ht := by decide },
  { original := ⟨34707, by norm_num⟩, p := 412171, hp := Block34560.hp412171, r := 181651, t := 341667, hrt := by decide, hc1 := Block34560.hc1412171, hpExp := Block34560.hpExp412171, ht := by decide },
  { original := ⟨34708, by norm_num⟩, p := 412189, hp := Block34560.hp412189, r := 314240, t := 101844, hrt := by decide, hc1 := Block34560.hc1412189, hpExp := Block34560.hpExp412189, ht := by decide },
  { original := ⟨34709, by norm_num⟩, p := 412193, hp := Block34560.hp412193, r := 25448, t := 299747, hrt := by decide, hc1 := Block34560.hc1412193, hpExp := Block34560.hpExp412193, ht := by decide },
  { original := ⟨34710, by norm_num⟩, p := 412193, hp := Block34560.hp412193, r := 164105, t := 193944, hrt := by decide, hc1 := Block34560.hc1412193, hpExp := Block34560.hpExp412193, ht := by decide },
  { original := ⟨34711, by norm_num⟩, p := 412193, hp := Block34560.hp412193, r := 374826, t := 330695, hrt := by decide, hc1 := Block34560.hc1412193, hpExp := Block34560.hpExp412193, ht := by decide },
  { original := ⟨34712, by norm_num⟩, p := 412201, hp := Block34560.hp412201, r := 258952, t := 256139, hrt := by decide, hc1 := Block34560.hc1412201, hpExp := Block34560.hpExp412201, ht := by decide },
  { original := ⟨34713, by norm_num⟩, p := 412201, hp := Block34560.hp412201, r := 273429, t := 171843, hrt := by decide, hc1 := Block34560.hc1412201, hpExp := Block34560.hpExp412201, ht := by decide },
  { original := ⟨34714, by norm_num⟩, p := 412201, hp := Block34560.hp412201, r := 318248, t := 396420, hrt := by decide, hc1 := Block34560.hc1412201, hpExp := Block34560.hpExp412201, ht := by decide },
  { original := ⟨34715, by norm_num⟩, p := 412213, hp := Block34560.hp412213, r := 292129, t := 186874, hrt := by decide, hc1 := Block34560.hc1412213, hpExp := Block34560.hpExp412213, ht := by decide },
  { original := ⟨34716, by norm_num⟩, p := 412249, hp := Block34560.hp412249, r := 58934, t := 103312, hrt := by decide, hc1 := Block34560.hc1412249, hpExp := Block34560.hpExp412249, ht := by decide },
  { original := ⟨34717, by norm_num⟩, p := 412253, hp := Block34560.hp412253, r := 92962, t := 363006, hrt := by decide, hc1 := Block34560.hc1412253, hpExp := Block34560.hpExp412253, ht := by decide },
  { original := ⟨34718, by norm_num⟩, p := 412273, hp := Block34560.hp412273, r := 59022, t := 13097, hrt := by decide, hc1 := Block34560.hc1412273, hpExp := Block34560.hpExp412273, ht := by decide },
  { original := ⟨34719, by norm_num⟩, p := 412289, hp := Block34560.hp412289, r := 267101, t := 356047, hrt := by decide, hc1 := Block34560.hc1412289, hpExp := Block34560.hpExp412289, ht := by decide },
  { original := ⟨34720, by norm_num⟩, p := 412303, hp := Block34560.hp412303, r := 127904, t := 50805, hrt := by decide, hc1 := Block34560.hc1412303, hpExp := Block34560.hpExp412303, ht := by decide },
  { original := ⟨34721, by norm_num⟩, p := 412303, hp := Block34560.hp412303, r := 251836, t := 184809, hrt := by decide, hc1 := Block34560.hc1412303, hpExp := Block34560.hpExp412303, ht := by decide },
  { original := ⟨34722, by norm_num⟩, p := 412303, hp := Block34560.hp412303, r := 281814, t := 176689, hrt := by decide, hc1 := Block34560.hc1412303, hpExp := Block34560.hpExp412303, ht := by decide },
  { original := ⟨34723, by norm_num⟩, p := 412333, hp := Block34560.hp412333, r := 244968, t := 12543, hrt := by decide, hc1 := Block34560.hc1412333, hpExp := Block34560.hpExp412333, ht := by decide },
  { original := ⟨34724, by norm_num⟩, p := 412339, hp := Block34560.hp412339, r := 1107, t := 184831, hrt := by decide, hc1 := Block34560.hc1412339, hpExp := Block34560.hpExp412339, ht := by decide },
  { original := ⟨34725, by norm_num⟩, p := 412339, hp := Block34560.hp412339, r := 64504, t := 245438, hrt := by decide, hc1 := Block34560.hc1412339, hpExp := Block34560.hpExp412339, ht := by decide },
  { original := ⟨34726, by norm_num⟩, p := 412339, hp := Block34560.hp412339, r := 83848, t := 394409, hrt := by decide, hc1 := Block34560.hc1412339, hpExp := Block34560.hpExp412339, ht := by decide },
  { original := ⟨34727, by norm_num⟩, p := 412343, hp := Block34560.hp412343, r := 110337, t := 276557, hrt := by decide, hc1 := Block34560.hc1412343, hpExp := Block34560.hpExp412343, ht := by decide },
  { original := ⟨34728, by norm_num⟩, p := 412343, hp := Block34560.hp412343, r := 263806, t := 258317, hrt := by decide, hc1 := Block34560.hc1412343, hpExp := Block34560.hpExp412343, ht := by decide },
  { original := ⟨34729, by norm_num⟩, p := 412343, hp := Block34560.hp412343, r := 376001, t := 289812, hrt := by decide, hc1 := Block34560.hc1412343, hpExp := Block34560.hpExp412343, ht := by decide },
  { original := ⟨34730, by norm_num⟩, p := 412397, hp := Block34560.hp412397, r := 82895, t := 217532, hrt := by decide, hc1 := Block34560.hc1412397, hpExp := Block34560.hpExp412397, ht := by decide },
  { original := ⟨34731, by norm_num⟩, p := 412457, hp := Block34560.hp412457, r := 54857, t := 252480, hrt := by decide, hc1 := Block34560.hc1412457, hpExp := Block34560.hpExp412457, ht := by decide },
  { original := ⟨34732, by norm_num⟩, p := 412457, hp := Block34560.hp412457, r := 215422, t := 339478, hrt := by decide, hc1 := Block34560.hc1412457, hpExp := Block34560.hpExp412457, ht := by decide },
  { original := ⟨34733, by norm_num⟩, p := 412457, hp := Block34560.hp412457, r := 256859, t := 232956, hrt := by decide, hc1 := Block34560.hc1412457, hpExp := Block34560.hpExp412457, ht := by decide },
  { original := ⟨34734, by norm_num⟩, p := 412463, hp := Block34560.hp412463, r := 109359, t := 171004, hrt := by decide, hc1 := Block34560.hc1412463, hpExp := Block34560.hpExp412463, ht := by decide },
  { original := ⟨34735, by norm_num⟩, p := 412487, hp := Block34560.hp412487, r := 171045, t := 71715, hrt := by decide, hc1 := Block34560.hc1412487, hpExp := Block34560.hpExp412487, ht := by decide },
  { original := ⟨34736, by norm_num⟩, p := 412487, hp := Block34560.hp412487, r := 322723, t := 215882, hrt := by decide, hc1 := Block34560.hc1412487, hpExp := Block34560.hpExp412487, ht := by decide },
  { original := ⟨34737, by norm_num⟩, p := 412487, hp := Block34560.hp412487, r := 395608, t := 124890, hrt := by decide, hc1 := Block34560.hc1412487, hpExp := Block34560.hpExp412487, ht := by decide },
  { original := ⟨34738, by norm_num⟩, p := 412493, hp := Block34560.hp412493, r := 252340, t := 127882, hrt := by decide, hc1 := Block34560.hc1412493, hpExp := Block34560.hpExp412493, ht := by decide },
  { original := ⟨34739, by norm_num⟩, p := 412537, hp := Block34560.hp412537, r := 322867, t := 362647, hrt := by decide, hc1 := Block34560.hc1412537, hpExp := Block34560.hpExp412537, ht := by decide },
  { original := ⟨34740, by norm_num⟩, p := 412561, hp := Block34560.hp412561, r := 349634, t := 196275, hrt := by decide, hc1 := Block34560.hc1412561, hpExp := Block34560.hpExp412561, ht := by decide },
  { original := ⟨34741, by norm_num⟩, p := 412567, hp := Block34560.hp412567, r := 213808, t := 85327, hrt := by decide, hc1 := Block34560.hc1412567, hpExp := Block34560.hpExp412567, ht := by decide },
  { original := ⟨34742, by norm_num⟩, p := 412571, hp := Block34560.hp412571, r := 54675, t := 407283, hrt := by decide, hc1 := Block34560.hc1412571, hpExp := Block34560.hpExp412571, ht := by decide },
  { original := ⟨34743, by norm_num⟩, p := 412589, hp := Block34560.hp412589, r := 98417, t := 224611, hrt := by decide, hc1 := Block34560.hc1412589, hpExp := Block34560.hpExp412589, ht := by decide },
  { original := ⟨34744, by norm_num⟩, p := 412591, hp := Block34560.hp412591, r := 105525, t := 71424, hrt := by decide, hc1 := Block34560.hc1412591, hpExp := Block34560.hpExp412591, ht := by decide },
  { original := ⟨34745, by norm_num⟩, p := 412603, hp := Block34560.hp412603, r := 7450, t := 255789, hrt := by decide, hc1 := Block34560.hc1412603, hpExp := Block34560.hpExp412603, ht := by decide },
  { original := ⟨34746, by norm_num⟩, p := 412603, hp := Block34560.hp412603, r := 240818, t := 354781, hrt := by decide, hc1 := Block34560.hc1412603, hpExp := Block34560.hpExp412603, ht := by decide },
  { original := ⟨34747, by norm_num⟩, p := 412603, hp := Block34560.hp412603, r := 347812, t := 214636, hrt := by decide, hc1 := Block34560.hc1412603, hpExp := Block34560.hpExp412603, ht := by decide },
  { original := ⟨34748, by norm_num⟩, p := 412619, hp := Block34560.hp412619, r := 10494, t := 216325, hrt := by decide, hc1 := Block34560.hc1412619, hpExp := Block34560.hpExp412619, ht := by decide },
  { original := ⟨34749, by norm_num⟩, p := 412627, hp := Block34560.hp412627, r := 51471, t := 376451, hrt := by decide, hc1 := Block34560.hc1412627, hpExp := Block34560.hpExp412627, ht := by decide },
  { original := ⟨34750, by norm_num⟩, p := 412639, hp := Block34560.hp412639, r := 33335, t := 364242, hrt := by decide, hc1 := Block34560.hc1412639, hpExp := Block34560.hpExp412639, ht := by decide },
  { original := ⟨34751, by norm_num⟩, p := 412639, hp := Block34560.hp412639, r := 57366, t := 80726, hrt := by decide, hc1 := Block34560.hc1412639, hpExp := Block34560.hpExp412639, ht := by decide },
  { original := ⟨34752, by norm_num⟩, p := 412639, hp := Block34560.hp412639, r := 300460, t := 380310, hrt := by decide, hc1 := Block34560.hc1412639, hpExp := Block34560.hpExp412639, ht := by decide },
  { original := ⟨34753, by norm_num⟩, p := 412651, hp := Block34560.hp412651, r := 39677, t := 19200, hrt := by decide, hc1 := Block34560.hc1412651, hpExp := Block34560.hpExp412651, ht := by decide },
  { original := ⟨34754, by norm_num⟩, p := 412663, hp := Block34560.hp412663, r := 168932, t := 302328, hrt := by decide, hc1 := Block34560.hc1412663, hpExp := Block34560.hpExp412663, ht := by decide },
  { original := ⟨34755, by norm_num⟩, p := 412667, hp := Block34560.hp412667, r := 35312, t := 274398, hrt := by decide, hc1 := Block34560.hc1412667, hpExp := Block34560.hpExp412667, ht := by decide },
  { original := ⟨34756, by norm_num⟩, p := 412667, hp := Block34560.hp412667, r := 40248, t := 394099, hrt := by decide, hc1 := Block34560.hc1412667, hpExp := Block34560.hpExp412667, ht := by decide },
  { original := ⟨34757, by norm_num⟩, p := 412667, hp := Block34560.hp412667, r := 115948, t := 156837, hrt := by decide, hc1 := Block34560.hc1412667, hpExp := Block34560.hpExp412667, ht := by decide },
  { original := ⟨34758, by norm_num⟩, p := 412739, hp := Block34560.hp412739, r := 372228, t := 301480, hrt := by decide, hc1 := Block34560.hc1412739, hpExp := Block34560.hpExp412739, ht := by decide },
  { original := ⟨34759, by norm_num⟩, p := 412771, hp := Block34560.hp412771, r := 28428, t := 140081, hrt := by decide, hc1 := Block34560.hc1412771, hpExp := Block34560.hpExp412771, ht := by decide },
  { original := ⟨34760, by norm_num⟩, p := 412849, hp := Block34560.hp412849, r := 321991, t := 17127, hrt := by decide, hc1 := Block34560.hc1412849, hpExp := Block34560.hpExp412849, ht := by decide },
  { original := ⟨34761, by norm_num⟩, p := 412859, hp := Block34560.hp412859, r := 227607, t := 189600, hrt := by decide, hc1 := Block34560.hc1412859, hpExp := Block34560.hpExp412859, ht := by decide },
  { original := ⟨34762, by norm_num⟩, p := 412891, hp := Block34560.hp412891, r := 142292, t := 316412, hrt := by decide, hc1 := Block34560.hc1412891, hpExp := Block34560.hpExp412891, ht := by decide },
  { original := ⟨34763, by norm_num⟩, p := 412901, hp := Block34560.hp412901, r := 231275, t := 298145, hrt := by decide, hc1 := Block34560.hc1412901, hpExp := Block34560.hpExp412901, ht := by decide },
  { original := ⟨34764, by norm_num⟩, p := 412903, hp := Block34560.hp412903, r := 323820, t := 323673, hrt := by decide, hc1 := Block34560.hc1412903, hpExp := Block34560.hpExp412903, ht := by decide },
  { original := ⟨34765, by norm_num⟩, p := 412939, hp := Block34560.hp412939, r := 56142, t := 393427, hrt := by decide, hc1 := Block34560.hc1412939, hpExp := Block34560.hpExp412939, ht := by decide },
  { original := ⟨34766, by norm_num⟩, p := 412943, hp := Block34560.hp412943, r := 101682, t := 241625, hrt := by decide, hc1 := Block34560.hc1412943, hpExp := Block34560.hpExp412943, ht := by decide },
  { original := ⟨34767, by norm_num⟩, p := 412943, hp := Block34560.hp412943, r := 310491, t := 319916, hrt := by decide, hc1 := Block34560.hc1412943, hpExp := Block34560.hpExp412943, ht := by decide },
  { original := ⟨34768, by norm_num⟩, p := 412943, hp := Block34560.hp412943, r := 402952, t := 264345, hrt := by decide, hc1 := Block34560.hc1412943, hpExp := Block34560.hpExp412943, ht := by decide },
  { original := ⟨34769, by norm_num⟩, p := 412949, hp := Block34560.hp412949, r := 242126, t := 110191, hrt := by decide, hc1 := Block34560.hc1412949, hpExp := Block34560.hpExp412949, ht := by decide },
  { original := ⟨34770, by norm_num⟩, p := 412967, hp := Block34560.hp412967, r := 102456, t := 117579, hrt := by decide, hc1 := Block34560.hc1412967, hpExp := Block34560.hpExp412967, ht := by decide },
  { original := ⟨34771, by norm_num⟩, p := 413009, hp := Block34560.hp413009, r := 19155, t := 309103, hrt := by decide, hc1 := Block34560.hc1413009, hpExp := Block34560.hpExp413009, ht := by decide },
  { original := ⟨34772, by norm_num⟩, p := 413053, hp := Block34560.hp413053, r := 15683, t := 43405, hrt := by decide, hc1 := Block34560.hc1413053, hpExp := Block34560.hpExp413053, ht := by decide },
  { original := ⟨34773, by norm_num⟩, p := 413053, hp := Block34560.hp413053, r := 82002, t := 44091, hrt := by decide, hc1 := Block34560.hc1413053, hpExp := Block34560.hpExp413053, ht := by decide },
  { original := ⟨34774, by norm_num⟩, p := 413053, hp := Block34560.hp413053, r := 229908, t := 325557, hrt := by decide, hc1 := Block34560.hc1413053, hpExp := Block34560.hpExp413053, ht := by decide },
  { original := ⟨34775, by norm_num⟩, p := 413069, hp := Block34560.hp413069, r := 408151, t := 261839, hrt := by decide, hc1 := Block34560.hc1413069, hpExp := Block34560.hpExp413069, ht := by decide },
  { original := ⟨34776, by norm_num⟩, p := 413071, hp := Block34560.hp413071, r := 43405, t := 52524, hrt := by decide, hc1 := Block34560.hc1413071, hpExp := Block34560.hpExp413071, ht := by decide },
  { original := ⟨34777, by norm_num⟩, p := 413087, hp := Block34560.hp413087, r := 210496, t := 184664, hrt := by decide, hc1 := Block34560.hc1413087, hpExp := Block34560.hpExp413087, ht := by decide },
  { original := ⟨34778, by norm_num⟩, p := 413087, hp := Block34560.hp413087, r := 211526, t := 353693, hrt := by decide, hc1 := Block34560.hc1413087, hpExp := Block34560.hpExp413087, ht := by decide },
  { original := ⟨34779, by norm_num⟩, p := 413087, hp := Block34560.hp413087, r := 390943, t := 287817, hrt := by decide, hc1 := Block34560.hc1413087, hpExp := Block34560.hpExp413087, ht := by decide },
  { original := ⟨34780, by norm_num⟩, p := 413089, hp := Block34560.hp413089, r := 399410, t := 330746, hrt := by decide, hc1 := Block34560.hc1413089, hpExp := Block34560.hpExp413089, ht := by decide },
  { original := ⟨34781, by norm_num⟩, p := 413093, hp := Block34560.hp413093, r := 118902, t := 57145, hrt := by decide, hc1 := Block34560.hc1413093, hpExp := Block34560.hpExp413093, ht := by decide },
  { original := ⟨34782, by norm_num⟩, p := 413111, hp := Block34560.hp413111, r := 177057, t := 102517, hrt := by decide, hc1 := Block34560.hc1413111, hpExp := Block34560.hpExp413111, ht := by decide },
  { original := ⟨34783, by norm_num⟩, p := 413111, hp := Block34560.hp413111, r := 197120, t := 334819, hrt := by decide, hc1 := Block34560.hc1413111, hpExp := Block34560.hpExp413111, ht := by decide },
  { original := ⟨34784, by norm_num⟩, p := 413111, hp := Block34560.hp413111, r := 233307, t := 388886, hrt := by decide, hc1 := Block34560.hc1413111, hpExp := Block34560.hpExp413111, ht := by decide },
  { original := ⟨34785, by norm_num⟩, p := 413113, hp := Block34560.hp413113, r := 26907, t := 411045, hrt := by decide, hc1 := Block34560.hc1413113, hpExp := Block34560.hpExp413113, ht := by decide },
  { original := ⟨34786, by norm_num⟩, p := 413141, hp := Block34560.hp413141, r := 102286, t := 290436, hrt := by decide, hc1 := Block34560.hc1413141, hpExp := Block34560.hpExp413141, ht := by decide },
  { original := ⟨34787, by norm_num⟩, p := 413159, hp := Block34560.hp413159, r := 6144, t := 347876, hrt := by decide, hc1 := Block34560.hc1413159, hpExp := Block34560.hpExp413159, ht := by decide },
  { original := ⟨34788, by norm_num⟩, p := 413167, hp := Block34560.hp413167, r := 236359, t := 53837, hrt := by decide, hc1 := Block34560.hc1413167, hpExp := Block34560.hpExp413167, ht := by decide },
  { original := ⟨34789, by norm_num⟩, p := 413183, hp := Block34560.hp413183, r := 189709, t := 95920, hrt := by decide, hc1 := Block34560.hc1413183, hpExp := Block34560.hpExp413183, ht := by decide },
  { original := ⟨34790, by norm_num⟩, p := 413183, hp := Block34560.hp413183, r := 236469, t := 293040, hrt := by decide, hc1 := Block34560.hc1413183, hpExp := Block34560.hpExp413183, ht := by decide },
  { original := ⟨34791, by norm_num⟩, p := 413183, hp := Block34560.hp413183, r := 384575, t := 24223, hrt := by decide, hc1 := Block34560.hc1413183, hpExp := Block34560.hpExp413183, ht := by decide },
  { original := ⟨34792, by norm_num⟩, p := 413201, hp := Block34560.hp413201, r := 366396, t := 370630, hrt := by decide, hc1 := Block34560.hc1413201, hpExp := Block34560.hpExp413201, ht := by decide },
  { original := ⟨34793, by norm_num⟩, p := 413207, hp := Block34560.hp413207, r := 201191, t := 307944, hrt := by decide, hc1 := Block34560.hc1413207, hpExp := Block34560.hpExp413207, ht := by decide },
  { original := ⟨34794, by norm_num⟩, p := 413233, hp := Block34560.hp413233, r := 340236, t := 303106, hrt := by decide, hc1 := Block34560.hc1413233, hpExp := Block34560.hpExp413233, ht := by decide },
  { original := ⟨34795, by norm_num⟩, p := 413251, hp := Block34560.hp413251, r := 237186, t := 384194, hrt := by decide, hc1 := Block34560.hc1413251, hpExp := Block34560.hpExp413251, ht := by decide },
  { original := ⟨34796, by norm_num⟩, p := 413251, hp := Block34560.hp413251, r := 296291, t := 134725, hrt := by decide, hc1 := Block34560.hc1413251, hpExp := Block34560.hpExp413251, ht := by decide },
  { original := ⟨34797, by norm_num⟩, p := 413251, hp := Block34560.hp413251, r := 338062, t := 307583, hrt := by decide, hc1 := Block34560.hc1413251, hpExp := Block34560.hpExp413251, ht := by decide },
  { original := ⟨34798, by norm_num⟩, p := 413267, hp := Block34560.hp413267, r := 65146, t := 222074, hrt := by decide, hc1 := Block34560.hc1413267, hpExp := Block34560.hpExp413267, ht := by decide },
  { original := ⟨34799, by norm_num⟩, p := 413267, hp := Block34560.hp413267, r := 173226, t := 288239, hrt := by decide, hc1 := Block34560.hc1413267, hpExp := Block34560.hpExp413267, ht := by decide },
  { original := ⟨34800, by norm_num⟩, p := 413267, hp := Block34560.hp413267, r := 325866, t := 316221, hrt := by decide, hc1 := Block34560.hc1413267, hpExp := Block34560.hpExp413267, ht := by decide },
  { original := ⟨34801, by norm_num⟩, p := 413293, hp := Block34560.hp413293, r := 241597, t := 287441, hrt := by decide, hc1 := Block34560.hc1413293, hpExp := Block34560.hpExp413293, ht := by decide },
  { original := ⟨34802, by norm_num⟩, p := 413299, hp := Block34560.hp413299, r := 55532, t := 128155, hrt := by decide, hc1 := Block34560.hc1413299, hpExp := Block34560.hpExp413299, ht := by decide },
  { original := ⟨34803, by norm_num⟩, p := 413353, hp := Block34560.hp413353, r := 269463, t := 213196, hrt := by decide, hc1 := Block34560.hc1413353, hpExp := Block34560.hpExp413353, ht := by decide },
  { original := ⟨34804, by norm_num⟩, p := 413411, hp := Block34560.hp413411, r := 412149, t := 86827, hrt := by decide, hc1 := Block34560.hc1413411, hpExp := Block34560.hpExp413411, ht := by decide },
  { original := ⟨34805, by norm_num⟩, p := 413417, hp := Block34560.hp413417, r := 208924, t := 265137, hrt := by decide, hc1 := Block34560.hc1413417, hpExp := Block34560.hpExp413417, ht := by decide },
  { original := ⟨34806, by norm_num⟩, p := 413443, hp := Block34560.hp413443, r := 328562, t := 393102, hrt := by decide, hc1 := Block34560.hc1413443, hpExp := Block34560.hpExp413443, ht := by decide },
  { original := ⟨34807, by norm_num⟩, p := 413477, hp := Block34560.hp413477, r := 211215, t := 258481, hrt := by decide, hc1 := Block34560.hc1413477, hpExp := Block34560.hpExp413477, ht := by decide },
  { original := ⟨34808, by norm_num⟩, p := 413477, hp := Block34560.hp413477, r := 253820, t := 16918, hrt := by decide, hc1 := Block34560.hc1413477, hpExp := Block34560.hpExp413477, ht := by decide },
  { original := ⟨34809, by norm_num⟩, p := 413477, hp := Block34560.hp413477, r := 410891, t := 138078, hrt := by decide, hc1 := Block34560.hc1413477, hpExp := Block34560.hpExp413477, ht := by decide },
  { original := ⟨34810, by norm_num⟩, p := 413533, hp := Block34560.hp413533, r := 263194, t := 31865, hrt := by decide, hc1 := Block34560.hc1413533, hpExp := Block34560.hpExp413533, ht := by decide },
  { original := ⟨34811, by norm_num⟩, p := 413537, hp := Block34560.hp413537, r := 334335, t := 348016, hrt := by decide, hc1 := Block34560.hc1413537, hpExp := Block34560.hpExp413537, ht := by decide },
  { original := ⟨34812, by norm_num⟩, p := 413551, hp := Block34560.hp413551, r := 97842, t := 103073, hrt := by decide, hc1 := Block34560.hc1413551, hpExp := Block34560.hpExp413551, ht := by decide },
  { original := ⟨34813, by norm_num⟩, p := 413579, hp := Block34560.hp413579, r := 157214, t := 383007, hrt := by decide, hc1 := Block34560.hc1413579, hpExp := Block34560.hpExp413579, ht := by decide },
  { original := ⟨34814, by norm_num⟩, p := 413587, hp := Block34560.hp413587, r := 142074, t := 113873, hrt := by decide, hc1 := Block34560.hc1413587, hpExp := Block34560.hpExp413587, ht := by decide },
  { original := ⟨34815, by norm_num⟩, p := 413587, hp := Block34560.hp413587, r := 184295, t := 76156, hrt := by decide, hc1 := Block34560.hc1413587, hpExp := Block34560.hpExp413587, ht := by decide },
  { original := ⟨34816, by norm_num⟩, p := 413587, hp := Block34560.hp413587, r := 312586, t := 223558, hrt := by decide, hc1 := Block34560.hc1413587, hpExp := Block34560.hpExp413587, ht := by decide },
  { original := ⟨34817, by norm_num⟩, p := 413629, hp := Block34560.hp413629, r := 31407, t := 284391, hrt := by decide, hc1 := Block34560.hc1413629, hpExp := Block34560.hpExp413629, ht := by decide },
  { original := ⟨34818, by norm_num⟩, p := 413653, hp := Block34560.hp413653, r := 101997, t := 320920, hrt := by decide, hc1 := Block34560.hc1413653, hpExp := Block34560.hpExp413653, ht := by decide },
  { original := ⟨34819, by norm_num⟩, p := 413683, hp := Block34560.hp413683, r := 45777, t := 86493, hrt := by decide, hc1 := Block34560.hc1413683, hpExp := Block34560.hpExp413683, ht := by decide },
  { original := ⟨34820, by norm_num⟩, p := 413683, hp := Block34560.hp413683, r := 224595, t := 209691, hrt := by decide, hc1 := Block34560.hc1413683, hpExp := Block34560.hpExp413683, ht := by decide },
  { original := ⟨34821, by norm_num⟩, p := 413683, hp := Block34560.hp413683, r := 275491, t := 117499, hrt := by decide, hc1 := Block34560.hc1413683, hpExp := Block34560.hpExp413683, ht := by decide },
  { original := ⟨34822, by norm_num⟩, p := 413689, hp := Block34560.hp413689, r := 93495, t := 8831, hrt := by decide, hc1 := Block34560.hc1413689, hpExp := Block34560.hpExp413689, ht := by decide },
  { original := ⟨34823, by norm_num⟩, p := 413711, hp := Block34560.hp413711, r := 39332, t := 405065, hrt := by decide, hc1 := Block34560.hc1413711, hpExp := Block34560.hpExp413711, ht := by decide },
  { original := ⟨34824, by norm_num⟩, p := 413711, hp := Block34560.hp413711, r := 197453, t := 222154, hrt := by decide, hc1 := Block34560.hc1413711, hpExp := Block34560.hpExp413711, ht := by decide },
  { original := ⟨34825, by norm_num⟩, p := 413711, hp := Block34560.hp413711, r := 292046, t := 200203, hrt := by decide, hc1 := Block34560.hc1413711, hpExp := Block34560.hpExp413711, ht := by decide },
  { original := ⟨34826, by norm_num⟩, p := 413713, hp := Block34560.hp413713, r := 186033, t := 91453, hrt := by decide, hc1 := Block34560.hc1413713, hpExp := Block34560.hpExp413713, ht := by decide },
  { original := ⟨34827, by norm_num⟩, p := 413713, hp := Block34560.hp413713, r := 279994, t := 271202, hrt := by decide, hc1 := Block34560.hc1413713, hpExp := Block34560.hpExp413713, ht := by decide },
  { original := ⟨34828, by norm_num⟩, p := 413713, hp := Block34560.hp413713, r := 349555, t := 51058, hrt := by decide, hc1 := Block34560.hc1413713, hpExp := Block34560.hpExp413713, ht := by decide },
  { original := ⟨34829, by norm_num⟩, p := 413719, hp := Block34560.hp413719, r := 28714, t := 10775, hrt := by decide, hc1 := Block34560.hc1413719, hpExp := Block34560.hpExp413719, ht := by decide },
  { original := ⟨34830, by norm_num⟩, p := 413737, hp := Block34560.hp413737, r := 334217, t := 124799, hrt := by decide, hc1 := Block34560.hc1413737, hpExp := Block34560.hpExp413737, ht := by decide },
  { original := ⟨34831, by norm_num⟩, p := 413759, hp := Block34560.hp413759, r := 197990, t := 248952, hrt := by decide, hc1 := Block34560.hc1413759, hpExp := Block34560.hpExp413759, ht := by decide },
  { original := ⟨34832, by norm_num⟩, p := 413759, hp := Block34560.hp413759, r := 214442, t := 68773, hrt := by decide, hc1 := Block34560.hc1413759, hpExp := Block34560.hpExp413759, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime34560 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert34560 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert34560_original : CertSeq 34560 cert34560 := by intro i; fin_cases i <;> rfl

theorem cert34560_rawRoot (i : Fin 256) : rawEval (cert34560 i).p (cert34560 i).r = 0 := by
  exact cert_rawRoot (cert34560 i)

@[simp] theorem prime34560_absNorm (i : Fin 256) :
    (prime34560 i).asIdeal.absNorm = (cert34560 i).p := by
  simp [prime34560]

@[simp] theorem prime34560_inertiaDeg (i : Fin 256) :
    (prime34560 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime34560]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert34560_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert34560_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime34560_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime34560_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
