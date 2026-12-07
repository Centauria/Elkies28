import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block76800
theorem hp977507 : Nat.Prime 977507 := by norm_num
theorem hc1977507 : (K28Cubic.c1 : ZMod 977507) ≠ 0 := by decide
theorem hpExp977507 : ¬ 977507 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 977507 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp977513 : Nat.Prime 977513 := by norm_num
theorem hc1977513 : (K28Cubic.c1 : ZMod 977513) ≠ 0 := by decide
theorem hpExp977513 : ¬ 977513 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 977513 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp977521 : Nat.Prime 977521 := by norm_num
theorem hc1977521 : (K28Cubic.c1 : ZMod 977521) ≠ 0 := by decide
theorem hpExp977521 : ¬ 977521 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 977521 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp977567 : Nat.Prime 977567 := by norm_num
theorem hc1977567 : (K28Cubic.c1 : ZMod 977567) ≠ 0 := by decide
theorem hpExp977567 : ¬ 977567 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 977567 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp977593 : Nat.Prime 977593 := by norm_num
theorem hc1977593 : (K28Cubic.c1 : ZMod 977593) ≠ 0 := by decide
theorem hpExp977593 : ¬ 977593 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 977593 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp977611 : Nat.Prime 977611 := by norm_num
theorem hc1977611 : (K28Cubic.c1 : ZMod 977611) ≠ 0 := by decide
theorem hpExp977611 : ¬ 977611 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 977611 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp977629 : Nat.Prime 977629 := by norm_num
theorem hc1977629 : (K28Cubic.c1 : ZMod 977629) ≠ 0 := by decide
theorem hpExp977629 : ¬ 977629 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 977629 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp977681 : Nat.Prime 977681 := by norm_num
theorem hc1977681 : (K28Cubic.c1 : ZMod 977681) ≠ 0 := by decide
theorem hpExp977681 : ¬ 977681 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 977681 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp977719 : Nat.Prime 977719 := by norm_num
theorem hc1977719 : (K28Cubic.c1 : ZMod 977719) ≠ 0 := by decide
theorem hpExp977719 : ¬ 977719 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 977719 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp977723 : Nat.Prime 977723 := by norm_num
theorem hc1977723 : (K28Cubic.c1 : ZMod 977723) ≠ 0 := by decide
theorem hpExp977723 : ¬ 977723 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 977723 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp977747 : Nat.Prime 977747 := by norm_num
theorem hc1977747 : (K28Cubic.c1 : ZMod 977747) ≠ 0 := by decide
theorem hpExp977747 : ¬ 977747 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 977747 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp977761 : Nat.Prime 977761 := by norm_num
theorem hc1977761 : (K28Cubic.c1 : ZMod 977761) ≠ 0 := by decide
theorem hpExp977761 : ¬ 977761 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 977761 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp977791 : Nat.Prime 977791 := by norm_num
theorem hc1977791 : (K28Cubic.c1 : ZMod 977791) ≠ 0 := by decide
theorem hpExp977791 : ¬ 977791 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 977791 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp977803 : Nat.Prime 977803 := by norm_num
theorem hc1977803 : (K28Cubic.c1 : ZMod 977803) ≠ 0 := by decide
theorem hpExp977803 : ¬ 977803 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 977803 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp977813 : Nat.Prime 977813 := by norm_num
theorem hc1977813 : (K28Cubic.c1 : ZMod 977813) ≠ 0 := by decide
theorem hpExp977813 : ¬ 977813 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 977813 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp977831 : Nat.Prime 977831 := by norm_num
theorem hc1977831 : (K28Cubic.c1 : ZMod 977831) ≠ 0 := by decide
theorem hpExp977831 : ¬ 977831 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 977831 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp977849 : Nat.Prime 977849 := by norm_num
theorem hc1977849 : (K28Cubic.c1 : ZMod 977849) ≠ 0 := by decide
theorem hpExp977849 : ¬ 977849 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 977849 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp977861 : Nat.Prime 977861 := by norm_num
theorem hc1977861 : (K28Cubic.c1 : ZMod 977861) ≠ 0 := by decide
theorem hpExp977861 : ¬ 977861 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 977861 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp977881 : Nat.Prime 977881 := by norm_num
theorem hc1977881 : (K28Cubic.c1 : ZMod 977881) ≠ 0 := by decide
theorem hpExp977881 : ¬ 977881 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 977881 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp977897 : Nat.Prime 977897 := by norm_num
theorem hc1977897 : (K28Cubic.c1 : ZMod 977897) ≠ 0 := by decide
theorem hpExp977897 : ¬ 977897 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 977897 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp977971 : Nat.Prime 977971 := by norm_num
theorem hc1977971 : (K28Cubic.c1 : ZMod 977971) ≠ 0 := by decide
theorem hpExp977971 : ¬ 977971 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 977971 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp978001 : Nat.Prime 978001 := by norm_num
theorem hc1978001 : (K28Cubic.c1 : ZMod 978001) ≠ 0 := by decide
theorem hpExp978001 : ¬ 978001 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 978001 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp978017 : Nat.Prime 978017 := by norm_num
theorem hc1978017 : (K28Cubic.c1 : ZMod 978017) ≠ 0 := by decide
theorem hpExp978017 : ¬ 978017 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 978017 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp978031 : Nat.Prime 978031 := by norm_num
theorem hc1978031 : (K28Cubic.c1 : ZMod 978031) ≠ 0 := by decide
theorem hpExp978031 : ¬ 978031 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 978031 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp978037 : Nat.Prime 978037 := by norm_num
theorem hc1978037 : (K28Cubic.c1 : ZMod 978037) ≠ 0 := by decide
theorem hpExp978037 : ¬ 978037 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 978037 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp978049 : Nat.Prime 978049 := by norm_num
theorem hc1978049 : (K28Cubic.c1 : ZMod 978049) ≠ 0 := by decide
theorem hpExp978049 : ¬ 978049 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 978049 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp978053 : Nat.Prime 978053 := by norm_num
theorem hc1978053 : (K28Cubic.c1 : ZMod 978053) ≠ 0 := by decide
theorem hpExp978053 : ¬ 978053 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 978053 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp978073 : Nat.Prime 978073 := by norm_num
theorem hc1978073 : (K28Cubic.c1 : ZMod 978073) ≠ 0 := by decide
theorem hpExp978073 : ¬ 978073 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 978073 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp978113 : Nat.Prime 978113 := by norm_num
theorem hc1978113 : (K28Cubic.c1 : ZMod 978113) ≠ 0 := by decide
theorem hpExp978113 : ¬ 978113 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 978113 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp978151 : Nat.Prime 978151 := by norm_num
theorem hc1978151 : (K28Cubic.c1 : ZMod 978151) ≠ 0 := by decide
theorem hpExp978151 : ¬ 978151 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 978151 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp978157 : Nat.Prime 978157 := by norm_num
theorem hc1978157 : (K28Cubic.c1 : ZMod 978157) ≠ 0 := by decide
theorem hpExp978157 : ¬ 978157 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 978157 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp978179 : Nat.Prime 978179 := by norm_num
theorem hc1978179 : (K28Cubic.c1 : ZMod 978179) ≠ 0 := by decide
theorem hpExp978179 : ¬ 978179 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 978179 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp978181 : Nat.Prime 978181 := by norm_num
theorem hc1978181 : (K28Cubic.c1 : ZMod 978181) ≠ 0 := by decide
theorem hpExp978181 : ¬ 978181 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 978181 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp978209 : Nat.Prime 978209 := by norm_num
theorem hc1978209 : (K28Cubic.c1 : ZMod 978209) ≠ 0 := by decide
theorem hpExp978209 : ¬ 978209 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 978209 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp978217 : Nat.Prime 978217 := by norm_num
theorem hc1978217 : (K28Cubic.c1 : ZMod 978217) ≠ 0 := by decide
theorem hpExp978217 : ¬ 978217 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 978217 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp978223 : Nat.Prime 978223 := by norm_num
theorem hc1978223 : (K28Cubic.c1 : ZMod 978223) ≠ 0 := by decide
theorem hpExp978223 : ¬ 978223 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 978223 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp978233 : Nat.Prime 978233 := by norm_num
theorem hc1978233 : (K28Cubic.c1 : ZMod 978233) ≠ 0 := by decide
theorem hpExp978233 : ¬ 978233 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 978233 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp978239 : Nat.Prime 978239 := by norm_num
theorem hc1978239 : (K28Cubic.c1 : ZMod 978239) ≠ 0 := by decide
theorem hpExp978239 : ¬ 978239 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 978239 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp978269 : Nat.Prime 978269 := by norm_num
theorem hc1978269 : (K28Cubic.c1 : ZMod 978269) ≠ 0 := by decide
theorem hpExp978269 : ¬ 978269 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 978269 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp978277 : Nat.Prime 978277 := by norm_num
theorem hc1978277 : (K28Cubic.c1 : ZMod 978277) ≠ 0 := by decide
theorem hpExp978277 : ¬ 978277 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 978277 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp978283 : Nat.Prime 978283 := by norm_num
theorem hc1978283 : (K28Cubic.c1 : ZMod 978283) ≠ 0 := by decide
theorem hpExp978283 : ¬ 978283 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 978283 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp978287 : Nat.Prime 978287 := by norm_num
theorem hc1978287 : (K28Cubic.c1 : ZMod 978287) ≠ 0 := by decide
theorem hpExp978287 : ¬ 978287 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 978287 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp978323 : Nat.Prime 978323 := by norm_num
theorem hc1978323 : (K28Cubic.c1 : ZMod 978323) ≠ 0 := by decide
theorem hpExp978323 : ¬ 978323 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 978323 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp978337 : Nat.Prime 978337 := by norm_num
theorem hc1978337 : (K28Cubic.c1 : ZMod 978337) ≠ 0 := by decide
theorem hpExp978337 : ¬ 978337 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 978337 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp978349 : Nat.Prime 978349 := by norm_num
theorem hc1978349 : (K28Cubic.c1 : ZMod 978349) ≠ 0 := by decide
theorem hpExp978349 : ¬ 978349 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 978349 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp978389 : Nat.Prime 978389 := by norm_num
theorem hc1978389 : (K28Cubic.c1 : ZMod 978389) ≠ 0 := by decide
theorem hpExp978389 : ¬ 978389 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 978389 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp978403 : Nat.Prime 978403 := by norm_num
theorem hc1978403 : (K28Cubic.c1 : ZMod 978403) ≠ 0 := by decide
theorem hpExp978403 : ¬ 978403 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 978403 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp978413 : Nat.Prime 978413 := by norm_num
theorem hc1978413 : (K28Cubic.c1 : ZMod 978413) ≠ 0 := by decide
theorem hpExp978413 : ¬ 978413 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 978413 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp978427 : Nat.Prime 978427 := by norm_num
theorem hc1978427 : (K28Cubic.c1 : ZMod 978427) ≠ 0 := by decide
theorem hpExp978427 : ¬ 978427 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 978427 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp978449 : Nat.Prime 978449 := by norm_num
theorem hc1978449 : (K28Cubic.c1 : ZMod 978449) ≠ 0 := by decide
theorem hpExp978449 : ¬ 978449 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 978449 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp978457 : Nat.Prime 978457 := by norm_num
theorem hc1978457 : (K28Cubic.c1 : ZMod 978457) ≠ 0 := by decide
theorem hpExp978457 : ¬ 978457 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 978457 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp978463 : Nat.Prime 978463 := by norm_num
theorem hc1978463 : (K28Cubic.c1 : ZMod 978463) ≠ 0 := by decide
theorem hpExp978463 : ¬ 978463 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 978463 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp978473 : Nat.Prime 978473 := by norm_num
theorem hc1978473 : (K28Cubic.c1 : ZMod 978473) ≠ 0 := by decide
theorem hpExp978473 : ¬ 978473 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 978473 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp978479 : Nat.Prime 978479 := by norm_num
theorem hc1978479 : (K28Cubic.c1 : ZMod 978479) ≠ 0 := by decide
theorem hpExp978479 : ¬ 978479 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 978479 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp978491 : Nat.Prime 978491 := by norm_num
theorem hc1978491 : (K28Cubic.c1 : ZMod 978491) ≠ 0 := by decide
theorem hpExp978491 : ¬ 978491 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 978491 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp978511 : Nat.Prime 978511 := by norm_num
theorem hc1978511 : (K28Cubic.c1 : ZMod 978511) ≠ 0 := by decide
theorem hpExp978511 : ¬ 978511 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 978511 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp978521 : Nat.Prime 978521 := by norm_num
theorem hc1978521 : (K28Cubic.c1 : ZMod 978521) ≠ 0 := by decide
theorem hpExp978521 : ¬ 978521 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 978521 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp978541 : Nat.Prime 978541 := by norm_num
theorem hc1978541 : (K28Cubic.c1 : ZMod 978541) ≠ 0 := by decide
theorem hpExp978541 : ¬ 978541 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 978541 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp978569 : Nat.Prime 978569 := by norm_num
theorem hc1978569 : (K28Cubic.c1 : ZMod 978569) ≠ 0 := by decide
theorem hpExp978569 : ¬ 978569 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 978569 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp978611 : Nat.Prime 978611 := by norm_num
theorem hc1978611 : (K28Cubic.c1 : ZMod 978611) ≠ 0 := by decide
theorem hpExp978611 : ¬ 978611 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 978611 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp978619 : Nat.Prime 978619 := by norm_num
theorem hc1978619 : (K28Cubic.c1 : ZMod 978619) ≠ 0 := by decide
theorem hpExp978619 : ¬ 978619 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 978619 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp978713 : Nat.Prime 978713 := by norm_num
theorem hc1978713 : (K28Cubic.c1 : ZMod 978713) ≠ 0 := by decide
theorem hpExp978713 : ¬ 978713 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 978713 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp978727 : Nat.Prime 978727 := by norm_num
theorem hc1978727 : (K28Cubic.c1 : ZMod 978727) ≠ 0 := by decide
theorem hpExp978727 : ¬ 978727 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 978727 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp978749 : Nat.Prime 978749 := by norm_num
theorem hc1978749 : (K28Cubic.c1 : ZMod 978749) ≠ 0 := by decide
theorem hpExp978749 : ¬ 978749 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 978749 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp978773 : Nat.Prime 978773 := by norm_num
theorem hc1978773 : (K28Cubic.c1 : ZMod 978773) ≠ 0 := by decide
theorem hpExp978773 : ¬ 978773 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 978773 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp978821 : Nat.Prime 978821 := by norm_num
theorem hc1978821 : (K28Cubic.c1 : ZMod 978821) ≠ 0 := by decide
theorem hpExp978821 : ¬ 978821 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 978821 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp978839 : Nat.Prime 978839 := by norm_num
theorem hc1978839 : (K28Cubic.c1 : ZMod 978839) ≠ 0 := by decide
theorem hpExp978839 : ¬ 978839 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 978839 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp978871 : Nat.Prime 978871 := by norm_num
theorem hc1978871 : (K28Cubic.c1 : ZMod 978871) ≠ 0 := by decide
theorem hpExp978871 : ¬ 978871 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 978871 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp978883 : Nat.Prime 978883 := by norm_num
theorem hc1978883 : (K28Cubic.c1 : ZMod 978883) ≠ 0 := by decide
theorem hpExp978883 : ¬ 978883 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 978883 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp978907 : Nat.Prime 978907 := by norm_num
theorem hc1978907 : (K28Cubic.c1 : ZMod 978907) ≠ 0 := by decide
theorem hpExp978907 : ¬ 978907 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 978907 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp978947 : Nat.Prime 978947 := by norm_num
theorem hc1978947 : (K28Cubic.c1 : ZMod 978947) ≠ 0 := by decide
theorem hpExp978947 : ¬ 978947 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 978947 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp978973 : Nat.Prime 978973 := by norm_num
theorem hc1978973 : (K28Cubic.c1 : ZMod 978973) ≠ 0 := by decide
theorem hpExp978973 : ¬ 978973 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 978973 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp978997 : Nat.Prime 978997 := by norm_num
theorem hc1978997 : (K28Cubic.c1 : ZMod 978997) ≠ 0 := by decide
theorem hpExp978997 : ¬ 978997 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 978997 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp979001 : Nat.Prime 979001 := by norm_num
theorem hc1979001 : (K28Cubic.c1 : ZMod 979001) ≠ 0 := by decide
theorem hpExp979001 : ¬ 979001 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 979001 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp979037 : Nat.Prime 979037 := by norm_num
theorem hc1979037 : (K28Cubic.c1 : ZMod 979037) ≠ 0 := by decide
theorem hpExp979037 : ¬ 979037 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 979037 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp979061 : Nat.Prime 979061 := by norm_num
theorem hc1979061 : (K28Cubic.c1 : ZMod 979061) ≠ 0 := by decide
theorem hpExp979061 : ¬ 979061 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 979061 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp979063 : Nat.Prime 979063 := by norm_num
theorem hc1979063 : (K28Cubic.c1 : ZMod 979063) ≠ 0 := by decide
theorem hpExp979063 : ¬ 979063 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 979063 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp979093 : Nat.Prime 979093 := by norm_num
theorem hc1979093 : (K28Cubic.c1 : ZMod 979093) ≠ 0 := by decide
theorem hpExp979093 : ¬ 979093 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 979093 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp979109 : Nat.Prime 979109 := by norm_num
theorem hc1979109 : (K28Cubic.c1 : ZMod 979109) ≠ 0 := by decide
theorem hpExp979109 : ¬ 979109 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 979109 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp979159 : Nat.Prime 979159 := by norm_num
theorem hc1979159 : (K28Cubic.c1 : ZMod 979159) ≠ 0 := by decide
theorem hpExp979159 : ¬ 979159 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 979159 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp979163 : Nat.Prime 979163 := by norm_num
theorem hc1979163 : (K28Cubic.c1 : ZMod 979163) ≠ 0 := by decide
theorem hpExp979163 : ¬ 979163 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 979163 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp979171 : Nat.Prime 979171 := by norm_num
theorem hc1979171 : (K28Cubic.c1 : ZMod 979171) ≠ 0 := by decide
theorem hpExp979171 : ¬ 979171 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 979171 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp979177 : Nat.Prime 979177 := by norm_num
theorem hc1979177 : (K28Cubic.c1 : ZMod 979177) ≠ 0 := by decide
theorem hpExp979177 : ¬ 979177 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 979177 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp979189 : Nat.Prime 979189 := by norm_num
theorem hc1979189 : (K28Cubic.c1 : ZMod 979189) ≠ 0 := by decide
theorem hpExp979189 : ¬ 979189 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 979189 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp979201 : Nat.Prime 979201 := by norm_num
theorem hc1979201 : (K28Cubic.c1 : ZMod 979201) ≠ 0 := by decide
theorem hpExp979201 : ¬ 979201 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 979201 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp979207 : Nat.Prime 979207 := by norm_num
theorem hc1979207 : (K28Cubic.c1 : ZMod 979207) ≠ 0 := by decide
theorem hpExp979207 : ¬ 979207 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 979207 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp979211 : Nat.Prime 979211 := by norm_num
theorem hc1979211 : (K28Cubic.c1 : ZMod 979211) ≠ 0 := by decide
theorem hpExp979211 : ¬ 979211 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 979211 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp979219 : Nat.Prime 979219 := by norm_num
theorem hc1979219 : (K28Cubic.c1 : ZMod 979219) ≠ 0 := by decide
theorem hpExp979219 : ¬ 979219 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 979219 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp979273 : Nat.Prime 979273 := by norm_num
theorem hc1979273 : (K28Cubic.c1 : ZMod 979273) ≠ 0 := by decide
theorem hpExp979273 : ¬ 979273 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 979273 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp979283 : Nat.Prime 979283 := by norm_num
theorem hc1979283 : (K28Cubic.c1 : ZMod 979283) ≠ 0 := by decide
theorem hpExp979283 : ¬ 979283 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 979283 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp979291 : Nat.Prime 979291 := by norm_num
theorem hc1979291 : (K28Cubic.c1 : ZMod 979291) ≠ 0 := by decide
theorem hpExp979291 : ¬ 979291 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 979291 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp979313 : Nat.Prime 979313 := by norm_num
theorem hc1979313 : (K28Cubic.c1 : ZMod 979313) ≠ 0 := by decide
theorem hpExp979313 : ¬ 979313 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 979313 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp979327 : Nat.Prime 979327 := by norm_num
theorem hc1979327 : (K28Cubic.c1 : ZMod 979327) ≠ 0 := by decide
theorem hpExp979327 : ¬ 979327 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 979327 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp979333 : Nat.Prime 979333 := by norm_num
theorem hc1979333 : (K28Cubic.c1 : ZMod 979333) ≠ 0 := by decide
theorem hpExp979333 : ¬ 979333 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 979333 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp979337 : Nat.Prime 979337 := by norm_num
theorem hc1979337 : (K28Cubic.c1 : ZMod 979337) ≠ 0 := by decide
theorem hpExp979337 : ¬ 979337 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 979337 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp979343 : Nat.Prime 979343 := by norm_num
theorem hc1979343 : (K28Cubic.c1 : ZMod 979343) ≠ 0 := by decide
theorem hpExp979343 : ¬ 979343 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 979343 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp979361 : Nat.Prime 979361 := by norm_num
theorem hc1979361 : (K28Cubic.c1 : ZMod 979361) ≠ 0 := by decide
theorem hpExp979361 : ¬ 979361 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 979361 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp979369 : Nat.Prime 979369 := by norm_num
theorem hc1979369 : (K28Cubic.c1 : ZMod 979369) ≠ 0 := by decide
theorem hpExp979369 : ¬ 979369 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 979369 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp979373 : Nat.Prime 979373 := by norm_num
theorem hc1979373 : (K28Cubic.c1 : ZMod 979373) ≠ 0 := by decide
theorem hpExp979373 : ¬ 979373 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 979373 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp979379 : Nat.Prime 979379 := by norm_num
theorem hc1979379 : (K28Cubic.c1 : ZMod 979379) ≠ 0 := by decide
theorem hpExp979379 : ¬ 979379 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 979379 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp979403 : Nat.Prime 979403 := by norm_num
theorem hc1979403 : (K28Cubic.c1 : ZMod 979403) ≠ 0 := by decide
theorem hpExp979403 : ¬ 979403 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 979403 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp979439 : Nat.Prime 979439 := by norm_num
theorem hc1979439 : (K28Cubic.c1 : ZMod 979439) ≠ 0 := by decide
theorem hpExp979439 : ¬ 979439 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 979439 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp979457 : Nat.Prime 979457 := by norm_num
theorem hc1979457 : (K28Cubic.c1 : ZMod 979457) ≠ 0 := by decide
theorem hpExp979457 : ¬ 979457 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 979457 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp979471 : Nat.Prime 979471 := by norm_num
theorem hc1979471 : (K28Cubic.c1 : ZMod 979471) ≠ 0 := by decide
theorem hpExp979471 : ¬ 979471 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 979471 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp979481 : Nat.Prime 979481 := by norm_num
theorem hc1979481 : (K28Cubic.c1 : ZMod 979481) ≠ 0 := by decide
theorem hpExp979481 : ¬ 979481 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 979481 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp979519 : Nat.Prime 979519 := by norm_num
theorem hc1979519 : (K28Cubic.c1 : ZMod 979519) ≠ 0 := by decide
theorem hpExp979519 : ¬ 979519 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 979519 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp979541 : Nat.Prime 979541 := by norm_num
theorem hc1979541 : (K28Cubic.c1 : ZMod 979541) ≠ 0 := by decide
theorem hpExp979541 : ¬ 979541 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 979541 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp979549 : Nat.Prime 979549 := by norm_num
theorem hc1979549 : (K28Cubic.c1 : ZMod 979549) ≠ 0 := by decide
theorem hpExp979549 : ¬ 979549 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 979549 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp979691 : Nat.Prime 979691 := by norm_num
theorem hc1979691 : (K28Cubic.c1 : ZMod 979691) ≠ 0 := by decide
theorem hpExp979691 : ¬ 979691 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 979691 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp979709 : Nat.Prime 979709 := by norm_num
theorem hc1979709 : (K28Cubic.c1 : ZMod 979709) ≠ 0 := by decide
theorem hpExp979709 : ¬ 979709 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 979709 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp979717 : Nat.Prime 979717 := by norm_num
theorem hc1979717 : (K28Cubic.c1 : ZMod 979717) ≠ 0 := by decide
theorem hpExp979717 : ¬ 979717 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 979717 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp979747 : Nat.Prime 979747 := by norm_num
theorem hc1979747 : (K28Cubic.c1 : ZMod 979747) ≠ 0 := by decide
theorem hpExp979747 : ¬ 979747 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 979747 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp979757 : Nat.Prime 979757 := by norm_num
theorem hc1979757 : (K28Cubic.c1 : ZMod 979757) ≠ 0 := by decide
theorem hpExp979757 : ¬ 979757 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 979757 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp979787 : Nat.Prime 979787 := by norm_num
theorem hc1979787 : (K28Cubic.c1 : ZMod 979787) ≠ 0 := by decide
theorem hpExp979787 : ¬ 979787 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 979787 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp979807 : Nat.Prime 979807 := by norm_num
theorem hc1979807 : (K28Cubic.c1 : ZMod 979807) ≠ 0 := by decide
theorem hpExp979807 : ¬ 979807 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 979807 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp979819 : Nat.Prime 979819 := by norm_num
theorem hc1979819 : (K28Cubic.c1 : ZMod 979819) ≠ 0 := by decide
theorem hpExp979819 : ¬ 979819 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 979819 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp979873 : Nat.Prime 979873 := by norm_num
theorem hc1979873 : (K28Cubic.c1 : ZMod 979873) ≠ 0 := by decide
theorem hpExp979873 : ¬ 979873 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 979873 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp979883 : Nat.Prime 979883 := by norm_num
theorem hc1979883 : (K28Cubic.c1 : ZMod 979883) ≠ 0 := by decide
theorem hpExp979883 : ¬ 979883 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 979883 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp979889 : Nat.Prime 979889 := by norm_num
theorem hc1979889 : (K28Cubic.c1 : ZMod 979889) ≠ 0 := by decide
theorem hpExp979889 : ¬ 979889 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 979889 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp979907 : Nat.Prime 979907 := by norm_num
theorem hc1979907 : (K28Cubic.c1 : ZMod 979907) ≠ 0 := by decide
theorem hpExp979907 : ¬ 979907 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 979907 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp979921 : Nat.Prime 979921 := by norm_num
theorem hc1979921 : (K28Cubic.c1 : ZMod 979921) ≠ 0 := by decide
theorem hpExp979921 : ¬ 979921 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 979921 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp979969 : Nat.Prime 979969 := by norm_num
theorem hc1979969 : (K28Cubic.c1 : ZMod 979969) ≠ 0 := by decide
theorem hpExp979969 : ¬ 979969 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 979969 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp979987 : Nat.Prime 979987 := by norm_num
theorem hc1979987 : (K28Cubic.c1 : ZMod 979987) ≠ 0 := by decide
theorem hpExp979987 : ¬ 979987 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 979987 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp980047 : Nat.Prime 980047 := by norm_num
theorem hc1980047 : (K28Cubic.c1 : ZMod 980047) ≠ 0 := by decide
theorem hpExp980047 : ¬ 980047 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 980047 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp980069 : Nat.Prime 980069 := by norm_num
theorem hc1980069 : (K28Cubic.c1 : ZMod 980069) ≠ 0 := by decide
theorem hpExp980069 : ¬ 980069 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 980069 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp980081 : Nat.Prime 980081 := by norm_num
theorem hc1980081 : (K28Cubic.c1 : ZMod 980081) ≠ 0 := by decide
theorem hpExp980081 : ¬ 980081 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 980081 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp980107 : Nat.Prime 980107 := by norm_num
theorem hc1980107 : (K28Cubic.c1 : ZMod 980107) ≠ 0 := by decide
theorem hpExp980107 : ¬ 980107 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 980107 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp980131 : Nat.Prime 980131 := by norm_num
theorem hc1980131 : (K28Cubic.c1 : ZMod 980131) ≠ 0 := by decide
theorem hpExp980131 : ¬ 980131 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 980131 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp980137 : Nat.Prime 980137 := by norm_num
theorem hc1980137 : (K28Cubic.c1 : ZMod 980137) ≠ 0 := by decide
theorem hpExp980137 : ¬ 980137 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 980137 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp980149 : Nat.Prime 980149 := by norm_num
theorem hc1980149 : (K28Cubic.c1 : ZMod 980149) ≠ 0 := by decide
theorem hpExp980149 : ¬ 980149 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 980149 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp980159 : Nat.Prime 980159 := by norm_num
theorem hc1980159 : (K28Cubic.c1 : ZMod 980159) ≠ 0 := by decide
theorem hpExp980159 : ¬ 980159 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 980159 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp980173 : Nat.Prime 980173 := by norm_num
theorem hc1980173 : (K28Cubic.c1 : ZMod 980173) ≠ 0 := by decide
theorem hpExp980173 : ¬ 980173 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 980173 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp980179 : Nat.Prime 980179 := by norm_num
theorem hc1980179 : (K28Cubic.c1 : ZMod 980179) ≠ 0 := by decide
theorem hpExp980179 : ¬ 980179 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 980179 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp980249 : Nat.Prime 980249 := by norm_num
theorem hc1980249 : (K28Cubic.c1 : ZMod 980249) ≠ 0 := by decide
theorem hpExp980249 : ¬ 980249 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 980249 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp980293 : Nat.Prime 980293 := by norm_num
theorem hc1980293 : (K28Cubic.c1 : ZMod 980293) ≠ 0 := by decide
theorem hpExp980293 : ¬ 980293 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 980293 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp980299 : Nat.Prime 980299 := by norm_num
theorem hc1980299 : (K28Cubic.c1 : ZMod 980299) ≠ 0 := by decide
theorem hpExp980299 : ¬ 980299 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 980299 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp980321 : Nat.Prime 980321 := by norm_num
theorem hc1980321 : (K28Cubic.c1 : ZMod 980321) ≠ 0 := by decide
theorem hpExp980321 : ¬ 980321 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 980321 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp980327 : Nat.Prime 980327 := by norm_num
theorem hc1980327 : (K28Cubic.c1 : ZMod 980327) ≠ 0 := by decide
theorem hpExp980327 : ¬ 980327 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 980327 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp980363 : Nat.Prime 980363 := by norm_num
theorem hc1980363 : (K28Cubic.c1 : ZMod 980363) ≠ 0 := by decide
theorem hpExp980363 : ¬ 980363 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 980363 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp980377 : Nat.Prime 980377 := by norm_num
theorem hc1980377 : (K28Cubic.c1 : ZMod 980377) ≠ 0 := by decide
theorem hpExp980377 : ¬ 980377 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 980377 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp980393 : Nat.Prime 980393 := by norm_num
theorem hc1980393 : (K28Cubic.c1 : ZMod 980393) ≠ 0 := by decide
theorem hpExp980393 : ¬ 980393 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 980393 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp980401 : Nat.Prime 980401 := by norm_num
theorem hc1980401 : (K28Cubic.c1 : ZMod 980401) ≠ 0 := by decide
theorem hpExp980401 : ¬ 980401 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 980401 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp980417 : Nat.Prime 980417 := by norm_num
theorem hc1980417 : (K28Cubic.c1 : ZMod 980417) ≠ 0 := by decide
theorem hpExp980417 : ¬ 980417 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 980417 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp980431 : Nat.Prime 980431 := by norm_num
theorem hc1980431 : (K28Cubic.c1 : ZMod 980431) ≠ 0 := by decide
theorem hpExp980431 : ¬ 980431 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 980431 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp980449 : Nat.Prime 980449 := by norm_num
theorem hc1980449 : (K28Cubic.c1 : ZMod 980449) ≠ 0 := by decide
theorem hpExp980449 : ¬ 980449 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 980449 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp980459 : Nat.Prime 980459 := by norm_num
theorem hc1980459 : (K28Cubic.c1 : ZMod 980459) ≠ 0 := by decide
theorem hpExp980459 : ¬ 980459 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 980459 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp980471 : Nat.Prime 980471 := by norm_num
theorem hc1980471 : (K28Cubic.c1 : ZMod 980471) ≠ 0 := by decide
theorem hpExp980471 : ¬ 980471 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 980471 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp980491 : Nat.Prime 980491 := by norm_num
theorem hc1980491 : (K28Cubic.c1 : ZMod 980491) ≠ 0 := by decide
theorem hpExp980491 : ¬ 980491 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 980491 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp980503 : Nat.Prime 980503 := by norm_num
theorem hc1980503 : (K28Cubic.c1 : ZMod 980503) ≠ 0 := by decide
theorem hpExp980503 : ¬ 980503 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 980503 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp980549 : Nat.Prime 980549 := by norm_num
theorem hc1980549 : (K28Cubic.c1 : ZMod 980549) ≠ 0 := by decide
theorem hpExp980549 : ¬ 980549 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 980549 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp980557 : Nat.Prime 980557 := by norm_num
theorem hc1980557 : (K28Cubic.c1 : ZMod 980557) ≠ 0 := by decide
theorem hpExp980557 : ¬ 980557 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 980557 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp980579 : Nat.Prime 980579 := by norm_num
theorem hc1980579 : (K28Cubic.c1 : ZMod 980579) ≠ 0 := by decide
theorem hpExp980579 : ¬ 980579 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 980579 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp980587 : Nat.Prime 980587 := by norm_num
theorem hc1980587 : (K28Cubic.c1 : ZMod 980587) ≠ 0 := by decide
theorem hpExp980587 : ¬ 980587 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 980587 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp980591 : Nat.Prime 980591 := by norm_num
theorem hc1980591 : (K28Cubic.c1 : ZMod 980591) ≠ 0 := by decide
theorem hpExp980591 : ¬ 980591 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 980591 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp980593 : Nat.Prime 980593 := by norm_num
theorem hc1980593 : (K28Cubic.c1 : ZMod 980593) ≠ 0 := by decide
theorem hpExp980593 : ¬ 980593 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 980593 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp980599 : Nat.Prime 980599 := by norm_num
theorem hc1980599 : (K28Cubic.c1 : ZMod 980599) ≠ 0 := by decide
theorem hpExp980599 : ¬ 980599 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 980599 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp980641 : Nat.Prime 980641 := by norm_num
theorem hc1980641 : (K28Cubic.c1 : ZMod 980641) ≠ 0 := by decide
theorem hpExp980641 : ¬ 980641 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 980641 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp980687 : Nat.Prime 980687 := by norm_num
theorem hc1980687 : (K28Cubic.c1 : ZMod 980687) ≠ 0 := by decide
theorem hpExp980687 : ¬ 980687 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 980687 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp980689 : Nat.Prime 980689 := by norm_num
theorem hc1980689 : (K28Cubic.c1 : ZMod 980689) ≠ 0 := by decide
theorem hpExp980689 : ¬ 980689 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 980689 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp980717 : Nat.Prime 980717 := by norm_num
theorem hc1980717 : (K28Cubic.c1 : ZMod 980717) ≠ 0 := by decide
theorem hpExp980717 : ¬ 980717 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 980717 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp980719 : Nat.Prime 980719 := by norm_num
theorem hc1980719 : (K28Cubic.c1 : ZMod 980719) ≠ 0 := by decide
theorem hpExp980719 : ¬ 980719 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 980719 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp980729 : Nat.Prime 980729 := by norm_num
theorem hc1980729 : (K28Cubic.c1 : ZMod 980729) ≠ 0 := by decide
theorem hpExp980729 : ¬ 980729 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 980729 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block76800

/-- Raw-root certificates 76800 through 77055; original columns are stored explicitly. -/
def cert76800 : Fin 256 → RootCert := ![
  { original := ⟨76817, by norm_num⟩, p := 977507, hp := Block76800.hp977507, r := 800173, t := 441005, hrt := by decide, hc1 := Block76800.hc1977507, hpExp := Block76800.hpExp977507, ht := by decide },
  { original := ⟨76818, by norm_num⟩, p := 977513, hp := Block76800.hp977513, r := 96910, t := 617541, hrt := by decide, hc1 := Block76800.hc1977513, hpExp := Block76800.hpExp977513, ht := by decide },
  { original := ⟨76819, by norm_num⟩, p := 977513, hp := Block76800.hp977513, r := 606064, t := 45459, hrt := by decide, hc1 := Block76800.hc1977513, hpExp := Block76800.hpExp977513, ht := by decide },
  { original := ⟨76820, by norm_num⟩, p := 977513, hp := Block76800.hp977513, r := 730547, t := 314513, hrt := by decide, hc1 := Block76800.hc1977513, hpExp := Block76800.hpExp977513, ht := by decide },
  { original := ⟨76821, by norm_num⟩, p := 977521, hp := Block76800.hp977521, r := 757419, t := 558478, hrt := by decide, hc1 := Block76800.hc1977521, hpExp := Block76800.hpExp977521, ht := by decide },
  { original := ⟨76822, by norm_num⟩, p := 977567, hp := Block76800.hp977567, r := 19269, t := 652460, hrt := by decide, hc1 := Block76800.hc1977567, hpExp := Block76800.hpExp977567, ht := by decide },
  { original := ⟨76823, by norm_num⟩, p := 977567, hp := Block76800.hp977567, r := 303162, t := 153169, hrt := by decide, hc1 := Block76800.hc1977567, hpExp := Block76800.hpExp977567, ht := by decide },
  { original := ⟨76824, by norm_num⟩, p := 977567, hp := Block76800.hp977567, r := 384134, t := 171938, hrt := by decide, hc1 := Block76800.hc1977567, hpExp := Block76800.hpExp977567, ht := by decide },
  { original := ⟨76825, by norm_num⟩, p := 977593, hp := Block76800.hp977593, r := 112706, t := 608910, hrt := by decide, hc1 := Block76800.hc1977593, hpExp := Block76800.hpExp977593, ht := by decide },
  { original := ⟨76826, by norm_num⟩, p := 977593, hp := Block76800.hp977593, r := 186890, t := 795852, hrt := by decide, hc1 := Block76800.hc1977593, hpExp := Block76800.hpExp977593, ht := by decide },
  { original := ⟨76827, by norm_num⟩, p := 977593, hp := Block76800.hp977593, r := 824896, t := 550424, hrt := by decide, hc1 := Block76800.hc1977593, hpExp := Block76800.hpExp977593, ht := by decide },
  { original := ⟨76828, by norm_num⟩, p := 977611, hp := Block76800.hp977611, r := 286029, t := 593293, hrt := by decide, hc1 := Block76800.hc1977611, hpExp := Block76800.hpExp977611, ht := by decide },
  { original := ⟨76829, by norm_num⟩, p := 977611, hp := Block76800.hp977611, r := 306474, t := 901360, hrt := by decide, hc1 := Block76800.hc1977611, hpExp := Block76800.hpExp977611, ht := by decide },
  { original := ⟨76830, by norm_num⟩, p := 977611, hp := Block76800.hp977611, r := 834909, t := 460569, hrt := by decide, hc1 := Block76800.hc1977611, hpExp := Block76800.hpExp977611, ht := by decide },
  { original := ⟨76831, by norm_num⟩, p := 977629, hp := Block76800.hp977629, r := 809260, t := 272955, hrt := by decide, hc1 := Block76800.hc1977629, hpExp := Block76800.hpExp977629, ht := by decide },
  { original := ⟨76832, by norm_num⟩, p := 977681, hp := Block76800.hp977681, r := 89869, t := 921830, hrt := by decide, hc1 := Block76800.hc1977681, hpExp := Block76800.hpExp977681, ht := by decide },
  { original := ⟨76833, by norm_num⟩, p := 977719, hp := Block76800.hp977719, r := 484311, t := 407110, hrt := by decide, hc1 := Block76800.hc1977719, hpExp := Block76800.hpExp977719, ht := by decide },
  { original := ⟨76834, by norm_num⟩, p := 977723, hp := Block76800.hp977723, r := 670250, t := 893397, hrt := by decide, hc1 := Block76800.hc1977723, hpExp := Block76800.hpExp977723, ht := by decide },
  { original := ⟨76835, by norm_num⟩, p := 977747, hp := Block76800.hp977747, r := 357695, t := 483056, hrt := by decide, hc1 := Block76800.hc1977747, hpExp := Block76800.hpExp977747, ht := by decide },
  { original := ⟨76836, by norm_num⟩, p := 977747, hp := Block76800.hp977747, r := 621177, t := 857935, hrt := by decide, hc1 := Block76800.hc1977747, hpExp := Block76800.hpExp977747, ht := by decide },
  { original := ⟨76837, by norm_num⟩, p := 977747, hp := Block76800.hp977747, r := 728522, t := 614503, hrt := by decide, hc1 := Block76800.hc1977747, hpExp := Block76800.hpExp977747, ht := by decide },
  { original := ⟨76838, by norm_num⟩, p := 977761, hp := Block76800.hp977761, r := 373990, t := 151037, hrt := by decide, hc1 := Block76800.hc1977761, hpExp := Block76800.hpExp977761, ht := by decide },
  { original := ⟨76839, by norm_num⟩, p := 977791, hp := Block76800.hp977791, r := 213261, t := 662067, hrt := by decide, hc1 := Block76800.hc1977791, hpExp := Block76800.hpExp977791, ht := by decide },
  { original := ⟨76840, by norm_num⟩, p := 977803, hp := Block76800.hp977803, r := 313435, t := 899092, hrt := by decide, hc1 := Block76800.hc1977803, hpExp := Block76800.hpExp977803, ht := by decide },
  { original := ⟨76841, by norm_num⟩, p := 977813, hp := Block76800.hp977813, r := 897706, t := 239262, hrt := by decide, hc1 := Block76800.hc1977813, hpExp := Block76800.hpExp977813, ht := by decide },
  { original := ⟨76842, by norm_num⟩, p := 977813, hp := Block76800.hp977813, r := 955852, t := 655021, hrt := by decide, hc1 := Block76800.hc1977813, hpExp := Block76800.hpExp977813, ht := by decide },
  { original := ⟨76843, by norm_num⟩, p := 977813, hp := Block76800.hp977813, r := 958618, t := 83530, hrt := by decide, hc1 := Block76800.hc1977813, hpExp := Block76800.hpExp977813, ht := by decide },
  { original := ⟨76844, by norm_num⟩, p := 977831, hp := Block76800.hp977831, r := 266824, t := 343749, hrt := by decide, hc1 := Block76800.hc1977831, hpExp := Block76800.hpExp977831, ht := by decide },
  { original := ⟨76845, by norm_num⟩, p := 977849, hp := Block76800.hp977849, r := 443478, t := 875017, hrt := by decide, hc1 := Block76800.hc1977849, hpExp := Block76800.hpExp977849, ht := by decide },
  { original := ⟨76846, by norm_num⟩, p := 977861, hp := Block76800.hp977861, r := 621858, t := 766178, hrt := by decide, hc1 := Block76800.hc1977861, hpExp := Block76800.hpExp977861, ht := by decide },
  { original := ⟨76847, by norm_num⟩, p := 977881, hp := Block76800.hp977881, r := 239036, t := 710095, hrt := by decide, hc1 := Block76800.hc1977881, hpExp := Block76800.hpExp977881, ht := by decide },
  { original := ⟨76848, by norm_num⟩, p := 977897, hp := Block76800.hp977897, r := 281450, t := 855650, hrt := by decide, hc1 := Block76800.hc1977897, hpExp := Block76800.hpExp977897, ht := by decide },
  { original := ⟨76849, by norm_num⟩, p := 977897, hp := Block76800.hp977897, r := 839097, t := 265540, hrt := by decide, hc1 := Block76800.hc1977897, hpExp := Block76800.hpExp977897, ht := by decide },
  { original := ⟨76850, by norm_num⟩, p := 977897, hp := Block76800.hp977897, r := 967964, t := 834604, hrt := by decide, hc1 := Block76800.hc1977897, hpExp := Block76800.hpExp977897, ht := by decide },
  { original := ⟨76851, by norm_num⟩, p := 977971, hp := Block76800.hp977971, r := 634997, t := 784314, hrt := by decide, hc1 := Block76800.hc1977971, hpExp := Block76800.hpExp977971, ht := by decide },
  { original := ⟨76852, by norm_num⟩, p := 978001, hp := Block76800.hp978001, r := 41447, t := 464857, hrt := by decide, hc1 := Block76800.hc1978001, hpExp := Block76800.hpExp978001, ht := by decide },
  { original := ⟨76853, by norm_num⟩, p := 978017, hp := Block76800.hp978017, r := 244915, t := 46317, hrt := by decide, hc1 := Block76800.hc1978017, hpExp := Block76800.hpExp978017, ht := by decide },
  { original := ⟨76854, by norm_num⟩, p := 978031, hp := Block76800.hp978031, r := 570032, t := 442425, hrt := by decide, hc1 := Block76800.hc1978031, hpExp := Block76800.hpExp978031, ht := by decide },
  { original := ⟨76855, by norm_num⟩, p := 978037, hp := Block76800.hp978037, r := 436098, t := 309538, hrt := by decide, hc1 := Block76800.hc1978037, hpExp := Block76800.hpExp978037, ht := by decide },
  { original := ⟨76856, by norm_num⟩, p := 978049, hp := Block76800.hp978049, r := 324598, t := 900596, hrt := by decide, hc1 := Block76800.hc1978049, hpExp := Block76800.hpExp978049, ht := by decide },
  { original := ⟨76857, by norm_num⟩, p := 978053, hp := Block76800.hp978053, r := 589748, t := 479777, hrt := by decide, hc1 := Block76800.hc1978053, hpExp := Block76800.hpExp978053, ht := by decide },
  { original := ⟨76858, by norm_num⟩, p := 978073, hp := Block76800.hp978073, r := 596721, t := 170329, hrt := by decide, hc1 := Block76800.hc1978073, hpExp := Block76800.hpExp978073, ht := by decide },
  { original := ⟨76859, by norm_num⟩, p := 978113, hp := Block76800.hp978113, r := 86286, t := 911736, hrt := by decide, hc1 := Block76800.hc1978113, hpExp := Block76800.hpExp978113, ht := by decide },
  { original := ⟨76860, by norm_num⟩, p := 978151, hp := Block76800.hp978151, r := 42459, t := 423958, hrt := by decide, hc1 := Block76800.hc1978151, hpExp := Block76800.hpExp978151, ht := by decide },
  { original := ⟨76861, by norm_num⟩, p := 978151, hp := Block76800.hp978151, r := 143088, t := 86200, hrt := by decide, hc1 := Block76800.hc1978151, hpExp := Block76800.hpExp978151, ht := by decide },
  { original := ⟨76862, by norm_num⟩, p := 978151, hp := Block76800.hp978151, r := 155568, t := 467993, hrt := by decide, hc1 := Block76800.hc1978151, hpExp := Block76800.hpExp978151, ht := by decide },
  { original := ⟨76863, by norm_num⟩, p := 978157, hp := Block76800.hp978157, r := 172042, t := 900859, hrt := by decide, hc1 := Block76800.hc1978157, hpExp := Block76800.hpExp978157, ht := by decide },
  { original := ⟨76864, by norm_num⟩, p := 978157, hp := Block76800.hp978157, r := 244192, t := 357020, hrt := by decide, hc1 := Block76800.hc1978157, hpExp := Block76800.hpExp978157, ht := by decide },
  { original := ⟨76865, by norm_num⟩, p := 978157, hp := Block76800.hp978157, r := 682489, t := 698435, hrt := by decide, hc1 := Block76800.hc1978157, hpExp := Block76800.hpExp978157, ht := by decide },
  { original := ⟨76866, by norm_num⟩, p := 978179, hp := Block76800.hp978179, r := 260251, t := 769945, hrt := by decide, hc1 := Block76800.hc1978179, hpExp := Block76800.hpExp978179, ht := by decide },
  { original := ⟨76867, by norm_num⟩, p := 978179, hp := Block76800.hp978179, r := 404193, t := 869827, hrt := by decide, hc1 := Block76800.hc1978179, hpExp := Block76800.hpExp978179, ht := by decide },
  { original := ⟨76868, by norm_num⟩, p := 978179, hp := Block76800.hp978179, r := 472109, t := 316586, hrt := by decide, hc1 := Block76800.hc1978179, hpExp := Block76800.hpExp978179, ht := by decide },
  { original := ⟨76869, by norm_num⟩, p := 978181, hp := Block76800.hp978181, r := 378567, t := 525992, hrt := by decide, hc1 := Block76800.hc1978181, hpExp := Block76800.hpExp978181, ht := by decide },
  { original := ⟨76870, by norm_num⟩, p := 978209, hp := Block76800.hp978209, r := 350227, t := 320915, hrt := by decide, hc1 := Block76800.hc1978209, hpExp := Block76800.hpExp978209, ht := by decide },
  { original := ⟨76871, by norm_num⟩, p := 978217, hp := Block76800.hp978217, r := 698990, t := 626196, hrt := by decide, hc1 := Block76800.hc1978217, hpExp := Block76800.hpExp978217, ht := by decide },
  { original := ⟨76872, by norm_num⟩, p := 978223, hp := Block76800.hp978223, r := 180198, t := 131875, hrt := by decide, hc1 := Block76800.hc1978223, hpExp := Block76800.hpExp978223, ht := by decide },
  { original := ⟨76873, by norm_num⟩, p := 978233, hp := Block76800.hp978233, r := 219910, t := 329233, hrt := by decide, hc1 := Block76800.hc1978233, hpExp := Block76800.hpExp978233, ht := by decide },
  { original := ⟨76874, by norm_num⟩, p := 978233, hp := Block76800.hp978233, r := 625808, t := 687048, hrt := by decide, hc1 := Block76800.hc1978233, hpExp := Block76800.hpExp978233, ht := by decide },
  { original := ⟨76875, by norm_num⟩, p := 978233, hp := Block76800.hp978233, r := 843296, t := 940185, hrt := by decide, hc1 := Block76800.hc1978233, hpExp := Block76800.hpExp978233, ht := by decide },
  { original := ⟨76876, by norm_num⟩, p := 978239, hp := Block76800.hp978239, r := 281844, t := 583496, hrt := by decide, hc1 := Block76800.hc1978239, hpExp := Block76800.hpExp978239, ht := by decide },
  { original := ⟨76877, by norm_num⟩, p := 978239, hp := Block76800.hp978239, r := 354204, t := 248157, hrt := by decide, hc1 := Block76800.hc1978239, hpExp := Block76800.hpExp978239, ht := by decide },
  { original := ⟨76878, by norm_num⟩, p := 978239, hp := Block76800.hp978239, r := 792771, t := 146586, hrt := by decide, hc1 := Block76800.hc1978239, hpExp := Block76800.hpExp978239, ht := by decide },
  { original := ⟨76879, by norm_num⟩, p := 978269, hp := Block76800.hp978269, r := 392426, t := 212862, hrt := by decide, hc1 := Block76800.hc1978269, hpExp := Block76800.hpExp978269, ht := by decide },
  { original := ⟨76880, by norm_num⟩, p := 978277, hp := Block76800.hp978277, r := 78396, t := 957815, hrt := by decide, hc1 := Block76800.hc1978277, hpExp := Block76800.hpExp978277, ht := by decide },
  { original := ⟨76881, by norm_num⟩, p := 978283, hp := Block76800.hp978283, r := 242003, t := 459365, hrt := by decide, hc1 := Block76800.hc1978283, hpExp := Block76800.hpExp978283, ht := by decide },
  { original := ⟨76882, by norm_num⟩, p := 978283, hp := Block76800.hp978283, r := 724060, t := 18368, hrt := by decide, hc1 := Block76800.hc1978283, hpExp := Block76800.hpExp978283, ht := by decide },
  { original := ⟨76883, by norm_num⟩, p := 978283, hp := Block76800.hp978283, r := 788314, t := 500550, hrt := by decide, hc1 := Block76800.hc1978283, hpExp := Block76800.hpExp978283, ht := by decide },
  { original := ⟨76884, by norm_num⟩, p := 978287, hp := Block76800.hp978287, r := 12187, t := 192400, hrt := by decide, hc1 := Block76800.hc1978287, hpExp := Block76800.hpExp978287, ht := by decide },
  { original := ⟨76885, by norm_num⟩, p := 978323, hp := Block76800.hp978323, r := 378826, t := 22197, hrt := by decide, hc1 := Block76800.hc1978323, hpExp := Block76800.hpExp978323, ht := by decide },
  { original := ⟨76886, by norm_num⟩, p := 978337, hp := Block76800.hp978337, r := 974286, t := 602012, hrt := by decide, hc1 := Block76800.hc1978337, hpExp := Block76800.hpExp978337, ht := by decide },
  { original := ⟨76887, by norm_num⟩, p := 978349, hp := Block76800.hp978349, r := 561987, t := 731873, hrt := by decide, hc1 := Block76800.hc1978349, hpExp := Block76800.hpExp978349, ht := by decide },
  { original := ⟨76888, by norm_num⟩, p := 978349, hp := Block76800.hp978349, r := 622248, t := 919500, hrt := by decide, hc1 := Block76800.hc1978349, hpExp := Block76800.hpExp978349, ht := by decide },
  { original := ⟨76889, by norm_num⟩, p := 978349, hp := Block76800.hp978349, r := 659088, t := 305325, hrt := by decide, hc1 := Block76800.hc1978349, hpExp := Block76800.hpExp978349, ht := by decide },
  { original := ⟨76890, by norm_num⟩, p := 978389, hp := Block76800.hp978389, r := 801639, t := 480584, hrt := by decide, hc1 := Block76800.hc1978389, hpExp := Block76800.hpExp978389, ht := by decide },
  { original := ⟨76891, by norm_num⟩, p := 978403, hp := Block76800.hp978403, r := 961428, t := 268251, hrt := by decide, hc1 := Block76800.hc1978403, hpExp := Block76800.hpExp978403, ht := by decide },
  { original := ⟨76892, by norm_num⟩, p := 978413, hp := Block76800.hp978413, r := 414001, t := 512197, hrt := by decide, hc1 := Block76800.hc1978413, hpExp := Block76800.hpExp978413, ht := by decide },
  { original := ⟨76893, by norm_num⟩, p := 978427, hp := Block76800.hp978427, r := 190585, t := 123297, hrt := by decide, hc1 := Block76800.hc1978427, hpExp := Block76800.hpExp978427, ht := by decide },
  { original := ⟨76894, by norm_num⟩, p := 978449, hp := Block76800.hp978449, r := 85148, t := 613724, hrt := by decide, hc1 := Block76800.hc1978449, hpExp := Block76800.hpExp978449, ht := by decide },
  { original := ⟨76895, by norm_num⟩, p := 978457, hp := Block76800.hp978457, r := 153681, t := 732706, hrt := by decide, hc1 := Block76800.hc1978457, hpExp := Block76800.hpExp978457, ht := by decide },
  { original := ⟨76896, by norm_num⟩, p := 978463, hp := Block76800.hp978463, r := 128377, t := 439969, hrt := by decide, hc1 := Block76800.hc1978463, hpExp := Block76800.hpExp978463, ht := by decide },
  { original := ⟨76897, by norm_num⟩, p := 978473, hp := Block76800.hp978473, r := 22854, t := 618626, hrt := by decide, hc1 := Block76800.hc1978473, hpExp := Block76800.hpExp978473, ht := by decide },
  { original := ⟨76898, by norm_num⟩, p := 978473, hp := Block76800.hp978473, r := 639506, t := 794709, hrt := by decide, hc1 := Block76800.hc1978473, hpExp := Block76800.hpExp978473, ht := by decide },
  { original := ⟨76899, by norm_num⟩, p := 978473, hp := Block76800.hp978473, r := 780675, t := 543611, hrt := by decide, hc1 := Block76800.hc1978473, hpExp := Block76800.hpExp978473, ht := by decide },
  { original := ⟨76900, by norm_num⟩, p := 978479, hp := Block76800.hp978479, r := 42148, t := 272238, hrt := by decide, hc1 := Block76800.hc1978479, hpExp := Block76800.hpExp978479, ht := by decide },
  { original := ⟨76901, by norm_num⟩, p := 978491, hp := Block76800.hp978491, r := 880321, t := 382626, hrt := by decide, hc1 := Block76800.hc1978491, hpExp := Block76800.hpExp978491, ht := by decide },
  { original := ⟨76902, by norm_num⟩, p := 978511, hp := Block76800.hp978511, r := 467484, t := 918517, hrt := by decide, hc1 := Block76800.hc1978511, hpExp := Block76800.hpExp978511, ht := by decide },
  { original := ⟨76903, by norm_num⟩, p := 978521, hp := Block76800.hp978521, r := 546363, t := 79787, hrt := by decide, hc1 := Block76800.hc1978521, hpExp := Block76800.hpExp978521, ht := by decide },
  { original := ⟨76904, by norm_num⟩, p := 978541, hp := Block76800.hp978541, r := 191012, t := 422790, hrt := by decide, hc1 := Block76800.hc1978541, hpExp := Block76800.hpExp978541, ht := by decide },
  { original := ⟨76905, by norm_num⟩, p := 978541, hp := Block76800.hp978541, r := 299381, t := 471446, hrt := by decide, hc1 := Block76800.hc1978541, hpExp := Block76800.hpExp978541, ht := by decide },
  { original := ⟨76906, by norm_num⟩, p := 978541, hp := Block76800.hp978541, r := 538443, t := 84305, hrt := by decide, hc1 := Block76800.hc1978541, hpExp := Block76800.hpExp978541, ht := by decide },
  { original := ⟨76907, by norm_num⟩, p := 978569, hp := Block76800.hp978569, r := 520497, t := 2057, hrt := by decide, hc1 := Block76800.hc1978569, hpExp := Block76800.hpExp978569, ht := by decide },
  { original := ⟨76908, by norm_num⟩, p := 978611, hp := Block76800.hp978611, r := 488735, t := 335636, hrt := by decide, hc1 := Block76800.hc1978611, hpExp := Block76800.hpExp978611, ht := by decide },
  { original := ⟨76909, by norm_num⟩, p := 978611, hp := Block76800.hp978611, r := 549126, t := 943024, hrt := by decide, hc1 := Block76800.hc1978611, hpExp := Block76800.hpExp978611, ht := by decide },
  { original := ⟨76910, by norm_num⟩, p := 978611, hp := Block76800.hp978611, r := 816372, t := 678562, hrt := by decide, hc1 := Block76800.hc1978611, hpExp := Block76800.hpExp978611, ht := by decide },
  { original := ⟨76911, by norm_num⟩, p := 978619, hp := Block76800.hp978619, r := 880601, t := 850051, hrt := by decide, hc1 := Block76800.hc1978619, hpExp := Block76800.hpExp978619, ht := by decide },
  { original := ⟨76912, by norm_num⟩, p := 978713, hp := Block76800.hp978713, r := 313326, t := 680540, hrt := by decide, hc1 := Block76800.hc1978713, hpExp := Block76800.hpExp978713, ht := by decide },
  { original := ⟨76913, by norm_num⟩, p := 978727, hp := Block76800.hp978727, r := 883215, t := 50528, hrt := by decide, hc1 := Block76800.hc1978727, hpExp := Block76800.hpExp978727, ht := by decide },
  { original := ⟨76914, by norm_num⟩, p := 978749, hp := Block76800.hp978749, r := 786116, t := 782147, hrt := by decide, hc1 := Block76800.hc1978749, hpExp := Block76800.hpExp978749, ht := by decide },
  { original := ⟨76915, by norm_num⟩, p := 978773, hp := Block76800.hp978773, r := 51677, t := 206972, hrt := by decide, hc1 := Block76800.hc1978773, hpExp := Block76800.hpExp978773, ht := by decide },
  { original := ⟨76916, by norm_num⟩, p := 978821, hp := Block76800.hp978821, r := 481033, t := 908610, hrt := by decide, hc1 := Block76800.hc1978821, hpExp := Block76800.hpExp978821, ht := by decide },
  { original := ⟨76917, by norm_num⟩, p := 978821, hp := Block76800.hp978821, r := 602879, t := 975299, hrt := by decide, hc1 := Block76800.hc1978821, hpExp := Block76800.hpExp978821, ht := by decide },
  { original := ⟨76918, by norm_num⟩, p := 978821, hp := Block76800.hp978821, r := 745527, t := 73733, hrt := by decide, hc1 := Block76800.hc1978821, hpExp := Block76800.hpExp978821, ht := by decide },
  { original := ⟨76919, by norm_num⟩, p := 978839, hp := Block76800.hp978839, r := 39214, t := 12650, hrt := by decide, hc1 := Block76800.hc1978839, hpExp := Block76800.hpExp978839, ht := by decide },
  { original := ⟨76920, by norm_num⟩, p := 978839, hp := Block76800.hp978839, r := 40718, t := 238413, hrt := by decide, hc1 := Block76800.hc1978839, hpExp := Block76800.hpExp978839, ht := by decide },
  { original := ⟨76921, by norm_num⟩, p := 978839, hp := Block76800.hp978839, r := 847512, t := 727776, hrt := by decide, hc1 := Block76800.hc1978839, hpExp := Block76800.hpExp978839, ht := by decide },
  { original := ⟨76922, by norm_num⟩, p := 978871, hp := Block76800.hp978871, r := 525113, t := 677150, hrt := by decide, hc1 := Block76800.hc1978871, hpExp := Block76800.hpExp978871, ht := by decide },
  { original := ⟨76923, by norm_num⟩, p := 978883, hp := Block76800.hp978883, r := 800906, t := 650577, hrt := by decide, hc1 := Block76800.hc1978883, hpExp := Block76800.hpExp978883, ht := by decide },
  { original := ⟨76924, by norm_num⟩, p := 978907, hp := Block76800.hp978907, r := 534373, t := 1893, hrt := by decide, hc1 := Block76800.hc1978907, hpExp := Block76800.hpExp978907, ht := by decide },
  { original := ⟨76925, by norm_num⟩, p := 978947, hp := Block76800.hp978947, r := 675858, t := 586574, hrt := by decide, hc1 := Block76800.hc1978947, hpExp := Block76800.hpExp978947, ht := by decide },
  { original := ⟨76926, by norm_num⟩, p := 978973, hp := Block76800.hp978973, r := 755601, t := 896981, hrt := by decide, hc1 := Block76800.hc1978973, hpExp := Block76800.hpExp978973, ht := by decide },
  { original := ⟨76927, by norm_num⟩, p := 978997, hp := Block76800.hp978997, r := 41162, t := 695605, hrt := by decide, hc1 := Block76800.hc1978997, hpExp := Block76800.hpExp978997, ht := by decide },
  { original := ⟨76928, by norm_num⟩, p := 979001, hp := Block76800.hp979001, r := 766616, t := 365163, hrt := by decide, hc1 := Block76800.hc1979001, hpExp := Block76800.hpExp979001, ht := by decide },
  { original := ⟨76929, by norm_num⟩, p := 979037, hp := Block76800.hp979037, r := 370601, t := 641227, hrt := by decide, hc1 := Block76800.hc1979037, hpExp := Block76800.hpExp979037, ht := by decide },
  { original := ⟨76930, by norm_num⟩, p := 979061, hp := Block76800.hp979061, r := 952138, t := 362581, hrt := by decide, hc1 := Block76800.hc1979061, hpExp := Block76800.hpExp979061, ht := by decide },
  { original := ⟨76931, by norm_num⟩, p := 979063, hp := Block76800.hp979063, r := 893930, t := 795181, hrt := by decide, hc1 := Block76800.hc1979063, hpExp := Block76800.hpExp979063, ht := by decide },
  { original := ⟨76932, by norm_num⟩, p := 979093, hp := Block76800.hp979093, r := 173776, t := 713436, hrt := by decide, hc1 := Block76800.hc1979093, hpExp := Block76800.hpExp979093, ht := by decide },
  { original := ⟨76933, by norm_num⟩, p := 979093, hp := Block76800.hp979093, r := 377044, t := 787775, hrt := by decide, hc1 := Block76800.hc1979093, hpExp := Block76800.hpExp979093, ht := by decide },
  { original := ⟨76934, by norm_num⟩, p := 979093, hp := Block76800.hp979093, r := 530589, t := 456975, hrt := by decide, hc1 := Block76800.hc1979093, hpExp := Block76800.hpExp979093, ht := by decide },
  { original := ⟨76935, by norm_num⟩, p := 979109, hp := Block76800.hp979109, r := 214221, t := 961369, hrt := by decide, hc1 := Block76800.hc1979109, hpExp := Block76800.hpExp979109, ht := by decide },
  { original := ⟨76936, by norm_num⟩, p := 979159, hp := Block76800.hp979159, r := 834946, t := 697892, hrt := by decide, hc1 := Block76800.hc1979159, hpExp := Block76800.hpExp979159, ht := by decide },
  { original := ⟨76937, by norm_num⟩, p := 979163, hp := Block76800.hp979163, r := 95724, t := 338951, hrt := by decide, hc1 := Block76800.hc1979163, hpExp := Block76800.hpExp979163, ht := by decide },
  { original := ⟨76938, by norm_num⟩, p := 979163, hp := Block76800.hp979163, r := 652719, t := 543276, hrt := by decide, hc1 := Block76800.hc1979163, hpExp := Block76800.hpExp979163, ht := by decide },
  { original := ⟨76939, by norm_num⟩, p := 979163, hp := Block76800.hp979163, r := 818051, t := 96936, hrt := by decide, hc1 := Block76800.hc1979163, hpExp := Block76800.hpExp979163, ht := by decide },
  { original := ⟨76940, by norm_num⟩, p := 979171, hp := Block76800.hp979171, r := 733152, t := 592815, hrt := by decide, hc1 := Block76800.hc1979171, hpExp := Block76800.hpExp979171, ht := by decide },
  { original := ⟨76941, by norm_num⟩, p := 979177, hp := Block76800.hp979177, r := 872048, t := 759941, hrt := by decide, hc1 := Block76800.hc1979177, hpExp := Block76800.hpExp979177, ht := by decide },
  { original := ⟨76942, by norm_num⟩, p := 979189, hp := Block76800.hp979189, r := 13971, t := 651967, hrt := by decide, hc1 := Block76800.hc1979189, hpExp := Block76800.hpExp979189, ht := by decide },
  { original := ⟨76943, by norm_num⟩, p := 979201, hp := Block76800.hp979201, r := 514598, t := 653116, hrt := by decide, hc1 := Block76800.hc1979201, hpExp := Block76800.hpExp979201, ht := by decide },
  { original := ⟨76944, by norm_num⟩, p := 979207, hp := Block76800.hp979207, r := 468320, t := 891146, hrt := by decide, hc1 := Block76800.hc1979207, hpExp := Block76800.hpExp979207, ht := by decide },
  { original := ⟨76945, by norm_num⟩, p := 979211, hp := Block76800.hp979211, r := 538727, t := 502288, hrt := by decide, hc1 := Block76800.hc1979211, hpExp := Block76800.hpExp979211, ht := by decide },
  { original := ⟨76946, by norm_num⟩, p := 979211, hp := Block76800.hp979211, r := 551229, t := 204874, hrt := by decide, hc1 := Block76800.hc1979211, hpExp := Block76800.hpExp979211, ht := by decide },
  { original := ⟨76947, by norm_num⟩, p := 979211, hp := Block76800.hp979211, r := 856885, t := 272049, hrt := by decide, hc1 := Block76800.hc1979211, hpExp := Block76800.hpExp979211, ht := by decide },
  { original := ⟨76948, by norm_num⟩, p := 979219, hp := Block76800.hp979219, r := 937691, t := 210641, hrt := by decide, hc1 := Block76800.hc1979219, hpExp := Block76800.hpExp979219, ht := by decide },
  { original := ⟨76949, by norm_num⟩, p := 979273, hp := Block76800.hp979273, r := 928477, t := 496143, hrt := by decide, hc1 := Block76800.hc1979273, hpExp := Block76800.hpExp979273, ht := by decide },
  { original := ⟨76950, by norm_num⟩, p := 979283, hp := Block76800.hp979283, r := 342703, t := 103240, hrt := by decide, hc1 := Block76800.hc1979283, hpExp := Block76800.hpExp979283, ht := by decide },
  { original := ⟨76951, by norm_num⟩, p := 979291, hp := Block76800.hp979291, r := 134426, t := 165950, hrt := by decide, hc1 := Block76800.hc1979291, hpExp := Block76800.hpExp979291, ht := by decide },
  { original := ⟨76952, by norm_num⟩, p := 979313, hp := Block76800.hp979313, r := 124085, t := 916609, hrt := by decide, hc1 := Block76800.hc1979313, hpExp := Block76800.hpExp979313, ht := by decide },
  { original := ⟨76953, by norm_num⟩, p := 979313, hp := Block76800.hp979313, r := 713066, t := 244534, hrt := by decide, hc1 := Block76800.hc1979313, hpExp := Block76800.hpExp979313, ht := by decide },
  { original := ⟨76954, by norm_num⟩, p := 979313, hp := Block76800.hp979313, r := 751727, t := 797483, hrt := by decide, hc1 := Block76800.hc1979313, hpExp := Block76800.hpExp979313, ht := by decide },
  { original := ⟨76955, by norm_num⟩, p := 979327, hp := Block76800.hp979327, r := 815352, t := 85669, hrt := by decide, hc1 := Block76800.hc1979327, hpExp := Block76800.hpExp979327, ht := by decide },
  { original := ⟨76956, by norm_num⟩, p := 979327, hp := Block76800.hp979327, r := 835997, t := 301924, hrt := by decide, hc1 := Block76800.hc1979327, hpExp := Block76800.hpExp979327, ht := by decide },
  { original := ⟨76957, by norm_num⟩, p := 979327, hp := Block76800.hp979327, r := 950590, t := 591734, hrt := by decide, hc1 := Block76800.hc1979327, hpExp := Block76800.hpExp979327, ht := by decide },
  { original := ⟨76958, by norm_num⟩, p := 979333, hp := Block76800.hp979333, r := 124781, t := 911653, hrt := by decide, hc1 := Block76800.hc1979333, hpExp := Block76800.hpExp979333, ht := by decide },
  { original := ⟨76959, by norm_num⟩, p := 979337, hp := Block76800.hp979337, r := 674100, t := 662173, hrt := by decide, hc1 := Block76800.hc1979337, hpExp := Block76800.hpExp979337, ht := by decide },
  { original := ⟨76960, by norm_num⟩, p := 979337, hp := Block76800.hp979337, r := 691099, t := 242874, hrt := by decide, hc1 := Block76800.hc1979337, hpExp := Block76800.hpExp979337, ht := by decide },
  { original := ⟨76961, by norm_num⟩, p := 979337, hp := Block76800.hp979337, r := 795286, t := 74290, hrt := by decide, hc1 := Block76800.hc1979337, hpExp := Block76800.hpExp979337, ht := by decide },
  { original := ⟨76962, by norm_num⟩, p := 979343, hp := Block76800.hp979343, r := 73302, t := 805719, hrt := by decide, hc1 := Block76800.hc1979343, hpExp := Block76800.hpExp979343, ht := by decide },
  { original := ⟨76963, by norm_num⟩, p := 979361, hp := Block76800.hp979361, r := 760054, t := 282704, hrt := by decide, hc1 := Block76800.hc1979361, hpExp := Block76800.hpExp979361, ht := by decide },
  { original := ⟨76964, by norm_num⟩, p := 979369, hp := Block76800.hp979369, r := 223759, t := 412417, hrt := by decide, hc1 := Block76800.hc1979369, hpExp := Block76800.hpExp979369, ht := by decide },
  { original := ⟨76965, by norm_num⟩, p := 979373, hp := Block76800.hp979373, r := 818496, t := 249638, hrt := by decide, hc1 := Block76800.hc1979373, hpExp := Block76800.hpExp979373, ht := by decide },
  { original := ⟨76966, by norm_num⟩, p := 979379, hp := Block76800.hp979379, r := 416986, t := 943723, hrt := by decide, hc1 := Block76800.hc1979379, hpExp := Block76800.hpExp979379, ht := by decide },
  { original := ⟨76967, by norm_num⟩, p := 979379, hp := Block76800.hp979379, r := 739822, t := 401660, hrt := by decide, hc1 := Block76800.hc1979379, hpExp := Block76800.hpExp979379, ht := by decide },
  { original := ⟨76968, by norm_num⟩, p := 979379, hp := Block76800.hp979379, r := 892594, t := 613375, hrt := by decide, hc1 := Block76800.hc1979379, hpExp := Block76800.hpExp979379, ht := by decide },
  { original := ⟨76969, by norm_num⟩, p := 979403, hp := Block76800.hp979403, r := 691822, t := 200173, hrt := by decide, hc1 := Block76800.hc1979403, hpExp := Block76800.hpExp979403, ht := by decide },
  { original := ⟨76970, by norm_num⟩, p := 979403, hp := Block76800.hp979403, r := 747620, t := 864786, hrt := by decide, hc1 := Block76800.hc1979403, hpExp := Block76800.hpExp979403, ht := by decide },
  { original := ⟨76971, by norm_num⟩, p := 979403, hp := Block76800.hp979403, r := 960340, t := 893847, hrt := by decide, hc1 := Block76800.hc1979403, hpExp := Block76800.hpExp979403, ht := by decide },
  { original := ⟨76972, by norm_num⟩, p := 979439, hp := Block76800.hp979439, r := 221394, t := 380720, hrt := by decide, hc1 := Block76800.hc1979439, hpExp := Block76800.hpExp979439, ht := by decide },
  { original := ⟨76973, by norm_num⟩, p := 979457, hp := Block76800.hp979457, r := 157854, t := 130501, hrt := by decide, hc1 := Block76800.hc1979457, hpExp := Block76800.hpExp979457, ht := by decide },
  { original := ⟨76974, by norm_num⟩, p := 979457, hp := Block76800.hp979457, r := 169090, t := 537459, hrt := by decide, hc1 := Block76800.hc1979457, hpExp := Block76800.hpExp979457, ht := by decide },
  { original := ⟨76975, by norm_num⟩, p := 979457, hp := Block76800.hp979457, r := 924649, t := 311497, hrt := by decide, hc1 := Block76800.hc1979457, hpExp := Block76800.hpExp979457, ht := by decide },
  { original := ⟨76976, by norm_num⟩, p := 979471, hp := Block76800.hp979471, r := 341504, t := 12650, hrt := by decide, hc1 := Block76800.hc1979471, hpExp := Block76800.hpExp979471, ht := by decide },
  { original := ⟨76977, by norm_num⟩, p := 979481, hp := Block76800.hp979481, r := 821742, t := 393797, hrt := by decide, hc1 := Block76800.hc1979481, hpExp := Block76800.hpExp979481, ht := by decide },
  { original := ⟨76978, by norm_num⟩, p := 979519, hp := Block76800.hp979519, r := 123586, t := 8361, hrt := by decide, hc1 := Block76800.hc1979519, hpExp := Block76800.hpExp979519, ht := by decide },
  { original := ⟨76979, by norm_num⟩, p := 979519, hp := Block76800.hp979519, r := 411125, t := 329528, hrt := by decide, hc1 := Block76800.hc1979519, hpExp := Block76800.hpExp979519, ht := by decide },
  { original := ⟨76980, by norm_num⟩, p := 979519, hp := Block76800.hp979519, r := 978377, t := 641630, hrt := by decide, hc1 := Block76800.hc1979519, hpExp := Block76800.hpExp979519, ht := by decide },
  { original := ⟨76981, by norm_num⟩, p := 979541, hp := Block76800.hp979541, r := 223880, t := 25232, hrt := by decide, hc1 := Block76800.hc1979541, hpExp := Block76800.hpExp979541, ht := by decide },
  { original := ⟨76982, by norm_num⟩, p := 979549, hp := Block76800.hp979549, r := 219940, t := 785493, hrt := by decide, hc1 := Block76800.hc1979549, hpExp := Block76800.hpExp979549, ht := by decide },
  { original := ⟨76983, by norm_num⟩, p := 979691, hp := Block76800.hp979691, r := 200318, t := 336132, hrt := by decide, hc1 := Block76800.hc1979691, hpExp := Block76800.hpExp979691, ht := by decide },
  { original := ⟨76984, by norm_num⟩, p := 979709, hp := Block76800.hp979709, r := 142696, t := 217848, hrt := by decide, hc1 := Block76800.hc1979709, hpExp := Block76800.hpExp979709, ht := by decide },
  { original := ⟨76985, by norm_num⟩, p := 979709, hp := Block76800.hp979709, r := 355722, t := 435652, hrt := by decide, hc1 := Block76800.hc1979709, hpExp := Block76800.hpExp979709, ht := by decide },
  { original := ⟨76986, by norm_num⟩, p := 979709, hp := Block76800.hp979709, r := 358551, t := 326209, hrt := by decide, hc1 := Block76800.hc1979709, hpExp := Block76800.hpExp979709, ht := by decide },
  { original := ⟨76987, by norm_num⟩, p := 979717, hp := Block76800.hp979717, r := 723721, t := 564862, hrt := by decide, hc1 := Block76800.hc1979717, hpExp := Block76800.hpExp979717, ht := by decide },
  { original := ⟨76988, by norm_num⟩, p := 979747, hp := Block76800.hp979747, r := 366929, t := 951601, hrt := by decide, hc1 := Block76800.hc1979747, hpExp := Block76800.hpExp979747, ht := by decide },
  { original := ⟨76989, by norm_num⟩, p := 979757, hp := Block76800.hp979757, r := 726180, t := 832727, hrt := by decide, hc1 := Block76800.hc1979757, hpExp := Block76800.hpExp979757, ht := by decide },
  { original := ⟨76990, by norm_num⟩, p := 979787, hp := Block76800.hp979787, r := 726897, t := 538126, hrt := by decide, hc1 := Block76800.hc1979787, hpExp := Block76800.hpExp979787, ht := by decide },
  { original := ⟨76991, by norm_num⟩, p := 979807, hp := Block76800.hp979807, r := 392916, t := 838723, hrt := by decide, hc1 := Block76800.hc1979807, hpExp := Block76800.hpExp979807, ht := by decide },
  { original := ⟨76992, by norm_num⟩, p := 979807, hp := Block76800.hp979807, r := 740088, t := 146221, hrt := by decide, hc1 := Block76800.hc1979807, hpExp := Block76800.hpExp979807, ht := by decide },
  { original := ⟨76993, by norm_num⟩, p := 979807, hp := Block76800.hp979807, r := 859357, t := 974670, hrt := by decide, hc1 := Block76800.hc1979807, hpExp := Block76800.hpExp979807, ht := by decide },
  { original := ⟨76994, by norm_num⟩, p := 979819, hp := Block76800.hp979819, r := 705185, t := 646121, hrt := by decide, hc1 := Block76800.hc1979819, hpExp := Block76800.hpExp979819, ht := by decide },
  { original := ⟨76995, by norm_num⟩, p := 979873, hp := Block76800.hp979873, r := 643541, t := 850143, hrt := by decide, hc1 := Block76800.hc1979873, hpExp := Block76800.hpExp979873, ht := by decide },
  { original := ⟨76996, by norm_num⟩, p := 979883, hp := Block76800.hp979883, r := 394764, t := 247659, hrt := by decide, hc1 := Block76800.hc1979883, hpExp := Block76800.hpExp979883, ht := by decide },
  { original := ⟨76997, by norm_num⟩, p := 979889, hp := Block76800.hp979889, r := 473353, t := 545545, hrt := by decide, hc1 := Block76800.hc1979889, hpExp := Block76800.hpExp979889, ht := by decide },
  { original := ⟨76998, by norm_num⟩, p := 979889, hp := Block76800.hp979889, r := 621013, t := 536414, hrt := by decide, hc1 := Block76800.hc1979889, hpExp := Block76800.hpExp979889, ht := by decide },
  { original := ⟨76999, by norm_num⟩, p := 979889, hp := Block76800.hp979889, r := 794272, t := 877819, hrt := by decide, hc1 := Block76800.hc1979889, hpExp := Block76800.hpExp979889, ht := by decide },
  { original := ⟨77000, by norm_num⟩, p := 979907, hp := Block76800.hp979907, r := 934940, t := 800493, hrt := by decide, hc1 := Block76800.hc1979907, hpExp := Block76800.hpExp979907, ht := by decide },
  { original := ⟨77001, by norm_num⟩, p := 979921, hp := Block76800.hp979921, r := 554062, t := 642280, hrt := by decide, hc1 := Block76800.hc1979921, hpExp := Block76800.hpExp979921, ht := by decide },
  { original := ⟨77002, by norm_num⟩, p := 979969, hp := Block76800.hp979969, r := 243918, t := 601817, hrt := by decide, hc1 := Block76800.hc1979969, hpExp := Block76800.hpExp979969, ht := by decide },
  { original := ⟨77003, by norm_num⟩, p := 979969, hp := Block76800.hp979969, r := 925754, t := 164602, hrt := by decide, hc1 := Block76800.hc1979969, hpExp := Block76800.hpExp979969, ht := by decide },
  { original := ⟨77004, by norm_num⟩, p := 979969, hp := Block76800.hp979969, r := 952091, t := 213550, hrt := by decide, hc1 := Block76800.hc1979969, hpExp := Block76800.hpExp979969, ht := by decide },
  { original := ⟨77005, by norm_num⟩, p := 979987, hp := Block76800.hp979987, r := 680321, t := 344659, hrt := by decide, hc1 := Block76800.hc1979987, hpExp := Block76800.hpExp979987, ht := by decide },
  { original := ⟨77006, by norm_num⟩, p := 980047, hp := Block76800.hp980047, r := 294524, t := 650, hrt := by decide, hc1 := Block76800.hc1980047, hpExp := Block76800.hpExp980047, ht := by decide },
  { original := ⟨77007, by norm_num⟩, p := 980047, hp := Block76800.hp980047, r := 570260, t := 412727, hrt := by decide, hc1 := Block76800.hc1980047, hpExp := Block76800.hpExp980047, ht := by decide },
  { original := ⟨77008, by norm_num⟩, p := 980047, hp := Block76800.hp980047, r := 899960, t := 566670, hrt := by decide, hc1 := Block76800.hc1980047, hpExp := Block76800.hpExp980047, ht := by decide },
  { original := ⟨77009, by norm_num⟩, p := 980069, hp := Block76800.hp980069, r := 245266, t := 485238, hrt := by decide, hc1 := Block76800.hc1980069, hpExp := Block76800.hpExp980069, ht := by decide },
  { original := ⟨77010, by norm_num⟩, p := 980069, hp := Block76800.hp980069, r := 294009, t := 773939, hrt := by decide, hc1 := Block76800.hc1980069, hpExp := Block76800.hpExp980069, ht := by decide },
  { original := ⟨77011, by norm_num⟩, p := 980069, hp := Block76800.hp980069, r := 402266, t := 700961, hrt := by decide, hc1 := Block76800.hc1980069, hpExp := Block76800.hpExp980069, ht := by decide },
  { original := ⟨77012, by norm_num⟩, p := 980081, hp := Block76800.hp980081, r := 805446, t := 455591, hrt := by decide, hc1 := Block76800.hc1980081, hpExp := Block76800.hpExp980081, ht := by decide },
  { original := ⟨77013, by norm_num⟩, p := 980107, hp := Block76800.hp980107, r := 117880, t := 52113, hrt := by decide, hc1 := Block76800.hc1980107, hpExp := Block76800.hpExp980107, ht := by decide },
  { original := ⟨77014, by norm_num⟩, p := 980107, hp := Block76800.hp980107, r := 816202, t := 788009, hrt := by decide, hc1 := Block76800.hc1980107, hpExp := Block76800.hpExp980107, ht := by decide },
  { original := ⟨77015, by norm_num⟩, p := 980107, hp := Block76800.hp980107, r := 824254, t := 139985, hrt := by decide, hc1 := Block76800.hc1980107, hpExp := Block76800.hpExp980107, ht := by decide },
  { original := ⟨77016, by norm_num⟩, p := 980131, hp := Block76800.hp980131, r := 436749, t := 458190, hrt := by decide, hc1 := Block76800.hc1980131, hpExp := Block76800.hpExp980131, ht := by decide },
  { original := ⟨77017, by norm_num⟩, p := 980137, hp := Block76800.hp980137, r := 628178, t := 170216, hrt := by decide, hc1 := Block76800.hc1980137, hpExp := Block76800.hpExp980137, ht := by decide },
  { original := ⟨77018, by norm_num⟩, p := 980137, hp := Block76800.hp980137, r := 683235, t := 494576, hrt := by decide, hc1 := Block76800.hc1980137, hpExp := Block76800.hpExp980137, ht := by decide },
  { original := ⟨77019, by norm_num⟩, p := 980137, hp := Block76800.hp980137, r := 941665, t := 315345, hrt := by decide, hc1 := Block76800.hc1980137, hpExp := Block76800.hpExp980137, ht := by decide },
  { original := ⟨77020, by norm_num⟩, p := 980149, hp := Block76800.hp980149, r := 723005, t := 287065, hrt := by decide, hc1 := Block76800.hc1980149, hpExp := Block76800.hpExp980149, ht := by decide },
  { original := ⟨77021, by norm_num⟩, p := 980159, hp := Block76800.hp980159, r := 208610, t := 858099, hrt := by decide, hc1 := Block76800.hc1980159, hpExp := Block76800.hpExp980159, ht := by decide },
  { original := ⟨77022, by norm_num⟩, p := 980173, hp := Block76800.hp980173, r := 126024, t := 273992, hrt := by decide, hc1 := Block76800.hc1980173, hpExp := Block76800.hpExp980173, ht := by decide },
  { original := ⟨77023, by norm_num⟩, p := 980179, hp := Block76800.hp980179, r := 522381, t := 935652, hrt := by decide, hc1 := Block76800.hc1980179, hpExp := Block76800.hpExp980179, ht := by decide },
  { original := ⟨77024, by norm_num⟩, p := 980249, hp := Block76800.hp980249, r := 592876, t := 790709, hrt := by decide, hc1 := Block76800.hc1980249, hpExp := Block76800.hpExp980249, ht := by decide },
  { original := ⟨77025, by norm_num⟩, p := 980293, hp := Block76800.hp980293, r := 958931, t := 733724, hrt := by decide, hc1 := Block76800.hc1980293, hpExp := Block76800.hpExp980293, ht := by decide },
  { original := ⟨77026, by norm_num⟩, p := 980299, hp := Block76800.hp980299, r := 211242, t := 886198, hrt := by decide, hc1 := Block76800.hc1980299, hpExp := Block76800.hpExp980299, ht := by decide },
  { original := ⟨77027, by norm_num⟩, p := 980321, hp := Block76800.hp980321, r := 135340, t := 516534, hrt := by decide, hc1 := Block76800.hc1980321, hpExp := Block76800.hpExp980321, ht := by decide },
  { original := ⟨77028, by norm_num⟩, p := 980321, hp := Block76800.hp980321, r := 830679, t := 109618, hrt := by decide, hc1 := Block76800.hc1980321, hpExp := Block76800.hpExp980321, ht := by decide },
  { original := ⟨77029, by norm_num⟩, p := 980321, hp := Block76800.hp980321, r := 965682, t := 354169, hrt := by decide, hc1 := Block76800.hc1980321, hpExp := Block76800.hpExp980321, ht := by decide },
  { original := ⟨77030, by norm_num⟩, p := 980327, hp := Block76800.hp980327, r := 28703, t := 967586, hrt := by decide, hc1 := Block76800.hc1980327, hpExp := Block76800.hpExp980327, ht := by decide },
  { original := ⟨77031, by norm_num⟩, p := 980327, hp := Block76800.hp980327, r := 361776, t := 570804, hrt := by decide, hc1 := Block76800.hc1980327, hpExp := Block76800.hpExp980327, ht := by decide },
  { original := ⟨77032, by norm_num⟩, p := 980327, hp := Block76800.hp980327, r := 559964, t := 422264, hrt := by decide, hc1 := Block76800.hc1980327, hpExp := Block76800.hpExp980327, ht := by decide },
  { original := ⟨77033, by norm_num⟩, p := 980363, hp := Block76800.hp980363, r := 569497, t := 489573, hrt := by decide, hc1 := Block76800.hc1980363, hpExp := Block76800.hpExp980363, ht := by decide },
  { original := ⟨77034, by norm_num⟩, p := 980377, hp := Block76800.hp980377, r := 339196, t := 124747, hrt := by decide, hc1 := Block76800.hc1980377, hpExp := Block76800.hpExp980377, ht := by decide },
  { original := ⟨77035, by norm_num⟩, p := 980393, hp := Block76800.hp980393, r := 278672, t := 271219, hrt := by decide, hc1 := Block76800.hc1980393, hpExp := Block76800.hpExp980393, ht := by decide },
  { original := ⟨77036, by norm_num⟩, p := 980401, hp := Block76800.hp980401, r := 312552, t := 849072, hrt := by decide, hc1 := Block76800.hc1980401, hpExp := Block76800.hpExp980401, ht := by decide },
  { original := ⟨77037, by norm_num⟩, p := 980417, hp := Block76800.hp980417, r := 431807, t := 908913, hrt := by decide, hc1 := Block76800.hc1980417, hpExp := Block76800.hpExp980417, ht := by decide },
  { original := ⟨77038, by norm_num⟩, p := 980431, hp := Block76800.hp980431, r := 454155, t := 566264, hrt := by decide, hc1 := Block76800.hc1980431, hpExp := Block76800.hpExp980431, ht := by decide },
  { original := ⟨77039, by norm_num⟩, p := 980431, hp := Block76800.hp980431, r := 865752, t := 966037, hrt := by decide, hc1 := Block76800.hc1980431, hpExp := Block76800.hpExp980431, ht := by decide },
  { original := ⟨77040, by norm_num⟩, p := 980431, hp := Block76800.hp980431, r := 931250, t := 428561, hrt := by decide, hc1 := Block76800.hc1980431, hpExp := Block76800.hpExp980431, ht := by decide },
  { original := ⟨77041, by norm_num⟩, p := 980449, hp := Block76800.hp980449, r := 843258, t := 191142, hrt := by decide, hc1 := Block76800.hc1980449, hpExp := Block76800.hpExp980449, ht := by decide },
  { original := ⟨77042, by norm_num⟩, p := 980459, hp := Block76800.hp980459, r := 111920, t := 446322, hrt := by decide, hc1 := Block76800.hc1980459, hpExp := Block76800.hpExp980459, ht := by decide },
  { original := ⟨77043, by norm_num⟩, p := 980459, hp := Block76800.hp980459, r := 311110, t := 75080, hrt := by decide, hc1 := Block76800.hc1980459, hpExp := Block76800.hpExp980459, ht := by decide },
  { original := ⟨77044, by norm_num⟩, p := 980459, hp := Block76800.hp980459, r := 664102, t := 459057, hrt := by decide, hc1 := Block76800.hc1980459, hpExp := Block76800.hpExp980459, ht := by decide },
  { original := ⟨77045, by norm_num⟩, p := 980471, hp := Block76800.hp980471, r := 370478, t := 701330, hrt := by decide, hc1 := Block76800.hc1980471, hpExp := Block76800.hpExp980471, ht := by decide },
  { original := ⟨77046, by norm_num⟩, p := 980491, hp := Block76800.hp980491, r := 747973, t := 960987, hrt := by decide, hc1 := Block76800.hc1980491, hpExp := Block76800.hpExp980491, ht := by decide },
  { original := ⟨77047, by norm_num⟩, p := 980503, hp := Block76800.hp980503, r := 419923, t := 148534, hrt := by decide, hc1 := Block76800.hc1980503, hpExp := Block76800.hpExp980503, ht := by decide },
  { original := ⟨77048, by norm_num⟩, p := 980503, hp := Block76800.hp980503, r := 556026, t := 184038, hrt := by decide, hc1 := Block76800.hc1980503, hpExp := Block76800.hpExp980503, ht := by decide },
  { original := ⟨77049, by norm_num⟩, p := 980503, hp := Block76800.hp980503, r := 785457, t := 647931, hrt := by decide, hc1 := Block76800.hc1980503, hpExp := Block76800.hpExp980503, ht := by decide },
  { original := ⟨77050, by norm_num⟩, p := 980549, hp := Block76800.hp980549, r := 18146, t := 526990, hrt := by decide, hc1 := Block76800.hc1980549, hpExp := Block76800.hpExp980549, ht := by decide },
  { original := ⟨77051, by norm_num⟩, p := 980549, hp := Block76800.hp980549, r := 284569, t := 449062, hrt := by decide, hc1 := Block76800.hc1980549, hpExp := Block76800.hpExp980549, ht := by decide },
  { original := ⟨77052, by norm_num⟩, p := 980549, hp := Block76800.hp980549, r := 332495, t := 4497, hrt := by decide, hc1 := Block76800.hc1980549, hpExp := Block76800.hpExp980549, ht := by decide },
  { original := ⟨77053, by norm_num⟩, p := 980557, hp := Block76800.hp980557, r := 867608, t := 10655, hrt := by decide, hc1 := Block76800.hc1980557, hpExp := Block76800.hpExp980557, ht := by decide },
  { original := ⟨77054, by norm_num⟩, p := 980579, hp := Block76800.hp980579, r := 797598, t := 559255, hrt := by decide, hc1 := Block76800.hc1980579, hpExp := Block76800.hpExp980579, ht := by decide },
  { original := ⟨77055, by norm_num⟩, p := 980587, hp := Block76800.hp980587, r := 97313, t := 282355, hrt := by decide, hc1 := Block76800.hc1980587, hpExp := Block76800.hpExp980587, ht := by decide },
  { original := ⟨77056, by norm_num⟩, p := 980591, hp := Block76800.hp980591, r := 976949, t := 35911, hrt := by decide, hc1 := Block76800.hc1980591, hpExp := Block76800.hpExp980591, ht := by decide },
  { original := ⟨77057, by norm_num⟩, p := 980593, hp := Block76800.hp980593, r := 514313, t := 246345, hrt := by decide, hc1 := Block76800.hc1980593, hpExp := Block76800.hpExp980593, ht := by decide },
  { original := ⟨77058, by norm_num⟩, p := 980599, hp := Block76800.hp980599, r := 655916, t := 435055, hrt := by decide, hc1 := Block76800.hc1980599, hpExp := Block76800.hpExp980599, ht := by decide },
  { original := ⟨77059, by norm_num⟩, p := 980599, hp := Block76800.hp980599, r := 716018, t := 899965, hrt := by decide, hc1 := Block76800.hc1980599, hpExp := Block76800.hpExp980599, ht := by decide },
  { original := ⟨77060, by norm_num⟩, p := 980599, hp := Block76800.hp980599, r := 739547, t := 626178, hrt := by decide, hc1 := Block76800.hc1980599, hpExp := Block76800.hpExp980599, ht := by decide },
  { original := ⟨77061, by norm_num⟩, p := 980641, hp := Block76800.hp980641, r := 288551, t := 70747, hrt := by decide, hc1 := Block76800.hc1980641, hpExp := Block76800.hpExp980641, ht := by decide },
  { original := ⟨77062, by norm_num⟩, p := 980641, hp := Block76800.hp980641, r := 524001, t := 306772, hrt := by decide, hc1 := Block76800.hc1980641, hpExp := Block76800.hpExp980641, ht := by decide },
  { original := ⟨77063, by norm_num⟩, p := 980641, hp := Block76800.hp980641, r := 623210, t := 603122, hrt := by decide, hc1 := Block76800.hc1980641, hpExp := Block76800.hpExp980641, ht := by decide },
  { original := ⟨77064, by norm_num⟩, p := 980687, hp := Block76800.hp980687, r := 26386, t := 322822, hrt := by decide, hc1 := Block76800.hc1980687, hpExp := Block76800.hpExp980687, ht := by decide },
  { original := ⟨77065, by norm_num⟩, p := 980687, hp := Block76800.hp980687, r := 385408, t := 459387, hrt := by decide, hc1 := Block76800.hc1980687, hpExp := Block76800.hpExp980687, ht := by decide },
  { original := ⟨77066, by norm_num⟩, p := 980687, hp := Block76800.hp980687, r := 623621, t := 198478, hrt := by decide, hc1 := Block76800.hc1980687, hpExp := Block76800.hpExp980687, ht := by decide },
  { original := ⟨77067, by norm_num⟩, p := 980689, hp := Block76800.hp980689, r := 76462, t := 940357, hrt := by decide, hc1 := Block76800.hc1980689, hpExp := Block76800.hpExp980689, ht := by decide },
  { original := ⟨77068, by norm_num⟩, p := 980689, hp := Block76800.hp980689, r := 483454, t := 6391, hrt := by decide, hc1 := Block76800.hc1980689, hpExp := Block76800.hpExp980689, ht := by decide },
  { original := ⟨77069, by norm_num⟩, p := 980689, hp := Block76800.hp980689, r := 745159, t := 33941, hrt := by decide, hc1 := Block76800.hc1980689, hpExp := Block76800.hpExp980689, ht := by decide },
  { original := ⟨77070, by norm_num⟩, p := 980717, hp := Block76800.hp980717, r := 818676, t := 714638, hrt := by decide, hc1 := Block76800.hc1980717, hpExp := Block76800.hpExp980717, ht := by decide },
  { original := ⟨77071, by norm_num⟩, p := 980719, hp := Block76800.hp980719, r := 806354, t := 339535, hrt := by decide, hc1 := Block76800.hc1980719, hpExp := Block76800.hpExp980719, ht := by decide },
  { original := ⟨77072, by norm_num⟩, p := 980729, hp := Block76800.hp980729, r := 651154, t := 872749, hrt := by decide, hc1 := Block76800.hc1980729, hpExp := Block76800.hpExp980729, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime76800 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert76800 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert76800_original : CertSeq 76800 cert76800 := by intro i; fin_cases i <;> rfl

theorem cert76800_rawRoot (i : Fin 256) : rawEval (cert76800 i).p (cert76800 i).r = 0 := by
  exact cert_rawRoot (cert76800 i)

@[simp] theorem prime76800_absNorm (i : Fin 256) :
    (prime76800 i).asIdeal.absNorm = (cert76800 i).p := by
  simp [prime76800]

@[simp] theorem prime76800_inertiaDeg (i : Fin 256) :
    (prime76800 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime76800]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert76800_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert76800_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime76800_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime76800_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
