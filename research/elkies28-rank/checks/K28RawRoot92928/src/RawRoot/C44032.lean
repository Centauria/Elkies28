import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block44032
theorem hp534341 : Nat.Prime 534341 := by norm_num
theorem hc1534341 : (K28Cubic.c1 : ZMod 534341) ≠ 0 := by decide
theorem hpExp534341 : ¬ 534341 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 534341 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp534367 : Nat.Prime 534367 := by norm_num
theorem hc1534367 : (K28Cubic.c1 : ZMod 534367) ≠ 0 := by decide
theorem hpExp534367 : ¬ 534367 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 534367 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp534371 : Nat.Prime 534371 := by norm_num
theorem hc1534371 : (K28Cubic.c1 : ZMod 534371) ≠ 0 := by decide
theorem hpExp534371 : ¬ 534371 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 534371 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp534403 : Nat.Prime 534403 := by norm_num
theorem hc1534403 : (K28Cubic.c1 : ZMod 534403) ≠ 0 := by decide
theorem hpExp534403 : ¬ 534403 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 534403 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp534407 : Nat.Prime 534407 := by norm_num
theorem hc1534407 : (K28Cubic.c1 : ZMod 534407) ≠ 0 := by decide
theorem hpExp534407 : ¬ 534407 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 534407 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp534431 : Nat.Prime 534431 := by norm_num
theorem hc1534431 : (K28Cubic.c1 : ZMod 534431) ≠ 0 := by decide
theorem hpExp534431 : ¬ 534431 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 534431 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp534491 : Nat.Prime 534491 := by norm_num
theorem hc1534491 : (K28Cubic.c1 : ZMod 534491) ≠ 0 := by decide
theorem hpExp534491 : ¬ 534491 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 534491 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp534511 : Nat.Prime 534511 := by norm_num
theorem hc1534511 : (K28Cubic.c1 : ZMod 534511) ≠ 0 := by decide
theorem hpExp534511 : ¬ 534511 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 534511 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp534529 : Nat.Prime 534529 := by norm_num
theorem hc1534529 : (K28Cubic.c1 : ZMod 534529) ≠ 0 := by decide
theorem hpExp534529 : ¬ 534529 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 534529 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp534571 : Nat.Prime 534571 := by norm_num
theorem hc1534571 : (K28Cubic.c1 : ZMod 534571) ≠ 0 := by decide
theorem hpExp534571 : ¬ 534571 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 534571 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp534577 : Nat.Prime 534577 := by norm_num
theorem hc1534577 : (K28Cubic.c1 : ZMod 534577) ≠ 0 := by decide
theorem hpExp534577 : ¬ 534577 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 534577 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp534581 : Nat.Prime 534581 := by norm_num
theorem hc1534581 : (K28Cubic.c1 : ZMod 534581) ≠ 0 := by decide
theorem hpExp534581 : ¬ 534581 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 534581 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp534601 : Nat.Prime 534601 := by norm_num
theorem hc1534601 : (K28Cubic.c1 : ZMod 534601) ≠ 0 := by decide
theorem hpExp534601 : ¬ 534601 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 534601 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp534629 : Nat.Prime 534629 := by norm_num
theorem hc1534629 : (K28Cubic.c1 : ZMod 534629) ≠ 0 := by decide
theorem hpExp534629 : ¬ 534629 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 534629 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp534631 : Nat.Prime 534631 := by norm_num
theorem hc1534631 : (K28Cubic.c1 : ZMod 534631) ≠ 0 := by decide
theorem hpExp534631 : ¬ 534631 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 534631 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp534649 : Nat.Prime 534649 := by norm_num
theorem hc1534649 : (K28Cubic.c1 : ZMod 534649) ≠ 0 := by decide
theorem hpExp534649 : ¬ 534649 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 534649 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp534659 : Nat.Prime 534659 := by norm_num
theorem hc1534659 : (K28Cubic.c1 : ZMod 534659) ≠ 0 := by decide
theorem hpExp534659 : ¬ 534659 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 534659 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp534661 : Nat.Prime 534661 := by norm_num
theorem hc1534661 : (K28Cubic.c1 : ZMod 534661) ≠ 0 := by decide
theorem hpExp534661 : ¬ 534661 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 534661 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp534671 : Nat.Prime 534671 := by norm_num
theorem hc1534671 : (K28Cubic.c1 : ZMod 534671) ≠ 0 := by decide
theorem hpExp534671 : ¬ 534671 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 534671 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp534739 : Nat.Prime 534739 := by norm_num
theorem hc1534739 : (K28Cubic.c1 : ZMod 534739) ≠ 0 := by decide
theorem hpExp534739 : ¬ 534739 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 534739 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp534799 : Nat.Prime 534799 := by norm_num
theorem hc1534799 : (K28Cubic.c1 : ZMod 534799) ≠ 0 := by decide
theorem hpExp534799 : ¬ 534799 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 534799 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp534839 : Nat.Prime 534839 := by norm_num
theorem hc1534839 : (K28Cubic.c1 : ZMod 534839) ≠ 0 := by decide
theorem hpExp534839 : ¬ 534839 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 534839 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp534851 : Nat.Prime 534851 := by norm_num
theorem hc1534851 : (K28Cubic.c1 : ZMod 534851) ≠ 0 := by decide
theorem hpExp534851 : ¬ 534851 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 534851 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp534857 : Nat.Prime 534857 := by norm_num
theorem hc1534857 : (K28Cubic.c1 : ZMod 534857) ≠ 0 := by decide
theorem hpExp534857 : ¬ 534857 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 534857 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp534883 : Nat.Prime 534883 := by norm_num
theorem hc1534883 : (K28Cubic.c1 : ZMod 534883) ≠ 0 := by decide
theorem hpExp534883 : ¬ 534883 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 534883 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp534889 : Nat.Prime 534889 := by norm_num
theorem hc1534889 : (K28Cubic.c1 : ZMod 534889) ≠ 0 := by decide
theorem hpExp534889 : ¬ 534889 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 534889 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp534913 : Nat.Prime 534913 := by norm_num
theorem hc1534913 : (K28Cubic.c1 : ZMod 534913) ≠ 0 := by decide
theorem hpExp534913 : ¬ 534913 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 534913 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp534943 : Nat.Prime 534943 := by norm_num
theorem hc1534943 : (K28Cubic.c1 : ZMod 534943) ≠ 0 := by decide
theorem hpExp534943 : ¬ 534943 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 534943 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp535019 : Nat.Prime 535019 := by norm_num
theorem hc1535019 : (K28Cubic.c1 : ZMod 535019) ≠ 0 := by decide
theorem hpExp535019 : ¬ 535019 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 535019 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp535037 : Nat.Prime 535037 := by norm_num
theorem hc1535037 : (K28Cubic.c1 : ZMod 535037) ≠ 0 := by decide
theorem hpExp535037 : ¬ 535037 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 535037 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp535061 : Nat.Prime 535061 := by norm_num
theorem hc1535061 : (K28Cubic.c1 : ZMod 535061) ≠ 0 := by decide
theorem hpExp535061 : ¬ 535061 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 535061 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp535099 : Nat.Prime 535099 := by norm_num
theorem hc1535099 : (K28Cubic.c1 : ZMod 535099) ≠ 0 := by decide
theorem hpExp535099 : ¬ 535099 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 535099 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp535103 : Nat.Prime 535103 := by norm_num
theorem hc1535103 : (K28Cubic.c1 : ZMod 535103) ≠ 0 := by decide
theorem hpExp535103 : ¬ 535103 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 535103 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp535151 : Nat.Prime 535151 := by norm_num
theorem hc1535151 : (K28Cubic.c1 : ZMod 535151) ≠ 0 := by decide
theorem hpExp535151 : ¬ 535151 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 535151 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp535159 : Nat.Prime 535159 := by norm_num
theorem hc1535159 : (K28Cubic.c1 : ZMod 535159) ≠ 0 := by decide
theorem hpExp535159 : ¬ 535159 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 535159 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp535169 : Nat.Prime 535169 := by norm_num
theorem hc1535169 : (K28Cubic.c1 : ZMod 535169) ≠ 0 := by decide
theorem hpExp535169 : ¬ 535169 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 535169 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp535181 : Nat.Prime 535181 := by norm_num
theorem hc1535181 : (K28Cubic.c1 : ZMod 535181) ≠ 0 := by decide
theorem hpExp535181 : ¬ 535181 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 535181 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp535207 : Nat.Prime 535207 := by norm_num
theorem hc1535207 : (K28Cubic.c1 : ZMod 535207) ≠ 0 := by decide
theorem hpExp535207 : ¬ 535207 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 535207 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp535219 : Nat.Prime 535219 := by norm_num
theorem hc1535219 : (K28Cubic.c1 : ZMod 535219) ≠ 0 := by decide
theorem hpExp535219 : ¬ 535219 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 535219 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp535229 : Nat.Prime 535229 := by norm_num
theorem hc1535229 : (K28Cubic.c1 : ZMod 535229) ≠ 0 := by decide
theorem hpExp535229 : ¬ 535229 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 535229 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp535237 : Nat.Prime 535237 := by norm_num
theorem hc1535237 : (K28Cubic.c1 : ZMod 535237) ≠ 0 := by decide
theorem hpExp535237 : ¬ 535237 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 535237 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp535243 : Nat.Prime 535243 := by norm_num
theorem hc1535243 : (K28Cubic.c1 : ZMod 535243) ≠ 0 := by decide
theorem hpExp535243 : ¬ 535243 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 535243 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp535273 : Nat.Prime 535273 := by norm_num
theorem hc1535273 : (K28Cubic.c1 : ZMod 535273) ≠ 0 := by decide
theorem hpExp535273 : ¬ 535273 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 535273 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp535319 : Nat.Prime 535319 := by norm_num
theorem hc1535319 : (K28Cubic.c1 : ZMod 535319) ≠ 0 := by decide
theorem hpExp535319 : ¬ 535319 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 535319 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp535333 : Nat.Prime 535333 := by norm_num
theorem hc1535333 : (K28Cubic.c1 : ZMod 535333) ≠ 0 := by decide
theorem hpExp535333 : ¬ 535333 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 535333 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp535349 : Nat.Prime 535349 := by norm_num
theorem hc1535349 : (K28Cubic.c1 : ZMod 535349) ≠ 0 := by decide
theorem hpExp535349 : ¬ 535349 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 535349 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp535351 : Nat.Prime 535351 := by norm_num
theorem hc1535351 : (K28Cubic.c1 : ZMod 535351) ≠ 0 := by decide
theorem hpExp535351 : ¬ 535351 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 535351 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp535361 : Nat.Prime 535361 := by norm_num
theorem hc1535361 : (K28Cubic.c1 : ZMod 535361) ≠ 0 := by decide
theorem hpExp535361 : ¬ 535361 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 535361 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp535387 : Nat.Prime 535387 := by norm_num
theorem hc1535387 : (K28Cubic.c1 : ZMod 535387) ≠ 0 := by decide
theorem hpExp535387 : ¬ 535387 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 535387 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp535391 : Nat.Prime 535391 := by norm_num
theorem hc1535391 : (K28Cubic.c1 : ZMod 535391) ≠ 0 := by decide
theorem hpExp535391 : ¬ 535391 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 535391 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp535399 : Nat.Prime 535399 := by norm_num
theorem hc1535399 : (K28Cubic.c1 : ZMod 535399) ≠ 0 := by decide
theorem hpExp535399 : ¬ 535399 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 535399 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp535487 : Nat.Prime 535487 := by norm_num
theorem hc1535487 : (K28Cubic.c1 : ZMod 535487) ≠ 0 := by decide
theorem hpExp535487 : ¬ 535487 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 535487 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp535489 : Nat.Prime 535489 := by norm_num
theorem hc1535489 : (K28Cubic.c1 : ZMod 535489) ≠ 0 := by decide
theorem hpExp535489 : ¬ 535489 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 535489 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp535499 : Nat.Prime 535499 := by norm_num
theorem hc1535499 : (K28Cubic.c1 : ZMod 535499) ≠ 0 := by decide
theorem hpExp535499 : ¬ 535499 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 535499 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp535523 : Nat.Prime 535523 := by norm_num
theorem hc1535523 : (K28Cubic.c1 : ZMod 535523) ≠ 0 := by decide
theorem hpExp535523 : ¬ 535523 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 535523 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp535529 : Nat.Prime 535529 := by norm_num
theorem hc1535529 : (K28Cubic.c1 : ZMod 535529) ≠ 0 := by decide
theorem hpExp535529 : ¬ 535529 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 535529 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp535571 : Nat.Prime 535571 := by norm_num
theorem hc1535571 : (K28Cubic.c1 : ZMod 535571) ≠ 0 := by decide
theorem hpExp535571 : ¬ 535571 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 535571 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp535573 : Nat.Prime 535573 := by norm_num
theorem hc1535573 : (K28Cubic.c1 : ZMod 535573) ≠ 0 := by decide
theorem hpExp535573 : ¬ 535573 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 535573 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp535589 : Nat.Prime 535589 := by norm_num
theorem hc1535589 : (K28Cubic.c1 : ZMod 535589) ≠ 0 := by decide
theorem hpExp535589 : ¬ 535589 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 535589 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp535607 : Nat.Prime 535607 := by norm_num
theorem hc1535607 : (K28Cubic.c1 : ZMod 535607) ≠ 0 := by decide
theorem hpExp535607 : ¬ 535607 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 535607 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp535609 : Nat.Prime 535609 := by norm_num
theorem hc1535609 : (K28Cubic.c1 : ZMod 535609) ≠ 0 := by decide
theorem hpExp535609 : ¬ 535609 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 535609 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp535637 : Nat.Prime 535637 := by norm_num
theorem hc1535637 : (K28Cubic.c1 : ZMod 535637) ≠ 0 := by decide
theorem hpExp535637 : ¬ 535637 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 535637 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp535673 : Nat.Prime 535673 := by norm_num
theorem hc1535673 : (K28Cubic.c1 : ZMod 535673) ≠ 0 := by decide
theorem hpExp535673 : ¬ 535673 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 535673 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp535697 : Nat.Prime 535697 := by norm_num
theorem hc1535697 : (K28Cubic.c1 : ZMod 535697) ≠ 0 := by decide
theorem hpExp535697 : ¬ 535697 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 535697 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp535709 : Nat.Prime 535709 := by norm_num
theorem hc1535709 : (K28Cubic.c1 : ZMod 535709) ≠ 0 := by decide
theorem hpExp535709 : ¬ 535709 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 535709 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp535727 : Nat.Prime 535727 := by norm_num
theorem hc1535727 : (K28Cubic.c1 : ZMod 535727) ≠ 0 := by decide
theorem hpExp535727 : ¬ 535727 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 535727 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp535741 : Nat.Prime 535741 := by norm_num
theorem hc1535741 : (K28Cubic.c1 : ZMod 535741) ≠ 0 := by decide
theorem hpExp535741 : ¬ 535741 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 535741 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp535751 : Nat.Prime 535751 := by norm_num
theorem hc1535751 : (K28Cubic.c1 : ZMod 535751) ≠ 0 := by decide
theorem hpExp535751 : ¬ 535751 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 535751 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp535757 : Nat.Prime 535757 := by norm_num
theorem hc1535757 : (K28Cubic.c1 : ZMod 535757) ≠ 0 := by decide
theorem hpExp535757 : ¬ 535757 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 535757 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp535771 : Nat.Prime 535771 := by norm_num
theorem hc1535771 : (K28Cubic.c1 : ZMod 535771) ≠ 0 := by decide
theorem hpExp535771 : ¬ 535771 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 535771 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp535793 : Nat.Prime 535793 := by norm_num
theorem hc1535793 : (K28Cubic.c1 : ZMod 535793) ≠ 0 := by decide
theorem hpExp535793 : ¬ 535793 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 535793 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp535811 : Nat.Prime 535811 := by norm_num
theorem hc1535811 : (K28Cubic.c1 : ZMod 535811) ≠ 0 := by decide
theorem hpExp535811 : ¬ 535811 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 535811 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp535849 : Nat.Prime 535849 := by norm_num
theorem hc1535849 : (K28Cubic.c1 : ZMod 535849) ≠ 0 := by decide
theorem hpExp535849 : ¬ 535849 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 535849 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp535859 : Nat.Prime 535859 := by norm_num
theorem hc1535859 : (K28Cubic.c1 : ZMod 535859) ≠ 0 := by decide
theorem hpExp535859 : ¬ 535859 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 535859 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp535861 : Nat.Prime 535861 := by norm_num
theorem hc1535861 : (K28Cubic.c1 : ZMod 535861) ≠ 0 := by decide
theorem hpExp535861 : ¬ 535861 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 535861 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp535879 : Nat.Prime 535879 := by norm_num
theorem hc1535879 : (K28Cubic.c1 : ZMod 535879) ≠ 0 := by decide
theorem hpExp535879 : ¬ 535879 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 535879 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp535943 : Nat.Prime 535943 := by norm_num
theorem hc1535943 : (K28Cubic.c1 : ZMod 535943) ≠ 0 := by decide
theorem hpExp535943 : ¬ 535943 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 535943 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp535957 : Nat.Prime 535957 := by norm_num
theorem hc1535957 : (K28Cubic.c1 : ZMod 535957) ≠ 0 := by decide
theorem hpExp535957 : ¬ 535957 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 535957 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp535991 : Nat.Prime 535991 := by norm_num
theorem hc1535991 : (K28Cubic.c1 : ZMod 535991) ≠ 0 := by decide
theorem hpExp535991 : ¬ 535991 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 535991 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp536017 : Nat.Prime 536017 := by norm_num
theorem hc1536017 : (K28Cubic.c1 : ZMod 536017) ≠ 0 := by decide
theorem hpExp536017 : ¬ 536017 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 536017 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp536023 : Nat.Prime 536023 := by norm_num
theorem hc1536023 : (K28Cubic.c1 : ZMod 536023) ≠ 0 := by decide
theorem hpExp536023 : ¬ 536023 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 536023 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp536051 : Nat.Prime 536051 := by norm_num
theorem hc1536051 : (K28Cubic.c1 : ZMod 536051) ≠ 0 := by decide
theorem hpExp536051 : ¬ 536051 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 536051 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp536087 : Nat.Prime 536087 := by norm_num
theorem hc1536087 : (K28Cubic.c1 : ZMod 536087) ≠ 0 := by decide
theorem hpExp536087 : ¬ 536087 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 536087 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp536099 : Nat.Prime 536099 := by norm_num
theorem hc1536099 : (K28Cubic.c1 : ZMod 536099) ≠ 0 := by decide
theorem hpExp536099 : ¬ 536099 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 536099 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp536101 : Nat.Prime 536101 := by norm_num
theorem hc1536101 : (K28Cubic.c1 : ZMod 536101) ≠ 0 := by decide
theorem hpExp536101 : ¬ 536101 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 536101 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp536111 : Nat.Prime 536111 := by norm_num
theorem hc1536111 : (K28Cubic.c1 : ZMod 536111) ≠ 0 := by decide
theorem hpExp536111 : ¬ 536111 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 536111 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp536149 : Nat.Prime 536149 := by norm_num
theorem hc1536149 : (K28Cubic.c1 : ZMod 536149) ≠ 0 := by decide
theorem hpExp536149 : ¬ 536149 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 536149 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp536189 : Nat.Prime 536189 := by norm_num
theorem hc1536189 : (K28Cubic.c1 : ZMod 536189) ≠ 0 := by decide
theorem hpExp536189 : ¬ 536189 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 536189 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp536191 : Nat.Prime 536191 := by norm_num
theorem hc1536191 : (K28Cubic.c1 : ZMod 536191) ≠ 0 := by decide
theorem hpExp536191 : ¬ 536191 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 536191 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp536203 : Nat.Prime 536203 := by norm_num
theorem hc1536203 : (K28Cubic.c1 : ZMod 536203) ≠ 0 := by decide
theorem hpExp536203 : ¬ 536203 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 536203 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp536213 : Nat.Prime 536213 := by norm_num
theorem hc1536213 : (K28Cubic.c1 : ZMod 536213) ≠ 0 := by decide
theorem hpExp536213 : ¬ 536213 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 536213 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp536267 : Nat.Prime 536267 := by norm_num
theorem hc1536267 : (K28Cubic.c1 : ZMod 536267) ≠ 0 := by decide
theorem hpExp536267 : ¬ 536267 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 536267 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp536273 : Nat.Prime 536273 := by norm_num
theorem hc1536273 : (K28Cubic.c1 : ZMod 536273) ≠ 0 := by decide
theorem hpExp536273 : ¬ 536273 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 536273 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp536279 : Nat.Prime 536279 := by norm_num
theorem hc1536279 : (K28Cubic.c1 : ZMod 536279) ≠ 0 := by decide
theorem hpExp536279 : ¬ 536279 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 536279 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp536293 : Nat.Prime 536293 := by norm_num
theorem hc1536293 : (K28Cubic.c1 : ZMod 536293) ≠ 0 := by decide
theorem hpExp536293 : ¬ 536293 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 536293 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp536311 : Nat.Prime 536311 := by norm_num
theorem hc1536311 : (K28Cubic.c1 : ZMod 536311) ≠ 0 := by decide
theorem hpExp536311 : ¬ 536311 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 536311 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp536323 : Nat.Prime 536323 := by norm_num
theorem hc1536323 : (K28Cubic.c1 : ZMod 536323) ≠ 0 := by decide
theorem hpExp536323 : ¬ 536323 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 536323 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp536357 : Nat.Prime 536357 := by norm_num
theorem hc1536357 : (K28Cubic.c1 : ZMod 536357) ≠ 0 := by decide
theorem hpExp536357 : ¬ 536357 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 536357 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp536377 : Nat.Prime 536377 := by norm_num
theorem hc1536377 : (K28Cubic.c1 : ZMod 536377) ≠ 0 := by decide
theorem hpExp536377 : ¬ 536377 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 536377 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp536407 : Nat.Prime 536407 := by norm_num
theorem hc1536407 : (K28Cubic.c1 : ZMod 536407) ≠ 0 := by decide
theorem hpExp536407 : ¬ 536407 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 536407 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp536423 : Nat.Prime 536423 := by norm_num
theorem hc1536423 : (K28Cubic.c1 : ZMod 536423) ≠ 0 := by decide
theorem hpExp536423 : ¬ 536423 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 536423 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp536443 : Nat.Prime 536443 := by norm_num
theorem hc1536443 : (K28Cubic.c1 : ZMod 536443) ≠ 0 := by decide
theorem hpExp536443 : ¬ 536443 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 536443 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp536453 : Nat.Prime 536453 := by norm_num
theorem hc1536453 : (K28Cubic.c1 : ZMod 536453) ≠ 0 := by decide
theorem hpExp536453 : ¬ 536453 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 536453 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp536461 : Nat.Prime 536461 := by norm_num
theorem hc1536461 : (K28Cubic.c1 : ZMod 536461) ≠ 0 := by decide
theorem hpExp536461 : ¬ 536461 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 536461 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp536467 : Nat.Prime 536467 := by norm_num
theorem hc1536467 : (K28Cubic.c1 : ZMod 536467) ≠ 0 := by decide
theorem hpExp536467 : ¬ 536467 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 536467 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp536479 : Nat.Prime 536479 := by norm_num
theorem hc1536479 : (K28Cubic.c1 : ZMod 536479) ≠ 0 := by decide
theorem hpExp536479 : ¬ 536479 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 536479 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp536491 : Nat.Prime 536491 := by norm_num
theorem hc1536491 : (K28Cubic.c1 : ZMod 536491) ≠ 0 := by decide
theorem hpExp536491 : ¬ 536491 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 536491 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp536509 : Nat.Prime 536509 := by norm_num
theorem hc1536509 : (K28Cubic.c1 : ZMod 536509) ≠ 0 := by decide
theorem hpExp536509 : ¬ 536509 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 536509 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp536531 : Nat.Prime 536531 := by norm_num
theorem hc1536531 : (K28Cubic.c1 : ZMod 536531) ≠ 0 := by decide
theorem hpExp536531 : ¬ 536531 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 536531 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp536533 : Nat.Prime 536533 := by norm_num
theorem hc1536533 : (K28Cubic.c1 : ZMod 536533) ≠ 0 := by decide
theorem hpExp536533 : ¬ 536533 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 536533 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp536561 : Nat.Prime 536561 := by norm_num
theorem hc1536561 : (K28Cubic.c1 : ZMod 536561) ≠ 0 := by decide
theorem hpExp536561 : ¬ 536561 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 536561 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp536593 : Nat.Prime 536593 := by norm_num
theorem hc1536593 : (K28Cubic.c1 : ZMod 536593) ≠ 0 := by decide
theorem hpExp536593 : ¬ 536593 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 536593 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp536609 : Nat.Prime 536609 := by norm_num
theorem hc1536609 : (K28Cubic.c1 : ZMod 536609) ≠ 0 := by decide
theorem hpExp536609 : ¬ 536609 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 536609 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp536633 : Nat.Prime 536633 := by norm_num
theorem hc1536633 : (K28Cubic.c1 : ZMod 536633) ≠ 0 := by decide
theorem hpExp536633 : ¬ 536633 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 536633 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp536671 : Nat.Prime 536671 := by norm_num
theorem hc1536671 : (K28Cubic.c1 : ZMod 536671) ≠ 0 := by decide
theorem hpExp536671 : ¬ 536671 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 536671 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp536677 : Nat.Prime 536677 := by norm_num
theorem hc1536677 : (K28Cubic.c1 : ZMod 536677) ≠ 0 := by decide
theorem hpExp536677 : ¬ 536677 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 536677 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp536687 : Nat.Prime 536687 := by norm_num
theorem hc1536687 : (K28Cubic.c1 : ZMod 536687) ≠ 0 := by decide
theorem hpExp536687 : ¬ 536687 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 536687 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp536743 : Nat.Prime 536743 := by norm_num
theorem hc1536743 : (K28Cubic.c1 : ZMod 536743) ≠ 0 := by decide
theorem hpExp536743 : ¬ 536743 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 536743 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp536749 : Nat.Prime 536749 := by norm_num
theorem hc1536749 : (K28Cubic.c1 : ZMod 536749) ≠ 0 := by decide
theorem hpExp536749 : ¬ 536749 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 536749 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp536771 : Nat.Prime 536771 := by norm_num
theorem hc1536771 : (K28Cubic.c1 : ZMod 536771) ≠ 0 := by decide
theorem hpExp536771 : ¬ 536771 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 536771 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp536773 : Nat.Prime 536773 := by norm_num
theorem hc1536773 : (K28Cubic.c1 : ZMod 536773) ≠ 0 := by decide
theorem hpExp536773 : ¬ 536773 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 536773 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp536779 : Nat.Prime 536779 := by norm_num
theorem hc1536779 : (K28Cubic.c1 : ZMod 536779) ≠ 0 := by decide
theorem hpExp536779 : ¬ 536779 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 536779 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp536791 : Nat.Prime 536791 := by norm_num
theorem hc1536791 : (K28Cubic.c1 : ZMod 536791) ≠ 0 := by decide
theorem hpExp536791 : ¬ 536791 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 536791 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp536801 : Nat.Prime 536801 := by norm_num
theorem hc1536801 : (K28Cubic.c1 : ZMod 536801) ≠ 0 := by decide
theorem hpExp536801 : ¬ 536801 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 536801 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp536803 : Nat.Prime 536803 := by norm_num
theorem hc1536803 : (K28Cubic.c1 : ZMod 536803) ≠ 0 := by decide
theorem hpExp536803 : ¬ 536803 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 536803 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp536839 : Nat.Prime 536839 := by norm_num
theorem hc1536839 : (K28Cubic.c1 : ZMod 536839) ≠ 0 := by decide
theorem hpExp536839 : ¬ 536839 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 536839 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp536849 : Nat.Prime 536849 := by norm_num
theorem hc1536849 : (K28Cubic.c1 : ZMod 536849) ≠ 0 := by decide
theorem hpExp536849 : ¬ 536849 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 536849 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp536867 : Nat.Prime 536867 := by norm_num
theorem hc1536867 : (K28Cubic.c1 : ZMod 536867) ≠ 0 := by decide
theorem hpExp536867 : ¬ 536867 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 536867 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp536869 : Nat.Prime 536869 := by norm_num
theorem hc1536869 : (K28Cubic.c1 : ZMod 536869) ≠ 0 := by decide
theorem hpExp536869 : ¬ 536869 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 536869 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp536891 : Nat.Prime 536891 := by norm_num
theorem hc1536891 : (K28Cubic.c1 : ZMod 536891) ≠ 0 := by decide
theorem hpExp536891 : ¬ 536891 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 536891 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp536909 : Nat.Prime 536909 := by norm_num
theorem hc1536909 : (K28Cubic.c1 : ZMod 536909) ≠ 0 := by decide
theorem hpExp536909 : ¬ 536909 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 536909 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp536917 : Nat.Prime 536917 := by norm_num
theorem hc1536917 : (K28Cubic.c1 : ZMod 536917) ≠ 0 := by decide
theorem hpExp536917 : ¬ 536917 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 536917 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp536929 : Nat.Prime 536929 := by norm_num
theorem hc1536929 : (K28Cubic.c1 : ZMod 536929) ≠ 0 := by decide
theorem hpExp536929 : ¬ 536929 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 536929 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp536947 : Nat.Prime 536947 := by norm_num
theorem hc1536947 : (K28Cubic.c1 : ZMod 536947) ≠ 0 := by decide
theorem hpExp536947 : ¬ 536947 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 536947 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp536953 : Nat.Prime 536953 := by norm_num
theorem hc1536953 : (K28Cubic.c1 : ZMod 536953) ≠ 0 := by decide
theorem hpExp536953 : ¬ 536953 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 536953 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp536971 : Nat.Prime 536971 := by norm_num
theorem hc1536971 : (K28Cubic.c1 : ZMod 536971) ≠ 0 := by decide
theorem hpExp536971 : ¬ 536971 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 536971 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp536989 : Nat.Prime 536989 := by norm_num
theorem hc1536989 : (K28Cubic.c1 : ZMod 536989) ≠ 0 := by decide
theorem hpExp536989 : ¬ 536989 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 536989 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp536999 : Nat.Prime 536999 := by norm_num
theorem hc1536999 : (K28Cubic.c1 : ZMod 536999) ≠ 0 := by decide
theorem hpExp536999 : ¬ 536999 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 536999 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp537001 : Nat.Prime 537001 := by norm_num
theorem hc1537001 : (K28Cubic.c1 : ZMod 537001) ≠ 0 := by decide
theorem hpExp537001 : ¬ 537001 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 537001 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp537011 : Nat.Prime 537011 := by norm_num
theorem hc1537011 : (K28Cubic.c1 : ZMod 537011) ≠ 0 := by decide
theorem hpExp537011 : ¬ 537011 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 537011 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp537029 : Nat.Prime 537029 := by norm_num
theorem hc1537029 : (K28Cubic.c1 : ZMod 537029) ≠ 0 := by decide
theorem hpExp537029 : ¬ 537029 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 537029 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp537037 : Nat.Prime 537037 := by norm_num
theorem hc1537037 : (K28Cubic.c1 : ZMod 537037) ≠ 0 := by decide
theorem hpExp537037 : ¬ 537037 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 537037 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp537079 : Nat.Prime 537079 := by norm_num
theorem hc1537079 : (K28Cubic.c1 : ZMod 537079) ≠ 0 := by decide
theorem hpExp537079 : ¬ 537079 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 537079 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp537091 : Nat.Prime 537091 := by norm_num
theorem hc1537091 : (K28Cubic.c1 : ZMod 537091) ≠ 0 := by decide
theorem hpExp537091 : ¬ 537091 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 537091 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp537133 : Nat.Prime 537133 := by norm_num
theorem hc1537133 : (K28Cubic.c1 : ZMod 537133) ≠ 0 := by decide
theorem hpExp537133 : ¬ 537133 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 537133 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp537143 : Nat.Prime 537143 := by norm_num
theorem hc1537143 : (K28Cubic.c1 : ZMod 537143) ≠ 0 := by decide
theorem hpExp537143 : ¬ 537143 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 537143 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp537157 : Nat.Prime 537157 := by norm_num
theorem hc1537157 : (K28Cubic.c1 : ZMod 537157) ≠ 0 := by decide
theorem hpExp537157 : ¬ 537157 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 537157 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp537169 : Nat.Prime 537169 := by norm_num
theorem hc1537169 : (K28Cubic.c1 : ZMod 537169) ≠ 0 := by decide
theorem hpExp537169 : ¬ 537169 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 537169 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp537181 : Nat.Prime 537181 := by norm_num
theorem hc1537181 : (K28Cubic.c1 : ZMod 537181) ≠ 0 := by decide
theorem hpExp537181 : ¬ 537181 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 537181 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp537197 : Nat.Prime 537197 := by norm_num
theorem hc1537197 : (K28Cubic.c1 : ZMod 537197) ≠ 0 := by decide
theorem hpExp537197 : ¬ 537197 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 537197 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp537233 : Nat.Prime 537233 := by norm_num
theorem hc1537233 : (K28Cubic.c1 : ZMod 537233) ≠ 0 := by decide
theorem hpExp537233 : ¬ 537233 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 537233 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp537241 : Nat.Prime 537241 := by norm_num
theorem hc1537241 : (K28Cubic.c1 : ZMod 537241) ≠ 0 := by decide
theorem hpExp537241 : ¬ 537241 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 537241 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp537269 : Nat.Prime 537269 := by norm_num
theorem hc1537269 : (K28Cubic.c1 : ZMod 537269) ≠ 0 := by decide
theorem hpExp537269 : ¬ 537269 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 537269 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp537281 : Nat.Prime 537281 := by norm_num
theorem hc1537281 : (K28Cubic.c1 : ZMod 537281) ≠ 0 := by decide
theorem hpExp537281 : ¬ 537281 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 537281 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp537307 : Nat.Prime 537307 := by norm_num
theorem hc1537307 : (K28Cubic.c1 : ZMod 537307) ≠ 0 := by decide
theorem hpExp537307 : ¬ 537307 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 537307 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp537343 : Nat.Prime 537343 := by norm_num
theorem hc1537343 : (K28Cubic.c1 : ZMod 537343) ≠ 0 := by decide
theorem hpExp537343 : ¬ 537343 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 537343 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp537347 : Nat.Prime 537347 := by norm_num
theorem hc1537347 : (K28Cubic.c1 : ZMod 537347) ≠ 0 := by decide
theorem hpExp537347 : ¬ 537347 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 537347 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp537379 : Nat.Prime 537379 := by norm_num
theorem hc1537379 : (K28Cubic.c1 : ZMod 537379) ≠ 0 := by decide
theorem hpExp537379 : ¬ 537379 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 537379 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp537401 : Nat.Prime 537401 := by norm_num
theorem hc1537401 : (K28Cubic.c1 : ZMod 537401) ≠ 0 := by decide
theorem hpExp537401 : ¬ 537401 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 537401 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp537403 : Nat.Prime 537403 := by norm_num
theorem hc1537403 : (K28Cubic.c1 : ZMod 537403) ≠ 0 := by decide
theorem hpExp537403 : ¬ 537403 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 537403 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp537413 : Nat.Prime 537413 := by norm_num
theorem hc1537413 : (K28Cubic.c1 : ZMod 537413) ≠ 0 := by decide
theorem hpExp537413 : ¬ 537413 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 537413 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp537527 : Nat.Prime 537527 := by norm_num
theorem hc1537527 : (K28Cubic.c1 : ZMod 537527) ≠ 0 := by decide
theorem hpExp537527 : ¬ 537527 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 537527 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp537547 : Nat.Prime 537547 := by norm_num
theorem hc1537547 : (K28Cubic.c1 : ZMod 537547) ≠ 0 := by decide
theorem hpExp537547 : ¬ 537547 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 537547 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp537569 : Nat.Prime 537569 := by norm_num
theorem hc1537569 : (K28Cubic.c1 : ZMod 537569) ≠ 0 := by decide
theorem hpExp537569 : ¬ 537569 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 537569 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block44032

/-- Raw-root certificates 44032 through 44287; original columns are stored explicitly. -/
def cert44032 : Fin 256 → RootCert := ![
  { original := ⟨44049, by norm_num⟩, p := 534341, hp := Block44032.hp534341, r := 181973, t := 523723, hrt := by decide, hc1 := Block44032.hc1534341, hpExp := Block44032.hpExp534341, ht := by decide },
  { original := ⟨44050, by norm_num⟩, p := 534367, hp := Block44032.hp534367, r := 526952, t := 238979, hrt := by decide, hc1 := Block44032.hc1534367, hpExp := Block44032.hpExp534367, ht := by decide },
  { original := ⟨44051, by norm_num⟩, p := 534371, hp := Block44032.hp534371, r := 192769, t := 52179, hrt := by decide, hc1 := Block44032.hc1534371, hpExp := Block44032.hpExp534371, ht := by decide },
  { original := ⟨44052, by norm_num⟩, p := 534403, hp := Block44032.hp534403, r := 117371, t := 161036, hrt := by decide, hc1 := Block44032.hc1534403, hpExp := Block44032.hpExp534403, ht := by decide },
  { original := ⟨44053, by norm_num⟩, p := 534407, hp := Block44032.hp534407, r := 16654, t := 323596, hrt := by decide, hc1 := Block44032.hc1534407, hpExp := Block44032.hpExp534407, ht := by decide },
  { original := ⟨44054, by norm_num⟩, p := 534407, hp := Block44032.hp534407, r := 166388, t := 449754, hrt := by decide, hc1 := Block44032.hc1534407, hpExp := Block44032.hpExp534407, ht := by decide },
  { original := ⟨44055, by norm_num⟩, p := 534407, hp := Block44032.hp534407, r := 333312, t := 295464, hrt := by decide, hc1 := Block44032.hc1534407, hpExp := Block44032.hpExp534407, ht := by decide },
  { original := ⟨44056, by norm_num⟩, p := 534431, hp := Block44032.hp534431, r := 238988, t := 56424, hrt := by decide, hc1 := Block44032.hc1534431, hpExp := Block44032.hpExp534431, ht := by decide },
  { original := ⟨44057, by norm_num⟩, p := 534431, hp := Block44032.hp534431, r := 379599, t := 84197, hrt := by decide, hc1 := Block44032.hc1534431, hpExp := Block44032.hpExp534431, ht := by decide },
  { original := ⟨44058, by norm_num⟩, p := 534431, hp := Block44032.hp534431, r := 525911, t := 393810, hrt := by decide, hc1 := Block44032.hc1534431, hpExp := Block44032.hpExp534431, ht := by decide },
  { original := ⟨44059, by norm_num⟩, p := 534491, hp := Block44032.hp534491, r := 159587, t := 84126, hrt := by decide, hc1 := Block44032.hc1534491, hpExp := Block44032.hpExp534491, ht := by decide },
  { original := ⟨44060, by norm_num⟩, p := 534491, hp := Block44032.hp534491, r := 212023, t := 4100, hrt := by decide, hc1 := Block44032.hc1534491, hpExp := Block44032.hpExp534491, ht := by decide },
  { original := ⟨44061, by norm_num⟩, p := 534491, hp := Block44032.hp534491, r := 458541, t := 446265, hrt := by decide, hc1 := Block44032.hc1534491, hpExp := Block44032.hpExp534491, ht := by decide },
  { original := ⟨44062, by norm_num⟩, p := 534511, hp := Block44032.hp534511, r := 7599, t := 151894, hrt := by decide, hc1 := Block44032.hc1534511, hpExp := Block44032.hpExp534511, ht := by decide },
  { original := ⟨44063, by norm_num⟩, p := 534529, hp := Block44032.hp534529, r := 145306, t := 414968, hrt := by decide, hc1 := Block44032.hc1534529, hpExp := Block44032.hpExp534529, ht := by decide },
  { original := ⟨44064, by norm_num⟩, p := 534529, hp := Block44032.hp534529, r := 499148, t := 78313, hrt := by decide, hc1 := Block44032.hc1534529, hpExp := Block44032.hpExp534529, ht := by decide },
  { original := ⟨44065, by norm_num⟩, p := 534529, hp := Block44032.hp534529, r := 500634, t := 41248, hrt := by decide, hc1 := Block44032.hc1534529, hpExp := Block44032.hpExp534529, ht := by decide },
  { original := ⟨44066, by norm_num⟩, p := 534571, hp := Block44032.hp534571, r := 320089, t := 163805, hrt := by decide, hc1 := Block44032.hc1534571, hpExp := Block44032.hpExp534571, ht := by decide },
  { original := ⟨44067, by norm_num⟩, p := 534577, hp := Block44032.hp534577, r := 250694, t := 394709, hrt := by decide, hc1 := Block44032.hc1534577, hpExp := Block44032.hpExp534577, ht := by decide },
  { original := ⟨44068, by norm_num⟩, p := 534581, hp := Block44032.hp534581, r := 9333, t := 433993, hrt := by decide, hc1 := Block44032.hc1534581, hpExp := Block44032.hpExp534581, ht := by decide },
  { original := ⟨44069, by norm_num⟩, p := 534601, hp := Block44032.hp534601, r := 118955, t := 366773, hrt := by decide, hc1 := Block44032.hc1534601, hpExp := Block44032.hpExp534601, ht := by decide },
  { original := ⟨44070, by norm_num⟩, p := 534601, hp := Block44032.hp534601, r := 310754, t := 76964, hrt := by decide, hc1 := Block44032.hc1534601, hpExp := Block44032.hpExp534601, ht := by decide },
  { original := ⟨44071, by norm_num⟩, p := 534601, hp := Block44032.hp534601, r := 500646, t := 90864, hrt := by decide, hc1 := Block44032.hc1534601, hpExp := Block44032.hpExp534601, ht := by decide },
  { original := ⟨44072, by norm_num⟩, p := 534629, hp := Block44032.hp534629, r := 488186, t := 162419, hrt := by decide, hc1 := Block44032.hc1534629, hpExp := Block44032.hpExp534629, ht := by decide },
  { original := ⟨44073, by norm_num⟩, p := 534631, hp := Block44032.hp534631, r := 149688, t := 405002, hrt := by decide, hc1 := Block44032.hc1534631, hpExp := Block44032.hpExp534631, ht := by decide },
  { original := ⟨44074, by norm_num⟩, p := 534649, hp := Block44032.hp534649, r := 466794, t := 373255, hrt := by decide, hc1 := Block44032.hc1534649, hpExp := Block44032.hpExp534649, ht := by decide },
  { original := ⟨44075, by norm_num⟩, p := 534659, hp := Block44032.hp534659, r := 447198, t := 227275, hrt := by decide, hc1 := Block44032.hc1534659, hpExp := Block44032.hpExp534659, ht := by decide },
  { original := ⟨44076, by norm_num⟩, p := 534661, hp := Block44032.hp534661, r := 248599, t := 82161, hrt := by decide, hc1 := Block44032.hc1534661, hpExp := Block44032.hpExp534661, ht := by decide },
  { original := ⟨44077, by norm_num⟩, p := 534671, hp := Block44032.hp534671, r := 4099, t := 497387, hrt := by decide, hc1 := Block44032.hc1534671, hpExp := Block44032.hpExp534671, ht := by decide },
  { original := ⟨44078, by norm_num⟩, p := 534739, hp := Block44032.hp534739, r := 104726, t := 58228, hrt := by decide, hc1 := Block44032.hc1534739, hpExp := Block44032.hpExp534739, ht := by decide },
  { original := ⟨44079, by norm_num⟩, p := 534799, hp := Block44032.hp534799, r := 526023, t := 498138, hrt := by decide, hc1 := Block44032.hc1534799, hpExp := Block44032.hpExp534799, ht := by decide },
  { original := ⟨44080, by norm_num⟩, p := 534839, hp := Block44032.hp534839, r := 340531, t := 485371, hrt := by decide, hc1 := Block44032.hc1534839, hpExp := Block44032.hpExp534839, ht := by decide },
  { original := ⟨44081, by norm_num⟩, p := 534851, hp := Block44032.hp534851, r := 462580, t := 346551, hrt := by decide, hc1 := Block44032.hc1534851, hpExp := Block44032.hpExp534851, ht := by decide },
  { original := ⟨44082, by norm_num⟩, p := 534857, hp := Block44032.hp534857, r := 481226, t := 229921, hrt := by decide, hc1 := Block44032.hc1534857, hpExp := Block44032.hpExp534857, ht := by decide },
  { original := ⟨44083, by norm_num⟩, p := 534883, hp := Block44032.hp534883, r := 80741, t := 443528, hrt := by decide, hc1 := Block44032.hc1534883, hpExp := Block44032.hpExp534883, ht := by decide },
  { original := ⟨44084, by norm_num⟩, p := 534889, hp := Block44032.hp534889, r := 145703, t := 181748, hrt := by decide, hc1 := Block44032.hc1534889, hpExp := Block44032.hpExp534889, ht := by decide },
  { original := ⟨44085, by norm_num⟩, p := 534889, hp := Block44032.hp534889, r := 209508, t := 224451, hrt := by decide, hc1 := Block44032.hc1534889, hpExp := Block44032.hpExp534889, ht := by decide },
  { original := ⟨44086, by norm_num⟩, p := 534889, hp := Block44032.hp534889, r := 302913, t := 128690, hrt := by decide, hc1 := Block44032.hc1534889, hpExp := Block44032.hpExp534889, ht := by decide },
  { original := ⟨44087, by norm_num⟩, p := 534913, hp := Block44032.hp534913, r := 5343, t := 494661, hrt := by decide, hc1 := Block44032.hc1534913, hpExp := Block44032.hpExp534913, ht := by decide },
  { original := ⟨44088, by norm_num⟩, p := 534943, hp := Block44032.hp534943, r := 486552, t := 36668, hrt := by decide, hc1 := Block44032.hc1534943, hpExp := Block44032.hpExp534943, ht := by decide },
  { original := ⟨44089, by norm_num⟩, p := 535019, hp := Block44032.hp535019, r := 497552, t := 72613, hrt := by decide, hc1 := Block44032.hc1535019, hpExp := Block44032.hpExp535019, ht := by decide },
  { original := ⟨44090, by norm_num⟩, p := 535037, hp := Block44032.hp535037, r := 417581, t := 463860, hrt := by decide, hc1 := Block44032.hc1535037, hpExp := Block44032.hpExp535037, ht := by decide },
  { original := ⟨44091, by norm_num⟩, p := 535061, hp := Block44032.hp535061, r := 339063, t := 273645, hrt := by decide, hc1 := Block44032.hc1535061, hpExp := Block44032.hpExp535061, ht := by decide },
  { original := ⟨44092, by norm_num⟩, p := 535061, hp := Block44032.hp535061, r := 350431, t := 150419, hrt := by decide, hc1 := Block44032.hc1535061, hpExp := Block44032.hpExp535061, ht := by decide },
  { original := ⟨44093, by norm_num⟩, p := 535061, hp := Block44032.hp535061, r := 531747, t := 110997, hrt := by decide, hc1 := Block44032.hc1535061, hpExp := Block44032.hpExp535061, ht := by decide },
  { original := ⟨44094, by norm_num⟩, p := 535099, hp := Block44032.hp535099, r := 250257, t := 75725, hrt := by decide, hc1 := Block44032.hc1535099, hpExp := Block44032.hpExp535099, ht := by decide },
  { original := ⟨44095, by norm_num⟩, p := 535103, hp := Block44032.hp535103, r := 249153, t := 35843, hrt := by decide, hc1 := Block44032.hc1535103, hpExp := Block44032.hpExp535103, ht := by decide },
  { original := ⟨44096, by norm_num⟩, p := 535151, hp := Block44032.hp535151, r := 57153, t := 65553, hrt := by decide, hc1 := Block44032.hc1535151, hpExp := Block44032.hpExp535151, ht := by decide },
  { original := ⟨44097, by norm_num⟩, p := 535151, hp := Block44032.hp535151, r := 352654, t := 388313, hrt := by decide, hc1 := Block44032.hc1535151, hpExp := Block44032.hpExp535151, ht := by decide },
  { original := ⟨44098, by norm_num⟩, p := 535151, hp := Block44032.hp535151, r := 491818, t := 81285, hrt := by decide, hc1 := Block44032.hc1535151, hpExp := Block44032.hpExp535151, ht := by decide },
  { original := ⟨44099, by norm_num⟩, p := 535159, hp := Block44032.hp535159, r := 104661, t := 186350, hrt := by decide, hc1 := Block44032.hc1535159, hpExp := Block44032.hpExp535159, ht := by decide },
  { original := ⟨44100, by norm_num⟩, p := 535169, hp := Block44032.hp535169, r := 524810, t := 94539, hrt := by decide, hc1 := Block44032.hc1535169, hpExp := Block44032.hpExp535169, ht := by decide },
  { original := ⟨44101, by norm_num⟩, p := 535181, hp := Block44032.hp535181, r := 62591, t := 272470, hrt := by decide, hc1 := Block44032.hc1535181, hpExp := Block44032.hpExp535181, ht := by decide },
  { original := ⟨44102, by norm_num⟩, p := 535181, hp := Block44032.hp535181, r := 110232, t := 192129, hrt := by decide, hc1 := Block44032.hc1535181, hpExp := Block44032.hpExp535181, ht := by decide },
  { original := ⟨44103, by norm_num⟩, p := 535181, hp := Block44032.hp535181, r := 490176, t := 70582, hrt := by decide, hc1 := Block44032.hc1535181, hpExp := Block44032.hpExp535181, ht := by decide },
  { original := ⟨44104, by norm_num⟩, p := 535207, hp := Block44032.hp535207, r := 194719, t := 155053, hrt := by decide, hc1 := Block44032.hc1535207, hpExp := Block44032.hpExp535207, ht := by decide },
  { original := ⟨44105, by norm_num⟩, p := 535219, hp := Block44032.hp535219, r := 174679, t := 158942, hrt := by decide, hc1 := Block44032.hc1535219, hpExp := Block44032.hpExp535219, ht := by decide },
  { original := ⟨44106, by norm_num⟩, p := 535229, hp := Block44032.hp535229, r := 311456, t := 345433, hrt := by decide, hc1 := Block44032.hc1535229, hpExp := Block44032.hpExp535229, ht := by decide },
  { original := ⟨44107, by norm_num⟩, p := 535237, hp := Block44032.hp535237, r := 154500, t := 414178, hrt := by decide, hc1 := Block44032.hc1535237, hpExp := Block44032.hpExp535237, ht := by decide },
  { original := ⟨44108, by norm_num⟩, p := 535243, hp := Block44032.hp535243, r := 170014, t := 458239, hrt := by decide, hc1 := Block44032.hc1535243, hpExp := Block44032.hpExp535243, ht := by decide },
  { original := ⟨44109, by norm_num⟩, p := 535273, hp := Block44032.hp535273, r := 233545, t := 139820, hrt := by decide, hc1 := Block44032.hc1535273, hpExp := Block44032.hpExp535273, ht := by decide },
  { original := ⟨44110, by norm_num⟩, p := 535319, hp := Block44032.hp535319, r := 189502, t := 230178, hrt := by decide, hc1 := Block44032.hc1535319, hpExp := Block44032.hpExp535319, ht := by decide },
  { original := ⟨44111, by norm_num⟩, p := 535333, hp := Block44032.hp535333, r := 41218, t := 57587, hrt := by decide, hc1 := Block44032.hc1535333, hpExp := Block44032.hpExp535333, ht := by decide },
  { original := ⟨44112, by norm_num⟩, p := 535349, hp := Block44032.hp535349, r := 489021, t := 216013, hrt := by decide, hc1 := Block44032.hc1535349, hpExp := Block44032.hpExp535349, ht := by decide },
  { original := ⟨44113, by norm_num⟩, p := 535351, hp := Block44032.hp535351, r := 199259, t := 525395, hrt := by decide, hc1 := Block44032.hc1535351, hpExp := Block44032.hpExp535351, ht := by decide },
  { original := ⟨44114, by norm_num⟩, p := 535361, hp := Block44032.hp535361, r := 311688, t := 473952, hrt := by decide, hc1 := Block44032.hc1535361, hpExp := Block44032.hpExp535361, ht := by decide },
  { original := ⟨44115, by norm_num⟩, p := 535361, hp := Block44032.hp535361, r := 418257, t := 140793, hrt := by decide, hc1 := Block44032.hc1535361, hpExp := Block44032.hpExp535361, ht := by decide },
  { original := ⟨44116, by norm_num⟩, p := 535361, hp := Block44032.hp535361, r := 444735, t := 455977, hrt := by decide, hc1 := Block44032.hc1535361, hpExp := Block44032.hpExp535361, ht := by decide },
  { original := ⟨44117, by norm_num⟩, p := 535387, hp := Block44032.hp535387, r := 157569, t := 441494, hrt := by decide, hc1 := Block44032.hc1535387, hpExp := Block44032.hpExp535387, ht := by decide },
  { original := ⟨44118, by norm_num⟩, p := 535391, hp := Block44032.hp535391, r := 405872, t := 459395, hrt := by decide, hc1 := Block44032.hc1535391, hpExp := Block44032.hpExp535391, ht := by decide },
  { original := ⟨44119, by norm_num⟩, p := 535399, hp := Block44032.hp535399, r := 76097, t := 150025, hrt := by decide, hc1 := Block44032.hc1535399, hpExp := Block44032.hpExp535399, ht := by decide },
  { original := ⟨44120, by norm_num⟩, p := 535487, hp := Block44032.hp535487, r := 529631, t := 210270, hrt := by decide, hc1 := Block44032.hc1535487, hpExp := Block44032.hpExp535487, ht := by decide },
  { original := ⟨44121, by norm_num⟩, p := 535489, hp := Block44032.hp535489, r := 40001, t := 189844, hrt := by decide, hc1 := Block44032.hc1535489, hpExp := Block44032.hpExp535489, ht := by decide },
  { original := ⟨44122, by norm_num⟩, p := 535499, hp := Block44032.hp535499, r := 102985, t := 42564, hrt := by decide, hc1 := Block44032.hc1535499, hpExp := Block44032.hpExp535499, ht := by decide },
  { original := ⟨44123, by norm_num⟩, p := 535499, hp := Block44032.hp535499, r := 364963, t := 263887, hrt := by decide, hc1 := Block44032.hc1535499, hpExp := Block44032.hpExp535499, ht := by decide },
  { original := ⟨44124, by norm_num⟩, p := 535499, hp := Block44032.hp535499, r := 528076, t := 229048, hrt := by decide, hc1 := Block44032.hc1535499, hpExp := Block44032.hpExp535499, ht := by decide },
  { original := ⟨44125, by norm_num⟩, p := 535523, hp := Block44032.hp535523, r := 493695, t := 328469, hrt := by decide, hc1 := Block44032.hc1535523, hpExp := Block44032.hpExp535523, ht := by decide },
  { original := ⟨44126, by norm_num⟩, p := 535529, hp := Block44032.hp535529, r := 143680, t := 17258, hrt := by decide, hc1 := Block44032.hc1535529, hpExp := Block44032.hpExp535529, ht := by decide },
  { original := ⟨44127, by norm_num⟩, p := 535571, hp := Block44032.hp535571, r := 205344, t := 337093, hrt := by decide, hc1 := Block44032.hc1535571, hpExp := Block44032.hpExp535571, ht := by decide },
  { original := ⟨44128, by norm_num⟩, p := 535573, hp := Block44032.hp535573, r := 490261, t := 389402, hrt := by decide, hc1 := Block44032.hc1535573, hpExp := Block44032.hpExp535573, ht := by decide },
  { original := ⟨44129, by norm_num⟩, p := 535589, hp := Block44032.hp535589, r := 468738, t := 509407, hrt := by decide, hc1 := Block44032.hc1535589, hpExp := Block44032.hpExp535589, ht := by decide },
  { original := ⟨44130, by norm_num⟩, p := 535589, hp := Block44032.hp535589, r := 491138, t := 125862, hrt := by decide, hc1 := Block44032.hc1535589, hpExp := Block44032.hpExp535589, ht := by decide },
  { original := ⟨44131, by norm_num⟩, p := 535589, hp := Block44032.hp535589, r := 491924, t := 435909, hrt := by decide, hc1 := Block44032.hc1535589, hpExp := Block44032.hpExp535589, ht := by decide },
  { original := ⟨44132, by norm_num⟩, p := 535607, hp := Block44032.hp535607, r := 30837, t := 135858, hrt := by decide, hc1 := Block44032.hc1535607, hpExp := Block44032.hpExp535607, ht := by decide },
  { original := ⟨44133, by norm_num⟩, p := 535607, hp := Block44032.hp535607, r := 255410, t := 508515, hrt := by decide, hc1 := Block44032.hc1535607, hpExp := Block44032.hpExp535607, ht := by decide },
  { original := ⟨44134, by norm_num⟩, p := 535607, hp := Block44032.hp535607, r := 438686, t := 426841, hrt := by decide, hc1 := Block44032.hc1535607, hpExp := Block44032.hpExp535607, ht := by decide },
  { original := ⟨44135, by norm_num⟩, p := 535609, hp := Block44032.hp535609, r := 261473, t := 386427, hrt := by decide, hc1 := Block44032.hc1535609, hpExp := Block44032.hpExp535609, ht := by decide },
  { original := ⟨44136, by norm_num⟩, p := 535637, hp := Block44032.hp535637, r := 8211, t := 318558, hrt := by decide, hc1 := Block44032.hc1535637, hpExp := Block44032.hpExp535637, ht := by decide },
  { original := ⟨44137, by norm_num⟩, p := 535637, hp := Block44032.hp535637, r := 85006, t := 195691, hrt := by decide, hc1 := Block44032.hc1535637, hpExp := Block44032.hpExp535637, ht := by decide },
  { original := ⟨44138, by norm_num⟩, p := 535637, hp := Block44032.hp535637, r := 356951, t := 21388, hrt := by decide, hc1 := Block44032.hc1535637, hpExp := Block44032.hpExp535637, ht := by decide },
  { original := ⟨44139, by norm_num⟩, p := 535673, hp := Block44032.hp535673, r := 156048, t := 55777, hrt := by decide, hc1 := Block44032.hc1535673, hpExp := Block44032.hpExp535673, ht := by decide },
  { original := ⟨44140, by norm_num⟩, p := 535697, hp := Block44032.hp535697, r := 143432, t := 6004, hrt := by decide, hc1 := Block44032.hc1535697, hpExp := Block44032.hpExp535697, ht := by decide },
  { original := ⟨44141, by norm_num⟩, p := 535697, hp := Block44032.hp535697, r := 417214, t := 330595, hrt := by decide, hc1 := Block44032.hc1535697, hpExp := Block44032.hpExp535697, ht := by decide },
  { original := ⟨44142, by norm_num⟩, p := 535697, hp := Block44032.hp535697, r := 511665, t := 199098, hrt := by decide, hc1 := Block44032.hc1535697, hpExp := Block44032.hpExp535697, ht := by decide },
  { original := ⟨44143, by norm_num⟩, p := 535709, hp := Block44032.hp535709, r := 178835, t := 125806, hrt := by decide, hc1 := Block44032.hc1535709, hpExp := Block44032.hpExp535709, ht := by decide },
  { original := ⟨44144, by norm_num⟩, p := 535727, hp := Block44032.hp535727, r := 480098, t := 297071, hrt := by decide, hc1 := Block44032.hc1535727, hpExp := Block44032.hpExp535727, ht := by decide },
  { original := ⟨44145, by norm_num⟩, p := 535741, hp := Block44032.hp535741, r := 277531, t := 151753, hrt := by decide, hc1 := Block44032.hc1535741, hpExp := Block44032.hpExp535741, ht := by decide },
  { original := ⟨44146, by norm_num⟩, p := 535751, hp := Block44032.hp535751, r := 428870, t := 119401, hrt := by decide, hc1 := Block44032.hc1535751, hpExp := Block44032.hpExp535751, ht := by decide },
  { original := ⟨44147, by norm_num⟩, p := 535757, hp := Block44032.hp535757, r := 197822, t := 515837, hrt := by decide, hc1 := Block44032.hc1535757, hpExp := Block44032.hpExp535757, ht := by decide },
  { original := ⟨44148, by norm_num⟩, p := 535771, hp := Block44032.hp535771, r := 290638, t := 311986, hrt := by decide, hc1 := Block44032.hc1535771, hpExp := Block44032.hpExp535771, ht := by decide },
  { original := ⟨44149, by norm_num⟩, p := 535771, hp := Block44032.hp535771, r := 380158, t := 58562, hrt := by decide, hc1 := Block44032.hc1535771, hpExp := Block44032.hpExp535771, ht := by decide },
  { original := ⟨44150, by norm_num⟩, p := 535771, hp := Block44032.hp535771, r := 501531, t := 165223, hrt := by decide, hc1 := Block44032.hc1535771, hpExp := Block44032.hpExp535771, ht := by decide },
  { original := ⟨44151, by norm_num⟩, p := 535793, hp := Block44032.hp535793, r := 315794, t := 359628, hrt := by decide, hc1 := Block44032.hc1535793, hpExp := Block44032.hpExp535793, ht := by decide },
  { original := ⟨44152, by norm_num⟩, p := 535811, hp := Block44032.hp535811, r := 327759, t := 321663, hrt := by decide, hc1 := Block44032.hc1535811, hpExp := Block44032.hpExp535811, ht := by decide },
  { original := ⟨44153, by norm_num⟩, p := 535849, hp := Block44032.hp535849, r := 95397, t := 502736, hrt := by decide, hc1 := Block44032.hc1535849, hpExp := Block44032.hpExp535849, ht := by decide },
  { original := ⟨44154, by norm_num⟩, p := 535859, hp := Block44032.hp535859, r := 376581, t := 470837, hrt := by decide, hc1 := Block44032.hc1535859, hpExp := Block44032.hpExp535859, ht := by decide },
  { original := ⟨44155, by norm_num⟩, p := 535861, hp := Block44032.hp535861, r := 51847, t := 7325, hrt := by decide, hc1 := Block44032.hc1535861, hpExp := Block44032.hpExp535861, ht := by decide },
  { original := ⟨44156, by norm_num⟩, p := 535861, hp := Block44032.hp535861, r := 328331, t := 429778, hrt := by decide, hc1 := Block44032.hc1535861, hpExp := Block44032.hpExp535861, ht := by decide },
  { original := ⟨44157, by norm_num⟩, p := 535861, hp := Block44032.hp535861, r := 519119, t := 98758, hrt := by decide, hc1 := Block44032.hc1535861, hpExp := Block44032.hpExp535861, ht := by decide },
  { original := ⟨44158, by norm_num⟩, p := 535879, hp := Block44032.hp535879, r := 517461, t := 213260, hrt := by decide, hc1 := Block44032.hc1535879, hpExp := Block44032.hpExp535879, ht := by decide },
  { original := ⟨44159, by norm_num⟩, p := 535943, hp := Block44032.hp535943, r := 523385, t := 99344, hrt := by decide, hc1 := Block44032.hc1535943, hpExp := Block44032.hpExp535943, ht := by decide },
  { original := ⟨44160, by norm_num⟩, p := 535957, hp := Block44032.hp535957, r := 199101, t := 509521, hrt := by decide, hc1 := Block44032.hc1535957, hpExp := Block44032.hpExp535957, ht := by decide },
  { original := ⟨44161, by norm_num⟩, p := 535991, hp := Block44032.hp535991, r := 470171, t := 227657, hrt := by decide, hc1 := Block44032.hc1535991, hpExp := Block44032.hpExp535991, ht := by decide },
  { original := ⟨44162, by norm_num⟩, p := 536017, hp := Block44032.hp536017, r := 157934, t := 9170, hrt := by decide, hc1 := Block44032.hc1536017, hpExp := Block44032.hpExp536017, ht := by decide },
  { original := ⟨44163, by norm_num⟩, p := 536017, hp := Block44032.hp536017, r := 214935, t := 334565, hrt := by decide, hc1 := Block44032.hc1536017, hpExp := Block44032.hpExp536017, ht := by decide },
  { original := ⟨44164, by norm_num⟩, p := 536017, hp := Block44032.hp536017, r := 480787, t := 192282, hrt := by decide, hc1 := Block44032.hc1536017, hpExp := Block44032.hpExp536017, ht := by decide },
  { original := ⟨44165, by norm_num⟩, p := 536023, hp := Block44032.hp536023, r := 211331, t := 302308, hrt := by decide, hc1 := Block44032.hc1536023, hpExp := Block44032.hpExp536023, ht := by decide },
  { original := ⟨44166, by norm_num⟩, p := 536023, hp := Block44032.hp536023, r := 266417, t := 242051, hrt := by decide, hc1 := Block44032.hc1536023, hpExp := Block44032.hpExp536023, ht := by decide },
  { original := ⟨44167, by norm_num⟩, p := 536023, hp := Block44032.hp536023, r := 444514, t := 527687, hrt := by decide, hc1 := Block44032.hc1536023, hpExp := Block44032.hpExp536023, ht := by decide },
  { original := ⟨44168, by norm_num⟩, p := 536051, hp := Block44032.hp536051, r := 145312, t := 522738, hrt := by decide, hc1 := Block44032.hc1536051, hpExp := Block44032.hpExp536051, ht := by decide },
  { original := ⟨44169, by norm_num⟩, p := 536087, hp := Block44032.hp536087, r := 13717, t := 507995, hrt := by decide, hc1 := Block44032.hc1536087, hpExp := Block44032.hpExp536087, ht := by decide },
  { original := ⟨44170, by norm_num⟩, p := 536099, hp := Block44032.hp536099, r := 14130, t := 166356, hrt := by decide, hc1 := Block44032.hc1536099, hpExp := Block44032.hpExp536099, ht := by decide },
  { original := ⟨44171, by norm_num⟩, p := 536101, hp := Block44032.hp536101, r := 247535, t := 67405, hrt := by decide, hc1 := Block44032.hc1536101, hpExp := Block44032.hpExp536101, ht := by decide },
  { original := ⟨44172, by norm_num⟩, p := 536111, hp := Block44032.hp536111, r := 63313, t := 86376, hrt := by decide, hc1 := Block44032.hc1536111, hpExp := Block44032.hpExp536111, ht := by decide },
  { original := ⟨44173, by norm_num⟩, p := 536149, hp := Block44032.hp536149, r := 229672, t := 66786, hrt := by decide, hc1 := Block44032.hc1536149, hpExp := Block44032.hpExp536149, ht := by decide },
  { original := ⟨44174, by norm_num⟩, p := 536189, hp := Block44032.hp536189, r := 291000, t := 302004, hrt := by decide, hc1 := Block44032.hc1536189, hpExp := Block44032.hpExp536189, ht := by decide },
  { original := ⟨44175, by norm_num⟩, p := 536191, hp := Block44032.hp536191, r := 83772, t := 458499, hrt := by decide, hc1 := Block44032.hc1536191, hpExp := Block44032.hpExp536191, ht := by decide },
  { original := ⟨44176, by norm_num⟩, p := 536203, hp := Block44032.hp536203, r := 279894, t := 286407, hrt := by decide, hc1 := Block44032.hc1536203, hpExp := Block44032.hpExp536203, ht := by decide },
  { original := ⟨44177, by norm_num⟩, p := 536213, hp := Block44032.hp536213, r := 132882, t := 311843, hrt := by decide, hc1 := Block44032.hc1536213, hpExp := Block44032.hpExp536213, ht := by decide },
  { original := ⟨44178, by norm_num⟩, p := 536267, hp := Block44032.hp536267, r := 225698, t := 54899, hrt := by decide, hc1 := Block44032.hc1536267, hpExp := Block44032.hpExp536267, ht := by decide },
  { original := ⟨44179, by norm_num⟩, p := 536267, hp := Block44032.hp536267, r := 323294, t := 87649, hrt := by decide, hc1 := Block44032.hc1536267, hpExp := Block44032.hpExp536267, ht := by decide },
  { original := ⟨44180, by norm_num⟩, p := 536267, hp := Block44032.hp536267, r := 377201, t := 393719, hrt := by decide, hc1 := Block44032.hc1536267, hpExp := Block44032.hpExp536267, ht := by decide },
  { original := ⟨44181, by norm_num⟩, p := 536273, hp := Block44032.hp536273, r := 130059, t := 83393, hrt := by decide, hc1 := Block44032.hc1536273, hpExp := Block44032.hpExp536273, ht := by decide },
  { original := ⟨44182, by norm_num⟩, p := 536273, hp := Block44032.hp536273, r := 414645, t := 398667, hrt := by decide, hc1 := Block44032.hc1536273, hpExp := Block44032.hpExp536273, ht := by decide },
  { original := ⟨44183, by norm_num⟩, p := 536273, hp := Block44032.hp536273, r := 530521, t := 54213, hrt := by decide, hc1 := Block44032.hc1536273, hpExp := Block44032.hpExp536273, ht := by decide },
  { original := ⟨44184, by norm_num⟩, p := 536279, hp := Block44032.hp536279, r := 90210, t := 194894, hrt := by decide, hc1 := Block44032.hc1536279, hpExp := Block44032.hpExp536279, ht := by decide },
  { original := ⟨44185, by norm_num⟩, p := 536293, hp := Block44032.hp536293, r := 191225, t := 44864, hrt := by decide, hc1 := Block44032.hc1536293, hpExp := Block44032.hpExp536293, ht := by decide },
  { original := ⟨44186, by norm_num⟩, p := 536293, hp := Block44032.hp536293, r := 370422, t := 188598, hrt := by decide, hc1 := Block44032.hc1536293, hpExp := Block44032.hpExp536293, ht := by decide },
  { original := ⟨44187, by norm_num⟩, p := 536293, hp := Block44032.hp536293, r := 467032, t := 302831, hrt := by decide, hc1 := Block44032.hc1536293, hpExp := Block44032.hpExp536293, ht := by decide },
  { original := ⟨44188, by norm_num⟩, p := 536311, hp := Block44032.hp536311, r := 114844, t := 289988, hrt := by decide, hc1 := Block44032.hc1536311, hpExp := Block44032.hpExp536311, ht := by decide },
  { original := ⟨44189, by norm_num⟩, p := 536311, hp := Block44032.hp536311, r := 443626, t := 63335, hrt := by decide, hc1 := Block44032.hc1536311, hpExp := Block44032.hpExp536311, ht := by decide },
  { original := ⟨44190, by norm_num⟩, p := 536311, hp := Block44032.hp536311, r := 457860, t := 182988, hrt := by decide, hc1 := Block44032.hc1536311, hpExp := Block44032.hpExp536311, ht := by decide },
  { original := ⟨44191, by norm_num⟩, p := 536323, hp := Block44032.hp536323, r := 469006, t := 187279, hrt := by decide, hc1 := Block44032.hc1536323, hpExp := Block44032.hpExp536323, ht := by decide },
  { original := ⟨44192, by norm_num⟩, p := 536357, hp := Block44032.hp536357, r := 27625, t := 121148, hrt := by decide, hc1 := Block44032.hc1536357, hpExp := Block44032.hpExp536357, ht := by decide },
  { original := ⟨44193, by norm_num⟩, p := 536377, hp := Block44032.hp536377, r := 96623, t := 330600, hrt := by decide, hc1 := Block44032.hc1536377, hpExp := Block44032.hpExp536377, ht := by decide },
  { original := ⟨44194, by norm_num⟩, p := 536407, hp := Block44032.hp536407, r := 243820, t := 293976, hrt := by decide, hc1 := Block44032.hc1536407, hpExp := Block44032.hpExp536407, ht := by decide },
  { original := ⟨44195, by norm_num⟩, p := 536423, hp := Block44032.hp536423, r := 480684, t := 162665, hrt := by decide, hc1 := Block44032.hc1536423, hpExp := Block44032.hpExp536423, ht := by decide },
  { original := ⟨44196, by norm_num⟩, p := 536443, hp := Block44032.hp536443, r := 121923, t := 219847, hrt := by decide, hc1 := Block44032.hc1536443, hpExp := Block44032.hpExp536443, ht := by decide },
  { original := ⟨44197, by norm_num⟩, p := 536453, hp := Block44032.hp536453, r := 116828, t := 398732, hrt := by decide, hc1 := Block44032.hc1536453, hpExp := Block44032.hpExp536453, ht := by decide },
  { original := ⟨44198, by norm_num⟩, p := 536453, hp := Block44032.hp536453, r := 337168, t := 480166, hrt := by decide, hc1 := Block44032.hc1536453, hpExp := Block44032.hpExp536453, ht := by decide },
  { original := ⟨44199, by norm_num⟩, p := 536453, hp := Block44032.hp536453, r := 448649, t := 194008, hrt := by decide, hc1 := Block44032.hc1536453, hpExp := Block44032.hpExp536453, ht := by decide },
  { original := ⟨44200, by norm_num⟩, p := 536461, hp := Block44032.hp536461, r := 249819, t := 425429, hrt := by decide, hc1 := Block44032.hc1536461, hpExp := Block44032.hpExp536461, ht := by decide },
  { original := ⟨44201, by norm_num⟩, p := 536467, hp := Block44032.hp536467, r := 39262, t := 130391, hrt := by decide, hc1 := Block44032.hc1536467, hpExp := Block44032.hpExp536467, ht := by decide },
  { original := ⟨44202, by norm_num⟩, p := 536479, hp := Block44032.hp536479, r := 390294, t := 404431, hrt := by decide, hc1 := Block44032.hc1536479, hpExp := Block44032.hpExp536479, ht := by decide },
  { original := ⟨44203, by norm_num⟩, p := 536491, hp := Block44032.hp536491, r := 463129, t := 345473, hrt := by decide, hc1 := Block44032.hc1536491, hpExp := Block44032.hpExp536491, ht := by decide },
  { original := ⟨44204, by norm_num⟩, p := 536491, hp := Block44032.hp536491, r := 514598, t := 224947, hrt := by decide, hc1 := Block44032.hc1536491, hpExp := Block44032.hpExp536491, ht := by decide },
  { original := ⟨44205, by norm_num⟩, p := 536491, hp := Block44032.hp536491, r := 532704, t := 502562, hrt := by decide, hc1 := Block44032.hc1536491, hpExp := Block44032.hpExp536491, ht := by decide },
  { original := ⟨44206, by norm_num⟩, p := 536509, hp := Block44032.hp536509, r := 235890, t := 302661, hrt := by decide, hc1 := Block44032.hc1536509, hpExp := Block44032.hpExp536509, ht := by decide },
  { original := ⟨44207, by norm_num⟩, p := 536509, hp := Block44032.hp536509, r := 363700, t := 368509, hrt := by decide, hc1 := Block44032.hc1536509, hpExp := Block44032.hpExp536509, ht := by decide },
  { original := ⟨44208, by norm_num⟩, p := 536509, hp := Block44032.hp536509, r := 444657, t := 401848, hrt := by decide, hc1 := Block44032.hc1536509, hpExp := Block44032.hpExp536509, ht := by decide },
  { original := ⟨44209, by norm_num⟩, p := 536531, hp := Block44032.hp536531, r := 437248, t := 275031, hrt := by decide, hc1 := Block44032.hc1536531, hpExp := Block44032.hpExp536531, ht := by decide },
  { original := ⟨44210, by norm_num⟩, p := 536533, hp := Block44032.hp536533, r := 83694, t := 91359, hrt := by decide, hc1 := Block44032.hc1536533, hpExp := Block44032.hpExp536533, ht := by decide },
  { original := ⟨44211, by norm_num⟩, p := 536561, hp := Block44032.hp536561, r := 162897, t := 281503, hrt := by decide, hc1 := Block44032.hc1536561, hpExp := Block44032.hpExp536561, ht := by decide },
  { original := ⟨44212, by norm_num⟩, p := 536593, hp := Block44032.hp536593, r := 218898, t := 56906, hrt := by decide, hc1 := Block44032.hc1536593, hpExp := Block44032.hpExp536593, ht := by decide },
  { original := ⟨44213, by norm_num⟩, p := 536609, hp := Block44032.hp536609, r := 130505, t := 470585, hrt := by decide, hc1 := Block44032.hc1536609, hpExp := Block44032.hpExp536609, ht := by decide },
  { original := ⟨44214, by norm_num⟩, p := 536609, hp := Block44032.hp536609, r := 492491, t := 185392, hrt := by decide, hc1 := Block44032.hc1536609, hpExp := Block44032.hpExp536609, ht := by decide },
  { original := ⟨44215, by norm_num⟩, p := 536609, hp := Block44032.hp536609, r := 517264, t := 417241, hrt := by decide, hc1 := Block44032.hc1536609, hpExp := Block44032.hpExp536609, ht := by decide },
  { original := ⟨44216, by norm_num⟩, p := 536633, hp := Block44032.hp536633, r := 186504, t := 100876, hrt := by decide, hc1 := Block44032.hc1536633, hpExp := Block44032.hpExp536633, ht := by decide },
  { original := ⟨44217, by norm_num⟩, p := 536671, hp := Block44032.hp536671, r := 75649, t := 507785, hrt := by decide, hc1 := Block44032.hc1536671, hpExp := Block44032.hpExp536671, ht := by decide },
  { original := ⟨44218, by norm_num⟩, p := 536671, hp := Block44032.hp536671, r := 97670, t := 139999, hrt := by decide, hc1 := Block44032.hc1536671, hpExp := Block44032.hpExp536671, ht := by decide },
  { original := ⟨44219, by norm_num⟩, p := 536671, hp := Block44032.hp536671, r := 300626, t := 425558, hrt := by decide, hc1 := Block44032.hc1536671, hpExp := Block44032.hpExp536671, ht := by decide },
  { original := ⟨44220, by norm_num⟩, p := 536677, hp := Block44032.hp536677, r := 208631, t := 221511, hrt := by decide, hc1 := Block44032.hc1536677, hpExp := Block44032.hpExp536677, ht := by decide },
  { original := ⟨44221, by norm_num⟩, p := 536687, hp := Block44032.hp536687, r := 135843, t := 151145, hrt := by decide, hc1 := Block44032.hc1536687, hpExp := Block44032.hpExp536687, ht := by decide },
  { original := ⟨44222, by norm_num⟩, p := 536687, hp := Block44032.hp536687, r := 382658, t := 263659, hrt := by decide, hc1 := Block44032.hc1536687, hpExp := Block44032.hpExp536687, ht := by decide },
  { original := ⟨44223, by norm_num⟩, p := 536687, hp := Block44032.hp536687, r := 422092, t := 121883, hrt := by decide, hc1 := Block44032.hc1536687, hpExp := Block44032.hpExp536687, ht := by decide },
  { original := ⟨44224, by norm_num⟩, p := 536743, hp := Block44032.hp536743, r := 157178, t := 26535, hrt := by decide, hc1 := Block44032.hc1536743, hpExp := Block44032.hpExp536743, ht := by decide },
  { original := ⟨44225, by norm_num⟩, p := 536749, hp := Block44032.hp536749, r := 129727, t := 382410, hrt := by decide, hc1 := Block44032.hc1536749, hpExp := Block44032.hpExp536749, ht := by decide },
  { original := ⟨44226, by norm_num⟩, p := 536749, hp := Block44032.hp536749, r := 428108, t := 326437, hrt := by decide, hc1 := Block44032.hc1536749, hpExp := Block44032.hpExp536749, ht := by decide },
  { original := ⟨44227, by norm_num⟩, p := 536749, hp := Block44032.hp536749, r := 445807, t := 364651, hrt := by decide, hc1 := Block44032.hc1536749, hpExp := Block44032.hpExp536749, ht := by decide },
  { original := ⟨44228, by norm_num⟩, p := 536771, hp := Block44032.hp536771, r := 50914, t := 339832, hrt := by decide, hc1 := Block44032.hc1536771, hpExp := Block44032.hpExp536771, ht := by decide },
  { original := ⟨44229, by norm_num⟩, p := 536771, hp := Block44032.hp536771, r := 161290, t := 202283, hrt := by decide, hc1 := Block44032.hc1536771, hpExp := Block44032.hpExp536771, ht := by decide },
  { original := ⟨44230, by norm_num⟩, p := 536771, hp := Block44032.hp536771, r := 315385, t := 531427, hrt := by decide, hc1 := Block44032.hc1536771, hpExp := Block44032.hpExp536771, ht := by decide },
  { original := ⟨44231, by norm_num⟩, p := 536773, hp := Block44032.hp536773, r := 297740, t := 165791, hrt := by decide, hc1 := Block44032.hc1536773, hpExp := Block44032.hpExp536773, ht := by decide },
  { original := ⟨44232, by norm_num⟩, p := 536779, hp := Block44032.hp536779, r := 45113, t := 244293, hrt := by decide, hc1 := Block44032.hc1536779, hpExp := Block44032.hpExp536779, ht := by decide },
  { original := ⟨44233, by norm_num⟩, p := 536791, hp := Block44032.hp536791, r := 48912, t := 325701, hrt := by decide, hc1 := Block44032.hc1536791, hpExp := Block44032.hpExp536791, ht := by decide },
  { original := ⟨44234, by norm_num⟩, p := 536791, hp := Block44032.hp536791, r := 244712, t := 164681, hrt := by decide, hc1 := Block44032.hc1536791, hpExp := Block44032.hpExp536791, ht := by decide },
  { original := ⟨44235, by norm_num⟩, p := 536791, hp := Block44032.hp536791, r := 315456, t := 46409, hrt := by decide, hc1 := Block44032.hc1536791, hpExp := Block44032.hpExp536791, ht := by decide },
  { original := ⟨44236, by norm_num⟩, p := 536801, hp := Block44032.hp536801, r := 315599, t := 266248, hrt := by decide, hc1 := Block44032.hc1536801, hpExp := Block44032.hpExp536801, ht := by decide },
  { original := ⟨44237, by norm_num⟩, p := 536803, hp := Block44032.hp536803, r := 408506, t := 353753, hrt := by decide, hc1 := Block44032.hc1536803, hpExp := Block44032.hpExp536803, ht := by decide },
  { original := ⟨44238, by norm_num⟩, p := 536839, hp := Block44032.hp536839, r := 248325, t := 479283, hrt := by decide, hc1 := Block44032.hc1536839, hpExp := Block44032.hpExp536839, ht := by decide },
  { original := ⟨44239, by norm_num⟩, p := 536849, hp := Block44032.hp536849, r := 246604, t := 329514, hrt := by decide, hc1 := Block44032.hc1536849, hpExp := Block44032.hpExp536849, ht := by decide },
  { original := ⟨44240, by norm_num⟩, p := 536867, hp := Block44032.hp536867, r := 399655, t := 533906, hrt := by decide, hc1 := Block44032.hc1536867, hpExp := Block44032.hpExp536867, ht := by decide },
  { original := ⟨44241, by norm_num⟩, p := 536869, hp := Block44032.hp536869, r := 507010, t := 6662, hrt := by decide, hc1 := Block44032.hc1536869, hpExp := Block44032.hpExp536869, ht := by decide },
  { original := ⟨44242, by norm_num⟩, p := 536891, hp := Block44032.hp536891, r := 192058, t := 366250, hrt := by decide, hc1 := Block44032.hc1536891, hpExp := Block44032.hpExp536891, ht := by decide },
  { original := ⟨44243, by norm_num⟩, p := 536909, hp := Block44032.hp536909, r := 413352, t := 35842, hrt := by decide, hc1 := Block44032.hc1536909, hpExp := Block44032.hpExp536909, ht := by decide },
  { original := ⟨44244, by norm_num⟩, p := 536917, hp := Block44032.hp536917, r := 39386, t := 518851, hrt := by decide, hc1 := Block44032.hc1536917, hpExp := Block44032.hpExp536917, ht := by decide },
  { original := ⟨44245, by norm_num⟩, p := 536929, hp := Block44032.hp536929, r := 154666, t := 129361, hrt := by decide, hc1 := Block44032.hc1536929, hpExp := Block44032.hpExp536929, ht := by decide },
  { original := ⟨44246, by norm_num⟩, p := 536947, hp := Block44032.hp536947, r := 71711, t := 369295, hrt := by decide, hc1 := Block44032.hc1536947, hpExp := Block44032.hpExp536947, ht := by decide },
  { original := ⟨44247, by norm_num⟩, p := 536947, hp := Block44032.hp536947, r := 226638, t := 128979, hrt := by decide, hc1 := Block44032.hc1536947, hpExp := Block44032.hpExp536947, ht := by decide },
  { original := ⟨44248, by norm_num⟩, p := 536947, hp := Block44032.hp536947, r := 290563, t := 38673, hrt := by decide, hc1 := Block44032.hc1536947, hpExp := Block44032.hpExp536947, ht := by decide },
  { original := ⟨44249, by norm_num⟩, p := 536953, hp := Block44032.hp536953, r := 91952, t := 482068, hrt := by decide, hc1 := Block44032.hc1536953, hpExp := Block44032.hpExp536953, ht := by decide },
  { original := ⟨44250, by norm_num⟩, p := 536971, hp := Block44032.hp536971, r := 223756, t := 518841, hrt := by decide, hc1 := Block44032.hc1536971, hpExp := Block44032.hpExp536971, ht := by decide },
  { original := ⟨44251, by norm_num⟩, p := 536989, hp := Block44032.hp536989, r := 184227, t := 133477, hrt := by decide, hc1 := Block44032.hc1536989, hpExp := Block44032.hpExp536989, ht := by decide },
  { original := ⟨44252, by norm_num⟩, p := 536989, hp := Block44032.hp536989, r := 326395, t := 315607, hrt := by decide, hc1 := Block44032.hc1536989, hpExp := Block44032.hpExp536989, ht := by decide },
  { original := ⟨44253, by norm_num⟩, p := 536989, hp := Block44032.hp536989, r := 516919, t := 87905, hrt := by decide, hc1 := Block44032.hc1536989, hpExp := Block44032.hpExp536989, ht := by decide },
  { original := ⟨44254, by norm_num⟩, p := 536999, hp := Block44032.hp536999, r := 188607, t := 332188, hrt := by decide, hc1 := Block44032.hc1536999, hpExp := Block44032.hpExp536999, ht := by decide },
  { original := ⟨44255, by norm_num⟩, p := 537001, hp := Block44032.hp537001, r := 113159, t := 389911, hrt := by decide, hc1 := Block44032.hc1537001, hpExp := Block44032.hpExp537001, ht := by decide },
  { original := ⟨44256, by norm_num⟩, p := 537011, hp := Block44032.hp537011, r := 207211, t := 225323, hrt := by decide, hc1 := Block44032.hc1537011, hpExp := Block44032.hpExp537011, ht := by decide },
  { original := ⟨44257, by norm_num⟩, p := 537029, hp := Block44032.hp537029, r := 215630, t := 454617, hrt := by decide, hc1 := Block44032.hc1537029, hpExp := Block44032.hpExp537029, ht := by decide },
  { original := ⟨44258, by norm_num⟩, p := 537029, hp := Block44032.hp537029, r := 370509, t := 409520, hrt := by decide, hc1 := Block44032.hc1537029, hpExp := Block44032.hpExp537029, ht := by decide },
  { original := ⟨44259, by norm_num⟩, p := 537029, hp := Block44032.hp537029, r := 396937, t := 209921, hrt := by decide, hc1 := Block44032.hc1537029, hpExp := Block44032.hpExp537029, ht := by decide },
  { original := ⟨44260, by norm_num⟩, p := 537037, hp := Block44032.hp537037, r := 181926, t := 166644, hrt := by decide, hc1 := Block44032.hc1537037, hpExp := Block44032.hpExp537037, ht := by decide },
  { original := ⟨44261, by norm_num⟩, p := 537079, hp := Block44032.hp537079, r := 140525, t := 345576, hrt := by decide, hc1 := Block44032.hc1537079, hpExp := Block44032.hpExp537079, ht := by decide },
  { original := ⟨44262, by norm_num⟩, p := 537079, hp := Block44032.hp537079, r := 257859, t := 186204, hrt := by decide, hc1 := Block44032.hc1537079, hpExp := Block44032.hpExp537079, ht := by decide },
  { original := ⟨44263, by norm_num⟩, p := 537079, hp := Block44032.hp537079, r := 395690, t := 5299, hrt := by decide, hc1 := Block44032.hc1537079, hpExp := Block44032.hpExp537079, ht := by decide },
  { original := ⟨44264, by norm_num⟩, p := 537091, hp := Block44032.hp537091, r := 42239, t := 152012, hrt := by decide, hc1 := Block44032.hc1537091, hpExp := Block44032.hpExp537091, ht := by decide },
  { original := ⟨44265, by norm_num⟩, p := 537091, hp := Block44032.hp537091, r := 94701, t := 222885, hrt := by decide, hc1 := Block44032.hc1537091, hpExp := Block44032.hpExp537091, ht := by decide },
  { original := ⟨44266, by norm_num⟩, p := 537091, hp := Block44032.hp537091, r := 344023, t := 162194, hrt := by decide, hc1 := Block44032.hc1537091, hpExp := Block44032.hpExp537091, ht := by decide },
  { original := ⟨44267, by norm_num⟩, p := 537133, hp := Block44032.hp537133, r := 8937, t := 302249, hrt := by decide, hc1 := Block44032.hc1537133, hpExp := Block44032.hpExp537133, ht := by decide },
  { original := ⟨44268, by norm_num⟩, p := 537133, hp := Block44032.hp537133, r := 129524, t := 253755, hrt := by decide, hc1 := Block44032.hc1537133, hpExp := Block44032.hpExp537133, ht := by decide },
  { original := ⟨44269, by norm_num⟩, p := 537133, hp := Block44032.hp537133, r := 168079, t := 518262, hrt := by decide, hc1 := Block44032.hc1537133, hpExp := Block44032.hpExp537133, ht := by decide },
  { original := ⟨44270, by norm_num⟩, p := 537143, hp := Block44032.hp537143, r := 399174, t := 231461, hrt := by decide, hc1 := Block44032.hc1537143, hpExp := Block44032.hpExp537143, ht := by decide },
  { original := ⟨44271, by norm_num⟩, p := 537157, hp := Block44032.hp537157, r := 53370, t := 207903, hrt := by decide, hc1 := Block44032.hc1537157, hpExp := Block44032.hpExp537157, ht := by decide },
  { original := ⟨44272, by norm_num⟩, p := 537169, hp := Block44032.hp537169, r := 52509, t := 367514, hrt := by decide, hc1 := Block44032.hc1537169, hpExp := Block44032.hpExp537169, ht := by decide },
  { original := ⟨44273, by norm_num⟩, p := 537169, hp := Block44032.hp537169, r := 274217, t := 389122, hrt := by decide, hc1 := Block44032.hc1537169, hpExp := Block44032.hpExp537169, ht := by decide },
  { original := ⟨44274, by norm_num⟩, p := 537169, hp := Block44032.hp537169, r := 368349, t := 317702, hrt := by decide, hc1 := Block44032.hc1537169, hpExp := Block44032.hpExp537169, ht := by decide },
  { original := ⟨44275, by norm_num⟩, p := 537181, hp := Block44032.hp537181, r := 73898, t := 141906, hrt := by decide, hc1 := Block44032.hc1537181, hpExp := Block44032.hpExp537181, ht := by decide },
  { original := ⟨44276, by norm_num⟩, p := 537181, hp := Block44032.hp537181, r := 150405, t := 528705, hrt := by decide, hc1 := Block44032.hc1537181, hpExp := Block44032.hpExp537181, ht := by decide },
  { original := ⟨44277, by norm_num⟩, p := 537181, hp := Block44032.hp537181, r := 176254, t := 403751, hrt := by decide, hc1 := Block44032.hc1537181, hpExp := Block44032.hpExp537181, ht := by decide },
  { original := ⟨44278, by norm_num⟩, p := 537197, hp := Block44032.hp537197, r := 85711, t := 98955, hrt := by decide, hc1 := Block44032.hc1537197, hpExp := Block44032.hpExp537197, ht := by decide },
  { original := ⟨44279, by norm_num⟩, p := 537197, hp := Block44032.hp537197, r := 265670, t := 133689, hrt := by decide, hc1 := Block44032.hc1537197, hpExp := Block44032.hpExp537197, ht := by decide },
  { original := ⟨44280, by norm_num⟩, p := 537197, hp := Block44032.hp537197, r := 300945, t := 304553, hrt := by decide, hc1 := Block44032.hc1537197, hpExp := Block44032.hpExp537197, ht := by decide },
  { original := ⟨44281, by norm_num⟩, p := 537233, hp := Block44032.hp537233, r := 37523, t := 480111, hrt := by decide, hc1 := Block44032.hc1537233, hpExp := Block44032.hpExp537233, ht := by decide },
  { original := ⟨44282, by norm_num⟩, p := 537241, hp := Block44032.hp537241, r := 22693, t := 467159, hrt := by decide, hc1 := Block44032.hc1537241, hpExp := Block44032.hpExp537241, ht := by decide },
  { original := ⟨44283, by norm_num⟩, p := 537241, hp := Block44032.hp537241, r := 197583, t := 170926, hrt := by decide, hc1 := Block44032.hc1537241, hpExp := Block44032.hpExp537241, ht := by decide },
  { original := ⟨44284, by norm_num⟩, p := 537241, hp := Block44032.hp537241, r := 491040, t := 436397, hrt := by decide, hc1 := Block44032.hc1537241, hpExp := Block44032.hpExp537241, ht := by decide },
  { original := ⟨44285, by norm_num⟩, p := 537269, hp := Block44032.hp537269, r := 99291, t := 442345, hrt := by decide, hc1 := Block44032.hc1537269, hpExp := Block44032.hpExp537269, ht := by decide },
  { original := ⟨44286, by norm_num⟩, p := 537269, hp := Block44032.hp537269, r := 192901, t := 338193, hrt := by decide, hc1 := Block44032.hc1537269, hpExp := Block44032.hpExp537269, ht := by decide },
  { original := ⟨44287, by norm_num⟩, p := 537269, hp := Block44032.hp537269, r := 213586, t := 294000, hrt := by decide, hc1 := Block44032.hc1537269, hpExp := Block44032.hpExp537269, ht := by decide },
  { original := ⟨44288, by norm_num⟩, p := 537281, hp := Block44032.hp537281, r := 87112, t := 402417, hrt := by decide, hc1 := Block44032.hc1537281, hpExp := Block44032.hpExp537281, ht := by decide },
  { original := ⟨44289, by norm_num⟩, p := 537281, hp := Block44032.hp537281, r := 289814, t := 187387, hrt := by decide, hc1 := Block44032.hc1537281, hpExp := Block44032.hpExp537281, ht := by decide },
  { original := ⟨44290, by norm_num⟩, p := 537281, hp := Block44032.hp537281, r := 500603, t := 484758, hrt := by decide, hc1 := Block44032.hc1537281, hpExp := Block44032.hpExp537281, ht := by decide },
  { original := ⟨44291, by norm_num⟩, p := 537307, hp := Block44032.hp537307, r := 136266, t := 308303, hrt := by decide, hc1 := Block44032.hc1537307, hpExp := Block44032.hpExp537307, ht := by decide },
  { original := ⟨44292, by norm_num⟩, p := 537307, hp := Block44032.hp537307, r := 187647, t := 424808, hrt := by decide, hc1 := Block44032.hc1537307, hpExp := Block44032.hpExp537307, ht := by decide },
  { original := ⟨44293, by norm_num⟩, p := 537307, hp := Block44032.hp537307, r := 376913, t := 341503, hrt := by decide, hc1 := Block44032.hc1537307, hpExp := Block44032.hpExp537307, ht := by decide },
  { original := ⟨44294, by norm_num⟩, p := 537343, hp := Block44032.hp537343, r := 197728, t := 68338, hrt := by decide, hc1 := Block44032.hc1537343, hpExp := Block44032.hpExp537343, ht := by decide },
  { original := ⟨44295, by norm_num⟩, p := 537347, hp := Block44032.hp537347, r := 53267, t := 251474, hrt := by decide, hc1 := Block44032.hc1537347, hpExp := Block44032.hpExp537347, ht := by decide },
  { original := ⟨44296, by norm_num⟩, p := 537379, hp := Block44032.hp537379, r := 331872, t := 159250, hrt := by decide, hc1 := Block44032.hc1537379, hpExp := Block44032.hpExp537379, ht := by decide },
  { original := ⟨44297, by norm_num⟩, p := 537401, hp := Block44032.hp537401, r := 376297, t := 17951, hrt := by decide, hc1 := Block44032.hc1537401, hpExp := Block44032.hpExp537401, ht := by decide },
  { original := ⟨44298, by norm_num⟩, p := 537403, hp := Block44032.hp537403, r := 375180, t := 155424, hrt := by decide, hc1 := Block44032.hc1537403, hpExp := Block44032.hpExp537403, ht := by decide },
  { original := ⟨44299, by norm_num⟩, p := 537413, hp := Block44032.hp537413, r := 51423, t := 112920, hrt := by decide, hc1 := Block44032.hc1537413, hpExp := Block44032.hpExp537413, ht := by decide },
  { original := ⟨44300, by norm_num⟩, p := 537527, hp := Block44032.hp537527, r := 522217, t := 17835, hrt := by decide, hc1 := Block44032.hc1537527, hpExp := Block44032.hpExp537527, ht := by decide },
  { original := ⟨44301, by norm_num⟩, p := 537547, hp := Block44032.hp537547, r := 265190, t := 357279, hrt := by decide, hc1 := Block44032.hc1537547, hpExp := Block44032.hpExp537547, ht := by decide },
  { original := ⟨44302, by norm_num⟩, p := 537569, hp := Block44032.hp537569, r := 220142, t := 521378, hrt := by decide, hc1 := Block44032.hc1537569, hpExp := Block44032.hpExp537569, ht := by decide },
  { original := ⟨44303, by norm_num⟩, p := 537569, hp := Block44032.hp537569, r := 397157, t := 392295, hrt := by decide, hc1 := Block44032.hc1537569, hpExp := Block44032.hpExp537569, ht := by decide },
  { original := ⟨44304, by norm_num⟩, p := 537569, hp := Block44032.hp537569, r := 446513, t := 161465, hrt := by decide, hc1 := Block44032.hc1537569, hpExp := Block44032.hpExp537569, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime44032 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert44032 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert44032_original : CertSeq 44032 cert44032 := by intro i; fin_cases i <;> rfl

theorem cert44032_rawRoot (i : Fin 256) : rawEval (cert44032 i).p (cert44032 i).r = 0 := by
  exact cert_rawRoot (cert44032 i)

@[simp] theorem prime44032_absNorm (i : Fin 256) :
    (prime44032 i).asIdeal.absNorm = (cert44032 i).p := by
  simp [prime44032]

@[simp] theorem prime44032_inertiaDeg (i : Fin 256) :
    (prime44032 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime44032]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert44032_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert44032_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime44032_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime44032_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
