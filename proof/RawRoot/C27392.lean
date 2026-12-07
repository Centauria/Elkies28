import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block27392
theorem hp317323 : Nat.Prime 317323 := by norm_num
theorem hc1317323 : (K28Cubic.c1 : ZMod 317323) ≠ 0 := by decide
theorem hpExp317323 : ¬ 317323 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 317323 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp317333 : Nat.Prime 317333 := by norm_num
theorem hc1317333 : (K28Cubic.c1 : ZMod 317333) ≠ 0 := by decide
theorem hpExp317333 : ¬ 317333 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 317333 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp317353 : Nat.Prime 317353 := by norm_num
theorem hc1317353 : (K28Cubic.c1 : ZMod 317353) ≠ 0 := by decide
theorem hpExp317353 : ¬ 317353 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 317353 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp317363 : Nat.Prime 317363 := by norm_num
theorem hc1317363 : (K28Cubic.c1 : ZMod 317363) ≠ 0 := by decide
theorem hpExp317363 : ¬ 317363 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 317363 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp317371 : Nat.Prime 317371 := by norm_num
theorem hc1317371 : (K28Cubic.c1 : ZMod 317371) ≠ 0 := by decide
theorem hpExp317371 : ¬ 317371 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 317371 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp317399 : Nat.Prime 317399 := by norm_num
theorem hc1317399 : (K28Cubic.c1 : ZMod 317399) ≠ 0 := by decide
theorem hpExp317399 : ¬ 317399 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 317399 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp317419 : Nat.Prime 317419 := by norm_num
theorem hc1317419 : (K28Cubic.c1 : ZMod 317419) ≠ 0 := by decide
theorem hpExp317419 : ¬ 317419 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 317419 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp317437 : Nat.Prime 317437 := by norm_num
theorem hc1317437 : (K28Cubic.c1 : ZMod 317437) ≠ 0 := by decide
theorem hpExp317437 : ¬ 317437 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 317437 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp317483 : Nat.Prime 317483 := by norm_num
theorem hc1317483 : (K28Cubic.c1 : ZMod 317483) ≠ 0 := by decide
theorem hpExp317483 : ¬ 317483 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 317483 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp317489 : Nat.Prime 317489 := by norm_num
theorem hc1317489 : (K28Cubic.c1 : ZMod 317489) ≠ 0 := by decide
theorem hpExp317489 : ¬ 317489 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 317489 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp317491 : Nat.Prime 317491 := by norm_num
theorem hc1317491 : (K28Cubic.c1 : ZMod 317491) ≠ 0 := by decide
theorem hpExp317491 : ¬ 317491 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 317491 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp317503 : Nat.Prime 317503 := by norm_num
theorem hc1317503 : (K28Cubic.c1 : ZMod 317503) ≠ 0 := by decide
theorem hpExp317503 : ¬ 317503 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 317503 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp317539 : Nat.Prime 317539 := by norm_num
theorem hc1317539 : (K28Cubic.c1 : ZMod 317539) ≠ 0 := by decide
theorem hpExp317539 : ¬ 317539 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 317539 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp317563 : Nat.Prime 317563 := by norm_num
theorem hc1317563 : (K28Cubic.c1 : ZMod 317563) ≠ 0 := by decide
theorem hpExp317563 : ¬ 317563 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 317563 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp317587 : Nat.Prime 317587 := by norm_num
theorem hc1317587 : (K28Cubic.c1 : ZMod 317587) ≠ 0 := by decide
theorem hpExp317587 : ¬ 317587 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 317587 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp317591 : Nat.Prime 317591 := by norm_num
theorem hc1317591 : (K28Cubic.c1 : ZMod 317591) ≠ 0 := by decide
theorem hpExp317591 : ¬ 317591 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 317591 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp317593 : Nat.Prime 317593 := by norm_num
theorem hc1317593 : (K28Cubic.c1 : ZMod 317593) ≠ 0 := by decide
theorem hpExp317593 : ¬ 317593 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 317593 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp317599 : Nat.Prime 317599 := by norm_num
theorem hc1317599 : (K28Cubic.c1 : ZMod 317599) ≠ 0 := by decide
theorem hpExp317599 : ¬ 317599 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 317599 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp317609 : Nat.Prime 317609 := by norm_num
theorem hc1317609 : (K28Cubic.c1 : ZMod 317609) ≠ 0 := by decide
theorem hpExp317609 : ¬ 317609 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 317609 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp317617 : Nat.Prime 317617 := by norm_num
theorem hc1317617 : (K28Cubic.c1 : ZMod 317617) ≠ 0 := by decide
theorem hpExp317617 : ¬ 317617 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 317617 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp317621 : Nat.Prime 317621 := by norm_num
theorem hc1317621 : (K28Cubic.c1 : ZMod 317621) ≠ 0 := by decide
theorem hpExp317621 : ¬ 317621 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 317621 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp317651 : Nat.Prime 317651 := by norm_num
theorem hc1317651 : (K28Cubic.c1 : ZMod 317651) ≠ 0 := by decide
theorem hpExp317651 : ¬ 317651 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 317651 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp317671 : Nat.Prime 317671 := by norm_num
theorem hc1317671 : (K28Cubic.c1 : ZMod 317671) ≠ 0 := by decide
theorem hpExp317671 : ¬ 317671 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 317671 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp317693 : Nat.Prime 317693 := by norm_num
theorem hc1317693 : (K28Cubic.c1 : ZMod 317693) ≠ 0 := by decide
theorem hpExp317693 : ¬ 317693 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 317693 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp317701 : Nat.Prime 317701 := by norm_num
theorem hc1317701 : (K28Cubic.c1 : ZMod 317701) ≠ 0 := by decide
theorem hpExp317701 : ¬ 317701 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 317701 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp317717 : Nat.Prime 317717 := by norm_num
theorem hc1317717 : (K28Cubic.c1 : ZMod 317717) ≠ 0 := by decide
theorem hpExp317717 : ¬ 317717 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 317717 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp317729 : Nat.Prime 317729 := by norm_num
theorem hc1317729 : (K28Cubic.c1 : ZMod 317729) ≠ 0 := by decide
theorem hpExp317729 : ¬ 317729 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 317729 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp317731 : Nat.Prime 317731 := by norm_num
theorem hc1317731 : (K28Cubic.c1 : ZMod 317731) ≠ 0 := by decide
theorem hpExp317731 : ¬ 317731 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 317731 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp317743 : Nat.Prime 317743 := by norm_num
theorem hc1317743 : (K28Cubic.c1 : ZMod 317743) ≠ 0 := by decide
theorem hpExp317743 : ¬ 317743 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 317743 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp317777 : Nat.Prime 317777 := by norm_num
theorem hc1317777 : (K28Cubic.c1 : ZMod 317777) ≠ 0 := by decide
theorem hpExp317777 : ¬ 317777 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 317777 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp317783 : Nat.Prime 317783 := by norm_num
theorem hc1317783 : (K28Cubic.c1 : ZMod 317783) ≠ 0 := by decide
theorem hpExp317783 : ¬ 317783 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 317783 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp317789 : Nat.Prime 317789 := by norm_num
theorem hc1317789 : (K28Cubic.c1 : ZMod 317789) ≠ 0 := by decide
theorem hpExp317789 : ¬ 317789 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 317789 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp317827 : Nat.Prime 317827 := by norm_num
theorem hc1317827 : (K28Cubic.c1 : ZMod 317827) ≠ 0 := by decide
theorem hpExp317827 : ¬ 317827 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 317827 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp317831 : Nat.Prime 317831 := by norm_num
theorem hc1317831 : (K28Cubic.c1 : ZMod 317831) ≠ 0 := by decide
theorem hpExp317831 : ¬ 317831 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 317831 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp317839 : Nat.Prime 317839 := by norm_num
theorem hc1317839 : (K28Cubic.c1 : ZMod 317839) ≠ 0 := by decide
theorem hpExp317839 : ¬ 317839 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 317839 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp317887 : Nat.Prime 317887 := by norm_num
theorem hc1317887 : (K28Cubic.c1 : ZMod 317887) ≠ 0 := by decide
theorem hpExp317887 : ¬ 317887 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 317887 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp317923 : Nat.Prime 317923 := by norm_num
theorem hc1317923 : (K28Cubic.c1 : ZMod 317923) ≠ 0 := by decide
theorem hpExp317923 : ¬ 317923 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 317923 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp317957 : Nat.Prime 317957 := by norm_num
theorem hc1317957 : (K28Cubic.c1 : ZMod 317957) ≠ 0 := by decide
theorem hpExp317957 : ¬ 317957 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 317957 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp317963 : Nat.Prime 317963 := by norm_num
theorem hc1317963 : (K28Cubic.c1 : ZMod 317963) ≠ 0 := by decide
theorem hpExp317963 : ¬ 317963 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 317963 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp317969 : Nat.Prime 317969 := by norm_num
theorem hc1317969 : (K28Cubic.c1 : ZMod 317969) ≠ 0 := by decide
theorem hpExp317969 : ¬ 317969 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 317969 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp317971 : Nat.Prime 317971 := by norm_num
theorem hc1317971 : (K28Cubic.c1 : ZMod 317971) ≠ 0 := by decide
theorem hpExp317971 : ¬ 317971 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 317971 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp317987 : Nat.Prime 317987 := by norm_num
theorem hc1317987 : (K28Cubic.c1 : ZMod 317987) ≠ 0 := by decide
theorem hpExp317987 : ¬ 317987 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 317987 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp318001 : Nat.Prime 318001 := by norm_num
theorem hc1318001 : (K28Cubic.c1 : ZMod 318001) ≠ 0 := by decide
theorem hpExp318001 : ¬ 318001 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 318001 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp318023 : Nat.Prime 318023 := by norm_num
theorem hc1318023 : (K28Cubic.c1 : ZMod 318023) ≠ 0 := by decide
theorem hpExp318023 : ¬ 318023 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 318023 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp318103 : Nat.Prime 318103 := by norm_num
theorem hc1318103 : (K28Cubic.c1 : ZMod 318103) ≠ 0 := by decide
theorem hpExp318103 : ¬ 318103 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 318103 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp318107 : Nat.Prime 318107 := by norm_num
theorem hc1318107 : (K28Cubic.c1 : ZMod 318107) ≠ 0 := by decide
theorem hpExp318107 : ¬ 318107 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 318107 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp318127 : Nat.Prime 318127 := by norm_num
theorem hc1318127 : (K28Cubic.c1 : ZMod 318127) ≠ 0 := by decide
theorem hpExp318127 : ¬ 318127 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 318127 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp318137 : Nat.Prime 318137 := by norm_num
theorem hc1318137 : (K28Cubic.c1 : ZMod 318137) ≠ 0 := by decide
theorem hpExp318137 : ¬ 318137 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 318137 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp318161 : Nat.Prime 318161 := by norm_num
theorem hc1318161 : (K28Cubic.c1 : ZMod 318161) ≠ 0 := by decide
theorem hpExp318161 : ¬ 318161 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 318161 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp318173 : Nat.Prime 318173 := by norm_num
theorem hc1318173 : (K28Cubic.c1 : ZMod 318173) ≠ 0 := by decide
theorem hpExp318173 : ¬ 318173 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 318173 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp318179 : Nat.Prime 318179 := by norm_num
theorem hc1318179 : (K28Cubic.c1 : ZMod 318179) ≠ 0 := by decide
theorem hpExp318179 : ¬ 318179 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 318179 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp318203 : Nat.Prime 318203 := by norm_num
theorem hc1318203 : (K28Cubic.c1 : ZMod 318203) ≠ 0 := by decide
theorem hpExp318203 : ¬ 318203 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 318203 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp318211 : Nat.Prime 318211 := by norm_num
theorem hc1318211 : (K28Cubic.c1 : ZMod 318211) ≠ 0 := by decide
theorem hpExp318211 : ¬ 318211 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 318211 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp318233 : Nat.Prime 318233 := by norm_num
theorem hc1318233 : (K28Cubic.c1 : ZMod 318233) ≠ 0 := by decide
theorem hpExp318233 : ¬ 318233 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 318233 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp318247 : Nat.Prime 318247 := by norm_num
theorem hc1318247 : (K28Cubic.c1 : ZMod 318247) ≠ 0 := by decide
theorem hpExp318247 : ¬ 318247 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 318247 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp318271 : Nat.Prime 318271 := by norm_num
theorem hc1318271 : (K28Cubic.c1 : ZMod 318271) ≠ 0 := by decide
theorem hpExp318271 : ¬ 318271 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 318271 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp318281 : Nat.Prime 318281 := by norm_num
theorem hc1318281 : (K28Cubic.c1 : ZMod 318281) ≠ 0 := by decide
theorem hpExp318281 : ¬ 318281 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 318281 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp318289 : Nat.Prime 318289 := by norm_num
theorem hc1318289 : (K28Cubic.c1 : ZMod 318289) ≠ 0 := by decide
theorem hpExp318289 : ¬ 318289 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 318289 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp318299 : Nat.Prime 318299 := by norm_num
theorem hc1318299 : (K28Cubic.c1 : ZMod 318299) ≠ 0 := by decide
theorem hpExp318299 : ¬ 318299 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 318299 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp318323 : Nat.Prime 318323 := by norm_num
theorem hc1318323 : (K28Cubic.c1 : ZMod 318323) ≠ 0 := by decide
theorem hpExp318323 : ¬ 318323 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 318323 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp318337 : Nat.Prime 318337 := by norm_num
theorem hc1318337 : (K28Cubic.c1 : ZMod 318337) ≠ 0 := by decide
theorem hpExp318337 : ¬ 318337 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 318337 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp318347 : Nat.Prime 318347 := by norm_num
theorem hc1318347 : (K28Cubic.c1 : ZMod 318347) ≠ 0 := by decide
theorem hpExp318347 : ¬ 318347 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 318347 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp318407 : Nat.Prime 318407 := by norm_num
theorem hc1318407 : (K28Cubic.c1 : ZMod 318407) ≠ 0 := by decide
theorem hpExp318407 : ¬ 318407 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 318407 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp318419 : Nat.Prime 318419 := by norm_num
theorem hc1318419 : (K28Cubic.c1 : ZMod 318419) ≠ 0 := by decide
theorem hpExp318419 : ¬ 318419 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 318419 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp318473 : Nat.Prime 318473 := by norm_num
theorem hc1318473 : (K28Cubic.c1 : ZMod 318473) ≠ 0 := by decide
theorem hpExp318473 : ¬ 318473 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 318473 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp318503 : Nat.Prime 318503 := by norm_num
theorem hc1318503 : (K28Cubic.c1 : ZMod 318503) ≠ 0 := by decide
theorem hpExp318503 : ¬ 318503 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 318503 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp318523 : Nat.Prime 318523 := by norm_num
theorem hc1318523 : (K28Cubic.c1 : ZMod 318523) ≠ 0 := by decide
theorem hpExp318523 : ¬ 318523 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 318523 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp318559 : Nat.Prime 318559 := by norm_num
theorem hc1318559 : (K28Cubic.c1 : ZMod 318559) ≠ 0 := by decide
theorem hpExp318559 : ¬ 318559 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 318559 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp318569 : Nat.Prime 318569 := by norm_num
theorem hc1318569 : (K28Cubic.c1 : ZMod 318569) ≠ 0 := by decide
theorem hpExp318569 : ¬ 318569 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 318569 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp318589 : Nat.Prime 318589 := by norm_num
theorem hc1318589 : (K28Cubic.c1 : ZMod 318589) ≠ 0 := by decide
theorem hpExp318589 : ¬ 318589 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 318589 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp318629 : Nat.Prime 318629 := by norm_num
theorem hc1318629 : (K28Cubic.c1 : ZMod 318629) ≠ 0 := by decide
theorem hpExp318629 : ¬ 318629 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 318629 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp318641 : Nat.Prime 318641 := by norm_num
theorem hc1318641 : (K28Cubic.c1 : ZMod 318641) ≠ 0 := by decide
theorem hpExp318641 : ¬ 318641 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 318641 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp318653 : Nat.Prime 318653 := by norm_num
theorem hc1318653 : (K28Cubic.c1 : ZMod 318653) ≠ 0 := by decide
theorem hpExp318653 : ¬ 318653 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 318653 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp318671 : Nat.Prime 318671 := by norm_num
theorem hc1318671 : (K28Cubic.c1 : ZMod 318671) ≠ 0 := by decide
theorem hpExp318671 : ¬ 318671 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 318671 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp318677 : Nat.Prime 318677 := by norm_num
theorem hc1318677 : (K28Cubic.c1 : ZMod 318677) ≠ 0 := by decide
theorem hpExp318677 : ¬ 318677 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 318677 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp318679 : Nat.Prime 318679 := by norm_num
theorem hc1318679 : (K28Cubic.c1 : ZMod 318679) ≠ 0 := by decide
theorem hpExp318679 : ¬ 318679 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 318679 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp318683 : Nat.Prime 318683 := by norm_num
theorem hc1318683 : (K28Cubic.c1 : ZMod 318683) ≠ 0 := by decide
theorem hpExp318683 : ¬ 318683 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 318683 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp318691 : Nat.Prime 318691 := by norm_num
theorem hc1318691 : (K28Cubic.c1 : ZMod 318691) ≠ 0 := by decide
theorem hpExp318691 : ¬ 318691 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 318691 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp318701 : Nat.Prime 318701 := by norm_num
theorem hc1318701 : (K28Cubic.c1 : ZMod 318701) ≠ 0 := by decide
theorem hpExp318701 : ¬ 318701 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 318701 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp318749 : Nat.Prime 318749 := by norm_num
theorem hc1318749 : (K28Cubic.c1 : ZMod 318749) ≠ 0 := by decide
theorem hpExp318749 : ¬ 318749 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 318749 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp318751 : Nat.Prime 318751 := by norm_num
theorem hc1318751 : (K28Cubic.c1 : ZMod 318751) ≠ 0 := by decide
theorem hpExp318751 : ¬ 318751 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 318751 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp318793 : Nat.Prime 318793 := by norm_num
theorem hc1318793 : (K28Cubic.c1 : ZMod 318793) ≠ 0 := by decide
theorem hpExp318793 : ¬ 318793 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 318793 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp318809 : Nat.Prime 318809 := by norm_num
theorem hc1318809 : (K28Cubic.c1 : ZMod 318809) ≠ 0 := by decide
theorem hpExp318809 : ¬ 318809 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 318809 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp318811 : Nat.Prime 318811 := by norm_num
theorem hc1318811 : (K28Cubic.c1 : ZMod 318811) ≠ 0 := by decide
theorem hpExp318811 : ¬ 318811 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 318811 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp318817 : Nat.Prime 318817 := by norm_num
theorem hc1318817 : (K28Cubic.c1 : ZMod 318817) ≠ 0 := by decide
theorem hpExp318817 : ¬ 318817 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 318817 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp318823 : Nat.Prime 318823 := by norm_num
theorem hc1318823 : (K28Cubic.c1 : ZMod 318823) ≠ 0 := by decide
theorem hpExp318823 : ¬ 318823 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 318823 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp318833 : Nat.Prime 318833 := by norm_num
theorem hc1318833 : (K28Cubic.c1 : ZMod 318833) ≠ 0 := by decide
theorem hpExp318833 : ¬ 318833 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 318833 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp318881 : Nat.Prime 318881 := by norm_num
theorem hc1318881 : (K28Cubic.c1 : ZMod 318881) ≠ 0 := by decide
theorem hpExp318881 : ¬ 318881 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 318881 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp318883 : Nat.Prime 318883 := by norm_num
theorem hc1318883 : (K28Cubic.c1 : ZMod 318883) ≠ 0 := by decide
theorem hpExp318883 : ¬ 318883 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 318883 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp318919 : Nat.Prime 318919 := by norm_num
theorem hc1318919 : (K28Cubic.c1 : ZMod 318919) ≠ 0 := by decide
theorem hpExp318919 : ¬ 318919 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 318919 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp318949 : Nat.Prime 318949 := by norm_num
theorem hc1318949 : (K28Cubic.c1 : ZMod 318949) ≠ 0 := by decide
theorem hpExp318949 : ¬ 318949 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 318949 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp319027 : Nat.Prime 319027 := by norm_num
theorem hc1319027 : (K28Cubic.c1 : ZMod 319027) ≠ 0 := by decide
theorem hpExp319027 : ¬ 319027 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 319027 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp319037 : Nat.Prime 319037 := by norm_num
theorem hc1319037 : (K28Cubic.c1 : ZMod 319037) ≠ 0 := by decide
theorem hpExp319037 : ¬ 319037 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 319037 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp319057 : Nat.Prime 319057 := by norm_num
theorem hc1319057 : (K28Cubic.c1 : ZMod 319057) ≠ 0 := by decide
theorem hpExp319057 : ¬ 319057 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 319057 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp319069 : Nat.Prime 319069 := by norm_num
theorem hc1319069 : (K28Cubic.c1 : ZMod 319069) ≠ 0 := by decide
theorem hpExp319069 : ¬ 319069 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 319069 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp319093 : Nat.Prime 319093 := by norm_num
theorem hc1319093 : (K28Cubic.c1 : ZMod 319093) ≠ 0 := by decide
theorem hpExp319093 : ¬ 319093 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 319093 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp319127 : Nat.Prime 319127 := by norm_num
theorem hc1319127 : (K28Cubic.c1 : ZMod 319127) ≠ 0 := by decide
theorem hpExp319127 : ¬ 319127 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 319127 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp319129 : Nat.Prime 319129 := by norm_num
theorem hc1319129 : (K28Cubic.c1 : ZMod 319129) ≠ 0 := by decide
theorem hpExp319129 : ¬ 319129 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 319129 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp319147 : Nat.Prime 319147 := by norm_num
theorem hc1319147 : (K28Cubic.c1 : ZMod 319147) ≠ 0 := by decide
theorem hpExp319147 : ¬ 319147 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 319147 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp319159 : Nat.Prime 319159 := by norm_num
theorem hc1319159 : (K28Cubic.c1 : ZMod 319159) ≠ 0 := by decide
theorem hpExp319159 : ¬ 319159 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 319159 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp319201 : Nat.Prime 319201 := by norm_num
theorem hc1319201 : (K28Cubic.c1 : ZMod 319201) ≠ 0 := by decide
theorem hpExp319201 : ¬ 319201 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 319201 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp319211 : Nat.Prime 319211 := by norm_num
theorem hc1319211 : (K28Cubic.c1 : ZMod 319211) ≠ 0 := by decide
theorem hpExp319211 : ¬ 319211 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 319211 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp319259 : Nat.Prime 319259 := by norm_num
theorem hc1319259 : (K28Cubic.c1 : ZMod 319259) ≠ 0 := by decide
theorem hpExp319259 : ¬ 319259 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 319259 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp319289 : Nat.Prime 319289 := by norm_num
theorem hc1319289 : (K28Cubic.c1 : ZMod 319289) ≠ 0 := by decide
theorem hpExp319289 : ¬ 319289 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 319289 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp319313 : Nat.Prime 319313 := by norm_num
theorem hc1319313 : (K28Cubic.c1 : ZMod 319313) ≠ 0 := by decide
theorem hpExp319313 : ¬ 319313 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 319313 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp319321 : Nat.Prime 319321 := by norm_num
theorem hc1319321 : (K28Cubic.c1 : ZMod 319321) ≠ 0 := by decide
theorem hpExp319321 : ¬ 319321 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 319321 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp319343 : Nat.Prime 319343 := by norm_num
theorem hc1319343 : (K28Cubic.c1 : ZMod 319343) ≠ 0 := by decide
theorem hpExp319343 : ¬ 319343 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 319343 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp319351 : Nat.Prime 319351 := by norm_num
theorem hc1319351 : (K28Cubic.c1 : ZMod 319351) ≠ 0 := by decide
theorem hpExp319351 : ¬ 319351 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 319351 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp319357 : Nat.Prime 319357 := by norm_num
theorem hc1319357 : (K28Cubic.c1 : ZMod 319357) ≠ 0 := by decide
theorem hpExp319357 : ¬ 319357 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 319357 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp319391 : Nat.Prime 319391 := by norm_num
theorem hc1319391 : (K28Cubic.c1 : ZMod 319391) ≠ 0 := by decide
theorem hpExp319391 : ¬ 319391 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 319391 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp319411 : Nat.Prime 319411 := by norm_num
theorem hc1319411 : (K28Cubic.c1 : ZMod 319411) ≠ 0 := by decide
theorem hpExp319411 : ¬ 319411 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 319411 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp319433 : Nat.Prime 319433 := by norm_num
theorem hc1319433 : (K28Cubic.c1 : ZMod 319433) ≠ 0 := by decide
theorem hpExp319433 : ¬ 319433 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 319433 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp319439 : Nat.Prime 319439 := by norm_num
theorem hc1319439 : (K28Cubic.c1 : ZMod 319439) ≠ 0 := by decide
theorem hpExp319439 : ¬ 319439 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 319439 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp319441 : Nat.Prime 319441 := by norm_num
theorem hc1319441 : (K28Cubic.c1 : ZMod 319441) ≠ 0 := by decide
theorem hpExp319441 : ¬ 319441 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 319441 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp319453 : Nat.Prime 319453 := by norm_num
theorem hc1319453 : (K28Cubic.c1 : ZMod 319453) ≠ 0 := by decide
theorem hpExp319453 : ¬ 319453 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 319453 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp319469 : Nat.Prime 319469 := by norm_num
theorem hc1319469 : (K28Cubic.c1 : ZMod 319469) ≠ 0 := by decide
theorem hpExp319469 : ¬ 319469 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 319469 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp319511 : Nat.Prime 319511 := by norm_num
theorem hc1319511 : (K28Cubic.c1 : ZMod 319511) ≠ 0 := by decide
theorem hpExp319511 : ¬ 319511 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 319511 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp319541 : Nat.Prime 319541 := by norm_num
theorem hc1319541 : (K28Cubic.c1 : ZMod 319541) ≠ 0 := by decide
theorem hpExp319541 : ¬ 319541 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 319541 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp319547 : Nat.Prime 319547 := by norm_num
theorem hc1319547 : (K28Cubic.c1 : ZMod 319547) ≠ 0 := by decide
theorem hpExp319547 : ¬ 319547 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 319547 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp319577 : Nat.Prime 319577 := by norm_num
theorem hc1319577 : (K28Cubic.c1 : ZMod 319577) ≠ 0 := by decide
theorem hpExp319577 : ¬ 319577 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 319577 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp319589 : Nat.Prime 319589 := by norm_num
theorem hc1319589 : (K28Cubic.c1 : ZMod 319589) ≠ 0 := by decide
theorem hpExp319589 : ¬ 319589 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 319589 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp319601 : Nat.Prime 319601 := by norm_num
theorem hc1319601 : (K28Cubic.c1 : ZMod 319601) ≠ 0 := by decide
theorem hpExp319601 : ¬ 319601 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 319601 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp319673 : Nat.Prime 319673 := by norm_num
theorem hc1319673 : (K28Cubic.c1 : ZMod 319673) ≠ 0 := by decide
theorem hpExp319673 : ¬ 319673 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 319673 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp319681 : Nat.Prime 319681 := by norm_num
theorem hc1319681 : (K28Cubic.c1 : ZMod 319681) ≠ 0 := by decide
theorem hpExp319681 : ¬ 319681 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 319681 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp319687 : Nat.Prime 319687 := by norm_num
theorem hc1319687 : (K28Cubic.c1 : ZMod 319687) ≠ 0 := by decide
theorem hpExp319687 : ¬ 319687 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 319687 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp319691 : Nat.Prime 319691 := by norm_num
theorem hc1319691 : (K28Cubic.c1 : ZMod 319691) ≠ 0 := by decide
theorem hpExp319691 : ¬ 319691 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 319691 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp319727 : Nat.Prime 319727 := by norm_num
theorem hc1319727 : (K28Cubic.c1 : ZMod 319727) ≠ 0 := by decide
theorem hpExp319727 : ¬ 319727 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 319727 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp319729 : Nat.Prime 319729 := by norm_num
theorem hc1319729 : (K28Cubic.c1 : ZMod 319729) ≠ 0 := by decide
theorem hpExp319729 : ¬ 319729 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 319729 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp319757 : Nat.Prime 319757 := by norm_num
theorem hc1319757 : (K28Cubic.c1 : ZMod 319757) ≠ 0 := by decide
theorem hpExp319757 : ¬ 319757 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 319757 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp319811 : Nat.Prime 319811 := by norm_num
theorem hc1319811 : (K28Cubic.c1 : ZMod 319811) ≠ 0 := by decide
theorem hpExp319811 : ¬ 319811 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 319811 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp319817 : Nat.Prime 319817 := by norm_num
theorem hc1319817 : (K28Cubic.c1 : ZMod 319817) ≠ 0 := by decide
theorem hpExp319817 : ¬ 319817 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 319817 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp319819 : Nat.Prime 319819 := by norm_num
theorem hc1319819 : (K28Cubic.c1 : ZMod 319819) ≠ 0 := by decide
theorem hpExp319819 : ¬ 319819 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 319819 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp319831 : Nat.Prime 319831 := by norm_num
theorem hc1319831 : (K28Cubic.c1 : ZMod 319831) ≠ 0 := by decide
theorem hpExp319831 : ¬ 319831 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 319831 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp319849 : Nat.Prime 319849 := by norm_num
theorem hc1319849 : (K28Cubic.c1 : ZMod 319849) ≠ 0 := by decide
theorem hpExp319849 : ¬ 319849 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 319849 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp319897 : Nat.Prime 319897 := by norm_num
theorem hc1319897 : (K28Cubic.c1 : ZMod 319897) ≠ 0 := by decide
theorem hpExp319897 : ¬ 319897 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 319897 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp319901 : Nat.Prime 319901 := by norm_num
theorem hc1319901 : (K28Cubic.c1 : ZMod 319901) ≠ 0 := by decide
theorem hpExp319901 : ¬ 319901 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 319901 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp319919 : Nat.Prime 319919 := by norm_num
theorem hc1319919 : (K28Cubic.c1 : ZMod 319919) ≠ 0 := by decide
theorem hpExp319919 : ¬ 319919 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 319919 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp319931 : Nat.Prime 319931 := by norm_num
theorem hc1319931 : (K28Cubic.c1 : ZMod 319931) ≠ 0 := by decide
theorem hpExp319931 : ¬ 319931 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 319931 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp319937 : Nat.Prime 319937 := by norm_num
theorem hc1319937 : (K28Cubic.c1 : ZMod 319937) ≠ 0 := by decide
theorem hpExp319937 : ¬ 319937 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 319937 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp319967 : Nat.Prime 319967 := by norm_num
theorem hc1319967 : (K28Cubic.c1 : ZMod 319967) ≠ 0 := by decide
theorem hpExp319967 : ¬ 319967 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 319967 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp319973 : Nat.Prime 319973 := by norm_num
theorem hc1319973 : (K28Cubic.c1 : ZMod 319973) ≠ 0 := by decide
theorem hpExp319973 : ¬ 319973 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 319973 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp319993 : Nat.Prime 319993 := by norm_num
theorem hc1319993 : (K28Cubic.c1 : ZMod 319993) ≠ 0 := by decide
theorem hpExp319993 : ¬ 319993 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 319993 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp320009 : Nat.Prime 320009 := by norm_num
theorem hc1320009 : (K28Cubic.c1 : ZMod 320009) ≠ 0 := by decide
theorem hpExp320009 : ¬ 320009 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 320009 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp320011 : Nat.Prime 320011 := by norm_num
theorem hc1320011 : (K28Cubic.c1 : ZMod 320011) ≠ 0 := by decide
theorem hpExp320011 : ¬ 320011 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 320011 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp320039 : Nat.Prime 320039 := by norm_num
theorem hc1320039 : (K28Cubic.c1 : ZMod 320039) ≠ 0 := by decide
theorem hpExp320039 : ¬ 320039 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 320039 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp320057 : Nat.Prime 320057 := by norm_num
theorem hc1320057 : (K28Cubic.c1 : ZMod 320057) ≠ 0 := by decide
theorem hpExp320057 : ¬ 320057 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 320057 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp320081 : Nat.Prime 320081 := by norm_num
theorem hc1320081 : (K28Cubic.c1 : ZMod 320081) ≠ 0 := by decide
theorem hpExp320081 : ¬ 320081 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 320081 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp320083 : Nat.Prime 320083 := by norm_num
theorem hc1320083 : (K28Cubic.c1 : ZMod 320083) ≠ 0 := by decide
theorem hpExp320083 : ¬ 320083 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 320083 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp320101 : Nat.Prime 320101 := by norm_num
theorem hc1320101 : (K28Cubic.c1 : ZMod 320101) ≠ 0 := by decide
theorem hpExp320101 : ¬ 320101 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 320101 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp320119 : Nat.Prime 320119 := by norm_num
theorem hc1320119 : (K28Cubic.c1 : ZMod 320119) ≠ 0 := by decide
theorem hpExp320119 : ¬ 320119 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 320119 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp320143 : Nat.Prime 320143 := by norm_num
theorem hc1320143 : (K28Cubic.c1 : ZMod 320143) ≠ 0 := by decide
theorem hpExp320143 : ¬ 320143 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 320143 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp320149 : Nat.Prime 320149 := by norm_num
theorem hc1320149 : (K28Cubic.c1 : ZMod 320149) ≠ 0 := by decide
theorem hpExp320149 : ¬ 320149 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 320149 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp320153 : Nat.Prime 320153 := by norm_num
theorem hc1320153 : (K28Cubic.c1 : ZMod 320153) ≠ 0 := by decide
theorem hpExp320153 : ¬ 320153 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 320153 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp320179 : Nat.Prime 320179 := by norm_num
theorem hc1320179 : (K28Cubic.c1 : ZMod 320179) ≠ 0 := by decide
theorem hpExp320179 : ¬ 320179 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 320179 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp320209 : Nat.Prime 320209 := by norm_num
theorem hc1320209 : (K28Cubic.c1 : ZMod 320209) ≠ 0 := by decide
theorem hpExp320209 : ¬ 320209 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 320209 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp320213 : Nat.Prime 320213 := by norm_num
theorem hc1320213 : (K28Cubic.c1 : ZMod 320213) ≠ 0 := by decide
theorem hpExp320213 : ¬ 320213 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 320213 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp320219 : Nat.Prime 320219 := by norm_num
theorem hc1320219 : (K28Cubic.c1 : ZMod 320219) ≠ 0 := by decide
theorem hpExp320219 : ¬ 320219 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 320219 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp320237 : Nat.Prime 320237 := by norm_num
theorem hc1320237 : (K28Cubic.c1 : ZMod 320237) ≠ 0 := by decide
theorem hpExp320237 : ¬ 320237 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 320237 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp320239 : Nat.Prime 320239 := by norm_num
theorem hc1320239 : (K28Cubic.c1 : ZMod 320239) ≠ 0 := by decide
theorem hpExp320239 : ¬ 320239 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 320239 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp320267 : Nat.Prime 320267 := by norm_num
theorem hc1320267 : (K28Cubic.c1 : ZMod 320267) ≠ 0 := by decide
theorem hpExp320267 : ¬ 320267 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 320267 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp320291 : Nat.Prime 320291 := by norm_num
theorem hc1320291 : (K28Cubic.c1 : ZMod 320291) ≠ 0 := by decide
theorem hpExp320291 : ¬ 320291 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 320291 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp320293 : Nat.Prime 320293 := by norm_num
theorem hc1320293 : (K28Cubic.c1 : ZMod 320293) ≠ 0 := by decide
theorem hpExp320293 : ¬ 320293 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 320293 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block27392

/-- Raw-root certificates 27392 through 27647; original columns are stored explicitly. -/
def cert27392 : Fin 256 → RootCert := ![
  { original := ⟨27409, by norm_num⟩, p := 317323, hp := Block27392.hp317323, r := 5140, t := 275402, hrt := by decide, hc1 := Block27392.hc1317323, hpExp := Block27392.hpExp317323, ht := by decide },
  { original := ⟨27410, by norm_num⟩, p := 317333, hp := Block27392.hp317333, r := 143500, t := 2072, hrt := by decide, hc1 := Block27392.hc1317333, hpExp := Block27392.hpExp317333, ht := by decide },
  { original := ⟨27411, by norm_num⟩, p := 317353, hp := Block27392.hp317353, r := 46134, t := 99150, hrt := by decide, hc1 := Block27392.hc1317353, hpExp := Block27392.hpExp317353, ht := by decide },
  { original := ⟨27412, by norm_num⟩, p := 317353, hp := Block27392.hp317353, r := 46476, t := 43668, hrt := by decide, hc1 := Block27392.hc1317353, hpExp := Block27392.hpExp317353, ht := by decide },
  { original := ⟨27413, by norm_num⟩, p := 317353, hp := Block27392.hp317353, r := 284053, t := 174535, hrt := by decide, hc1 := Block27392.hc1317353, hpExp := Block27392.hpExp317353, ht := by decide },
  { original := ⟨27414, by norm_num⟩, p := 317363, hp := Block27392.hp317363, r := 221317, t := 254060, hrt := by decide, hc1 := Block27392.hc1317363, hpExp := Block27392.hpExp317363, ht := by decide },
  { original := ⟨27415, by norm_num⟩, p := 317363, hp := Block27392.hp317363, r := 242108, t := 266113, hrt := by decide, hc1 := Block27392.hc1317363, hpExp := Block27392.hpExp317363, ht := by decide },
  { original := ⟨27416, by norm_num⟩, p := 317363, hp := Block27392.hp317363, r := 294902, t := 114553, hrt := by decide, hc1 := Block27392.hc1317363, hpExp := Block27392.hpExp317363, ht := by decide },
  { original := ⟨27417, by norm_num⟩, p := 317371, hp := Block27392.hp317371, r := 145725, t := 238631, hrt := by decide, hc1 := Block27392.hc1317371, hpExp := Block27392.hpExp317371, ht := by decide },
  { original := ⟨27418, by norm_num⟩, p := 317399, hp := Block27392.hp317399, r := 52791, t := 312606, hrt := by decide, hc1 := Block27392.hc1317399, hpExp := Block27392.hpExp317399, ht := by decide },
  { original := ⟨27419, by norm_num⟩, p := 317419, hp := Block27392.hp317419, r := 265948, t := 86310, hrt := by decide, hc1 := Block27392.hc1317419, hpExp := Block27392.hpExp317419, ht := by decide },
  { original := ⟨27420, by norm_num⟩, p := 317437, hp := Block27392.hp317437, r := 213289, t := 109054, hrt := by decide, hc1 := Block27392.hc1317437, hpExp := Block27392.hpExp317437, ht := by decide },
  { original := ⟨27421, by norm_num⟩, p := 317483, hp := Block27392.hp317483, r := 155200, t := 307543, hrt := by decide, hc1 := Block27392.hc1317483, hpExp := Block27392.hpExp317483, ht := by decide },
  { original := ⟨27422, by norm_num⟩, p := 317489, hp := Block27392.hp317489, r := 29503, t := 183133, hrt := by decide, hc1 := Block27392.hc1317489, hpExp := Block27392.hpExp317489, ht := by decide },
  { original := ⟨27423, by norm_num⟩, p := 317489, hp := Block27392.hp317489, r := 206976, t := 106960, hrt := by decide, hc1 := Block27392.hc1317489, hpExp := Block27392.hpExp317489, ht := by decide },
  { original := ⟨27424, by norm_num⟩, p := 317489, hp := Block27392.hp317489, r := 297215, t := 27396, hrt := by decide, hc1 := Block27392.hc1317489, hpExp := Block27392.hpExp317489, ht := by decide },
  { original := ⟨27425, by norm_num⟩, p := 317491, hp := Block27392.hp317491, r := 140863, t := 10572, hrt := by decide, hc1 := Block27392.hc1317491, hpExp := Block27392.hpExp317491, ht := by decide },
  { original := ⟨27426, by norm_num⟩, p := 317503, hp := Block27392.hp317503, r := 94911, t := 265942, hrt := by decide, hc1 := Block27392.hc1317503, hpExp := Block27392.hpExp317503, ht := by decide },
  { original := ⟨27427, by norm_num⟩, p := 317503, hp := Block27392.hp317503, r := 108216, t := 87981, hrt := by decide, hc1 := Block27392.hc1317503, hpExp := Block27392.hpExp317503, ht := by decide },
  { original := ⟨27428, by norm_num⟩, p := 317503, hp := Block27392.hp317503, r := 310847, t := 281083, hrt := by decide, hc1 := Block27392.hc1317503, hpExp := Block27392.hpExp317503, ht := by decide },
  { original := ⟨27429, by norm_num⟩, p := 317539, hp := Block27392.hp317539, r := 122989, t := 34553, hrt := by decide, hc1 := Block27392.hc1317539, hpExp := Block27392.hpExp317539, ht := by decide },
  { original := ⟨27430, by norm_num⟩, p := 317539, hp := Block27392.hp317539, r := 250333, t := 115103, hrt := by decide, hc1 := Block27392.hc1317539, hpExp := Block27392.hpExp317539, ht := by decide },
  { original := ⟨27431, by norm_num⟩, p := 317539, hp := Block27392.hp317539, r := 255602, t := 167883, hrt := by decide, hc1 := Block27392.hc1317539, hpExp := Block27392.hpExp317539, ht := by decide },
  { original := ⟨27432, by norm_num⟩, p := 317563, hp := Block27392.hp317563, r := 99375, t := 35837, hrt := by decide, hc1 := Block27392.hc1317563, hpExp := Block27392.hpExp317563, ht := by decide },
  { original := ⟨27433, by norm_num⟩, p := 317563, hp := Block27392.hp317563, r := 133475, t := 115735, hrt := by decide, hc1 := Block27392.hc1317563, hpExp := Block27392.hpExp317563, ht := by decide },
  { original := ⟨27434, by norm_num⟩, p := 317563, hp := Block27392.hp317563, r := 208446, t := 165991, hrt := by decide, hc1 := Block27392.hc1317563, hpExp := Block27392.hpExp317563, ht := by decide },
  { original := ⟨27435, by norm_num⟩, p := 317587, hp := Block27392.hp317587, r := 211233, t := 38783, hrt := by decide, hc1 := Block27392.hc1317587, hpExp := Block27392.hpExp317587, ht := by decide },
  { original := ⟨27436, by norm_num⟩, p := 317591, hp := Block27392.hp317591, r := 82002, t := 230142, hrt := by decide, hc1 := Block27392.hc1317591, hpExp := Block27392.hpExp317591, ht := by decide },
  { original := ⟨27437, by norm_num⟩, p := 317591, hp := Block27392.hp317591, r := 213122, t := 190092, hrt := by decide, hc1 := Block27392.hc1317591, hpExp := Block27392.hpExp317591, ht := by decide },
  { original := ⟨27438, by norm_num⟩, p := 317591, hp := Block27392.hp317591, r := 296449, t := 214948, hrt := by decide, hc1 := Block27392.hc1317591, hpExp := Block27392.hpExp317591, ht := by decide },
  { original := ⟨27439, by norm_num⟩, p := 317593, hp := Block27392.hp317593, r := 57960, t := 298884, hrt := by decide, hc1 := Block27392.hc1317593, hpExp := Block27392.hpExp317593, ht := by decide },
  { original := ⟨27440, by norm_num⟩, p := 317593, hp := Block27392.hp317593, r := 143743, t := 297563, hrt := by decide, hc1 := Block27392.hc1317593, hpExp := Block27392.hpExp317593, ht := by decide },
  { original := ⟨27441, by norm_num⟩, p := 317593, hp := Block27392.hp317593, r := 256808, t := 38739, hrt := by decide, hc1 := Block27392.hc1317593, hpExp := Block27392.hpExp317593, ht := by decide },
  { original := ⟨27442, by norm_num⟩, p := 317599, hp := Block27392.hp317599, r := 282171, t := 182662, hrt := by decide, hc1 := Block27392.hc1317599, hpExp := Block27392.hpExp317599, ht := by decide },
  { original := ⟨27443, by norm_num⟩, p := 317609, hp := Block27392.hp317609, r := 25709, t := 169008, hrt := by decide, hc1 := Block27392.hc1317609, hpExp := Block27392.hpExp317609, ht := by decide },
  { original := ⟨27444, by norm_num⟩, p := 317617, hp := Block27392.hp317617, r := 222817, t := 212334, hrt := by decide, hc1 := Block27392.hc1317617, hpExp := Block27392.hpExp317617, ht := by decide },
  { original := ⟨27445, by norm_num⟩, p := 317621, hp := Block27392.hp317621, r := 150390, t := 268730, hrt := by decide, hc1 := Block27392.hc1317621, hpExp := Block27392.hpExp317621, ht := by decide },
  { original := ⟨27446, by norm_num⟩, p := 317651, hp := Block27392.hp317651, r := 289306, t := 114548, hrt := by decide, hc1 := Block27392.hc1317651, hpExp := Block27392.hpExp317651, ht := by decide },
  { original := ⟨27447, by norm_num⟩, p := 317671, hp := Block27392.hp317671, r := 203962, t := 122092, hrt := by decide, hc1 := Block27392.hc1317671, hpExp := Block27392.hpExp317671, ht := by decide },
  { original := ⟨27448, by norm_num⟩, p := 317693, hp := Block27392.hp317693, r := 132252, t := 176041, hrt := by decide, hc1 := Block27392.hc1317693, hpExp := Block27392.hpExp317693, ht := by decide },
  { original := ⟨27449, by norm_num⟩, p := 317701, hp := Block27392.hp317701, r := 23215, t := 198044, hrt := by decide, hc1 := Block27392.hc1317701, hpExp := Block27392.hpExp317701, ht := by decide },
  { original := ⟨27450, by norm_num⟩, p := 317717, hp := Block27392.hp317717, r := 291321, t := 303911, hrt := by decide, hc1 := Block27392.hc1317717, hpExp := Block27392.hpExp317717, ht := by decide },
  { original := ⟨27451, by norm_num⟩, p := 317729, hp := Block27392.hp317729, r := 51393, t := 5299, hrt := by decide, hc1 := Block27392.hc1317729, hpExp := Block27392.hpExp317729, ht := by decide },
  { original := ⟨27452, by norm_num⟩, p := 317731, hp := Block27392.hp317731, r := 136042, t := 32074, hrt := by decide, hc1 := Block27392.hc1317731, hpExp := Block27392.hpExp317731, ht := by decide },
  { original := ⟨27453, by norm_num⟩, p := 317743, hp := Block27392.hp317743, r := 76515, t := 72248, hrt := by decide, hc1 := Block27392.hc1317743, hpExp := Block27392.hpExp317743, ht := by decide },
  { original := ⟨27454, by norm_num⟩, p := 317777, hp := Block27392.hp317777, r := 159557, t := 141340, hrt := by decide, hc1 := Block27392.hc1317777, hpExp := Block27392.hpExp317777, ht := by decide },
  { original := ⟨27455, by norm_num⟩, p := 317777, hp := Block27392.hp317777, r := 224460, t := 152773, hrt := by decide, hc1 := Block27392.hc1317777, hpExp := Block27392.hpExp317777, ht := by decide },
  { original := ⟨27456, by norm_num⟩, p := 317777, hp := Block27392.hp317777, r := 260640, t := 23664, hrt := by decide, hc1 := Block27392.hc1317777, hpExp := Block27392.hpExp317777, ht := by decide },
  { original := ⟨27457, by norm_num⟩, p := 317783, hp := Block27392.hp317783, r := 89869, t := 148591, hrt := by decide, hc1 := Block27392.hc1317783, hpExp := Block27392.hpExp317783, ht := by decide },
  { original := ⟨27458, by norm_num⟩, p := 317789, hp := Block27392.hp317789, r := 38288, t := 24048, hrt := by decide, hc1 := Block27392.hc1317789, hpExp := Block27392.hpExp317789, ht := by decide },
  { original := ⟨27459, by norm_num⟩, p := 317827, hp := Block27392.hp317827, r := 70251, t := 232790, hrt := by decide, hc1 := Block27392.hc1317827, hpExp := Block27392.hpExp317827, ht := by decide },
  { original := ⟨27460, by norm_num⟩, p := 317831, hp := Block27392.hp317831, r := 92047, t := 100819, hrt := by decide, hc1 := Block27392.hc1317831, hpExp := Block27392.hpExp317831, ht := by decide },
  { original := ⟨27461, by norm_num⟩, p := 317839, hp := Block27392.hp317839, r := 112718, t := 111253, hrt := by decide, hc1 := Block27392.hc1317839, hpExp := Block27392.hpExp317839, ht := by decide },
  { original := ⟨27462, by norm_num⟩, p := 317887, hp := Block27392.hp317887, r := 117271, t := 114786, hrt := by decide, hc1 := Block27392.hc1317887, hpExp := Block27392.hpExp317887, ht := by decide },
  { original := ⟨27463, by norm_num⟩, p := 317923, hp := Block27392.hp317923, r := 160541, t := 191036, hrt := by decide, hc1 := Block27392.hc1317923, hpExp := Block27392.hpExp317923, ht := by decide },
  { original := ⟨27464, by norm_num⟩, p := 317923, hp := Block27392.hp317923, r := 174941, t := 297149, hrt := by decide, hc1 := Block27392.hc1317923, hpExp := Block27392.hpExp317923, ht := by decide },
  { original := ⟨27465, by norm_num⟩, p := 317923, hp := Block27392.hp317923, r := 302781, t := 147661, hrt := by decide, hc1 := Block27392.hc1317923, hpExp := Block27392.hpExp317923, ht := by decide },
  { original := ⟨27466, by norm_num⟩, p := 317957, hp := Block27392.hp317957, r := 86207, t := 298968, hrt := by decide, hc1 := Block27392.hc1317957, hpExp := Block27392.hpExp317957, ht := by decide },
  { original := ⟨27467, by norm_num⟩, p := 317963, hp := Block27392.hp317963, r := 153230, t := 80122, hrt := by decide, hc1 := Block27392.hc1317963, hpExp := Block27392.hpExp317963, ht := by decide },
  { original := ⟨27468, by norm_num⟩, p := 317969, hp := Block27392.hp317969, r := 501, t := 274042, hrt := by decide, hc1 := Block27392.hc1317969, hpExp := Block27392.hpExp317969, ht := by decide },
  { original := ⟨27469, by norm_num⟩, p := 317969, hp := Block27392.hp317969, r := 60212, t := 45149, hrt := by decide, hc1 := Block27392.hc1317969, hpExp := Block27392.hpExp317969, ht := by decide },
  { original := ⟨27470, by norm_num⟩, p := 317969, hp := Block27392.hp317969, r := 157624, t := 316747, hrt := by decide, hc1 := Block27392.hc1317969, hpExp := Block27392.hpExp317969, ht := by decide },
  { original := ⟨27471, by norm_num⟩, p := 317971, hp := Block27392.hp317971, r := 175428, t := 12642, hrt := by decide, hc1 := Block27392.hc1317971, hpExp := Block27392.hpExp317971, ht := by decide },
  { original := ⟨27472, by norm_num⟩, p := 317987, hp := Block27392.hp317987, r := 245723, t := 310726, hrt := by decide, hc1 := Block27392.hc1317987, hpExp := Block27392.hpExp317987, ht := by decide },
  { original := ⟨27473, by norm_num⟩, p := 318001, hp := Block27392.hp318001, r := 129529, t := 166149, hrt := by decide, hc1 := Block27392.hc1318001, hpExp := Block27392.hpExp318001, ht := by decide },
  { original := ⟨27474, by norm_num⟩, p := 318001, hp := Block27392.hp318001, r := 198373, t := 88219, hrt := by decide, hc1 := Block27392.hc1318001, hpExp := Block27392.hpExp318001, ht := by decide },
  { original := ⟨27475, by norm_num⟩, p := 318001, hp := Block27392.hp318001, r := 275001, t := 63633, hrt := by decide, hc1 := Block27392.hc1318001, hpExp := Block27392.hpExp318001, ht := by decide },
  { original := ⟨27476, by norm_num⟩, p := 318023, hp := Block27392.hp318023, r := 66368, t := 184363, hrt := by decide, hc1 := Block27392.hc1318023, hpExp := Block27392.hpExp318023, ht := by decide },
  { original := ⟨27477, by norm_num⟩, p := 318103, hp := Block27392.hp318103, r := 57398, t := 209319, hrt := by decide, hc1 := Block27392.hc1318103, hpExp := Block27392.hpExp318103, ht := by decide },
  { original := ⟨27478, by norm_num⟩, p := 318107, hp := Block27392.hp318107, r := 237941, t := 221038, hrt := by decide, hc1 := Block27392.hc1318107, hpExp := Block27392.hpExp318107, ht := by decide },
  { original := ⟨27479, by norm_num⟩, p := 318127, hp := Block27392.hp318127, r := 47940, t := 252994, hrt := by decide, hc1 := Block27392.hc1318127, hpExp := Block27392.hpExp318127, ht := by decide },
  { original := ⟨27480, by norm_num⟩, p := 318127, hp := Block27392.hp318127, r := 176260, t := 76663, hrt := by decide, hc1 := Block27392.hc1318127, hpExp := Block27392.hpExp318127, ht := by decide },
  { original := ⟨27481, by norm_num⟩, p := 318127, hp := Block27392.hp318127, r := 213634, t := 306597, hrt := by decide, hc1 := Block27392.hc1318127, hpExp := Block27392.hpExp318127, ht := by decide },
  { original := ⟨27482, by norm_num⟩, p := 318137, hp := Block27392.hp318137, r := 11001, t := 297770, hrt := by decide, hc1 := Block27392.hc1318137, hpExp := Block27392.hpExp318137, ht := by decide },
  { original := ⟨27483, by norm_num⟩, p := 318161, hp := Block27392.hp318161, r := 96272, t := 167903, hrt := by decide, hc1 := Block27392.hc1318161, hpExp := Block27392.hpExp318161, ht := by decide },
  { original := ⟨27484, by norm_num⟩, p := 318173, hp := Block27392.hp318173, r := 298913, t := 317363, hrt := by decide, hc1 := Block27392.hc1318173, hpExp := Block27392.hpExp318173, ht := by decide },
  { original := ⟨27485, by norm_num⟩, p := 318179, hp := Block27392.hp318179, r := 3455, t := 160517, hrt := by decide, hc1 := Block27392.hc1318179, hpExp := Block27392.hpExp318179, ht := by decide },
  { original := ⟨27486, by norm_num⟩, p := 318203, hp := Block27392.hp318203, r := 12616, t := 238744, hrt := by decide, hc1 := Block27392.hc1318203, hpExp := Block27392.hpExp318203, ht := by decide },
  { original := ⟨27487, by norm_num⟩, p := 318211, hp := Block27392.hp318211, r := 17278, t := 36260, hrt := by decide, hc1 := Block27392.hc1318211, hpExp := Block27392.hpExp318211, ht := by decide },
  { original := ⟨27488, by norm_num⟩, p := 318211, hp := Block27392.hp318211, r := 123234, t := 253761, hrt := by decide, hc1 := Block27392.hc1318211, hpExp := Block27392.hpExp318211, ht := by decide },
  { original := ⟨27489, by norm_num⟩, p := 318211, hp := Block27392.hp318211, r := 289001, t := 28190, hrt := by decide, hc1 := Block27392.hc1318211, hpExp := Block27392.hpExp318211, ht := by decide },
  { original := ⟨27490, by norm_num⟩, p := 318233, hp := Block27392.hp318233, r := 141414, t := 282787, hrt := by decide, hc1 := Block27392.hc1318233, hpExp := Block27392.hpExp318233, ht := by decide },
  { original := ⟨27491, by norm_num⟩, p := 318247, hp := Block27392.hp318247, r := 137486, t := 50259, hrt := by decide, hc1 := Block27392.hc1318247, hpExp := Block27392.hpExp318247, ht := by decide },
  { original := ⟨27492, by norm_num⟩, p := 318271, hp := Block27392.hp318271, r := 5062, t := 141375, hrt := by decide, hc1 := Block27392.hc1318271, hpExp := Block27392.hpExp318271, ht := by decide },
  { original := ⟨27493, by norm_num⟩, p := 318271, hp := Block27392.hp318271, r := 15700, t := 88797, hrt := by decide, hc1 := Block27392.hc1318271, hpExp := Block27392.hpExp318271, ht := by decide },
  { original := ⟨27494, by norm_num⟩, p := 318271, hp := Block27392.hp318271, r := 132428, t := 88099, hrt := by decide, hc1 := Block27392.hc1318271, hpExp := Block27392.hpExp318271, ht := by decide },
  { original := ⟨27495, by norm_num⟩, p := 318281, hp := Block27392.hp318281, r := 210939, t := 308482, hrt := by decide, hc1 := Block27392.hc1318281, hpExp := Block27392.hpExp318281, ht := by decide },
  { original := ⟨27496, by norm_num⟩, p := 318289, hp := Block27392.hp318289, r := 8630, t := 28885, hrt := by decide, hc1 := Block27392.hc1318289, hpExp := Block27392.hpExp318289, ht := by decide },
  { original := ⟨27497, by norm_num⟩, p := 318299, hp := Block27392.hp318299, r := 172519, t := 247269, hrt := by decide, hc1 := Block27392.hc1318299, hpExp := Block27392.hpExp318299, ht := by decide },
  { original := ⟨27498, by norm_num⟩, p := 318323, hp := Block27392.hp318323, r := 8203, t := 148466, hrt := by decide, hc1 := Block27392.hc1318323, hpExp := Block27392.hpExp318323, ht := by decide },
  { original := ⟨27499, by norm_num⟩, p := 318337, hp := Block27392.hp318337, r := 114781, t := 50249, hrt := by decide, hc1 := Block27392.hc1318337, hpExp := Block27392.hpExp318337, ht := by decide },
  { original := ⟨27500, by norm_num⟩, p := 318347, hp := Block27392.hp318347, r := 52210, t := 202319, hrt := by decide, hc1 := Block27392.hc1318347, hpExp := Block27392.hpExp318347, ht := by decide },
  { original := ⟨27501, by norm_num⟩, p := 318407, hp := Block27392.hp318407, r := 111256, t := 225393, hrt := by decide, hc1 := Block27392.hc1318407, hpExp := Block27392.hpExp318407, ht := by decide },
  { original := ⟨27502, by norm_num⟩, p := 318419, hp := Block27392.hp318419, r := 120199, t := 235415, hrt := by decide, hc1 := Block27392.hc1318419, hpExp := Block27392.hpExp318419, ht := by decide },
  { original := ⟨27503, by norm_num⟩, p := 318473, hp := Block27392.hp318473, r := 95129, t := 180738, hrt := by decide, hc1 := Block27392.hc1318473, hpExp := Block27392.hpExp318473, ht := by decide },
  { original := ⟨27504, by norm_num⟩, p := 318473, hp := Block27392.hp318473, r := 96803, t := 294861, hrt := by decide, hc1 := Block27392.hc1318473, hpExp := Block27392.hpExp318473, ht := by decide },
  { original := ⟨27505, by norm_num⟩, p := 318473, hp := Block27392.hp318473, r := 202498, t := 161347, hrt := by decide, hc1 := Block27392.hc1318473, hpExp := Block27392.hpExp318473, ht := by decide },
  { original := ⟨27506, by norm_num⟩, p := 318503, hp := Block27392.hp318503, r := 42659, t := 221655, hrt := by decide, hc1 := Block27392.hc1318503, hpExp := Block27392.hpExp318503, ht := by decide },
  { original := ⟨27507, by norm_num⟩, p := 318523, hp := Block27392.hp318523, r := 17897, t := 249156, hrt := by decide, hc1 := Block27392.hc1318523, hpExp := Block27392.hpExp318523, ht := by decide },
  { original := ⟨27508, by norm_num⟩, p := 318559, hp := Block27392.hp318559, r := 4182, t := 147694, hrt := by decide, hc1 := Block27392.hc1318559, hpExp := Block27392.hpExp318559, ht := by decide },
  { original := ⟨27509, by norm_num⟩, p := 318559, hp := Block27392.hp318559, r := 57292, t := 44933, hrt := by decide, hc1 := Block27392.hc1318559, hpExp := Block27392.hpExp318559, ht := by decide },
  { original := ⟨27510, by norm_num⟩, p := 318559, hp := Block27392.hp318559, r := 210754, t := 125932, hrt := by decide, hc1 := Block27392.hc1318559, hpExp := Block27392.hpExp318559, ht := by decide },
  { original := ⟨27511, by norm_num⟩, p := 318569, hp := Block27392.hp318569, r := 107762, t := 2493, hrt := by decide, hc1 := Block27392.hc1318569, hpExp := Block27392.hpExp318569, ht := by decide },
  { original := ⟨27512, by norm_num⟩, p := 318589, hp := Block27392.hp318589, r := 211742, t := 79692, hrt := by decide, hc1 := Block27392.hc1318589, hpExp := Block27392.hpExp318589, ht := by decide },
  { original := ⟨27513, by norm_num⟩, p := 318629, hp := Block27392.hp318629, r := 179892, t := 121594, hrt := by decide, hc1 := Block27392.hc1318629, hpExp := Block27392.hpExp318629, ht := by decide },
  { original := ⟨27514, by norm_num⟩, p := 318641, hp := Block27392.hp318641, r := 317811, t := 132577, hrt := by decide, hc1 := Block27392.hc1318641, hpExp := Block27392.hpExp318641, ht := by decide },
  { original := ⟨27515, by norm_num⟩, p := 318653, hp := Block27392.hp318653, r := 226210, t := 14818, hrt := by decide, hc1 := Block27392.hc1318653, hpExp := Block27392.hpExp318653, ht := by decide },
  { original := ⟨27516, by norm_num⟩, p := 318671, hp := Block27392.hp318671, r := 222299, t := 5184, hrt := by decide, hc1 := Block27392.hc1318671, hpExp := Block27392.hpExp318671, ht := by decide },
  { original := ⟨27517, by norm_num⟩, p := 318671, hp := Block27392.hp318671, r := 272841, t := 52342, hrt := by decide, hc1 := Block27392.hc1318671, hpExp := Block27392.hpExp318671, ht := by decide },
  { original := ⟨27518, by norm_num⟩, p := 318671, hp := Block27392.hp318671, r := 306552, t := 261145, hrt := by decide, hc1 := Block27392.hc1318671, hpExp := Block27392.hpExp318671, ht := by decide },
  { original := ⟨27519, by norm_num⟩, p := 318677, hp := Block27392.hp318677, r := 103160, t := 96863, hrt := by decide, hc1 := Block27392.hc1318677, hpExp := Block27392.hpExp318677, ht := by decide },
  { original := ⟨27520, by norm_num⟩, p := 318677, hp := Block27392.hp318677, r := 278708, t := 200043, hrt := by decide, hc1 := Block27392.hc1318677, hpExp := Block27392.hpExp318677, ht := by decide },
  { original := ⟨27521, by norm_num⟩, p := 318677, hp := Block27392.hp318677, r := 297870, t := 21771, hrt := by decide, hc1 := Block27392.hc1318677, hpExp := Block27392.hpExp318677, ht := by decide },
  { original := ⟨27522, by norm_num⟩, p := 318679, hp := Block27392.hp318679, r := 312878, t := 185197, hrt := by decide, hc1 := Block27392.hc1318679, hpExp := Block27392.hpExp318679, ht := by decide },
  { original := ⟨27523, by norm_num⟩, p := 318683, hp := Block27392.hp318683, r := 20760, t := 298071, hrt := by decide, hc1 := Block27392.hc1318683, hpExp := Block27392.hpExp318683, ht := by decide },
  { original := ⟨27524, by norm_num⟩, p := 318691, hp := Block27392.hp318691, r := 166480, t := 148015, hrt := by decide, hc1 := Block27392.hc1318691, hpExp := Block27392.hpExp318691, ht := by decide },
  { original := ⟨27525, by norm_num⟩, p := 318701, hp := Block27392.hp318701, r := 300220, t := 101691, hrt := by decide, hc1 := Block27392.hc1318701, hpExp := Block27392.hpExp318701, ht := by decide },
  { original := ⟨27526, by norm_num⟩, p := 318749, hp := Block27392.hp318749, r := 33602, t := 296785, hrt := by decide, hc1 := Block27392.hc1318749, hpExp := Block27392.hpExp318749, ht := by decide },
  { original := ⟨27527, by norm_num⟩, p := 318749, hp := Block27392.hp318749, r := 99344, t := 258807, hrt := by decide, hc1 := Block27392.hc1318749, hpExp := Block27392.hpExp318749, ht := by decide },
  { original := ⟨27528, by norm_num⟩, p := 318749, hp := Block27392.hp318749, r := 102062, t := 81906, hrt := by decide, hc1 := Block27392.hc1318749, hpExp := Block27392.hpExp318749, ht := by decide },
  { original := ⟨27529, by norm_num⟩, p := 318751, hp := Block27392.hp318751, r := 154593, t := 77665, hrt := by decide, hc1 := Block27392.hc1318751, hpExp := Block27392.hpExp318751, ht := by decide },
  { original := ⟨27530, by norm_num⟩, p := 318793, hp := Block27392.hp318793, r := 243149, t := 107903, hrt := by decide, hc1 := Block27392.hc1318793, hpExp := Block27392.hpExp318793, ht := by decide },
  { original := ⟨27531, by norm_num⟩, p := 318809, hp := Block27392.hp318809, r := 53605, t := 27814, hrt := by decide, hc1 := Block27392.hc1318809, hpExp := Block27392.hpExp318809, ht := by decide },
  { original := ⟨27532, by norm_num⟩, p := 318809, hp := Block27392.hp318809, r := 183806, t := 45805, hrt := by decide, hc1 := Block27392.hc1318809, hpExp := Block27392.hpExp318809, ht := by decide },
  { original := ⟨27533, by norm_num⟩, p := 318809, hp := Block27392.hp318809, r := 199674, t := 245190, hrt := by decide, hc1 := Block27392.hc1318809, hpExp := Block27392.hpExp318809, ht := by decide },
  { original := ⟨27534, by norm_num⟩, p := 318811, hp := Block27392.hp318811, r := 102274, t := 223786, hrt := by decide, hc1 := Block27392.hc1318811, hpExp := Block27392.hpExp318811, ht := by decide },
  { original := ⟨27535, by norm_num⟩, p := 318811, hp := Block27392.hp318811, r := 131140, t := 111625, hrt := by decide, hc1 := Block27392.hc1318811, hpExp := Block27392.hpExp318811, ht := by decide },
  { original := ⟨27536, by norm_num⟩, p := 318811, hp := Block27392.hp318811, r := 293423, t := 302211, hrt := by decide, hc1 := Block27392.hc1318811, hpExp := Block27392.hpExp318811, ht := by decide },
  { original := ⟨27537, by norm_num⟩, p := 318817, hp := Block27392.hp318817, r := 73403, t := 7313, hrt := by decide, hc1 := Block27392.hc1318817, hpExp := Block27392.hpExp318817, ht := by decide },
  { original := ⟨27538, by norm_num⟩, p := 318823, hp := Block27392.hp318823, r := 15250, t := 682, hrt := by decide, hc1 := Block27392.hc1318823, hpExp := Block27392.hpExp318823, ht := by decide },
  { original := ⟨27539, by norm_num⟩, p := 318823, hp := Block27392.hp318823, r := 34853, t := 121903, hrt := by decide, hc1 := Block27392.hc1318823, hpExp := Block27392.hpExp318823, ht := by decide },
  { original := ⟨27540, by norm_num⟩, p := 318823, hp := Block27392.hp318823, r := 167719, t := 196238, hrt := by decide, hc1 := Block27392.hc1318823, hpExp := Block27392.hpExp318823, ht := by decide },
  { original := ⟨27541, by norm_num⟩, p := 318833, hp := Block27392.hp318833, r := 159264, t := 66322, hrt := by decide, hc1 := Block27392.hc1318833, hpExp := Block27392.hpExp318833, ht := by decide },
  { original := ⟨27542, by norm_num⟩, p := 318881, hp := Block27392.hp318881, r := 265049, t := 139074, hrt := by decide, hc1 := Block27392.hc1318881, hpExp := Block27392.hpExp318881, ht := by decide },
  { original := ⟨27543, by norm_num⟩, p := 318883, hp := Block27392.hp318883, r := 20405, t := 26343, hrt := by decide, hc1 := Block27392.hc1318883, hpExp := Block27392.hpExp318883, ht := by decide },
  { original := ⟨27544, by norm_num⟩, p := 318919, hp := Block27392.hp318919, r := 108887, t := 177456, hrt := by decide, hc1 := Block27392.hc1318919, hpExp := Block27392.hpExp318919, ht := by decide },
  { original := ⟨27545, by norm_num⟩, p := 318949, hp := Block27392.hp318949, r := 152190, t := 108598, hrt := by decide, hc1 := Block27392.hc1318949, hpExp := Block27392.hpExp318949, ht := by decide },
  { original := ⟨27546, by norm_num⟩, p := 319027, hp := Block27392.hp319027, r := 247071, t := 44017, hrt := by decide, hc1 := Block27392.hc1319027, hpExp := Block27392.hpExp319027, ht := by decide },
  { original := ⟨27547, by norm_num⟩, p := 319037, hp := Block27392.hp319037, r := 248657, t := 315274, hrt := by decide, hc1 := Block27392.hc1319037, hpExp := Block27392.hpExp319037, ht := by decide },
  { original := ⟨27548, by norm_num⟩, p := 319057, hp := Block27392.hp319057, r := 168439, t := 140588, hrt := by decide, hc1 := Block27392.hc1319057, hpExp := Block27392.hpExp319057, ht := by decide },
  { original := ⟨27549, by norm_num⟩, p := 319069, hp := Block27392.hp319069, r := 4930, t := 219326, hrt := by decide, hc1 := Block27392.hc1319069, hpExp := Block27392.hpExp319069, ht := by decide },
  { original := ⟨27550, by norm_num⟩, p := 319093, hp := Block27392.hp319093, r := 58516, t := 233063, hrt := by decide, hc1 := Block27392.hc1319093, hpExp := Block27392.hpExp319093, ht := by decide },
  { original := ⟨27551, by norm_num⟩, p := 319093, hp := Block27392.hp319093, r := 115831, t := 78801, hrt := by decide, hc1 := Block27392.hc1319093, hpExp := Block27392.hpExp319093, ht := by decide },
  { original := ⟨27552, by norm_num⟩, p := 319093, hp := Block27392.hp319093, r := 228647, t := 7229, hrt := by decide, hc1 := Block27392.hc1319093, hpExp := Block27392.hpExp319093, ht := by decide },
  { original := ⟨27553, by norm_num⟩, p := 319127, hp := Block27392.hp319127, r := 16837, t := 254353, hrt := by decide, hc1 := Block27392.hc1319127, hpExp := Block27392.hpExp319127, ht := by decide },
  { original := ⟨27554, by norm_num⟩, p := 319127, hp := Block27392.hp319127, r := 31322, t := 293766, hrt := by decide, hc1 := Block27392.hc1319127, hpExp := Block27392.hpExp319127, ht := by decide },
  { original := ⟨27555, by norm_num⟩, p := 319127, hp := Block27392.hp319127, r := 258008, t := 90135, hrt := by decide, hc1 := Block27392.hc1319127, hpExp := Block27392.hpExp319127, ht := by decide },
  { original := ⟨27556, by norm_num⟩, p := 319129, hp := Block27392.hp319129, r := 43703, t := 304906, hrt := by decide, hc1 := Block27392.hc1319129, hpExp := Block27392.hpExp319129, ht := by decide },
  { original := ⟨27557, by norm_num⟩, p := 319129, hp := Block27392.hp319129, r := 297337, t := 274220, hrt := by decide, hc1 := Block27392.hc1319129, hpExp := Block27392.hpExp319129, ht := by decide },
  { original := ⟨27558, by norm_num⟩, p := 319129, hp := Block27392.hp319129, r := 309436, t := 59132, hrt := by decide, hc1 := Block27392.hc1319129, hpExp := Block27392.hpExp319129, ht := by decide },
  { original := ⟨27559, by norm_num⟩, p := 319147, hp := Block27392.hp319147, r := 10658, t := 98574, hrt := by decide, hc1 := Block27392.hc1319147, hpExp := Block27392.hpExp319147, ht := by decide },
  { original := ⟨27560, by norm_num⟩, p := 319147, hp := Block27392.hp319147, r := 36495, t := 168642, hrt := by decide, hc1 := Block27392.hc1319147, hpExp := Block27392.hpExp319147, ht := by decide },
  { original := ⟨27561, by norm_num⟩, p := 319147, hp := Block27392.hp319147, r := 48358, t := 51931, hrt := by decide, hc1 := Block27392.hc1319147, hpExp := Block27392.hpExp319147, ht := by decide },
  { original := ⟨27562, by norm_num⟩, p := 319159, hp := Block27392.hp319159, r := 60151, t := 311843, hrt := by decide, hc1 := Block27392.hc1319159, hpExp := Block27392.hpExp319159, ht := by decide },
  { original := ⟨27563, by norm_num⟩, p := 319201, hp := Block27392.hp319201, r := 35506, t := 168003, hrt := by decide, hc1 := Block27392.hc1319201, hpExp := Block27392.hpExp319201, ht := by decide },
  { original := ⟨27564, by norm_num⟩, p := 319201, hp := Block27392.hp319201, r := 90003, t := 254785, hrt := by decide, hc1 := Block27392.hc1319201, hpExp := Block27392.hpExp319201, ht := by decide },
  { original := ⟨27565, by norm_num⟩, p := 319201, hp := Block27392.hp319201, r := 125429, t := 215614, hrt := by decide, hc1 := Block27392.hc1319201, hpExp := Block27392.hpExp319201, ht := by decide },
  { original := ⟨27566, by norm_num⟩, p := 319211, hp := Block27392.hp319211, r := 303407, t := 224620, hrt := by decide, hc1 := Block27392.hc1319211, hpExp := Block27392.hpExp319211, ht := by decide },
  { original := ⟨27567, by norm_num⟩, p := 319259, hp := Block27392.hp319259, r := 174978, t := 259019, hrt := by decide, hc1 := Block27392.hc1319259, hpExp := Block27392.hpExp319259, ht := by decide },
  { original := ⟨27568, by norm_num⟩, p := 319289, hp := Block27392.hp319289, r := 37184, t := 156154, hrt := by decide, hc1 := Block27392.hc1319289, hpExp := Block27392.hpExp319289, ht := by decide },
  { original := ⟨27569, by norm_num⟩, p := 319313, hp := Block27392.hp319313, r := 211248, t := 64129, hrt := by decide, hc1 := Block27392.hc1319313, hpExp := Block27392.hpExp319313, ht := by decide },
  { original := ⟨27570, by norm_num⟩, p := 319313, hp := Block27392.hp319313, r := 273170, t := 148408, hrt := by decide, hc1 := Block27392.hc1319313, hpExp := Block27392.hpExp319313, ht := by decide },
  { original := ⟨27571, by norm_num⟩, p := 319313, hp := Block27392.hp319313, r := 274093, t := 106776, hrt := by decide, hc1 := Block27392.hc1319313, hpExp := Block27392.hpExp319313, ht := by decide },
  { original := ⟨27572, by norm_num⟩, p := 319321, hp := Block27392.hp319321, r := 8617, t := 23577, hrt := by decide, hc1 := Block27392.hc1319321, hpExp := Block27392.hpExp319321, ht := by decide },
  { original := ⟨27573, by norm_num⟩, p := 319343, hp := Block27392.hp319343, r := 76057, t := 290871, hrt := by decide, hc1 := Block27392.hc1319343, hpExp := Block27392.hpExp319343, ht := by decide },
  { original := ⟨27574, by norm_num⟩, p := 319343, hp := Block27392.hp319343, r := 173916, t := 33936, hrt := by decide, hc1 := Block27392.hc1319343, hpExp := Block27392.hpExp319343, ht := by decide },
  { original := ⟨27575, by norm_num⟩, p := 319343, hp := Block27392.hp319343, r := 217136, t := 313879, hrt := by decide, hc1 := Block27392.hc1319343, hpExp := Block27392.hpExp319343, ht := by decide },
  { original := ⟨27576, by norm_num⟩, p := 319351, hp := Block27392.hp319351, r := 254086, t := 289577, hrt := by decide, hc1 := Block27392.hc1319351, hpExp := Block27392.hpExp319351, ht := by decide },
  { original := ⟨27577, by norm_num⟩, p := 319357, hp := Block27392.hp319357, r := 139640, t := 76897, hrt := by decide, hc1 := Block27392.hc1319357, hpExp := Block27392.hpExp319357, ht := by decide },
  { original := ⟨27578, by norm_num⟩, p := 319391, hp := Block27392.hp319391, r := 12475, t := 229793, hrt := by decide, hc1 := Block27392.hc1319391, hpExp := Block27392.hpExp319391, ht := by decide },
  { original := ⟨27579, by norm_num⟩, p := 319411, hp := Block27392.hp319411, r := 89418, t := 92467, hrt := by decide, hc1 := Block27392.hc1319411, hpExp := Block27392.hpExp319411, ht := by decide },
  { original := ⟨27580, by norm_num⟩, p := 319433, hp := Block27392.hp319433, r := 37412, t := 173534, hrt := by decide, hc1 := Block27392.hc1319433, hpExp := Block27392.hpExp319433, ht := by decide },
  { original := ⟨27581, by norm_num⟩, p := 319433, hp := Block27392.hp319433, r := 205930, t := 184189, hrt := by decide, hc1 := Block27392.hc1319433, hpExp := Block27392.hpExp319433, ht := by decide },
  { original := ⟨27582, by norm_num⟩, p := 319433, hp := Block27392.hp319433, r := 304096, t := 281143, hrt := by decide, hc1 := Block27392.hc1319433, hpExp := Block27392.hpExp319433, ht := by decide },
  { original := ⟨27583, by norm_num⟩, p := 319439, hp := Block27392.hp319439, r := 217445, t := 269412, hrt := by decide, hc1 := Block27392.hc1319439, hpExp := Block27392.hpExp319439, ht := by decide },
  { original := ⟨27584, by norm_num⟩, p := 319439, hp := Block27392.hp319439, r := 280439, t := 286288, hrt := by decide, hc1 := Block27392.hc1319439, hpExp := Block27392.hpExp319439, ht := by decide },
  { original := ⟨27585, by norm_num⟩, p := 319439, hp := Block27392.hp319439, r := 301607, t := 83178, hrt := by decide, hc1 := Block27392.hc1319439, hpExp := Block27392.hpExp319439, ht := by decide },
  { original := ⟨27586, by norm_num⟩, p := 319441, hp := Block27392.hp319441, r := 153587, t := 175116, hrt := by decide, hc1 := Block27392.hc1319441, hpExp := Block27392.hpExp319441, ht := by decide },
  { original := ⟨27587, by norm_num⟩, p := 319453, hp := Block27392.hp319453, r := 46303, t := 168366, hrt := by decide, hc1 := Block27392.hc1319453, hpExp := Block27392.hpExp319453, ht := by decide },
  { original := ⟨27588, by norm_num⟩, p := 319469, hp := Block27392.hp319469, r := 144529, t := 251378, hrt := by decide, hc1 := Block27392.hc1319469, hpExp := Block27392.hpExp319469, ht := by decide },
  { original := ⟨27589, by norm_num⟩, p := 319511, hp := Block27392.hp319511, r := 71333, t := 220695, hrt := by decide, hc1 := Block27392.hc1319511, hpExp := Block27392.hpExp319511, ht := by decide },
  { original := ⟨27590, by norm_num⟩, p := 319541, hp := Block27392.hp319541, r := 175319, t := 218578, hrt := by decide, hc1 := Block27392.hc1319541, hpExp := Block27392.hpExp319541, ht := by decide },
  { original := ⟨27591, by norm_num⟩, p := 319547, hp := Block27392.hp319547, r := 60969, t := 269809, hrt := by decide, hc1 := Block27392.hc1319547, hpExp := Block27392.hpExp319547, ht := by decide },
  { original := ⟨27592, by norm_num⟩, p := 319577, hp := Block27392.hp319577, r := 264500, t := 87305, hrt := by decide, hc1 := Block27392.hc1319577, hpExp := Block27392.hpExp319577, ht := by decide },
  { original := ⟨27593, by norm_num⟩, p := 319589, hp := Block27392.hp319589, r := 275826, t := 214033, hrt := by decide, hc1 := Block27392.hc1319589, hpExp := Block27392.hpExp319589, ht := by decide },
  { original := ⟨27594, by norm_num⟩, p := 319601, hp := Block27392.hp319601, r := 2939, t := 59387, hrt := by decide, hc1 := Block27392.hc1319601, hpExp := Block27392.hpExp319601, ht := by decide },
  { original := ⟨27595, by norm_num⟩, p := 319673, hp := Block27392.hp319673, r := 100118, t := 169726, hrt := by decide, hc1 := Block27392.hc1319673, hpExp := Block27392.hpExp319673, ht := by decide },
  { original := ⟨27596, by norm_num⟩, p := 319681, hp := Block27392.hp319681, r := 5136, t := 227422, hrt := by decide, hc1 := Block27392.hc1319681, hpExp := Block27392.hpExp319681, ht := by decide },
  { original := ⟨27597, by norm_num⟩, p := 319681, hp := Block27392.hp319681, r := 164733, t := 270315, hrt := by decide, hc1 := Block27392.hc1319681, hpExp := Block27392.hpExp319681, ht := by decide },
  { original := ⟨27598, by norm_num⟩, p := 319681, hp := Block27392.hp319681, r := 179028, t := 141625, hrt := by decide, hc1 := Block27392.hc1319681, hpExp := Block27392.hpExp319681, ht := by decide },
  { original := ⟨27599, by norm_num⟩, p := 319687, hp := Block27392.hp319687, r := 113142, t := 203710, hrt := by decide, hc1 := Block27392.hc1319687, hpExp := Block27392.hpExp319687, ht := by decide },
  { original := ⟨27600, by norm_num⟩, p := 319687, hp := Block27392.hp319687, r := 157371, t := 307601, hrt := by decide, hc1 := Block27392.hc1319687, hpExp := Block27392.hpExp319687, ht := by decide },
  { original := ⟨27601, by norm_num⟩, p := 319687, hp := Block27392.hp319687, r := 246478, t := 128063, hrt := by decide, hc1 := Block27392.hc1319687, hpExp := Block27392.hpExp319687, ht := by decide },
  { original := ⟨27602, by norm_num⟩, p := 319691, hp := Block27392.hp319691, r := 206721, t := 303234, hrt := by decide, hc1 := Block27392.hc1319691, hpExp := Block27392.hpExp319691, ht := by decide },
  { original := ⟨27603, by norm_num⟩, p := 319727, hp := Block27392.hp319727, r := 41173, t := 48069, hrt := by decide, hc1 := Block27392.hc1319727, hpExp := Block27392.hpExp319727, ht := by decide },
  { original := ⟨27604, by norm_num⟩, p := 319729, hp := Block27392.hp319729, r := 13597, t := 256751, hrt := by decide, hc1 := Block27392.hc1319729, hpExp := Block27392.hpExp319729, ht := by decide },
  { original := ⟨27605, by norm_num⟩, p := 319729, hp := Block27392.hp319729, r := 188834, t := 131421, hrt := by decide, hc1 := Block27392.hc1319729, hpExp := Block27392.hpExp319729, ht := by decide },
  { original := ⟨27606, by norm_num⟩, p := 319729, hp := Block27392.hp319729, r := 262049, t := 251286, hrt := by decide, hc1 := Block27392.hc1319729, hpExp := Block27392.hpExp319729, ht := by decide },
  { original := ⟨27607, by norm_num⟩, p := 319757, hp := Block27392.hp319757, r := 149875, t := 19964, hrt := by decide, hc1 := Block27392.hc1319757, hpExp := Block27392.hpExp319757, ht := by decide },
  { original := ⟨27608, by norm_num⟩, p := 319811, hp := Block27392.hp319811, r := 192365, t := 260076, hrt := by decide, hc1 := Block27392.hc1319811, hpExp := Block27392.hpExp319811, ht := by decide },
  { original := ⟨27609, by norm_num⟩, p := 319817, hp := Block27392.hp319817, r := 81937, t := 102366, hrt := by decide, hc1 := Block27392.hc1319817, hpExp := Block27392.hpExp319817, ht := by decide },
  { original := ⟨27610, by norm_num⟩, p := 319819, hp := Block27392.hp319819, r := 181801, t := 62537, hrt := by decide, hc1 := Block27392.hc1319819, hpExp := Block27392.hpExp319819, ht := by decide },
  { original := ⟨27611, by norm_num⟩, p := 319831, hp := Block27392.hp319831, r := 62394, t := 141678, hrt := by decide, hc1 := Block27392.hc1319831, hpExp := Block27392.hpExp319831, ht := by decide },
  { original := ⟨27612, by norm_num⟩, p := 319849, hp := Block27392.hp319849, r := 259808, t := 161350, hrt := by decide, hc1 := Block27392.hc1319849, hpExp := Block27392.hpExp319849, ht := by decide },
  { original := ⟨27613, by norm_num⟩, p := 319897, hp := Block27392.hp319897, r := 145175, t := 152920, hrt := by decide, hc1 := Block27392.hc1319897, hpExp := Block27392.hpExp319897, ht := by decide },
  { original := ⟨27614, by norm_num⟩, p := 319897, hp := Block27392.hp319897, r := 177059, t := 63463, hrt := by decide, hc1 := Block27392.hc1319897, hpExp := Block27392.hpExp319897, ht := by decide },
  { original := ⟨27615, by norm_num⟩, p := 319897, hp := Block27392.hp319897, r := 292807, t := 103514, hrt := by decide, hc1 := Block27392.hc1319897, hpExp := Block27392.hpExp319897, ht := by decide },
  { original := ⟨27616, by norm_num⟩, p := 319901, hp := Block27392.hp319901, r := 88034, t := 203546, hrt := by decide, hc1 := Block27392.hc1319901, hpExp := Block27392.hpExp319901, ht := by decide },
  { original := ⟨27617, by norm_num⟩, p := 319919, hp := Block27392.hp319919, r := 38363, t := 278978, hrt := by decide, hc1 := Block27392.hc1319919, hpExp := Block27392.hpExp319919, ht := by decide },
  { original := ⟨27618, by norm_num⟩, p := 319919, hp := Block27392.hp319919, r := 133916, t := 225182, hrt := by decide, hc1 := Block27392.hc1319919, hpExp := Block27392.hpExp319919, ht := by decide },
  { original := ⟨27619, by norm_num⟩, p := 319919, hp := Block27392.hp319919, r := 258283, t := 135678, hrt := by decide, hc1 := Block27392.hc1319919, hpExp := Block27392.hpExp319919, ht := by decide },
  { original := ⟨27620, by norm_num⟩, p := 319931, hp := Block27392.hp319931, r := 201586, t := 306898, hrt := by decide, hc1 := Block27392.hc1319931, hpExp := Block27392.hpExp319931, ht := by decide },
  { original := ⟨27621, by norm_num⟩, p := 319937, hp := Block27392.hp319937, r := 157306, t := 206391, hrt := by decide, hc1 := Block27392.hc1319937, hpExp := Block27392.hpExp319937, ht := by decide },
  { original := ⟨27622, by norm_num⟩, p := 319937, hp := Block27392.hp319937, r := 251990, t := 259808, hrt := by decide, hc1 := Block27392.hc1319937, hpExp := Block27392.hpExp319937, ht := by decide },
  { original := ⟨27623, by norm_num⟩, p := 319937, hp := Block27392.hp319937, r := 261515, t := 173675, hrt := by decide, hc1 := Block27392.hc1319937, hpExp := Block27392.hpExp319937, ht := by decide },
  { original := ⟨27624, by norm_num⟩, p := 319967, hp := Block27392.hp319967, r := 17658, t := 140062, hrt := by decide, hc1 := Block27392.hc1319967, hpExp := Block27392.hpExp319967, ht := by decide },
  { original := ⟨27625, by norm_num⟩, p := 319967, hp := Block27392.hp319967, r := 52056, t := 283040, hrt := by decide, hc1 := Block27392.hc1319967, hpExp := Block27392.hpExp319967, ht := by decide },
  { original := ⟨27626, by norm_num⟩, p := 319967, hp := Block27392.hp319967, r := 285127, t := 216832, hrt := by decide, hc1 := Block27392.hc1319967, hpExp := Block27392.hpExp319967, ht := by decide },
  { original := ⟨27627, by norm_num⟩, p := 319973, hp := Block27392.hp319973, r := 32846, t := 272113, hrt := by decide, hc1 := Block27392.hc1319973, hpExp := Block27392.hpExp319973, ht := by decide },
  { original := ⟨27628, by norm_num⟩, p := 319993, hp := Block27392.hp319993, r := 62398, t := 179354, hrt := by decide, hc1 := Block27392.hc1319993, hpExp := Block27392.hpExp319993, ht := by decide },
  { original := ⟨27629, by norm_num⟩, p := 319993, hp := Block27392.hp319993, r := 169168, t := 145921, hrt := by decide, hc1 := Block27392.hc1319993, hpExp := Block27392.hpExp319993, ht := by decide },
  { original := ⟨27630, by norm_num⟩, p := 319993, hp := Block27392.hp319993, r := 288003, t := 314711, hrt := by decide, hc1 := Block27392.hc1319993, hpExp := Block27392.hpExp319993, ht := by decide },
  { original := ⟨27631, by norm_num⟩, p := 320009, hp := Block27392.hp320009, r := 200983, t := 161522, hrt := by decide, hc1 := Block27392.hc1320009, hpExp := Block27392.hpExp320009, ht := by decide },
  { original := ⟨27632, by norm_num⟩, p := 320011, hp := Block27392.hp320011, r := 238007, t := 48530, hrt := by decide, hc1 := Block27392.hc1320011, hpExp := Block27392.hpExp320011, ht := by decide },
  { original := ⟨27633, by norm_num⟩, p := 320039, hp := Block27392.hp320039, r := 154784, t := 198175, hrt := by decide, hc1 := Block27392.hc1320039, hpExp := Block27392.hpExp320039, ht := by decide },
  { original := ⟨27634, by norm_num⟩, p := 320057, hp := Block27392.hp320057, r := 287232, t := 182612, hrt := by decide, hc1 := Block27392.hc1320057, hpExp := Block27392.hpExp320057, ht := by decide },
  { original := ⟨27635, by norm_num⟩, p := 320081, hp := Block27392.hp320081, r := 73229, t := 151722, hrt := by decide, hc1 := Block27392.hc1320081, hpExp := Block27392.hpExp320081, ht := by decide },
  { original := ⟨27636, by norm_num⟩, p := 320081, hp := Block27392.hp320081, r := 182710, t := 62972, hrt := by decide, hc1 := Block27392.hc1320081, hpExp := Block27392.hpExp320081, ht := by decide },
  { original := ⟨27637, by norm_num⟩, p := 320081, hp := Block27392.hp320081, r := 273441, t := 105387, hrt := by decide, hc1 := Block27392.hc1320081, hpExp := Block27392.hpExp320081, ht := by decide },
  { original := ⟨27638, by norm_num⟩, p := 320083, hp := Block27392.hp320083, r := 13890, t := 19489, hrt := by decide, hc1 := Block27392.hc1320083, hpExp := Block27392.hpExp320083, ht := by decide },
  { original := ⟨27639, by norm_num⟩, p := 320083, hp := Block27392.hp320083, r := 130719, t := 270268, hrt := by decide, hc1 := Block27392.hc1320083, hpExp := Block27392.hpExp320083, ht := by decide },
  { original := ⟨27640, by norm_num⟩, p := 320083, hp := Block27392.hp320083, r := 175980, t := 30326, hrt := by decide, hc1 := Block27392.hc1320083, hpExp := Block27392.hpExp320083, ht := by decide },
  { original := ⟨27641, by norm_num⟩, p := 320101, hp := Block27392.hp320101, r := 88628, t := 185314, hrt := by decide, hc1 := Block27392.hc1320101, hpExp := Block27392.hpExp320101, ht := by decide },
  { original := ⟨27642, by norm_num⟩, p := 320101, hp := Block27392.hp320101, r := 153755, t := 238862, hrt := by decide, hc1 := Block27392.hc1320101, hpExp := Block27392.hpExp320101, ht := by decide },
  { original := ⟨27643, by norm_num⟩, p := 320101, hp := Block27392.hp320101, r := 285637, t := 216026, hrt := by decide, hc1 := Block27392.hc1320101, hpExp := Block27392.hpExp320101, ht := by decide },
  { original := ⟨27644, by norm_num⟩, p := 320119, hp := Block27392.hp320119, r := 51949, t := 255, hrt := by decide, hc1 := Block27392.hc1320119, hpExp := Block27392.hpExp320119, ht := by decide },
  { original := ⟨27645, by norm_num⟩, p := 320143, hp := Block27392.hp320143, r := 66378, t := 206990, hrt := by decide, hc1 := Block27392.hc1320143, hpExp := Block27392.hpExp320143, ht := by decide },
  { original := ⟨27646, by norm_num⟩, p := 320149, hp := Block27392.hp320149, r := 60882, t := 119380, hrt := by decide, hc1 := Block27392.hc1320149, hpExp := Block27392.hpExp320149, ht := by decide },
  { original := ⟨27647, by norm_num⟩, p := 320149, hp := Block27392.hp320149, r := 233933, t := 221157, hrt := by decide, hc1 := Block27392.hc1320149, hpExp := Block27392.hpExp320149, ht := by decide },
  { original := ⟨27648, by norm_num⟩, p := 320149, hp := Block27392.hp320149, r := 301167, t := 299761, hrt := by decide, hc1 := Block27392.hc1320149, hpExp := Block27392.hpExp320149, ht := by decide },
  { original := ⟨27649, by norm_num⟩, p := 320153, hp := Block27392.hp320153, r := 101014, t := 158135, hrt := by decide, hc1 := Block27392.hc1320153, hpExp := Block27392.hpExp320153, ht := by decide },
  { original := ⟨27650, by norm_num⟩, p := 320179, hp := Block27392.hp320179, r := 256677, t := 84376, hrt := by decide, hc1 := Block27392.hc1320179, hpExp := Block27392.hpExp320179, ht := by decide },
  { original := ⟨27651, by norm_num⟩, p := 320209, hp := Block27392.hp320209, r := 57895, t := 219660, hrt := by decide, hc1 := Block27392.hc1320209, hpExp := Block27392.hpExp320209, ht := by decide },
  { original := ⟨27652, by norm_num⟩, p := 320213, hp := Block27392.hp320213, r := 183146, t := 273379, hrt := by decide, hc1 := Block27392.hc1320213, hpExp := Block27392.hpExp320213, ht := by decide },
  { original := ⟨27653, by norm_num⟩, p := 320213, hp := Block27392.hp320213, r := 195562, t := 241201, hrt := by decide, hc1 := Block27392.hc1320213, hpExp := Block27392.hpExp320213, ht := by decide },
  { original := ⟨27654, by norm_num⟩, p := 320213, hp := Block27392.hp320213, r := 306925, t := 125846, hrt := by decide, hc1 := Block27392.hc1320213, hpExp := Block27392.hpExp320213, ht := by decide },
  { original := ⟨27655, by norm_num⟩, p := 320219, hp := Block27392.hp320219, r := 20214, t := 79094, hrt := by decide, hc1 := Block27392.hc1320219, hpExp := Block27392.hpExp320219, ht := by decide },
  { original := ⟨27656, by norm_num⟩, p := 320237, hp := Block27392.hp320237, r := 37248, t := 115474, hrt := by decide, hc1 := Block27392.hc1320237, hpExp := Block27392.hpExp320237, ht := by decide },
  { original := ⟨27657, by norm_num⟩, p := 320237, hp := Block27392.hp320237, r := 149980, t := 265596, hrt := by decide, hc1 := Block27392.hc1320237, hpExp := Block27392.hpExp320237, ht := by decide },
  { original := ⟨27658, by norm_num⟩, p := 320237, hp := Block27392.hp320237, r := 185771, t := 259404, hrt := by decide, hc1 := Block27392.hc1320237, hpExp := Block27392.hpExp320237, ht := by decide },
  { original := ⟨27659, by norm_num⟩, p := 320239, hp := Block27392.hp320239, r := 113580, t := 131823, hrt := by decide, hc1 := Block27392.hc1320239, hpExp := Block27392.hpExp320239, ht := by decide },
  { original := ⟨27660, by norm_num⟩, p := 320267, hp := Block27392.hp320267, r := 18471, t := 163822, hrt := by decide, hc1 := Block27392.hc1320267, hpExp := Block27392.hpExp320267, ht := by decide },
  { original := ⟨27661, by norm_num⟩, p := 320267, hp := Block27392.hp320267, r := 188055, t := 167113, hrt := by decide, hc1 := Block27392.hc1320267, hpExp := Block27392.hpExp320267, ht := by decide },
  { original := ⟨27662, by norm_num⟩, p := 320267, hp := Block27392.hp320267, r := 205329, t := 309599, hrt := by decide, hc1 := Block27392.hc1320267, hpExp := Block27392.hpExp320267, ht := by decide },
  { original := ⟨27663, by norm_num⟩, p := 320291, hp := Block27392.hp320291, r := 269954, t := 127961, hrt := by decide, hc1 := Block27392.hc1320291, hpExp := Block27392.hpExp320291, ht := by decide },
  { original := ⟨27664, by norm_num⟩, p := 320293, hp := Block27392.hp320293, r := 40966, t := 57456, hrt := by decide, hc1 := Block27392.hc1320293, hpExp := Block27392.hpExp320293, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime27392 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert27392 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert27392_original : CertSeq 27392 cert27392 := by intro i; fin_cases i <;> rfl

theorem cert27392_rawRoot (i : Fin 256) : rawEval (cert27392 i).p (cert27392 i).r = 0 := by
  exact cert_rawRoot (cert27392 i)

@[simp] theorem prime27392_absNorm (i : Fin 256) :
    (prime27392 i).asIdeal.absNorm = (cert27392 i).p := by
  simp [prime27392]

@[simp] theorem prime27392_inertiaDeg (i : Fin 256) :
    (prime27392 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime27392]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert27392_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert27392_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime27392_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime27392_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
