import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block86016
theorem hp1105141 : Nat.Prime 1105141 := by norm_num
theorem hc11105141 : (K28Cubic.c1 : ZMod 1105141) ≠ 0 := by decide
theorem hpExp1105141 : ¬ 1105141 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1105141 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1105157 : Nat.Prime 1105157 := by norm_num
theorem hc11105157 : (K28Cubic.c1 : ZMod 1105157) ≠ 0 := by decide
theorem hpExp1105157 : ¬ 1105157 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1105157 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1105163 : Nat.Prime 1105163 := by norm_num
theorem hc11105163 : (K28Cubic.c1 : ZMod 1105163) ≠ 0 := by decide
theorem hpExp1105163 : ¬ 1105163 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1105163 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1105177 : Nat.Prime 1105177 := by norm_num
theorem hc11105177 : (K28Cubic.c1 : ZMod 1105177) ≠ 0 := by decide
theorem hpExp1105177 : ¬ 1105177 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1105177 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1105193 : Nat.Prime 1105193 := by norm_num
theorem hc11105193 : (K28Cubic.c1 : ZMod 1105193) ≠ 0 := by decide
theorem hpExp1105193 : ¬ 1105193 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1105193 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1105201 : Nat.Prime 1105201 := by norm_num
theorem hc11105201 : (K28Cubic.c1 : ZMod 1105201) ≠ 0 := by decide
theorem hpExp1105201 : ¬ 1105201 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1105201 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1105217 : Nat.Prime 1105217 := by norm_num
theorem hc11105217 : (K28Cubic.c1 : ZMod 1105217) ≠ 0 := by decide
theorem hpExp1105217 : ¬ 1105217 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1105217 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1105267 : Nat.Prime 1105267 := by norm_num
theorem hc11105267 : (K28Cubic.c1 : ZMod 1105267) ≠ 0 := by decide
theorem hpExp1105267 : ¬ 1105267 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1105267 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1105271 : Nat.Prime 1105271 := by norm_num
theorem hc11105271 : (K28Cubic.c1 : ZMod 1105271) ≠ 0 := by decide
theorem hpExp1105271 : ¬ 1105271 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1105271 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1105309 : Nat.Prime 1105309 := by norm_num
theorem hc11105309 : (K28Cubic.c1 : ZMod 1105309) ≠ 0 := by decide
theorem hpExp1105309 : ¬ 1105309 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1105309 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1105327 : Nat.Prime 1105327 := by norm_num
theorem hc11105327 : (K28Cubic.c1 : ZMod 1105327) ≠ 0 := by decide
theorem hpExp1105327 : ¬ 1105327 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1105327 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1105333 : Nat.Prime 1105333 := by norm_num
theorem hc11105333 : (K28Cubic.c1 : ZMod 1105333) ≠ 0 := by decide
theorem hpExp1105333 : ¬ 1105333 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1105333 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1105337 : Nat.Prime 1105337 := by norm_num
theorem hc11105337 : (K28Cubic.c1 : ZMod 1105337) ≠ 0 := by decide
theorem hpExp1105337 : ¬ 1105337 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1105337 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1105343 : Nat.Prime 1105343 := by norm_num
theorem hc11105343 : (K28Cubic.c1 : ZMod 1105343) ≠ 0 := by decide
theorem hpExp1105343 : ¬ 1105343 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1105343 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1105397 : Nat.Prime 1105397 := by norm_num
theorem hc11105397 : (K28Cubic.c1 : ZMod 1105397) ≠ 0 := by decide
theorem hpExp1105397 : ¬ 1105397 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1105397 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1105427 : Nat.Prime 1105427 := by norm_num
theorem hc11105427 : (K28Cubic.c1 : ZMod 1105427) ≠ 0 := by decide
theorem hpExp1105427 : ¬ 1105427 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1105427 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1105457 : Nat.Prime 1105457 := by norm_num
theorem hc11105457 : (K28Cubic.c1 : ZMod 1105457) ≠ 0 := by decide
theorem hpExp1105457 : ¬ 1105457 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1105457 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1105501 : Nat.Prime 1105501 := by norm_num
theorem hc11105501 : (K28Cubic.c1 : ZMod 1105501) ≠ 0 := by decide
theorem hpExp1105501 : ¬ 1105501 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1105501 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1105519 : Nat.Prime 1105519 := by norm_num
theorem hc11105519 : (K28Cubic.c1 : ZMod 1105519) ≠ 0 := by decide
theorem hpExp1105519 : ¬ 1105519 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1105519 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1105547 : Nat.Prime 1105547 := by norm_num
theorem hc11105547 : (K28Cubic.c1 : ZMod 1105547) ≠ 0 := by decide
theorem hpExp1105547 : ¬ 1105547 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1105547 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1105579 : Nat.Prime 1105579 := by norm_num
theorem hc11105579 : (K28Cubic.c1 : ZMod 1105579) ≠ 0 := by decide
theorem hpExp1105579 : ¬ 1105579 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1105579 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1105583 : Nat.Prime 1105583 := by norm_num
theorem hc11105583 : (K28Cubic.c1 : ZMod 1105583) ≠ 0 := by decide
theorem hpExp1105583 : ¬ 1105583 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1105583 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1105589 : Nat.Prime 1105589 := by norm_num
theorem hc11105589 : (K28Cubic.c1 : ZMod 1105589) ≠ 0 := by decide
theorem hpExp1105589 : ¬ 1105589 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1105589 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1105607 : Nat.Prime 1105607 := by norm_num
theorem hc11105607 : (K28Cubic.c1 : ZMod 1105607) ≠ 0 := by decide
theorem hpExp1105607 : ¬ 1105607 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1105607 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1105613 : Nat.Prime 1105613 := by norm_num
theorem hc11105613 : (K28Cubic.c1 : ZMod 1105613) ≠ 0 := by decide
theorem hpExp1105613 : ¬ 1105613 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1105613 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1105619 : Nat.Prime 1105619 := by norm_num
theorem hc11105619 : (K28Cubic.c1 : ZMod 1105619) ≠ 0 := by decide
theorem hpExp1105619 : ¬ 1105619 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1105619 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1105627 : Nat.Prime 1105627 := by norm_num
theorem hc11105627 : (K28Cubic.c1 : ZMod 1105627) ≠ 0 := by decide
theorem hpExp1105627 : ¬ 1105627 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1105627 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1105649 : Nat.Prime 1105649 := by norm_num
theorem hc11105649 : (K28Cubic.c1 : ZMod 1105649) ≠ 0 := by decide
theorem hpExp1105649 : ¬ 1105649 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1105649 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1105651 : Nat.Prime 1105651 := by norm_num
theorem hc11105651 : (K28Cubic.c1 : ZMod 1105651) ≠ 0 := by decide
theorem hpExp1105651 : ¬ 1105651 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1105651 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1105661 : Nat.Prime 1105661 := by norm_num
theorem hc11105661 : (K28Cubic.c1 : ZMod 1105661) ≠ 0 := by decide
theorem hpExp1105661 : ¬ 1105661 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1105661 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1105669 : Nat.Prime 1105669 := by norm_num
theorem hc11105669 : (K28Cubic.c1 : ZMod 1105669) ≠ 0 := by decide
theorem hpExp1105669 : ¬ 1105669 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1105669 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1105693 : Nat.Prime 1105693 := by norm_num
theorem hc11105693 : (K28Cubic.c1 : ZMod 1105693) ≠ 0 := by decide
theorem hpExp1105693 : ¬ 1105693 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1105693 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1105711 : Nat.Prime 1105711 := by norm_num
theorem hc11105711 : (K28Cubic.c1 : ZMod 1105711) ≠ 0 := by decide
theorem hpExp1105711 : ¬ 1105711 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1105711 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1105787 : Nat.Prime 1105787 := by norm_num
theorem hc11105787 : (K28Cubic.c1 : ZMod 1105787) ≠ 0 := by decide
theorem hpExp1105787 : ¬ 1105787 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1105787 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1105807 : Nat.Prime 1105807 := by norm_num
theorem hc11105807 : (K28Cubic.c1 : ZMod 1105807) ≠ 0 := by decide
theorem hpExp1105807 : ¬ 1105807 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1105807 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1105813 : Nat.Prime 1105813 := by norm_num
theorem hc11105813 : (K28Cubic.c1 : ZMod 1105813) ≠ 0 := by decide
theorem hpExp1105813 : ¬ 1105813 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1105813 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1105847 : Nat.Prime 1105847 := by norm_num
theorem hc11105847 : (K28Cubic.c1 : ZMod 1105847) ≠ 0 := by decide
theorem hpExp1105847 : ¬ 1105847 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1105847 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1105861 : Nat.Prime 1105861 := by norm_num
theorem hc11105861 : (K28Cubic.c1 : ZMod 1105861) ≠ 0 := by decide
theorem hpExp1105861 : ¬ 1105861 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1105861 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1105873 : Nat.Prime 1105873 := by norm_num
theorem hc11105873 : (K28Cubic.c1 : ZMod 1105873) ≠ 0 := by decide
theorem hpExp1105873 : ¬ 1105873 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1105873 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1105879 : Nat.Prime 1105879 := by norm_num
theorem hc11105879 : (K28Cubic.c1 : ZMod 1105879) ≠ 0 := by decide
theorem hpExp1105879 : ¬ 1105879 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1105879 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1105913 : Nat.Prime 1105913 := by norm_num
theorem hc11105913 : (K28Cubic.c1 : ZMod 1105913) ≠ 0 := by decide
theorem hpExp1105913 : ¬ 1105913 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1105913 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1105919 : Nat.Prime 1105919 := by norm_num
theorem hc11105919 : (K28Cubic.c1 : ZMod 1105919) ≠ 0 := by decide
theorem hpExp1105919 : ¬ 1105919 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1105919 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1105943 : Nat.Prime 1105943 := by norm_num
theorem hc11105943 : (K28Cubic.c1 : ZMod 1105943) ≠ 0 := by decide
theorem hpExp1105943 : ¬ 1105943 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1105943 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1105997 : Nat.Prime 1105997 := by norm_num
theorem hc11105997 : (K28Cubic.c1 : ZMod 1105997) ≠ 0 := by decide
theorem hpExp1105997 : ¬ 1105997 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1105997 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1106087 : Nat.Prime 1106087 := by norm_num
theorem hc11106087 : (K28Cubic.c1 : ZMod 1106087) ≠ 0 := by decide
theorem hpExp1106087 : ¬ 1106087 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1106087 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1106099 : Nat.Prime 1106099 := by norm_num
theorem hc11106099 : (K28Cubic.c1 : ZMod 1106099) ≠ 0 := by decide
theorem hpExp1106099 : ¬ 1106099 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1106099 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1106101 : Nat.Prime 1106101 := by norm_num
theorem hc11106101 : (K28Cubic.c1 : ZMod 1106101) ≠ 0 := by decide
theorem hpExp1106101 : ¬ 1106101 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1106101 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1106129 : Nat.Prime 1106129 := by norm_num
theorem hc11106129 : (K28Cubic.c1 : ZMod 1106129) ≠ 0 := by decide
theorem hpExp1106129 : ¬ 1106129 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1106129 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1106137 : Nat.Prime 1106137 := by norm_num
theorem hc11106137 : (K28Cubic.c1 : ZMod 1106137) ≠ 0 := by decide
theorem hpExp1106137 : ¬ 1106137 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1106137 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1106159 : Nat.Prime 1106159 := by norm_num
theorem hc11106159 : (K28Cubic.c1 : ZMod 1106159) ≠ 0 := by decide
theorem hpExp1106159 : ¬ 1106159 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1106159 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1106177 : Nat.Prime 1106177 := by norm_num
theorem hc11106177 : (K28Cubic.c1 : ZMod 1106177) ≠ 0 := by decide
theorem hpExp1106177 : ¬ 1106177 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1106177 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1106179 : Nat.Prime 1106179 := by norm_num
theorem hc11106179 : (K28Cubic.c1 : ZMod 1106179) ≠ 0 := by decide
theorem hpExp1106179 : ¬ 1106179 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1106179 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1106197 : Nat.Prime 1106197 := by norm_num
theorem hc11106197 : (K28Cubic.c1 : ZMod 1106197) ≠ 0 := by decide
theorem hpExp1106197 : ¬ 1106197 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1106197 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1106201 : Nat.Prime 1106201 := by norm_num
theorem hc11106201 : (K28Cubic.c1 : ZMod 1106201) ≠ 0 := by decide
theorem hpExp1106201 : ¬ 1106201 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1106201 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1106213 : Nat.Prime 1106213 := by norm_num
theorem hc11106213 : (K28Cubic.c1 : ZMod 1106213) ≠ 0 := by decide
theorem hpExp1106213 : ¬ 1106213 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1106213 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1106233 : Nat.Prime 1106233 := by norm_num
theorem hc11106233 : (K28Cubic.c1 : ZMod 1106233) ≠ 0 := by decide
theorem hpExp1106233 : ¬ 1106233 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1106233 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1106243 : Nat.Prime 1106243 := by norm_num
theorem hc11106243 : (K28Cubic.c1 : ZMod 1106243) ≠ 0 := by decide
theorem hpExp1106243 : ¬ 1106243 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1106243 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1106249 : Nat.Prime 1106249 := by norm_num
theorem hc11106249 : (K28Cubic.c1 : ZMod 1106249) ≠ 0 := by decide
theorem hpExp1106249 : ¬ 1106249 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1106249 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1106257 : Nat.Prime 1106257 := by norm_num
theorem hc11106257 : (K28Cubic.c1 : ZMod 1106257) ≠ 0 := by decide
theorem hpExp1106257 : ¬ 1106257 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1106257 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1106267 : Nat.Prime 1106267 := by norm_num
theorem hc11106267 : (K28Cubic.c1 : ZMod 1106267) ≠ 0 := by decide
theorem hpExp1106267 : ¬ 1106267 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1106267 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1106293 : Nat.Prime 1106293 := by norm_num
theorem hc11106293 : (K28Cubic.c1 : ZMod 1106293) ≠ 0 := by decide
theorem hpExp1106293 : ¬ 1106293 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1106293 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1106317 : Nat.Prime 1106317 := by norm_num
theorem hc11106317 : (K28Cubic.c1 : ZMod 1106317) ≠ 0 := by decide
theorem hpExp1106317 : ¬ 1106317 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1106317 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1106381 : Nat.Prime 1106381 := by norm_num
theorem hc11106381 : (K28Cubic.c1 : ZMod 1106381) ≠ 0 := by decide
theorem hpExp1106381 : ¬ 1106381 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1106381 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1106401 : Nat.Prime 1106401 := by norm_num
theorem hc11106401 : (K28Cubic.c1 : ZMod 1106401) ≠ 0 := by decide
theorem hpExp1106401 : ¬ 1106401 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1106401 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1106407 : Nat.Prime 1106407 := by norm_num
theorem hc11106407 : (K28Cubic.c1 : ZMod 1106407) ≠ 0 := by decide
theorem hpExp1106407 : ¬ 1106407 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1106407 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1106419 : Nat.Prime 1106419 := by norm_num
theorem hc11106419 : (K28Cubic.c1 : ZMod 1106419) ≠ 0 := by decide
theorem hpExp1106419 : ¬ 1106419 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1106419 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1106423 : Nat.Prime 1106423 := by norm_num
theorem hc11106423 : (K28Cubic.c1 : ZMod 1106423) ≠ 0 := by decide
theorem hpExp1106423 : ¬ 1106423 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1106423 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1106447 : Nat.Prime 1106447 := by norm_num
theorem hc11106447 : (K28Cubic.c1 : ZMod 1106447) ≠ 0 := by decide
theorem hpExp1106447 : ¬ 1106447 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1106447 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1106477 : Nat.Prime 1106477 := by norm_num
theorem hc11106477 : (K28Cubic.c1 : ZMod 1106477) ≠ 0 := by decide
theorem hpExp1106477 : ¬ 1106477 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1106477 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1106491 : Nat.Prime 1106491 := by norm_num
theorem hc11106491 : (K28Cubic.c1 : ZMod 1106491) ≠ 0 := by decide
theorem hpExp1106491 : ¬ 1106491 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1106491 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1106527 : Nat.Prime 1106527 := by norm_num
theorem hc11106527 : (K28Cubic.c1 : ZMod 1106527) ≠ 0 := by decide
theorem hpExp1106527 : ¬ 1106527 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1106527 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1106531 : Nat.Prime 1106531 := by norm_num
theorem hc11106531 : (K28Cubic.c1 : ZMod 1106531) ≠ 0 := by decide
theorem hpExp1106531 : ¬ 1106531 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1106531 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1106543 : Nat.Prime 1106543 := by norm_num
theorem hc11106543 : (K28Cubic.c1 : ZMod 1106543) ≠ 0 := by decide
theorem hpExp1106543 : ¬ 1106543 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1106543 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1106563 : Nat.Prime 1106563 := by norm_num
theorem hc11106563 : (K28Cubic.c1 : ZMod 1106563) ≠ 0 := by decide
theorem hpExp1106563 : ¬ 1106563 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1106563 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1106569 : Nat.Prime 1106569 := by norm_num
theorem hc11106569 : (K28Cubic.c1 : ZMod 1106569) ≠ 0 := by decide
theorem hpExp1106569 : ¬ 1106569 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1106569 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1106593 : Nat.Prime 1106593 := by norm_num
theorem hc11106593 : (K28Cubic.c1 : ZMod 1106593) ≠ 0 := by decide
theorem hpExp1106593 : ¬ 1106593 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1106593 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1106621 : Nat.Prime 1106621 := by norm_num
theorem hc11106621 : (K28Cubic.c1 : ZMod 1106621) ≠ 0 := by decide
theorem hpExp1106621 : ¬ 1106621 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1106621 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1106627 : Nat.Prime 1106627 := by norm_num
theorem hc11106627 : (K28Cubic.c1 : ZMod 1106627) ≠ 0 := by decide
theorem hpExp1106627 : ¬ 1106627 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1106627 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1106653 : Nat.Prime 1106653 := by norm_num
theorem hc11106653 : (K28Cubic.c1 : ZMod 1106653) ≠ 0 := by decide
theorem hpExp1106653 : ¬ 1106653 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1106653 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1106671 : Nat.Prime 1106671 := by norm_num
theorem hc11106671 : (K28Cubic.c1 : ZMod 1106671) ≠ 0 := by decide
theorem hpExp1106671 : ¬ 1106671 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1106671 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1106687 : Nat.Prime 1106687 := by norm_num
theorem hc11106687 : (K28Cubic.c1 : ZMod 1106687) ≠ 0 := by decide
theorem hpExp1106687 : ¬ 1106687 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1106687 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1106689 : Nat.Prime 1106689 := by norm_num
theorem hc11106689 : (K28Cubic.c1 : ZMod 1106689) ≠ 0 := by decide
theorem hpExp1106689 : ¬ 1106689 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1106689 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1106741 : Nat.Prime 1106741 := by norm_num
theorem hc11106741 : (K28Cubic.c1 : ZMod 1106741) ≠ 0 := by decide
theorem hpExp1106741 : ¬ 1106741 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1106741 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1106761 : Nat.Prime 1106761 := by norm_num
theorem hc11106761 : (K28Cubic.c1 : ZMod 1106761) ≠ 0 := by decide
theorem hpExp1106761 : ¬ 1106761 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1106761 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1106767 : Nat.Prime 1106767 := by norm_num
theorem hc11106767 : (K28Cubic.c1 : ZMod 1106767) ≠ 0 := by decide
theorem hpExp1106767 : ¬ 1106767 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1106767 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1106771 : Nat.Prime 1106771 := by norm_num
theorem hc11106771 : (K28Cubic.c1 : ZMod 1106771) ≠ 0 := by decide
theorem hpExp1106771 : ¬ 1106771 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1106771 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1106779 : Nat.Prime 1106779 := by norm_num
theorem hc11106779 : (K28Cubic.c1 : ZMod 1106779) ≠ 0 := by decide
theorem hpExp1106779 : ¬ 1106779 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1106779 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1106789 : Nat.Prime 1106789 := by norm_num
theorem hc11106789 : (K28Cubic.c1 : ZMod 1106789) ≠ 0 := by decide
theorem hpExp1106789 : ¬ 1106789 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1106789 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1106801 : Nat.Prime 1106801 := by norm_num
theorem hc11106801 : (K28Cubic.c1 : ZMod 1106801) ≠ 0 := by decide
theorem hpExp1106801 : ¬ 1106801 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1106801 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1106821 : Nat.Prime 1106821 := by norm_num
theorem hc11106821 : (K28Cubic.c1 : ZMod 1106821) ≠ 0 := by decide
theorem hpExp1106821 : ¬ 1106821 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1106821 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1106827 : Nat.Prime 1106827 := by norm_num
theorem hc11106827 : (K28Cubic.c1 : ZMod 1106827) ≠ 0 := by decide
theorem hpExp1106827 : ¬ 1106827 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1106827 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1106851 : Nat.Prime 1106851 := by norm_num
theorem hc11106851 : (K28Cubic.c1 : ZMod 1106851) ≠ 0 := by decide
theorem hpExp1106851 : ¬ 1106851 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1106851 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1106881 : Nat.Prime 1106881 := by norm_num
theorem hc11106881 : (K28Cubic.c1 : ZMod 1106881) ≠ 0 := by decide
theorem hpExp1106881 : ¬ 1106881 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1106881 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1106891 : Nat.Prime 1106891 := by norm_num
theorem hc11106891 : (K28Cubic.c1 : ZMod 1106891) ≠ 0 := by decide
theorem hpExp1106891 : ¬ 1106891 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1106891 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1106909 : Nat.Prime 1106909 := by norm_num
theorem hc11106909 : (K28Cubic.c1 : ZMod 1106909) ≠ 0 := by decide
theorem hpExp1106909 : ¬ 1106909 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1106909 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1106923 : Nat.Prime 1106923 := by norm_num
theorem hc11106923 : (K28Cubic.c1 : ZMod 1106923) ≠ 0 := by decide
theorem hpExp1106923 : ¬ 1106923 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1106923 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1106939 : Nat.Prime 1106939 := by norm_num
theorem hc11106939 : (K28Cubic.c1 : ZMod 1106939) ≠ 0 := by decide
theorem hpExp1106939 : ¬ 1106939 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1106939 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1106957 : Nat.Prime 1106957 := by norm_num
theorem hc11106957 : (K28Cubic.c1 : ZMod 1106957) ≠ 0 := by decide
theorem hpExp1106957 : ¬ 1106957 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1106957 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1106977 : Nat.Prime 1106977 := by norm_num
theorem hc11106977 : (K28Cubic.c1 : ZMod 1106977) ≠ 0 := by decide
theorem hpExp1106977 : ¬ 1106977 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1106977 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1106993 : Nat.Prime 1106993 := by norm_num
theorem hc11106993 : (K28Cubic.c1 : ZMod 1106993) ≠ 0 := by decide
theorem hpExp1106993 : ¬ 1106993 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1106993 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1106999 : Nat.Prime 1106999 := by norm_num
theorem hc11106999 : (K28Cubic.c1 : ZMod 1106999) ≠ 0 := by decide
theorem hpExp1106999 : ¬ 1106999 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1106999 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1107019 : Nat.Prime 1107019 := by norm_num
theorem hc11107019 : (K28Cubic.c1 : ZMod 1107019) ≠ 0 := by decide
theorem hpExp1107019 : ¬ 1107019 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1107019 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1107031 : Nat.Prime 1107031 := by norm_num
theorem hc11107031 : (K28Cubic.c1 : ZMod 1107031) ≠ 0 := by decide
theorem hpExp1107031 : ¬ 1107031 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1107031 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1107047 : Nat.Prime 1107047 := by norm_num
theorem hc11107047 : (K28Cubic.c1 : ZMod 1107047) ≠ 0 := by decide
theorem hpExp1107047 : ¬ 1107047 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1107047 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1107049 : Nat.Prime 1107049 := by norm_num
theorem hc11107049 : (K28Cubic.c1 : ZMod 1107049) ≠ 0 := by decide
theorem hpExp1107049 : ¬ 1107049 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1107049 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1107083 : Nat.Prime 1107083 := by norm_num
theorem hc11107083 : (K28Cubic.c1 : ZMod 1107083) ≠ 0 := by decide
theorem hpExp1107083 : ¬ 1107083 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1107083 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1107101 : Nat.Prime 1107101 := by norm_num
theorem hc11107101 : (K28Cubic.c1 : ZMod 1107101) ≠ 0 := by decide
theorem hpExp1107101 : ¬ 1107101 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1107101 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1107107 : Nat.Prime 1107107 := by norm_num
theorem hc11107107 : (K28Cubic.c1 : ZMod 1107107) ≠ 0 := by decide
theorem hpExp1107107 : ¬ 1107107 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1107107 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1107109 : Nat.Prime 1107109 := by norm_num
theorem hc11107109 : (K28Cubic.c1 : ZMod 1107109) ≠ 0 := by decide
theorem hpExp1107109 : ¬ 1107109 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1107109 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1107157 : Nat.Prime 1107157 := by norm_num
theorem hc11107157 : (K28Cubic.c1 : ZMod 1107157) ≠ 0 := by decide
theorem hpExp1107157 : ¬ 1107157 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1107157 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1107203 : Nat.Prime 1107203 := by norm_num
theorem hc11107203 : (K28Cubic.c1 : ZMod 1107203) ≠ 0 := by decide
theorem hpExp1107203 : ¬ 1107203 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1107203 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1107217 : Nat.Prime 1107217 := by norm_num
theorem hc11107217 : (K28Cubic.c1 : ZMod 1107217) ≠ 0 := by decide
theorem hpExp1107217 : ¬ 1107217 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1107217 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1107269 : Nat.Prime 1107269 := by norm_num
theorem hc11107269 : (K28Cubic.c1 : ZMod 1107269) ≠ 0 := by decide
theorem hpExp1107269 : ¬ 1107269 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1107269 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1107319 : Nat.Prime 1107319 := by norm_num
theorem hc11107319 : (K28Cubic.c1 : ZMod 1107319) ≠ 0 := by decide
theorem hpExp1107319 : ¬ 1107319 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1107319 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1107341 : Nat.Prime 1107341 := by norm_num
theorem hc11107341 : (K28Cubic.c1 : ZMod 1107341) ≠ 0 := by decide
theorem hpExp1107341 : ¬ 1107341 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1107341 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1107383 : Nat.Prime 1107383 := by norm_num
theorem hc11107383 : (K28Cubic.c1 : ZMod 1107383) ≠ 0 := by decide
theorem hpExp1107383 : ¬ 1107383 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1107383 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1107389 : Nat.Prime 1107389 := by norm_num
theorem hc11107389 : (K28Cubic.c1 : ZMod 1107389) ≠ 0 := by decide
theorem hpExp1107389 : ¬ 1107389 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1107389 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1107401 : Nat.Prime 1107401 := by norm_num
theorem hc11107401 : (K28Cubic.c1 : ZMod 1107401) ≠ 0 := by decide
theorem hpExp1107401 : ¬ 1107401 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1107401 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1107409 : Nat.Prime 1107409 := by norm_num
theorem hc11107409 : (K28Cubic.c1 : ZMod 1107409) ≠ 0 := by decide
theorem hpExp1107409 : ¬ 1107409 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1107409 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1107419 : Nat.Prime 1107419 := by norm_num
theorem hc11107419 : (K28Cubic.c1 : ZMod 1107419) ≠ 0 := by decide
theorem hpExp1107419 : ¬ 1107419 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1107419 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1107439 : Nat.Prime 1107439 := by norm_num
theorem hc11107439 : (K28Cubic.c1 : ZMod 1107439) ≠ 0 := by decide
theorem hpExp1107439 : ¬ 1107439 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1107439 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1107467 : Nat.Prime 1107467 := by norm_num
theorem hc11107467 : (K28Cubic.c1 : ZMod 1107467) ≠ 0 := by decide
theorem hpExp1107467 : ¬ 1107467 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1107467 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1107497 : Nat.Prime 1107497 := by norm_num
theorem hc11107497 : (K28Cubic.c1 : ZMod 1107497) ≠ 0 := by decide
theorem hpExp1107497 : ¬ 1107497 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1107497 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1107503 : Nat.Prime 1107503 := by norm_num
theorem hc11107503 : (K28Cubic.c1 : ZMod 1107503) ≠ 0 := by decide
theorem hpExp1107503 : ¬ 1107503 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1107503 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1107569 : Nat.Prime 1107569 := by norm_num
theorem hc11107569 : (K28Cubic.c1 : ZMod 1107569) ≠ 0 := by decide
theorem hpExp1107569 : ¬ 1107569 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1107569 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1107571 : Nat.Prime 1107571 := by norm_num
theorem hc11107571 : (K28Cubic.c1 : ZMod 1107571) ≠ 0 := by decide
theorem hpExp1107571 : ¬ 1107571 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1107571 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1107583 : Nat.Prime 1107583 := by norm_num
theorem hc11107583 : (K28Cubic.c1 : ZMod 1107583) ≠ 0 := by decide
theorem hpExp1107583 : ¬ 1107583 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1107583 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1107593 : Nat.Prime 1107593 := by norm_num
theorem hc11107593 : (K28Cubic.c1 : ZMod 1107593) ≠ 0 := by decide
theorem hpExp1107593 : ¬ 1107593 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1107593 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1107619 : Nat.Prime 1107619 := by norm_num
theorem hc11107619 : (K28Cubic.c1 : ZMod 1107619) ≠ 0 := by decide
theorem hpExp1107619 : ¬ 1107619 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1107619 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1107677 : Nat.Prime 1107677 := by norm_num
theorem hc11107677 : (K28Cubic.c1 : ZMod 1107677) ≠ 0 := by decide
theorem hpExp1107677 : ¬ 1107677 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1107677 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1107679 : Nat.Prime 1107679 := by norm_num
theorem hc11107679 : (K28Cubic.c1 : ZMod 1107679) ≠ 0 := by decide
theorem hpExp1107679 : ¬ 1107679 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1107679 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1107721 : Nat.Prime 1107721 := by norm_num
theorem hc11107721 : (K28Cubic.c1 : ZMod 1107721) ≠ 0 := by decide
theorem hpExp1107721 : ¬ 1107721 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1107721 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1107751 : Nat.Prime 1107751 := by norm_num
theorem hc11107751 : (K28Cubic.c1 : ZMod 1107751) ≠ 0 := by decide
theorem hpExp1107751 : ¬ 1107751 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1107751 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1107763 : Nat.Prime 1107763 := by norm_num
theorem hc11107763 : (K28Cubic.c1 : ZMod 1107763) ≠ 0 := by decide
theorem hpExp1107763 : ¬ 1107763 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1107763 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1107773 : Nat.Prime 1107773 := by norm_num
theorem hc11107773 : (K28Cubic.c1 : ZMod 1107773) ≠ 0 := by decide
theorem hpExp1107773 : ¬ 1107773 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1107773 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1107787 : Nat.Prime 1107787 := by norm_num
theorem hc11107787 : (K28Cubic.c1 : ZMod 1107787) ≠ 0 := by decide
theorem hpExp1107787 : ¬ 1107787 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1107787 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1107797 : Nat.Prime 1107797 := by norm_num
theorem hc11107797 : (K28Cubic.c1 : ZMod 1107797) ≠ 0 := by decide
theorem hpExp1107797 : ¬ 1107797 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1107797 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1107811 : Nat.Prime 1107811 := by norm_num
theorem hc11107811 : (K28Cubic.c1 : ZMod 1107811) ≠ 0 := by decide
theorem hpExp1107811 : ¬ 1107811 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1107811 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1107823 : Nat.Prime 1107823 := by norm_num
theorem hc11107823 : (K28Cubic.c1 : ZMod 1107823) ≠ 0 := by decide
theorem hpExp1107823 : ¬ 1107823 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1107823 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1107851 : Nat.Prime 1107851 := by norm_num
theorem hc11107851 : (K28Cubic.c1 : ZMod 1107851) ≠ 0 := by decide
theorem hpExp1107851 : ¬ 1107851 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1107851 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1107853 : Nat.Prime 1107853 := by norm_num
theorem hc11107853 : (K28Cubic.c1 : ZMod 1107853) ≠ 0 := by decide
theorem hpExp1107853 : ¬ 1107853 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1107853 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1107881 : Nat.Prime 1107881 := by norm_num
theorem hc11107881 : (K28Cubic.c1 : ZMod 1107881) ≠ 0 := by decide
theorem hpExp1107881 : ¬ 1107881 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1107881 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1107893 : Nat.Prime 1107893 := by norm_num
theorem hc11107893 : (K28Cubic.c1 : ZMod 1107893) ≠ 0 := by decide
theorem hpExp1107893 : ¬ 1107893 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1107893 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1107913 : Nat.Prime 1107913 := by norm_num
theorem hc11107913 : (K28Cubic.c1 : ZMod 1107913) ≠ 0 := by decide
theorem hpExp1107913 : ¬ 1107913 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1107913 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1107917 : Nat.Prime 1107917 := by norm_num
theorem hc11107917 : (K28Cubic.c1 : ZMod 1107917) ≠ 0 := by decide
theorem hpExp1107917 : ¬ 1107917 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1107917 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1107923 : Nat.Prime 1107923 := by norm_num
theorem hc11107923 : (K28Cubic.c1 : ZMod 1107923) ≠ 0 := by decide
theorem hpExp1107923 : ¬ 1107923 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1107923 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1107937 : Nat.Prime 1107937 := by norm_num
theorem hc11107937 : (K28Cubic.c1 : ZMod 1107937) ≠ 0 := by decide
theorem hpExp1107937 : ¬ 1107937 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1107937 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1107989 : Nat.Prime 1107989 := by norm_num
theorem hc11107989 : (K28Cubic.c1 : ZMod 1107989) ≠ 0 := by decide
theorem hpExp1107989 : ¬ 1107989 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1107989 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1108001 : Nat.Prime 1108001 := by norm_num
theorem hc11108001 : (K28Cubic.c1 : ZMod 1108001) ≠ 0 := by decide
theorem hpExp1108001 : ¬ 1108001 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1108001 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1108007 : Nat.Prime 1108007 := by norm_num
theorem hc11108007 : (K28Cubic.c1 : ZMod 1108007) ≠ 0 := by decide
theorem hpExp1108007 : ¬ 1108007 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1108007 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1108021 : Nat.Prime 1108021 := by norm_num
theorem hc11108021 : (K28Cubic.c1 : ZMod 1108021) ≠ 0 := by decide
theorem hpExp1108021 : ¬ 1108021 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1108021 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1108049 : Nat.Prime 1108049 := by norm_num
theorem hc11108049 : (K28Cubic.c1 : ZMod 1108049) ≠ 0 := by decide
theorem hpExp1108049 : ¬ 1108049 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1108049 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1108069 : Nat.Prime 1108069 := by norm_num
theorem hc11108069 : (K28Cubic.c1 : ZMod 1108069) ≠ 0 := by decide
theorem hpExp1108069 : ¬ 1108069 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1108069 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1108073 : Nat.Prime 1108073 := by norm_num
theorem hc11108073 : (K28Cubic.c1 : ZMod 1108073) ≠ 0 := by decide
theorem hpExp1108073 : ¬ 1108073 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1108073 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1108123 : Nat.Prime 1108123 := by norm_num
theorem hc11108123 : (K28Cubic.c1 : ZMod 1108123) ≠ 0 := by decide
theorem hpExp1108123 : ¬ 1108123 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1108123 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1108127 : Nat.Prime 1108127 := by norm_num
theorem hc11108127 : (K28Cubic.c1 : ZMod 1108127) ≠ 0 := by decide
theorem hpExp1108127 : ¬ 1108127 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1108127 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1108169 : Nat.Prime 1108169 := by norm_num
theorem hc11108169 : (K28Cubic.c1 : ZMod 1108169) ≠ 0 := by decide
theorem hpExp1108169 : ¬ 1108169 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1108169 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1108171 : Nat.Prime 1108171 := by norm_num
theorem hc11108171 : (K28Cubic.c1 : ZMod 1108171) ≠ 0 := by decide
theorem hpExp1108171 : ¬ 1108171 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1108171 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1108181 : Nat.Prime 1108181 := by norm_num
theorem hc11108181 : (K28Cubic.c1 : ZMod 1108181) ≠ 0 := by decide
theorem hpExp1108181 : ¬ 1108181 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1108181 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1108223 : Nat.Prime 1108223 := by norm_num
theorem hc11108223 : (K28Cubic.c1 : ZMod 1108223) ≠ 0 := by decide
theorem hpExp1108223 : ¬ 1108223 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1108223 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1108241 : Nat.Prime 1108241 := by norm_num
theorem hc11108241 : (K28Cubic.c1 : ZMod 1108241) ≠ 0 := by decide
theorem hpExp1108241 : ¬ 1108241 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1108241 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1108253 : Nat.Prime 1108253 := by norm_num
theorem hc11108253 : (K28Cubic.c1 : ZMod 1108253) ≠ 0 := by decide
theorem hpExp1108253 : ¬ 1108253 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1108253 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1108267 : Nat.Prime 1108267 := by norm_num
theorem hc11108267 : (K28Cubic.c1 : ZMod 1108267) ≠ 0 := by decide
theorem hpExp1108267 : ¬ 1108267 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1108267 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1108313 : Nat.Prime 1108313 := by norm_num
theorem hc11108313 : (K28Cubic.c1 : ZMod 1108313) ≠ 0 := by decide
theorem hpExp1108313 : ¬ 1108313 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1108313 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1108321 : Nat.Prime 1108321 := by norm_num
theorem hc11108321 : (K28Cubic.c1 : ZMod 1108321) ≠ 0 := by decide
theorem hpExp1108321 : ¬ 1108321 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1108321 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1108337 : Nat.Prime 1108337 := by norm_num
theorem hc11108337 : (K28Cubic.c1 : ZMod 1108337) ≠ 0 := by decide
theorem hpExp1108337 : ¬ 1108337 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1108337 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1108357 : Nat.Prime 1108357 := by norm_num
theorem hc11108357 : (K28Cubic.c1 : ZMod 1108357) ≠ 0 := by decide
theorem hpExp1108357 : ¬ 1108357 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1108357 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1108361 : Nat.Prime 1108361 := by norm_num
theorem hc11108361 : (K28Cubic.c1 : ZMod 1108361) ≠ 0 := by decide
theorem hpExp1108361 : ¬ 1108361 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1108361 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1108363 : Nat.Prime 1108363 := by norm_num
theorem hc11108363 : (K28Cubic.c1 : ZMod 1108363) ≠ 0 := by decide
theorem hpExp1108363 : ¬ 1108363 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1108363 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1108369 : Nat.Prime 1108369 := by norm_num
theorem hc11108369 : (K28Cubic.c1 : ZMod 1108369) ≠ 0 := by decide
theorem hpExp1108369 : ¬ 1108369 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1108369 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1108397 : Nat.Prime 1108397 := by norm_num
theorem hc11108397 : (K28Cubic.c1 : ZMod 1108397) ≠ 0 := by decide
theorem hpExp1108397 : ¬ 1108397 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1108397 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1108453 : Nat.Prime 1108453 := by norm_num
theorem hc11108453 : (K28Cubic.c1 : ZMod 1108453) ≠ 0 := by decide
theorem hpExp1108453 : ¬ 1108453 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1108453 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1108463 : Nat.Prime 1108463 := by norm_num
theorem hc11108463 : (K28Cubic.c1 : ZMod 1108463) ≠ 0 := by decide
theorem hpExp1108463 : ¬ 1108463 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1108463 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1108469 : Nat.Prime 1108469 := by norm_num
theorem hc11108469 : (K28Cubic.c1 : ZMod 1108469) ≠ 0 := by decide
theorem hpExp1108469 : ¬ 1108469 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1108469 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1108477 : Nat.Prime 1108477 := by norm_num
theorem hc11108477 : (K28Cubic.c1 : ZMod 1108477) ≠ 0 := by decide
theorem hpExp1108477 : ¬ 1108477 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1108477 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1108487 : Nat.Prime 1108487 := by norm_num
theorem hc11108487 : (K28Cubic.c1 : ZMod 1108487) ≠ 0 := by decide
theorem hpExp1108487 : ¬ 1108487 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1108487 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block86016

/-- Raw-root certificates 86016 through 86271; original columns are stored explicitly. -/
def cert86016 : Fin 256 → RootCert := ![
  { original := ⟨86033, by norm_num⟩, p := 1105141, hp := Block86016.hp1105141, r := 610148, t := 327241, hrt := by decide, hc1 := Block86016.hc11105141, hpExp := Block86016.hpExp1105141, ht := by decide },
  { original := ⟨86034, by norm_num⟩, p := 1105157, hp := Block86016.hp1105157, r := 118800, t := 294328, hrt := by decide, hc1 := Block86016.hc11105157, hpExp := Block86016.hpExp1105157, ht := by decide },
  { original := ⟨86035, by norm_num⟩, p := 1105163, hp := Block86016.hp1105163, r := 751916, t := 658136, hrt := by decide, hc1 := Block86016.hc11105163, hpExp := Block86016.hpExp1105163, ht := by decide },
  { original := ⟨86036, by norm_num⟩, p := 1105177, hp := Block86016.hp1105177, r := 465977, t := 802366, hrt := by decide, hc1 := Block86016.hc11105177, hpExp := Block86016.hpExp1105177, ht := by decide },
  { original := ⟨86037, by norm_num⟩, p := 1105193, hp := Block86016.hp1105193, r := 44865, t := 919551, hrt := by decide, hc1 := Block86016.hc11105193, hpExp := Block86016.hpExp1105193, ht := by decide },
  { original := ⟨86038, by norm_num⟩, p := 1105201, hp := Block86016.hp1105201, r := 800629, t := 561354, hrt := by decide, hc1 := Block86016.hc11105201, hpExp := Block86016.hpExp1105201, ht := by decide },
  { original := ⟨86039, by norm_num⟩, p := 1105217, hp := Block86016.hp1105217, r := 239515, t := 1089374, hrt := by decide, hc1 := Block86016.hc11105217, hpExp := Block86016.hpExp1105217, ht := by decide },
  { original := ⟨86040, by norm_num⟩, p := 1105267, hp := Block86016.hp1105267, r := 1006477, t := 71314, hrt := by decide, hc1 := Block86016.hc11105267, hpExp := Block86016.hpExp1105267, ht := by decide },
  { original := ⟨86041, by norm_num⟩, p := 1105271, hp := Block86016.hp1105271, r := 29755, t := 751639, hrt := by decide, hc1 := Block86016.hc11105271, hpExp := Block86016.hpExp1105271, ht := by decide },
  { original := ⟨86042, by norm_num⟩, p := 1105309, hp := Block86016.hp1105309, r := 767621, t := 645173, hrt := by decide, hc1 := Block86016.hc11105309, hpExp := Block86016.hpExp1105309, ht := by decide },
  { original := ⟨86043, by norm_num⟩, p := 1105327, hp := Block86016.hp1105327, r := 206066, t := 594361, hrt := by decide, hc1 := Block86016.hc11105327, hpExp := Block86016.hpExp1105327, ht := by decide },
  { original := ⟨86044, by norm_num⟩, p := 1105333, hp := Block86016.hp1105333, r := 208058, t := 98846, hrt := by decide, hc1 := Block86016.hc11105333, hpExp := Block86016.hpExp1105333, ht := by decide },
  { original := ⟨86045, by norm_num⟩, p := 1105333, hp := Block86016.hp1105333, r := 285075, t := 186664, hrt := by decide, hc1 := Block86016.hc11105333, hpExp := Block86016.hpExp1105333, ht := by decide },
  { original := ⟨86046, by norm_num⟩, p := 1105333, hp := Block86016.hp1105333, r := 602183, t := 819823, hrt := by decide, hc1 := Block86016.hc11105333, hpExp := Block86016.hpExp1105333, ht := by decide },
  { original := ⟨86047, by norm_num⟩, p := 1105337, hp := Block86016.hp1105337, r := 709739, t := 749825, hrt := by decide, hc1 := Block86016.hc11105337, hpExp := Block86016.hpExp1105337, ht := by decide },
  { original := ⟨86048, by norm_num⟩, p := 1105343, hp := Block86016.hp1105343, r := 1046554, t := 497200, hrt := by decide, hc1 := Block86016.hc11105343, hpExp := Block86016.hpExp1105343, ht := by decide },
  { original := ⟨86049, by norm_num⟩, p := 1105397, hp := Block86016.hp1105397, r := 57938, t := 769107, hrt := by decide, hc1 := Block86016.hc11105397, hpExp := Block86016.hpExp1105397, ht := by decide },
  { original := ⟨86050, by norm_num⟩, p := 1105397, hp := Block86016.hp1105397, r := 67064, t := 1017118, hrt := by decide, hc1 := Block86016.hc11105397, hpExp := Block86016.hpExp1105397, ht := by decide },
  { original := ⟨86051, by norm_num⟩, p := 1105397, hp := Block86016.hp1105397, r := 790073, t := 424569, hrt := by decide, hc1 := Block86016.hc11105397, hpExp := Block86016.hpExp1105397, ht := by decide },
  { original := ⟨86052, by norm_num⟩, p := 1105427, hp := Block86016.hp1105427, r := 376251, t := 793799, hrt := by decide, hc1 := Block86016.hc11105427, hpExp := Block86016.hpExp1105427, ht := by decide },
  { original := ⟨86053, by norm_num⟩, p := 1105457, hp := Block86016.hp1105457, r := 695882, t := 892410, hrt := by decide, hc1 := Block86016.hc11105457, hpExp := Block86016.hpExp1105457, ht := by decide },
  { original := ⟨86054, by norm_num⟩, p := 1105501, hp := Block86016.hp1105501, r := 890428, t := 646150, hrt := by decide, hc1 := Block86016.hc11105501, hpExp := Block86016.hpExp1105501, ht := by decide },
  { original := ⟨86055, by norm_num⟩, p := 1105519, hp := Block86016.hp1105519, r := 23087, t := 774310, hrt := by decide, hc1 := Block86016.hc11105519, hpExp := Block86016.hpExp1105519, ht := by decide },
  { original := ⟨86056, by norm_num⟩, p := 1105519, hp := Block86016.hp1105519, r := 358584, t := 144488, hrt := by decide, hc1 := Block86016.hc11105519, hpExp := Block86016.hpExp1105519, ht := by decide },
  { original := ⟨86057, by norm_num⟩, p := 1105519, hp := Block86016.hp1105519, r := 1073538, t := 186721, hrt := by decide, hc1 := Block86016.hc11105519, hpExp := Block86016.hpExp1105519, ht := by decide },
  { original := ⟨86058, by norm_num⟩, p := 1105547, hp := Block86016.hp1105547, r := 260655, t := 951380, hrt := by decide, hc1 := Block86016.hc11105547, hpExp := Block86016.hpExp1105547, ht := by decide },
  { original := ⟨86059, by norm_num⟩, p := 1105579, hp := Block86016.hp1105579, r := 123835, t := 798285, hrt := by decide, hc1 := Block86016.hc11105579, hpExp := Block86016.hpExp1105579, ht := by decide },
  { original := ⟨86060, by norm_num⟩, p := 1105583, hp := Block86016.hp1105583, r := 359154, t := 467971, hrt := by decide, hc1 := Block86016.hc11105583, hpExp := Block86016.hpExp1105583, ht := by decide },
  { original := ⟨86061, by norm_num⟩, p := 1105583, hp := Block86016.hp1105583, r := 429555, t := 211710, hrt := by decide, hc1 := Block86016.hc11105583, hpExp := Block86016.hpExp1105583, ht := by decide },
  { original := ⟨86062, by norm_num⟩, p := 1105583, hp := Block86016.hp1105583, r := 825588, t := 425902, hrt := by decide, hc1 := Block86016.hc11105583, hpExp := Block86016.hpExp1105583, ht := by decide },
  { original := ⟨86063, by norm_num⟩, p := 1105589, hp := Block86016.hp1105589, r := 257771, t := 311900, hrt := by decide, hc1 := Block86016.hc11105589, hpExp := Block86016.hpExp1105589, ht := by decide },
  { original := ⟨86064, by norm_num⟩, p := 1105589, hp := Block86016.hp1105589, r := 726458, t := 470745, hrt := by decide, hc1 := Block86016.hc11105589, hpExp := Block86016.hpExp1105589, ht := by decide },
  { original := ⟨86065, by norm_num⟩, p := 1105589, hp := Block86016.hp1105589, r := 909451, t := 322944, hrt := by decide, hc1 := Block86016.hc11105589, hpExp := Block86016.hpExp1105589, ht := by decide },
  { original := ⟨86066, by norm_num⟩, p := 1105607, hp := Block86016.hp1105607, r := 684565, t := 196983, hrt := by decide, hc1 := Block86016.hc11105607, hpExp := Block86016.hpExp1105607, ht := by decide },
  { original := ⟨86067, by norm_num⟩, p := 1105607, hp := Block86016.hp1105607, r := 808725, t := 224149, hrt := by decide, hc1 := Block86016.hc11105607, hpExp := Block86016.hpExp1105607, ht := by decide },
  { original := ⟨86068, by norm_num⟩, p := 1105607, hp := Block86016.hp1105607, r := 958769, t := 684475, hrt := by decide, hc1 := Block86016.hc11105607, hpExp := Block86016.hpExp1105607, ht := by decide },
  { original := ⟨86069, by norm_num⟩, p := 1105613, hp := Block86016.hp1105613, r := 643890, t := 292450, hrt := by decide, hc1 := Block86016.hc11105613, hpExp := Block86016.hpExp1105613, ht := by decide },
  { original := ⟨86070, by norm_num⟩, p := 1105613, hp := Block86016.hp1105613, r := 711564, t := 493990, hrt := by decide, hc1 := Block86016.hc11105613, hpExp := Block86016.hpExp1105613, ht := by decide },
  { original := ⟨86071, by norm_num⟩, p := 1105613, hp := Block86016.hp1105613, r := 1090994, t := 319173, hrt := by decide, hc1 := Block86016.hc11105613, hpExp := Block86016.hpExp1105613, ht := by decide },
  { original := ⟨86072, by norm_num⟩, p := 1105619, hp := Block86016.hp1105619, r := 160245, t := 190796, hrt := by decide, hc1 := Block86016.hc11105619, hpExp := Block86016.hpExp1105619, ht := by decide },
  { original := ⟨86073, by norm_num⟩, p := 1105627, hp := Block86016.hp1105627, r := 343286, t := 74712, hrt := by decide, hc1 := Block86016.hc11105627, hpExp := Block86016.hpExp1105627, ht := by decide },
  { original := ⟨86074, by norm_num⟩, p := 1105649, hp := Block86016.hp1105649, r := 715602, t := 1000676, hrt := by decide, hc1 := Block86016.hc11105649, hpExp := Block86016.hpExp1105649, ht := by decide },
  { original := ⟨86075, by norm_num⟩, p := 1105651, hp := Block86016.hp1105651, r := 237665, t := 319898, hrt := by decide, hc1 := Block86016.hc11105651, hpExp := Block86016.hpExp1105651, ht := by decide },
  { original := ⟨86076, by norm_num⟩, p := 1105661, hp := Block86016.hp1105661, r := 548452, t := 852831, hrt := by decide, hc1 := Block86016.hc11105661, hpExp := Block86016.hpExp1105661, ht := by decide },
  { original := ⟨86077, by norm_num⟩, p := 1105669, hp := Block86016.hp1105669, r := 779093, t := 867122, hrt := by decide, hc1 := Block86016.hc11105669, hpExp := Block86016.hpExp1105669, ht := by decide },
  { original := ⟨86078, by norm_num⟩, p := 1105693, hp := Block86016.hp1105693, r := 835804, t := 878703, hrt := by decide, hc1 := Block86016.hc11105693, hpExp := Block86016.hpExp1105693, ht := by decide },
  { original := ⟨86079, by norm_num⟩, p := 1105711, hp := Block86016.hp1105711, r := 146689, t := 373085, hrt := by decide, hc1 := Block86016.hc11105711, hpExp := Block86016.hpExp1105711, ht := by decide },
  { original := ⟨86080, by norm_num⟩, p := 1105787, hp := Block86016.hp1105787, r := 590113, t := 238468, hrt := by decide, hc1 := Block86016.hc11105787, hpExp := Block86016.hpExp1105787, ht := by decide },
  { original := ⟨86081, by norm_num⟩, p := 1105807, hp := Block86016.hp1105807, r := 665727, t := 652470, hrt := by decide, hc1 := Block86016.hc11105807, hpExp := Block86016.hpExp1105807, ht := by decide },
  { original := ⟨86082, by norm_num⟩, p := 1105813, hp := Block86016.hp1105813, r := 134729, t := 825105, hrt := by decide, hc1 := Block86016.hc11105813, hpExp := Block86016.hpExp1105813, ht := by decide },
  { original := ⟨86083, by norm_num⟩, p := 1105847, hp := Block86016.hp1105847, r := 140789, t := 238180, hrt := by decide, hc1 := Block86016.hc11105847, hpExp := Block86016.hpExp1105847, ht := by decide },
  { original := ⟨86084, by norm_num⟩, p := 1105847, hp := Block86016.hp1105847, r := 631132, t := 374359, hrt := by decide, hc1 := Block86016.hc11105847, hpExp := Block86016.hpExp1105847, ht := by decide },
  { original := ⟨86085, by norm_num⟩, p := 1105847, hp := Block86016.hp1105847, r := 898120, t := 493308, hrt := by decide, hc1 := Block86016.hc11105847, hpExp := Block86016.hpExp1105847, ht := by decide },
  { original := ⟨86086, by norm_num⟩, p := 1105861, hp := Block86016.hp1105861, r := 243894, t := 309502, hrt := by decide, hc1 := Block86016.hc11105861, hpExp := Block86016.hpExp1105861, ht := by decide },
  { original := ⟨86087, by norm_num⟩, p := 1105873, hp := Block86016.hp1105873, r := 118279, t := 557927, hrt := by decide, hc1 := Block86016.hc11105873, hpExp := Block86016.hpExp1105873, ht := by decide },
  { original := ⟨86088, by norm_num⟩, p := 1105879, hp := Block86016.hp1105879, r := 296395, t := 300589, hrt := by decide, hc1 := Block86016.hc11105879, hpExp := Block86016.hpExp1105879, ht := by decide },
  { original := ⟨86089, by norm_num⟩, p := 1105879, hp := Block86016.hp1105879, r := 540862, t := 774899, hrt := by decide, hc1 := Block86016.hc11105879, hpExp := Block86016.hpExp1105879, ht := by decide },
  { original := ⟨86090, by norm_num⟩, p := 1105879, hp := Block86016.hp1105879, r := 980458, t := 30391, hrt := by decide, hc1 := Block86016.hc11105879, hpExp := Block86016.hpExp1105879, ht := by decide },
  { original := ⟨86091, by norm_num⟩, p := 1105913, hp := Block86016.hp1105913, r := 522523, t := 174955, hrt := by decide, hc1 := Block86016.hc11105913, hpExp := Block86016.hpExp1105913, ht := by decide },
  { original := ⟨86092, by norm_num⟩, p := 1105919, hp := Block86016.hp1105919, r := 255198, t := 354552, hrt := by decide, hc1 := Block86016.hc11105919, hpExp := Block86016.hpExp1105919, ht := by decide },
  { original := ⟨86093, by norm_num⟩, p := 1105943, hp := Block86016.hp1105943, r := 963375, t := 561120, hrt := by decide, hc1 := Block86016.hc11105943, hpExp := Block86016.hpExp1105943, ht := by decide },
  { original := ⟨86094, by norm_num⟩, p := 1105997, hp := Block86016.hp1105997, r := 820008, t := 274530, hrt := by decide, hc1 := Block86016.hc11105997, hpExp := Block86016.hpExp1105997, ht := by decide },
  { original := ⟨86095, by norm_num⟩, p := 1106087, hp := Block86016.hp1106087, r := 1092266, t := 762605, hrt := by decide, hc1 := Block86016.hc11106087, hpExp := Block86016.hpExp1106087, ht := by decide },
  { original := ⟨86096, by norm_num⟩, p := 1106099, hp := Block86016.hp1106099, r := 243781, t := 69063, hrt := by decide, hc1 := Block86016.hc11106099, hpExp := Block86016.hpExp1106099, ht := by decide },
  { original := ⟨86097, by norm_num⟩, p := 1106101, hp := Block86016.hp1106101, r := 24226, t := 611899, hrt := by decide, hc1 := Block86016.hc11106101, hpExp := Block86016.hpExp1106101, ht := by decide },
  { original := ⟨86098, by norm_num⟩, p := 1106101, hp := Block86016.hp1106101, r := 406195, t := 558331, hrt := by decide, hc1 := Block86016.hc11106101, hpExp := Block86016.hpExp1106101, ht := by decide },
  { original := ⟨86099, by norm_num⟩, p := 1106101, hp := Block86016.hp1106101, r := 649964, t := 1041972, hrt := by decide, hc1 := Block86016.hc11106101, hpExp := Block86016.hpExp1106101, ht := by decide },
  { original := ⟨86100, by norm_num⟩, p := 1106129, hp := Block86016.hp1106129, r := 702291, t := 417511, hrt := by decide, hc1 := Block86016.hc11106129, hpExp := Block86016.hpExp1106129, ht := by decide },
  { original := ⟨86101, by norm_num⟩, p := 1106137, hp := Block86016.hp1106137, r := 655231, t := 22779, hrt := by decide, hc1 := Block86016.hc11106137, hpExp := Block86016.hpExp1106137, ht := by decide },
  { original := ⟨86102, by norm_num⟩, p := 1106137, hp := Block86016.hp1106137, r := 910071, t := 702367, hrt := by decide, hc1 := Block86016.hc11106137, hpExp := Block86016.hpExp1106137, ht := by decide },
  { original := ⟨86103, by norm_num⟩, p := 1106137, hp := Block86016.hp1106137, r := 1104529, t := 380991, hrt := by decide, hc1 := Block86016.hc11106137, hpExp := Block86016.hpExp1106137, ht := by decide },
  { original := ⟨86104, by norm_num⟩, p := 1106159, hp := Block86016.hp1106159, r := 674983, t := 215805, hrt := by decide, hc1 := Block86016.hc11106159, hpExp := Block86016.hpExp1106159, ht := by decide },
  { original := ⟨86105, by norm_num⟩, p := 1106177, hp := Block86016.hp1106177, r := 246865, t := 482049, hrt := by decide, hc1 := Block86016.hc11106177, hpExp := Block86016.hpExp1106177, ht := by decide },
  { original := ⟨86106, by norm_num⟩, p := 1106179, hp := Block86016.hp1106179, r := 149950, t := 297770, hrt := by decide, hc1 := Block86016.hc11106179, hpExp := Block86016.hpExp1106179, ht := by decide },
  { original := ⟨86107, by norm_num⟩, p := 1106179, hp := Block86016.hp1106179, r := 462607, t := 492921, hrt := by decide, hc1 := Block86016.hc11106179, hpExp := Block86016.hpExp1106179, ht := by decide },
  { original := ⟨86108, by norm_num⟩, p := 1106179, hp := Block86016.hp1106179, r := 632732, t := 315488, hrt := by decide, hc1 := Block86016.hc11106179, hpExp := Block86016.hpExp1106179, ht := by decide },
  { original := ⟨86109, by norm_num⟩, p := 1106197, hp := Block86016.hp1106197, r := 275930, t := 239129, hrt := by decide, hc1 := Block86016.hc11106197, hpExp := Block86016.hpExp1106197, ht := by decide },
  { original := ⟨86110, by norm_num⟩, p := 1106201, hp := Block86016.hp1106201, r := 684090, t := 981960, hrt := by decide, hc1 := Block86016.hc11106201, hpExp := Block86016.hpExp1106201, ht := by decide },
  { original := ⟨86111, by norm_num⟩, p := 1106213, hp := Block86016.hp1106213, r := 901654, t := 399197, hrt := by decide, hc1 := Block86016.hc11106213, hpExp := Block86016.hpExp1106213, ht := by decide },
  { original := ⟨86112, by norm_num⟩, p := 1106233, hp := Block86016.hp1106233, r := 14074, t := 407693, hrt := by decide, hc1 := Block86016.hc11106233, hpExp := Block86016.hpExp1106233, ht := by decide },
  { original := ⟨86113, by norm_num⟩, p := 1106243, hp := Block86016.hp1106243, r := 60372, t := 157711, hrt := by decide, hc1 := Block86016.hc11106243, hpExp := Block86016.hpExp1106243, ht := by decide },
  { original := ⟨86114, by norm_num⟩, p := 1106243, hp := Block86016.hp1106243, r := 586664, t := 830384, hrt := by decide, hc1 := Block86016.hc11106243, hpExp := Block86016.hpExp1106243, ht := by decide },
  { original := ⟨86115, by norm_num⟩, p := 1106243, hp := Block86016.hp1106243, r := 664153, t := 118148, hrt := by decide, hc1 := Block86016.hc11106243, hpExp := Block86016.hpExp1106243, ht := by decide },
  { original := ⟨86116, by norm_num⟩, p := 1106249, hp := Block86016.hp1106249, r := 525908, t := 117942, hrt := by decide, hc1 := Block86016.hc11106249, hpExp := Block86016.hpExp1106249, ht := by decide },
  { original := ⟨86117, by norm_num⟩, p := 1106257, hp := Block86016.hp1106257, r := 407015, t := 952887, hrt := by decide, hc1 := Block86016.hc11106257, hpExp := Block86016.hpExp1106257, ht := by decide },
  { original := ⟨86118, by norm_num⟩, p := 1106267, hp := Block86016.hp1106267, r := 408776, t := 1011193, hrt := by decide, hc1 := Block86016.hc11106267, hpExp := Block86016.hpExp1106267, ht := by decide },
  { original := ⟨86119, by norm_num⟩, p := 1106267, hp := Block86016.hp1106267, r := 595682, t := 397003, hrt := by decide, hc1 := Block86016.hc11106267, hpExp := Block86016.hpExp1106267, ht := by decide },
  { original := ⟨86120, by norm_num⟩, p := 1106267, hp := Block86016.hp1106267, r := 667549, t := 804338, hrt := by decide, hc1 := Block86016.hc11106267, hpExp := Block86016.hpExp1106267, ht := by decide },
  { original := ⟨86121, by norm_num⟩, p := 1106293, hp := Block86016.hp1106293, r := 472970, t := 1007737, hrt := by decide, hc1 := Block86016.hc11106293, hpExp := Block86016.hpExp1106293, ht := by decide },
  { original := ⟨86122, by norm_num⟩, p := 1106317, hp := Block86016.hp1106317, r := 875984, t := 78325, hrt := by decide, hc1 := Block86016.hc11106317, hpExp := Block86016.hpExp1106317, ht := by decide },
  { original := ⟨86123, by norm_num⟩, p := 1106381, hp := Block86016.hp1106381, r := 407193, t := 694312, hrt := by decide, hc1 := Block86016.hc11106381, hpExp := Block86016.hpExp1106381, ht := by decide },
  { original := ⟨86124, by norm_num⟩, p := 1106381, hp := Block86016.hp1106381, r := 556799, t := 1060019, hrt := by decide, hc1 := Block86016.hc11106381, hpExp := Block86016.hpExp1106381, ht := by decide },
  { original := ⟨86125, by norm_num⟩, p := 1106381, hp := Block86016.hp1106381, r := 1041657, t := 458431, hrt := by decide, hc1 := Block86016.hc11106381, hpExp := Block86016.hpExp1106381, ht := by decide },
  { original := ⟨86126, by norm_num⟩, p := 1106401, hp := Block86016.hp1106401, r := 406912, t := 982506, hrt := by decide, hc1 := Block86016.hc11106401, hpExp := Block86016.hpExp1106401, ht := by decide },
  { original := ⟨86127, by norm_num⟩, p := 1106407, hp := Block86016.hp1106407, r := 678976, t := 882719, hrt := by decide, hc1 := Block86016.hc11106407, hpExp := Block86016.hpExp1106407, ht := by decide },
  { original := ⟨86128, by norm_num⟩, p := 1106419, hp := Block86016.hp1106419, r := 418307, t := 934128, hrt := by decide, hc1 := Block86016.hc11106419, hpExp := Block86016.hpExp1106419, ht := by decide },
  { original := ⟨86129, by norm_num⟩, p := 1106419, hp := Block86016.hp1106419, r := 585977, t := 301624, hrt := by decide, hc1 := Block86016.hc11106419, hpExp := Block86016.hpExp1106419, ht := by decide },
  { original := ⟨86130, by norm_num⟩, p := 1106419, hp := Block86016.hp1106419, r := 711117, t := 977086, hrt := by decide, hc1 := Block86016.hc11106419, hpExp := Block86016.hpExp1106419, ht := by decide },
  { original := ⟨86131, by norm_num⟩, p := 1106423, hp := Block86016.hp1106423, r := 1004382, t := 339420, hrt := by decide, hc1 := Block86016.hc11106423, hpExp := Block86016.hpExp1106423, ht := by decide },
  { original := ⟨86132, by norm_num⟩, p := 1106447, hp := Block86016.hp1106447, r := 327883, t := 762638, hrt := by decide, hc1 := Block86016.hc11106447, hpExp := Block86016.hpExp1106447, ht := by decide },
  { original := ⟨86133, by norm_num⟩, p := 1106447, hp := Block86016.hp1106447, r := 491882, t := 485390, hrt := by decide, hc1 := Block86016.hc11106447, hpExp := Block86016.hpExp1106447, ht := by decide },
  { original := ⟨86134, by norm_num⟩, p := 1106447, hp := Block86016.hp1106447, r := 876116, t := 964866, hrt := by decide, hc1 := Block86016.hc11106447, hpExp := Block86016.hpExp1106447, ht := by decide },
  { original := ⟨86135, by norm_num⟩, p := 1106477, hp := Block86016.hp1106477, r := 670695, t := 119701, hrt := by decide, hc1 := Block86016.hc11106477, hpExp := Block86016.hpExp1106477, ht := by decide },
  { original := ⟨86136, by norm_num⟩, p := 1106477, hp := Block86016.hp1106477, r := 783248, t := 1017462, hrt := by decide, hc1 := Block86016.hc11106477, hpExp := Block86016.hpExp1106477, ht := by decide },
  { original := ⟨86137, by norm_num⟩, p := 1106477, hp := Block86016.hp1106477, r := 1067123, t := 1075791, hrt := by decide, hc1 := Block86016.hc11106477, hpExp := Block86016.hpExp1106477, ht := by decide },
  { original := ⟨86138, by norm_num⟩, p := 1106491, hp := Block86016.hp1106491, r := 251222, t := 782075, hrt := by decide, hc1 := Block86016.hc11106491, hpExp := Block86016.hpExp1106491, ht := by decide },
  { original := ⟨86139, by norm_num⟩, p := 1106491, hp := Block86016.hp1106491, r := 335449, t := 464496, hrt := by decide, hc1 := Block86016.hc11106491, hpExp := Block86016.hpExp1106491, ht := by decide },
  { original := ⟨86140, by norm_num⟩, p := 1106491, hp := Block86016.hp1106491, r := 752483, t := 966411, hrt := by decide, hc1 := Block86016.hc11106491, hpExp := Block86016.hpExp1106491, ht := by decide },
  { original := ⟨86141, by norm_num⟩, p := 1106527, hp := Block86016.hp1106527, r := 46793, t := 967819, hrt := by decide, hc1 := Block86016.hc11106527, hpExp := Block86016.hpExp1106527, ht := by decide },
  { original := ⟨86142, by norm_num⟩, p := 1106527, hp := Block86016.hp1106527, r := 762614, t := 142799, hrt := by decide, hc1 := Block86016.hc11106527, hpExp := Block86016.hpExp1106527, ht := by decide },
  { original := ⟨86143, by norm_num⟩, p := 1106527, hp := Block86016.hp1106527, r := 831035, t := 1102436, hrt := by decide, hc1 := Block86016.hc11106527, hpExp := Block86016.hpExp1106527, ht := by decide },
  { original := ⟨86144, by norm_num⟩, p := 1106531, hp := Block86016.hp1106531, r := 885743, t := 970568, hrt := by decide, hc1 := Block86016.hc11106531, hpExp := Block86016.hpExp1106531, ht := by decide },
  { original := ⟨86145, by norm_num⟩, p := 1106543, hp := Block86016.hp1106543, r := 866185, t := 401011, hrt := by decide, hc1 := Block86016.hc11106543, hpExp := Block86016.hpExp1106543, ht := by decide },
  { original := ⟨86146, by norm_num⟩, p := 1106563, hp := Block86016.hp1106563, r := 843607, t := 750265, hrt := by decide, hc1 := Block86016.hc11106563, hpExp := Block86016.hpExp1106563, ht := by decide },
  { original := ⟨86147, by norm_num⟩, p := 1106569, hp := Block86016.hp1106569, r := 447614, t := 1051320, hrt := by decide, hc1 := Block86016.hc11106569, hpExp := Block86016.hpExp1106569, ht := by decide },
  { original := ⟨86148, by norm_num⟩, p := 1106569, hp := Block86016.hp1106569, r := 876648, t := 789885, hrt := by decide, hc1 := Block86016.hc11106569, hpExp := Block86016.hpExp1106569, ht := by decide },
  { original := ⟨86149, by norm_num⟩, p := 1106569, hp := Block86016.hp1106569, r := 1060492, t := 371933, hrt := by decide, hc1 := Block86016.hc11106569, hpExp := Block86016.hpExp1106569, ht := by decide },
  { original := ⟨86150, by norm_num⟩, p := 1106593, hp := Block86016.hp1106593, r := 632299, t := 594074, hrt := by decide, hc1 := Block86016.hc11106593, hpExp := Block86016.hpExp1106593, ht := by decide },
  { original := ⟨86151, by norm_num⟩, p := 1106621, hp := Block86016.hp1106621, r := 198652, t := 465613, hrt := by decide, hc1 := Block86016.hc11106621, hpExp := Block86016.hpExp1106621, ht := by decide },
  { original := ⟨86152, by norm_num⟩, p := 1106621, hp := Block86016.hp1106621, r := 429211, t := 581957, hrt := by decide, hc1 := Block86016.hc11106621, hpExp := Block86016.hpExp1106621, ht := by decide },
  { original := ⟨86153, by norm_num⟩, p := 1106621, hp := Block86016.hp1106621, r := 763156, t := 59051, hrt := by decide, hc1 := Block86016.hc11106621, hpExp := Block86016.hpExp1106621, ht := by decide },
  { original := ⟨86154, by norm_num⟩, p := 1106627, hp := Block86016.hp1106627, r := 1049580, t := 493184, hrt := by decide, hc1 := Block86016.hc11106627, hpExp := Block86016.hpExp1106627, ht := by decide },
  { original := ⟨86155, by norm_num⟩, p := 1106653, hp := Block86016.hp1106653, r := 554339, t := 132496, hrt := by decide, hc1 := Block86016.hc11106653, hpExp := Block86016.hpExp1106653, ht := by decide },
  { original := ⟨86156, by norm_num⟩, p := 1106671, hp := Block86016.hp1106671, r := 854646, t := 838584, hrt := by decide, hc1 := Block86016.hc11106671, hpExp := Block86016.hpExp1106671, ht := by decide },
  { original := ⟨86157, by norm_num⟩, p := 1106687, hp := Block86016.hp1106687, r := 642843, t := 523755, hrt := by decide, hc1 := Block86016.hc11106687, hpExp := Block86016.hpExp1106687, ht := by decide },
  { original := ⟨86158, by norm_num⟩, p := 1106687, hp := Block86016.hp1106687, r := 691459, t := 603660, hrt := by decide, hc1 := Block86016.hc11106687, hpExp := Block86016.hpExp1106687, ht := by decide },
  { original := ⟨86159, by norm_num⟩, p := 1106687, hp := Block86016.hp1106687, r := 938960, t := 1085959, hrt := by decide, hc1 := Block86016.hc11106687, hpExp := Block86016.hpExp1106687, ht := by decide },
  { original := ⟨86160, by norm_num⟩, p := 1106689, hp := Block86016.hp1106689, r := 210845, t := 376936, hrt := by decide, hc1 := Block86016.hc11106689, hpExp := Block86016.hpExp1106689, ht := by decide },
  { original := ⟨86161, by norm_num⟩, p := 1106689, hp := Block86016.hp1106689, r := 827033, t := 387077, hrt := by decide, hc1 := Block86016.hc11106689, hpExp := Block86016.hpExp1106689, ht := by decide },
  { original := ⟨86162, by norm_num⟩, p := 1106689, hp := Block86016.hp1106689, r := 902571, t := 342676, hrt := by decide, hc1 := Block86016.hc11106689, hpExp := Block86016.hpExp1106689, ht := by decide },
  { original := ⟨86163, by norm_num⟩, p := 1106741, hp := Block86016.hp1106741, r := 86620, t := 496991, hrt := by decide, hc1 := Block86016.hc11106741, hpExp := Block86016.hpExp1106741, ht := by decide },
  { original := ⟨86164, by norm_num⟩, p := 1106761, hp := Block86016.hp1106761, r := 313353, t := 20081, hrt := by decide, hc1 := Block86016.hc11106761, hpExp := Block86016.hpExp1106761, ht := by decide },
  { original := ⟨86165, by norm_num⟩, p := 1106767, hp := Block86016.hp1106767, r := 870360, t := 268779, hrt := by decide, hc1 := Block86016.hc11106767, hpExp := Block86016.hpExp1106767, ht := by decide },
  { original := ⟨86166, by norm_num⟩, p := 1106771, hp := Block86016.hp1106771, r := 447990, t := 827863, hrt := by decide, hc1 := Block86016.hc11106771, hpExp := Block86016.hpExp1106771, ht := by decide },
  { original := ⟨86167, by norm_num⟩, p := 1106779, hp := Block86016.hp1106779, r := 719023, t := 403008, hrt := by decide, hc1 := Block86016.hc11106779, hpExp := Block86016.hpExp1106779, ht := by decide },
  { original := ⟨86168, by norm_num⟩, p := 1106789, hp := Block86016.hp1106789, r := 250023, t := 550507, hrt := by decide, hc1 := Block86016.hc11106789, hpExp := Block86016.hpExp1106789, ht := by decide },
  { original := ⟨86169, by norm_num⟩, p := 1106801, hp := Block86016.hp1106801, r := 889162, t := 826131, hrt := by decide, hc1 := Block86016.hc11106801, hpExp := Block86016.hpExp1106801, ht := by decide },
  { original := ⟨86170, by norm_num⟩, p := 1106821, hp := Block86016.hp1106821, r := 18274, t := 865749, hrt := by decide, hc1 := Block86016.hc11106821, hpExp := Block86016.hpExp1106821, ht := by decide },
  { original := ⟨86171, by norm_num⟩, p := 1106827, hp := Block86016.hp1106827, r := 377662, t := 744781, hrt := by decide, hc1 := Block86016.hc11106827, hpExp := Block86016.hpExp1106827, ht := by decide },
  { original := ⟨86172, by norm_num⟩, p := 1106851, hp := Block86016.hp1106851, r := 1090826, t := 619543, hrt := by decide, hc1 := Block86016.hc11106851, hpExp := Block86016.hpExp1106851, ht := by decide },
  { original := ⟨86173, by norm_num⟩, p := 1106881, hp := Block86016.hp1106881, r := 995266, t := 975938, hrt := by decide, hc1 := Block86016.hc11106881, hpExp := Block86016.hpExp1106881, ht := by decide },
  { original := ⟨86174, by norm_num⟩, p := 1106891, hp := Block86016.hp1106891, r := 439470, t := 446346, hrt := by decide, hc1 := Block86016.hc11106891, hpExp := Block86016.hpExp1106891, ht := by decide },
  { original := ⟨86175, by norm_num⟩, p := 1106909, hp := Block86016.hp1106909, r := 52850, t := 611072, hrt := by decide, hc1 := Block86016.hc11106909, hpExp := Block86016.hpExp1106909, ht := by decide },
  { original := ⟨86176, by norm_num⟩, p := 1106909, hp := Block86016.hp1106909, r := 221909, t := 328271, hrt := by decide, hc1 := Block86016.hc11106909, hpExp := Block86016.hpExp1106909, ht := by decide },
  { original := ⟨86177, by norm_num⟩, p := 1106909, hp := Block86016.hp1106909, r := 455563, t := 167566, hrt := by decide, hc1 := Block86016.hc11106909, hpExp := Block86016.hpExp1106909, ht := by decide },
  { original := ⟨86178, by norm_num⟩, p := 1106923, hp := Block86016.hp1106923, r := 158748, t := 759077, hrt := by decide, hc1 := Block86016.hc11106923, hpExp := Block86016.hpExp1106923, ht := by decide },
  { original := ⟨86179, by norm_num⟩, p := 1106939, hp := Block86016.hp1106939, r := 344998, t := 144790, hrt := by decide, hc1 := Block86016.hc11106939, hpExp := Block86016.hpExp1106939, ht := by decide },
  { original := ⟨86180, by norm_num⟩, p := 1106957, hp := Block86016.hp1106957, r := 940764, t := 393408, hrt := by decide, hc1 := Block86016.hc11106957, hpExp := Block86016.hpExp1106957, ht := by decide },
  { original := ⟨86181, by norm_num⟩, p := 1106977, hp := Block86016.hp1106977, r := 680931, t := 639251, hrt := by decide, hc1 := Block86016.hc11106977, hpExp := Block86016.hpExp1106977, ht := by decide },
  { original := ⟨86182, by norm_num⟩, p := 1106993, hp := Block86016.hp1106993, r := 497787, t := 341194, hrt := by decide, hc1 := Block86016.hc11106993, hpExp := Block86016.hpExp1106993, ht := by decide },
  { original := ⟨86183, by norm_num⟩, p := 1106999, hp := Block86016.hp1106999, r := 426929, t := 32187, hrt := by decide, hc1 := Block86016.hc11106999, hpExp := Block86016.hpExp1106999, ht := by decide },
  { original := ⟨86184, by norm_num⟩, p := 1107019, hp := Block86016.hp1107019, r := 459269, t := 957070, hrt := by decide, hc1 := Block86016.hc11107019, hpExp := Block86016.hpExp1107019, ht := by decide },
  { original := ⟨86185, by norm_num⟩, p := 1107031, hp := Block86016.hp1107031, r := 632940, t := 890787, hrt := by decide, hc1 := Block86016.hc11107031, hpExp := Block86016.hpExp1107031, ht := by decide },
  { original := ⟨86186, by norm_num⟩, p := 1107047, hp := Block86016.hp1107047, r := 862345, t := 545349, hrt := by decide, hc1 := Block86016.hc11107047, hpExp := Block86016.hpExp1107047, ht := by decide },
  { original := ⟨86187, by norm_num⟩, p := 1107049, hp := Block86016.hp1107049, r := 453598, t := 494772, hrt := by decide, hc1 := Block86016.hc11107049, hpExp := Block86016.hpExp1107049, ht := by decide },
  { original := ⟨86188, by norm_num⟩, p := 1107083, hp := Block86016.hp1107083, r := 1025024, t := 280909, hrt := by decide, hc1 := Block86016.hc11107083, hpExp := Block86016.hpExp1107083, ht := by decide },
  { original := ⟨86189, by norm_num⟩, p := 1107101, hp := Block86016.hp1107101, r := 457008, t := 184692, hrt := by decide, hc1 := Block86016.hc11107101, hpExp := Block86016.hpExp1107101, ht := by decide },
  { original := ⟨86190, by norm_num⟩, p := 1107107, hp := Block86016.hp1107107, r := 105793, t := 891193, hrt := by decide, hc1 := Block86016.hc11107107, hpExp := Block86016.hpExp1107107, ht := by decide },
  { original := ⟨86191, by norm_num⟩, p := 1107109, hp := Block86016.hp1107109, r := 30253, t := 817117, hrt := by decide, hc1 := Block86016.hc11107109, hpExp := Block86016.hpExp1107109, ht := by decide },
  { original := ⟨86192, by norm_num⟩, p := 1107157, hp := Block86016.hp1107157, r := 153549, t := 831615, hrt := by decide, hc1 := Block86016.hc11107157, hpExp := Block86016.hpExp1107157, ht := by decide },
  { original := ⟨86193, by norm_num⟩, p := 1107157, hp := Block86016.hp1107157, r := 306143, t := 824760, hrt := by decide, hc1 := Block86016.hc11107157, hpExp := Block86016.hpExp1107157, ht := by decide },
  { original := ⟨86194, by norm_num⟩, p := 1107157, hp := Block86016.hp1107157, r := 670774, t := 557939, hrt := by decide, hc1 := Block86016.hc11107157, hpExp := Block86016.hpExp1107157, ht := by decide },
  { original := ⟨86195, by norm_num⟩, p := 1107203, hp := Block86016.hp1107203, r := 608067, t := 989554, hrt := by decide, hc1 := Block86016.hc11107203, hpExp := Block86016.hpExp1107203, ht := by decide },
  { original := ⟨86196, by norm_num⟩, p := 1107203, hp := Block86016.hp1107203, r := 653685, t := 24237, hrt := by decide, hc1 := Block86016.hc11107203, hpExp := Block86016.hpExp1107203, ht := by decide },
  { original := ⟨86197, by norm_num⟩, p := 1107203, hp := Block86016.hp1107203, r := 724588, t := 93412, hrt := by decide, hc1 := Block86016.hc11107203, hpExp := Block86016.hpExp1107203, ht := by decide },
  { original := ⟨86198, by norm_num⟩, p := 1107217, hp := Block86016.hp1107217, r := 870520, t := 540158, hrt := by decide, hc1 := Block86016.hc11107217, hpExp := Block86016.hpExp1107217, ht := by decide },
  { original := ⟨86199, by norm_num⟩, p := 1107269, hp := Block86016.hp1107269, r := 33430, t := 222703, hrt := by decide, hc1 := Block86016.hc11107269, hpExp := Block86016.hpExp1107269, ht := by decide },
  { original := ⟨86200, by norm_num⟩, p := 1107269, hp := Block86016.hp1107269, r := 96829, t := 725090, hrt := by decide, hc1 := Block86016.hc11107269, hpExp := Block86016.hpExp1107269, ht := by decide },
  { original := ⟨86201, by norm_num⟩, p := 1107269, hp := Block86016.hp1107269, r := 163731, t := 159476, hrt := by decide, hc1 := Block86016.hc11107269, hpExp := Block86016.hpExp1107269, ht := by decide },
  { original := ⟨86202, by norm_num⟩, p := 1107319, hp := Block86016.hp1107319, r := 254013, t := 373211, hrt := by decide, hc1 := Block86016.hc11107319, hpExp := Block86016.hpExp1107319, ht := by decide },
  { original := ⟨86203, by norm_num⟩, p := 1107319, hp := Block86016.hp1107319, r := 472442, t := 544316, hrt := by decide, hc1 := Block86016.hc11107319, hpExp := Block86016.hpExp1107319, ht := by decide },
  { original := ⟨86204, by norm_num⟩, p := 1107319, hp := Block86016.hp1107319, r := 768522, t := 189792, hrt := by decide, hc1 := Block86016.hc11107319, hpExp := Block86016.hpExp1107319, ht := by decide },
  { original := ⟨86205, by norm_num⟩, p := 1107341, hp := Block86016.hp1107341, r := 1084042, t := 678109, hrt := by decide, hc1 := Block86016.hc11107341, hpExp := Block86016.hpExp1107341, ht := by decide },
  { original := ⟨86206, by norm_num⟩, p := 1107383, hp := Block86016.hp1107383, r := 651345, t := 29343, hrt := by decide, hc1 := Block86016.hc11107383, hpExp := Block86016.hpExp1107383, ht := by decide },
  { original := ⟨86207, by norm_num⟩, p := 1107389, hp := Block86016.hp1107389, r := 97635, t := 894142, hrt := by decide, hc1 := Block86016.hc11107389, hpExp := Block86016.hpExp1107389, ht := by decide },
  { original := ⟨86208, by norm_num⟩, p := 1107401, hp := Block86016.hp1107401, r := 894139, t := 670091, hrt := by decide, hc1 := Block86016.hc11107401, hpExp := Block86016.hpExp1107401, ht := by decide },
  { original := ⟨86209, by norm_num⟩, p := 1107409, hp := Block86016.hp1107409, r := 716321, t := 846415, hrt := by decide, hc1 := Block86016.hc11107409, hpExp := Block86016.hpExp1107409, ht := by decide },
  { original := ⟨86210, by norm_num⟩, p := 1107419, hp := Block86016.hp1107419, r := 449588, t := 561397, hrt := by decide, hc1 := Block86016.hc11107419, hpExp := Block86016.hpExp1107419, ht := by decide },
  { original := ⟨86211, by norm_num⟩, p := 1107439, hp := Block86016.hp1107439, r := 434506, t := 1057122, hrt := by decide, hc1 := Block86016.hc11107439, hpExp := Block86016.hpExp1107439, ht := by decide },
  { original := ⟨86212, by norm_num⟩, p := 1107439, hp := Block86016.hp1107439, r := 994130, t := 733749, hrt := by decide, hc1 := Block86016.hc11107439, hpExp := Block86016.hpExp1107439, ht := by decide },
  { original := ⟨86213, by norm_num⟩, p := 1107439, hp := Block86016.hp1107439, r := 1035491, t := 424007, hrt := by decide, hc1 := Block86016.hc11107439, hpExp := Block86016.hpExp1107439, ht := by decide },
  { original := ⟨86214, by norm_num⟩, p := 1107467, hp := Block86016.hp1107467, r := 34835, t := 620229, hrt := by decide, hc1 := Block86016.hc11107467, hpExp := Block86016.hpExp1107467, ht := by decide },
  { original := ⟨86215, by norm_num⟩, p := 1107497, hp := Block86016.hp1107497, r := 543098, t := 564810, hrt := by decide, hc1 := Block86016.hc11107497, hpExp := Block86016.hpExp1107497, ht := by decide },
  { original := ⟨86216, by norm_num⟩, p := 1107503, hp := Block86016.hp1107503, r := 146555, t := 479787, hrt := by decide, hc1 := Block86016.hc11107503, hpExp := Block86016.hpExp1107503, ht := by decide },
  { original := ⟨86217, by norm_num⟩, p := 1107569, hp := Block86016.hp1107569, r := 901831, t := 627580, hrt := by decide, hc1 := Block86016.hc11107569, hpExp := Block86016.hpExp1107569, ht := by decide },
  { original := ⟨86218, by norm_num⟩, p := 1107571, hp := Block86016.hp1107571, r := 644708, t := 242915, hrt := by decide, hc1 := Block86016.hc11107571, hpExp := Block86016.hpExp1107571, ht := by decide },
  { original := ⟨86219, by norm_num⟩, p := 1107583, hp := Block86016.hp1107583, r := 7173, t := 60549, hrt := by decide, hc1 := Block86016.hc11107583, hpExp := Block86016.hpExp1107583, ht := by decide },
  { original := ⟨86220, by norm_num⟩, p := 1107583, hp := Block86016.hp1107583, r := 620099, t := 994092, hrt := by decide, hc1 := Block86016.hc11107583, hpExp := Block86016.hpExp1107583, ht := by decide },
  { original := ⟨86221, by norm_num⟩, p := 1107583, hp := Block86016.hp1107583, r := 995595, t := 52942, hrt := by decide, hc1 := Block86016.hc11107583, hpExp := Block86016.hpExp1107583, ht := by decide },
  { original := ⟨86222, by norm_num⟩, p := 1107593, hp := Block86016.hp1107593, r := 694778, t := 264703, hrt := by decide, hc1 := Block86016.hc11107593, hpExp := Block86016.hpExp1107593, ht := by decide },
  { original := ⟨86223, by norm_num⟩, p := 1107619, hp := Block86016.hp1107619, r := 231327, t := 173293, hrt := by decide, hc1 := Block86016.hc11107619, hpExp := Block86016.hpExp1107619, ht := by decide },
  { original := ⟨86224, by norm_num⟩, p := 1107677, hp := Block86016.hp1107677, r := 278154, t := 1105394, hrt := by decide, hc1 := Block86016.hc11107677, hpExp := Block86016.hpExp1107677, ht := by decide },
  { original := ⟨86225, by norm_num⟩, p := 1107677, hp := Block86016.hp1107677, r := 287687, t := 566785, hrt := by decide, hc1 := Block86016.hc11107677, hpExp := Block86016.hpExp1107677, ht := by decide },
  { original := ⟨86226, by norm_num⟩, p := 1107677, hp := Block86016.hp1107677, r := 980521, t := 543175, hrt := by decide, hc1 := Block86016.hc11107677, hpExp := Block86016.hpExp1107677, ht := by decide },
  { original := ⟨86227, by norm_num⟩, p := 1107679, hp := Block86016.hp1107679, r := 794657, t := 224248, hrt := by decide, hc1 := Block86016.hc11107679, hpExp := Block86016.hpExp1107679, ht := by decide },
  { original := ⟨86228, by norm_num⟩, p := 1107721, hp := Block86016.hp1107721, r := 597236, t := 319146, hrt := by decide, hc1 := Block86016.hc11107721, hpExp := Block86016.hpExp1107721, ht := by decide },
  { original := ⟨86229, by norm_num⟩, p := 1107751, hp := Block86016.hp1107751, r := 16199, t := 484541, hrt := by decide, hc1 := Block86016.hc11107751, hpExp := Block86016.hpExp1107751, ht := by decide },
  { original := ⟨86230, by norm_num⟩, p := 1107763, hp := Block86016.hp1107763, r := 388093, t := 744439, hrt := by decide, hc1 := Block86016.hc11107763, hpExp := Block86016.hpExp1107763, ht := by decide },
  { original := ⟨86231, by norm_num⟩, p := 1107773, hp := Block86016.hp1107773, r := 120550, t := 713635, hrt := by decide, hc1 := Block86016.hc11107773, hpExp := Block86016.hpExp1107773, ht := by decide },
  { original := ⟨86232, by norm_num⟩, p := 1107787, hp := Block86016.hp1107787, r := 559313, t := 184216, hrt := by decide, hc1 := Block86016.hc11107787, hpExp := Block86016.hpExp1107787, ht := by decide },
  { original := ⟨86233, by norm_num⟩, p := 1107797, hp := Block86016.hp1107797, r := 634731, t := 15476, hrt := by decide, hc1 := Block86016.hc11107797, hpExp := Block86016.hpExp1107797, ht := by decide },
  { original := ⟨86234, by norm_num⟩, p := 1107811, hp := Block86016.hp1107811, r := 1028900, t := 789871, hrt := by decide, hc1 := Block86016.hc11107811, hpExp := Block86016.hpExp1107811, ht := by decide },
  { original := ⟨86235, by norm_num⟩, p := 1107823, hp := Block86016.hp1107823, r := 40341, t := 956882, hrt := by decide, hc1 := Block86016.hc11107823, hpExp := Block86016.hpExp1107823, ht := by decide },
  { original := ⟨86236, by norm_num⟩, p := 1107851, hp := Block86016.hp1107851, r := 410961, t := 323573, hrt := by decide, hc1 := Block86016.hc11107851, hpExp := Block86016.hpExp1107851, ht := by decide },
  { original := ⟨86237, by norm_num⟩, p := 1107853, hp := Block86016.hp1107853, r := 1893, t := 256450, hrt := by decide, hc1 := Block86016.hc11107853, hpExp := Block86016.hpExp1107853, ht := by decide },
  { original := ⟨86238, by norm_num⟩, p := 1107881, hp := Block86016.hp1107881, r := 34608, t := 587209, hrt := by decide, hc1 := Block86016.hc11107881, hpExp := Block86016.hpExp1107881, ht := by decide },
  { original := ⟨86239, by norm_num⟩, p := 1107881, hp := Block86016.hp1107881, r := 259456, t := 1091957, hrt := by decide, hc1 := Block86016.hc11107881, hpExp := Block86016.hpExp1107881, ht := by decide },
  { original := ⟨86240, by norm_num⟩, p := 1107881, hp := Block86016.hp1107881, r := 986992, t := 536596, hrt := by decide, hc1 := Block86016.hc11107881, hpExp := Block86016.hpExp1107881, ht := by decide },
  { original := ⟨86241, by norm_num⟩, p := 1107893, hp := Block86016.hp1107893, r := 376672, t := 690420, hrt := by decide, hc1 := Block86016.hc11107893, hpExp := Block86016.hpExp1107893, ht := by decide },
  { original := ⟨86242, by norm_num⟩, p := 1107913, hp := Block86016.hp1107913, r := 217617, t := 1105359, hrt := by decide, hc1 := Block86016.hc11107913, hpExp := Block86016.hpExp1107913, ht := by decide },
  { original := ⟨86243, by norm_num⟩, p := 1107913, hp := Block86016.hp1107913, r := 791948, t := 489062, hrt := by decide, hc1 := Block86016.hc11107913, hpExp := Block86016.hpExp1107913, ht := by decide },
  { original := ⟨86244, by norm_num⟩, p := 1107913, hp := Block86016.hp1107913, r := 831450, t := 621405, hrt := by decide, hc1 := Block86016.hc11107913, hpExp := Block86016.hpExp1107913, ht := by decide },
  { original := ⟨86245, by norm_num⟩, p := 1107917, hp := Block86016.hp1107917, r := 262525, t := 656430, hrt := by decide, hc1 := Block86016.hc11107917, hpExp := Block86016.hpExp1107917, ht := by decide },
  { original := ⟨86246, by norm_num⟩, p := 1107917, hp := Block86016.hp1107917, r := 495469, t := 703937, hrt := by decide, hc1 := Block86016.hc11107917, hpExp := Block86016.hpExp1107917, ht := by decide },
  { original := ⟨86247, by norm_num⟩, p := 1107917, hp := Block86016.hp1107917, r := 744184, t := 855467, hrt := by decide, hc1 := Block86016.hc11107917, hpExp := Block86016.hpExp1107917, ht := by decide },
  { original := ⟨86248, by norm_num⟩, p := 1107923, hp := Block86016.hp1107923, r := 983247, t := 1062175, hrt := by decide, hc1 := Block86016.hc11107923, hpExp := Block86016.hpExp1107923, ht := by decide },
  { original := ⟨86249, by norm_num⟩, p := 1107937, hp := Block86016.hp1107937, r := 333149, t := 146708, hrt := by decide, hc1 := Block86016.hc11107937, hpExp := Block86016.hpExp1107937, ht := by decide },
  { original := ⟨86250, by norm_num⟩, p := 1107989, hp := Block86016.hp1107989, r := 489588, t := 1020949, hrt := by decide, hc1 := Block86016.hc11107989, hpExp := Block86016.hpExp1107989, ht := by decide },
  { original := ⟨86251, by norm_num⟩, p := 1108001, hp := Block86016.hp1108001, r := 712855, t := 17108, hrt := by decide, hc1 := Block86016.hc11108001, hpExp := Block86016.hpExp1108001, ht := by decide },
  { original := ⟨86252, by norm_num⟩, p := 1108007, hp := Block86016.hp1108007, r := 245185, t := 472209, hrt := by decide, hc1 := Block86016.hc11108007, hpExp := Block86016.hpExp1108007, ht := by decide },
  { original := ⟨86253, by norm_num⟩, p := 1108007, hp := Block86016.hp1108007, r := 368512, t := 169310, hrt := by decide, hc1 := Block86016.hc11108007, hpExp := Block86016.hpExp1108007, ht := by decide },
  { original := ⟨86254, by norm_num⟩, p := 1108007, hp := Block86016.hp1108007, r := 1057679, t := 466488, hrt := by decide, hc1 := Block86016.hc11108007, hpExp := Block86016.hpExp1108007, ht := by decide },
  { original := ⟨86255, by norm_num⟩, p := 1108021, hp := Block86016.hp1108021, r := 858689, t := 999888, hrt := by decide, hc1 := Block86016.hc11108021, hpExp := Block86016.hpExp1108021, ht := by decide },
  { original := ⟨86256, by norm_num⟩, p := 1108049, hp := Block86016.hp1108049, r := 566767, t := 653917, hrt := by decide, hc1 := Block86016.hc11108049, hpExp := Block86016.hpExp1108049, ht := by decide },
  { original := ⟨86257, by norm_num⟩, p := 1108069, hp := Block86016.hp1108069, r := 317571, t := 978746, hrt := by decide, hc1 := Block86016.hc11108069, hpExp := Block86016.hpExp1108069, ht := by decide },
  { original := ⟨86258, by norm_num⟩, p := 1108073, hp := Block86016.hp1108073, r := 678974, t := 603957, hrt := by decide, hc1 := Block86016.hc11108073, hpExp := Block86016.hpExp1108073, ht := by decide },
  { original := ⟨86259, by norm_num⟩, p := 1108123, hp := Block86016.hp1108123, r := 562417, t := 37967, hrt := by decide, hc1 := Block86016.hc11108123, hpExp := Block86016.hpExp1108123, ht := by decide },
  { original := ⟨86260, by norm_num⟩, p := 1108127, hp := Block86016.hp1108127, r := 430670, t := 222353, hrt := by decide, hc1 := Block86016.hc11108127, hpExp := Block86016.hpExp1108127, ht := by decide },
  { original := ⟨86261, by norm_num⟩, p := 1108169, hp := Block86016.hp1108169, r := 55256, t := 951575, hrt := by decide, hc1 := Block86016.hc11108169, hpExp := Block86016.hpExp1108169, ht := by decide },
  { original := ⟨86262, by norm_num⟩, p := 1108171, hp := Block86016.hp1108171, r := 470070, t := 33553, hrt := by decide, hc1 := Block86016.hc11108171, hpExp := Block86016.hpExp1108171, ht := by decide },
  { original := ⟨86263, by norm_num⟩, p := 1108171, hp := Block86016.hp1108171, r := 633091, t := 210083, hrt := by decide, hc1 := Block86016.hc11108171, hpExp := Block86016.hpExp1108171, ht := by decide },
  { original := ⟨86264, by norm_num⟩, p := 1108171, hp := Block86016.hp1108171, r := 1011332, t := 864535, hrt := by decide, hc1 := Block86016.hc11108171, hpExp := Block86016.hpExp1108171, ht := by decide },
  { original := ⟨86265, by norm_num⟩, p := 1108181, hp := Block86016.hp1108181, r := 336693, t := 485795, hrt := by decide, hc1 := Block86016.hc11108181, hpExp := Block86016.hpExp1108181, ht := by decide },
  { original := ⟨86266, by norm_num⟩, p := 1108223, hp := Block86016.hp1108223, r := 52470, t := 928887, hrt := by decide, hc1 := Block86016.hc11108223, hpExp := Block86016.hpExp1108223, ht := by decide },
  { original := ⟨86267, by norm_num⟩, p := 1108241, hp := Block86016.hp1108241, r := 148697, t := 267566, hrt := by decide, hc1 := Block86016.hc11108241, hpExp := Block86016.hpExp1108241, ht := by decide },
  { original := ⟨86268, by norm_num⟩, p := 1108241, hp := Block86016.hp1108241, r := 285122, t := 1104242, hrt := by decide, hc1 := Block86016.hc11108241, hpExp := Block86016.hpExp1108241, ht := by decide },
  { original := ⟨86269, by norm_num⟩, p := 1108241, hp := Block86016.hp1108241, r := 423682, t := 844674, hrt := by decide, hc1 := Block86016.hc11108241, hpExp := Block86016.hpExp1108241, ht := by decide },
  { original := ⟨86270, by norm_num⟩, p := 1108253, hp := Block86016.hp1108253, r := 814508, t := 162375, hrt := by decide, hc1 := Block86016.hc11108253, hpExp := Block86016.hpExp1108253, ht := by decide },
  { original := ⟨86271, by norm_num⟩, p := 1108267, hp := Block86016.hp1108267, r := 252133, t := 1042606, hrt := by decide, hc1 := Block86016.hc11108267, hpExp := Block86016.hpExp1108267, ht := by decide },
  { original := ⟨86272, by norm_num⟩, p := 1108313, hp := Block86016.hp1108313, r := 991355, t := 659614, hrt := by decide, hc1 := Block86016.hc11108313, hpExp := Block86016.hpExp1108313, ht := by decide },
  { original := ⟨86273, by norm_num⟩, p := 1108321, hp := Block86016.hp1108321, r := 10499, t := 358065, hrt := by decide, hc1 := Block86016.hc11108321, hpExp := Block86016.hpExp1108321, ht := by decide },
  { original := ⟨86274, by norm_num⟩, p := 1108321, hp := Block86016.hp1108321, r := 441645, t := 395059, hrt := by decide, hc1 := Block86016.hc11108321, hpExp := Block86016.hpExp1108321, ht := by decide },
  { original := ⟨86275, by norm_num⟩, p := 1108321, hp := Block86016.hp1108321, r := 581836, t := 355197, hrt := by decide, hc1 := Block86016.hc11108321, hpExp := Block86016.hpExp1108321, ht := by decide },
  { original := ⟨86276, by norm_num⟩, p := 1108337, hp := Block86016.hp1108337, r := 791542, t := 509428, hrt := by decide, hc1 := Block86016.hc11108337, hpExp := Block86016.hpExp1108337, ht := by decide },
  { original := ⟨86277, by norm_num⟩, p := 1108357, hp := Block86016.hp1108357, r := 554896, t := 1095262, hrt := by decide, hc1 := Block86016.hc11108357, hpExp := Block86016.hpExp1108357, ht := by decide },
  { original := ⟨86278, by norm_num⟩, p := 1108361, hp := Block86016.hp1108361, r := 410381, t := 91873, hrt := by decide, hc1 := Block86016.hc11108361, hpExp := Block86016.hpExp1108361, ht := by decide },
  { original := ⟨86279, by norm_num⟩, p := 1108363, hp := Block86016.hp1108363, r := 209487, t := 166272, hrt := by decide, hc1 := Block86016.hc11108363, hpExp := Block86016.hpExp1108363, ht := by decide },
  { original := ⟨86280, by norm_num⟩, p := 1108369, hp := Block86016.hp1108369, r := 1040031, t := 441310, hrt := by decide, hc1 := Block86016.hc11108369, hpExp := Block86016.hpExp1108369, ht := by decide },
  { original := ⟨86281, by norm_num⟩, p := 1108397, hp := Block86016.hp1108397, r := 452657, t := 602835, hrt := by decide, hc1 := Block86016.hc11108397, hpExp := Block86016.hpExp1108397, ht := by decide },
  { original := ⟨86282, by norm_num⟩, p := 1108453, hp := Block86016.hp1108453, r := 192442, t := 325397, hrt := by decide, hc1 := Block86016.hc11108453, hpExp := Block86016.hpExp1108453, ht := by decide },
  { original := ⟨86283, by norm_num⟩, p := 1108463, hp := Block86016.hp1108463, r := 900902, t := 492766, hrt := by decide, hc1 := Block86016.hc11108463, hpExp := Block86016.hpExp1108463, ht := by decide },
  { original := ⟨86284, by norm_num⟩, p := 1108469, hp := Block86016.hp1108469, r := 493413, t := 992449, hrt := by decide, hc1 := Block86016.hc11108469, hpExp := Block86016.hpExp1108469, ht := by decide },
  { original := ⟨86285, by norm_num⟩, p := 1108469, hp := Block86016.hp1108469, r := 516269, t := 410046, hrt := by decide, hc1 := Block86016.hc11108469, hpExp := Block86016.hpExp1108469, ht := by decide },
  { original := ⟨86286, by norm_num⟩, p := 1108469, hp := Block86016.hp1108469, r := 896996, t := 814443, hrt := by decide, hc1 := Block86016.hc11108469, hpExp := Block86016.hpExp1108469, ht := by decide },
  { original := ⟨86287, by norm_num⟩, p := 1108477, hp := Block86016.hp1108477, r := 272239, t := 292894, hrt := by decide, hc1 := Block86016.hc11108477, hpExp := Block86016.hpExp1108477, ht := by decide },
  { original := ⟨86288, by norm_num⟩, p := 1108487, hp := Block86016.hp1108487, r := 972874, t := 330216, hrt := by decide, hc1 := Block86016.hc11108487, hpExp := Block86016.hpExp1108487, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime86016 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert86016 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert86016_original : CertSeq 86016 cert86016 := by intro i; fin_cases i <;> rfl

theorem cert86016_rawRoot (i : Fin 256) : rawEval (cert86016 i).p (cert86016 i).r = 0 := by
  exact cert_rawRoot (cert86016 i)

@[simp] theorem prime86016_absNorm (i : Fin 256) :
    (prime86016 i).asIdeal.absNorm = (cert86016 i).p := by
  simp [prime86016]

@[simp] theorem prime86016_inertiaDeg (i : Fin 256) :
    (prime86016 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime86016]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert86016_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert86016_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime86016_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime86016_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
