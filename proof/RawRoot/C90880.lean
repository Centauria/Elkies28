import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block90880
theorem hp1174021 : Nat.Prime 1174021 := by norm_num
theorem hc11174021 : (K28Cubic.c1 : ZMod 1174021) ≠ 0 := by decide
theorem hpExp1174021 : ¬ 1174021 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1174021 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1174027 : Nat.Prime 1174027 := by norm_num
theorem hc11174027 : (K28Cubic.c1 : ZMod 1174027) ≠ 0 := by decide
theorem hpExp1174027 : ¬ 1174027 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1174027 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1174031 : Nat.Prime 1174031 := by norm_num
theorem hc11174031 : (K28Cubic.c1 : ZMod 1174031) ≠ 0 := by decide
theorem hpExp1174031 : ¬ 1174031 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1174031 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1174049 : Nat.Prime 1174049 := by norm_num
theorem hc11174049 : (K28Cubic.c1 : ZMod 1174049) ≠ 0 := by decide
theorem hpExp1174049 : ¬ 1174049 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1174049 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1174073 : Nat.Prime 1174073 := by norm_num
theorem hc11174073 : (K28Cubic.c1 : ZMod 1174073) ≠ 0 := by decide
theorem hpExp1174073 : ¬ 1174073 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1174073 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1174079 : Nat.Prime 1174079 := by norm_num
theorem hc11174079 : (K28Cubic.c1 : ZMod 1174079) ≠ 0 := by decide
theorem hpExp1174079 : ¬ 1174079 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1174079 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1174093 : Nat.Prime 1174093 := by norm_num
theorem hc11174093 : (K28Cubic.c1 : ZMod 1174093) ≠ 0 := by decide
theorem hpExp1174093 : ¬ 1174093 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1174093 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1174099 : Nat.Prime 1174099 := by norm_num
theorem hc11174099 : (K28Cubic.c1 : ZMod 1174099) ≠ 0 := by decide
theorem hpExp1174099 : ¬ 1174099 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1174099 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1174141 : Nat.Prime 1174141 := by norm_num
theorem hc11174141 : (K28Cubic.c1 : ZMod 1174141) ≠ 0 := by decide
theorem hpExp1174141 : ¬ 1174141 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1174141 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1174163 : Nat.Prime 1174163 := by norm_num
theorem hc11174163 : (K28Cubic.c1 : ZMod 1174163) ≠ 0 := by decide
theorem hpExp1174163 : ¬ 1174163 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1174163 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1174171 : Nat.Prime 1174171 := by norm_num
theorem hc11174171 : (K28Cubic.c1 : ZMod 1174171) ≠ 0 := by decide
theorem hpExp1174171 : ¬ 1174171 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1174171 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1174193 : Nat.Prime 1174193 := by norm_num
theorem hc11174193 : (K28Cubic.c1 : ZMod 1174193) ≠ 0 := by decide
theorem hpExp1174193 : ¬ 1174193 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1174193 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1174213 : Nat.Prime 1174213 := by norm_num
theorem hc11174213 : (K28Cubic.c1 : ZMod 1174213) ≠ 0 := by decide
theorem hpExp1174213 : ¬ 1174213 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1174213 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1174237 : Nat.Prime 1174237 := by norm_num
theorem hc11174237 : (K28Cubic.c1 : ZMod 1174237) ≠ 0 := by decide
theorem hpExp1174237 : ¬ 1174237 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1174237 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1174267 : Nat.Prime 1174267 := by norm_num
theorem hc11174267 : (K28Cubic.c1 : ZMod 1174267) ≠ 0 := by decide
theorem hpExp1174267 : ¬ 1174267 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1174267 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1174273 : Nat.Prime 1174273 := by norm_num
theorem hc11174273 : (K28Cubic.c1 : ZMod 1174273) ≠ 0 := by decide
theorem hpExp1174273 : ¬ 1174273 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1174273 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1174301 : Nat.Prime 1174301 := by norm_num
theorem hc11174301 : (K28Cubic.c1 : ZMod 1174301) ≠ 0 := by decide
theorem hpExp1174301 : ¬ 1174301 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1174301 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1174307 : Nat.Prime 1174307 := by norm_num
theorem hc11174307 : (K28Cubic.c1 : ZMod 1174307) ≠ 0 := by decide
theorem hpExp1174307 : ¬ 1174307 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1174307 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1174331 : Nat.Prime 1174331 := by norm_num
theorem hc11174331 : (K28Cubic.c1 : ZMod 1174331) ≠ 0 := by decide
theorem hpExp1174331 : ¬ 1174331 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1174331 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1174337 : Nat.Prime 1174337 := by norm_num
theorem hc11174337 : (K28Cubic.c1 : ZMod 1174337) ≠ 0 := by decide
theorem hpExp1174337 : ¬ 1174337 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1174337 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1174339 : Nat.Prime 1174339 := by norm_num
theorem hc11174339 : (K28Cubic.c1 : ZMod 1174339) ≠ 0 := by decide
theorem hpExp1174339 : ¬ 1174339 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1174339 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1174361 : Nat.Prime 1174361 := by norm_num
theorem hc11174361 : (K28Cubic.c1 : ZMod 1174361) ≠ 0 := by decide
theorem hpExp1174361 : ¬ 1174361 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1174361 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1174387 : Nat.Prime 1174387 := by norm_num
theorem hc11174387 : (K28Cubic.c1 : ZMod 1174387) ≠ 0 := by decide
theorem hpExp1174387 : ¬ 1174387 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1174387 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1174399 : Nat.Prime 1174399 := by norm_num
theorem hc11174399 : (K28Cubic.c1 : ZMod 1174399) ≠ 0 := by decide
theorem hpExp1174399 : ¬ 1174399 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1174399 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1174423 : Nat.Prime 1174423 := by norm_num
theorem hc11174423 : (K28Cubic.c1 : ZMod 1174423) ≠ 0 := by decide
theorem hpExp1174423 : ¬ 1174423 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1174423 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1174469 : Nat.Prime 1174469 := by norm_num
theorem hc11174469 : (K28Cubic.c1 : ZMod 1174469) ≠ 0 := by decide
theorem hpExp1174469 : ¬ 1174469 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1174469 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1174477 : Nat.Prime 1174477 := by norm_num
theorem hc11174477 : (K28Cubic.c1 : ZMod 1174477) ≠ 0 := by decide
theorem hpExp1174477 : ¬ 1174477 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1174477 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1174487 : Nat.Prime 1174487 := by norm_num
theorem hc11174487 : (K28Cubic.c1 : ZMod 1174487) ≠ 0 := by decide
theorem hpExp1174487 : ¬ 1174487 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1174487 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1174507 : Nat.Prime 1174507 := by norm_num
theorem hc11174507 : (K28Cubic.c1 : ZMod 1174507) ≠ 0 := by decide
theorem hpExp1174507 : ¬ 1174507 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1174507 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1174519 : Nat.Prime 1174519 := by norm_num
theorem hc11174519 : (K28Cubic.c1 : ZMod 1174519) ≠ 0 := by decide
theorem hpExp1174519 : ¬ 1174519 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1174519 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1174583 : Nat.Prime 1174583 := by norm_num
theorem hc11174583 : (K28Cubic.c1 : ZMod 1174583) ≠ 0 := by decide
theorem hpExp1174583 : ¬ 1174583 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1174583 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1174601 : Nat.Prime 1174601 := by norm_num
theorem hc11174601 : (K28Cubic.c1 : ZMod 1174601) ≠ 0 := by decide
theorem hpExp1174601 : ¬ 1174601 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1174601 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1174603 : Nat.Prime 1174603 := by norm_num
theorem hc11174603 : (K28Cubic.c1 : ZMod 1174603) ≠ 0 := by decide
theorem hpExp1174603 : ¬ 1174603 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1174603 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1174627 : Nat.Prime 1174627 := by norm_num
theorem hc11174627 : (K28Cubic.c1 : ZMod 1174627) ≠ 0 := by decide
theorem hpExp1174627 : ¬ 1174627 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1174627 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1174681 : Nat.Prime 1174681 := by norm_num
theorem hc11174681 : (K28Cubic.c1 : ZMod 1174681) ≠ 0 := by decide
theorem hpExp1174681 : ¬ 1174681 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1174681 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1174687 : Nat.Prime 1174687 := by norm_num
theorem hc11174687 : (K28Cubic.c1 : ZMod 1174687) ≠ 0 := by decide
theorem hpExp1174687 : ¬ 1174687 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1174687 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1174709 : Nat.Prime 1174709 := by norm_num
theorem hc11174709 : (K28Cubic.c1 : ZMod 1174709) ≠ 0 := by decide
theorem hpExp1174709 : ¬ 1174709 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1174709 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1174721 : Nat.Prime 1174721 := by norm_num
theorem hc11174721 : (K28Cubic.c1 : ZMod 1174721) ≠ 0 := by decide
theorem hpExp1174721 : ¬ 1174721 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1174721 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1174727 : Nat.Prime 1174727 := by norm_num
theorem hc11174727 : (K28Cubic.c1 : ZMod 1174727) ≠ 0 := by decide
theorem hpExp1174727 : ¬ 1174727 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1174727 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1174739 : Nat.Prime 1174739 := by norm_num
theorem hc11174739 : (K28Cubic.c1 : ZMod 1174739) ≠ 0 := by decide
theorem hpExp1174739 : ¬ 1174739 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1174739 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1174763 : Nat.Prime 1174763 := by norm_num
theorem hc11174763 : (K28Cubic.c1 : ZMod 1174763) ≠ 0 := by decide
theorem hpExp1174763 : ¬ 1174763 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1174763 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1174769 : Nat.Prime 1174769 := by norm_num
theorem hc11174769 : (K28Cubic.c1 : ZMod 1174769) ≠ 0 := by decide
theorem hpExp1174769 : ¬ 1174769 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1174769 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1174783 : Nat.Prime 1174783 := by norm_num
theorem hc11174783 : (K28Cubic.c1 : ZMod 1174783) ≠ 0 := by decide
theorem hpExp1174783 : ¬ 1174783 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1174783 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1174793 : Nat.Prime 1174793 := by norm_num
theorem hc11174793 : (K28Cubic.c1 : ZMod 1174793) ≠ 0 := by decide
theorem hpExp1174793 : ¬ 1174793 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1174793 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1174801 : Nat.Prime 1174801 := by norm_num
theorem hc11174801 : (K28Cubic.c1 : ZMod 1174801) ≠ 0 := by decide
theorem hpExp1174801 : ¬ 1174801 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1174801 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1174829 : Nat.Prime 1174829 := by norm_num
theorem hc11174829 : (K28Cubic.c1 : ZMod 1174829) ≠ 0 := by decide
theorem hpExp1174829 : ¬ 1174829 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1174829 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1174847 : Nat.Prime 1174847 := by norm_num
theorem hc11174847 : (K28Cubic.c1 : ZMod 1174847) ≠ 0 := by decide
theorem hpExp1174847 : ¬ 1174847 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1174847 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1174879 : Nat.Prime 1174879 := by norm_num
theorem hc11174879 : (K28Cubic.c1 : ZMod 1174879) ≠ 0 := by decide
theorem hpExp1174879 : ¬ 1174879 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1174879 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1174883 : Nat.Prime 1174883 := by norm_num
theorem hc11174883 : (K28Cubic.c1 : ZMod 1174883) ≠ 0 := by decide
theorem hpExp1174883 : ¬ 1174883 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1174883 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1174891 : Nat.Prime 1174891 := by norm_num
theorem hc11174891 : (K28Cubic.c1 : ZMod 1174891) ≠ 0 := by decide
theorem hpExp1174891 : ¬ 1174891 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1174891 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1174919 : Nat.Prime 1174919 := by norm_num
theorem hc11174919 : (K28Cubic.c1 : ZMod 1174919) ≠ 0 := by decide
theorem hpExp1174919 : ¬ 1174919 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1174919 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1174949 : Nat.Prime 1174949 := by norm_num
theorem hc11174949 : (K28Cubic.c1 : ZMod 1174949) ≠ 0 := by decide
theorem hpExp1174949 : ¬ 1174949 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1174949 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1174951 : Nat.Prime 1174951 := by norm_num
theorem hc11174951 : (K28Cubic.c1 : ZMod 1174951) ≠ 0 := by decide
theorem hpExp1174951 : ¬ 1174951 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1174951 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1174969 : Nat.Prime 1174969 := by norm_num
theorem hc11174969 : (K28Cubic.c1 : ZMod 1174969) ≠ 0 := by decide
theorem hpExp1174969 : ¬ 1174969 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1174969 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1175003 : Nat.Prime 1175003 := by norm_num
theorem hc11175003 : (K28Cubic.c1 : ZMod 1175003) ≠ 0 := by decide
theorem hpExp1175003 : ¬ 1175003 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1175003 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1175029 : Nat.Prime 1175029 := by norm_num
theorem hc11175029 : (K28Cubic.c1 : ZMod 1175029) ≠ 0 := by decide
theorem hpExp1175029 : ¬ 1175029 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1175029 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1175107 : Nat.Prime 1175107 := by norm_num
theorem hc11175107 : (K28Cubic.c1 : ZMod 1175107) ≠ 0 := by decide
theorem hpExp1175107 : ¬ 1175107 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1175107 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1175173 : Nat.Prime 1175173 := by norm_num
theorem hc11175173 : (K28Cubic.c1 : ZMod 1175173) ≠ 0 := by decide
theorem hpExp1175173 : ¬ 1175173 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1175173 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1175191 : Nat.Prime 1175191 := by norm_num
theorem hc11175191 : (K28Cubic.c1 : ZMod 1175191) ≠ 0 := by decide
theorem hpExp1175191 : ¬ 1175191 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1175191 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1175243 : Nat.Prime 1175243 := by norm_num
theorem hc11175243 : (K28Cubic.c1 : ZMod 1175243) ≠ 0 := by decide
theorem hpExp1175243 : ¬ 1175243 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1175243 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1175249 : Nat.Prime 1175249 := by norm_num
theorem hc11175249 : (K28Cubic.c1 : ZMod 1175249) ≠ 0 := by decide
theorem hpExp1175249 : ¬ 1175249 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1175249 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1175257 : Nat.Prime 1175257 := by norm_num
theorem hc11175257 : (K28Cubic.c1 : ZMod 1175257) ≠ 0 := by decide
theorem hpExp1175257 : ¬ 1175257 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1175257 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1175267 : Nat.Prime 1175267 := by norm_num
theorem hc11175267 : (K28Cubic.c1 : ZMod 1175267) ≠ 0 := by decide
theorem hpExp1175267 : ¬ 1175267 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1175267 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1175351 : Nat.Prime 1175351 := by norm_num
theorem hc11175351 : (K28Cubic.c1 : ZMod 1175351) ≠ 0 := by decide
theorem hpExp1175351 : ¬ 1175351 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1175351 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1175353 : Nat.Prime 1175353 := by norm_num
theorem hc11175353 : (K28Cubic.c1 : ZMod 1175353) ≠ 0 := by decide
theorem hpExp1175353 : ¬ 1175353 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1175353 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1175371 : Nat.Prime 1175371 := by norm_num
theorem hc11175371 : (K28Cubic.c1 : ZMod 1175371) ≠ 0 := by decide
theorem hpExp1175371 : ¬ 1175371 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1175371 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1175389 : Nat.Prime 1175389 := by norm_num
theorem hc11175389 : (K28Cubic.c1 : ZMod 1175389) ≠ 0 := by decide
theorem hpExp1175389 : ¬ 1175389 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1175389 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1175437 : Nat.Prime 1175437 := by norm_num
theorem hc11175437 : (K28Cubic.c1 : ZMod 1175437) ≠ 0 := by decide
theorem hpExp1175437 : ¬ 1175437 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1175437 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1175479 : Nat.Prime 1175479 := by norm_num
theorem hc11175479 : (K28Cubic.c1 : ZMod 1175479) ≠ 0 := by decide
theorem hpExp1175479 : ¬ 1175479 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1175479 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1175483 : Nat.Prime 1175483 := by norm_num
theorem hc11175483 : (K28Cubic.c1 : ZMod 1175483) ≠ 0 := by decide
theorem hpExp1175483 : ¬ 1175483 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1175483 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1175561 : Nat.Prime 1175561 := by norm_num
theorem hc11175561 : (K28Cubic.c1 : ZMod 1175561) ≠ 0 := by decide
theorem hpExp1175561 : ¬ 1175561 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1175561 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1175569 : Nat.Prime 1175569 := by norm_num
theorem hc11175569 : (K28Cubic.c1 : ZMod 1175569) ≠ 0 := by decide
theorem hpExp1175569 : ¬ 1175569 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1175569 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1175591 : Nat.Prime 1175591 := by norm_num
theorem hc11175591 : (K28Cubic.c1 : ZMod 1175591) ≠ 0 := by decide
theorem hpExp1175591 : ¬ 1175591 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1175591 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1175617 : Nat.Prime 1175617 := by norm_num
theorem hc11175617 : (K28Cubic.c1 : ZMod 1175617) ≠ 0 := by decide
theorem hpExp1175617 : ¬ 1175617 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1175617 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1175627 : Nat.Prime 1175627 := by norm_num
theorem hc11175627 : (K28Cubic.c1 : ZMod 1175627) ≠ 0 := by decide
theorem hpExp1175627 : ¬ 1175627 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1175627 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1175651 : Nat.Prime 1175651 := by norm_num
theorem hc11175651 : (K28Cubic.c1 : ZMod 1175651) ≠ 0 := by decide
theorem hpExp1175651 : ¬ 1175651 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1175651 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1175677 : Nat.Prime 1175677 := by norm_num
theorem hc11175677 : (K28Cubic.c1 : ZMod 1175677) ≠ 0 := by decide
theorem hpExp1175677 : ¬ 1175677 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1175677 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1175683 : Nat.Prime 1175683 := by norm_num
theorem hc11175683 : (K28Cubic.c1 : ZMod 1175683) ≠ 0 := by decide
theorem hpExp1175683 : ¬ 1175683 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1175683 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1175687 : Nat.Prime 1175687 := by norm_num
theorem hc11175687 : (K28Cubic.c1 : ZMod 1175687) ≠ 0 := by decide
theorem hpExp1175687 : ¬ 1175687 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1175687 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1175711 : Nat.Prime 1175711 := by norm_num
theorem hc11175711 : (K28Cubic.c1 : ZMod 1175711) ≠ 0 := by decide
theorem hpExp1175711 : ¬ 1175711 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1175711 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1175717 : Nat.Prime 1175717 := by norm_num
theorem hc11175717 : (K28Cubic.c1 : ZMod 1175717) ≠ 0 := by decide
theorem hpExp1175717 : ¬ 1175717 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1175717 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1175743 : Nat.Prime 1175743 := by norm_num
theorem hc11175743 : (K28Cubic.c1 : ZMod 1175743) ≠ 0 := by decide
theorem hpExp1175743 : ¬ 1175743 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1175743 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1175791 : Nat.Prime 1175791 := by norm_num
theorem hc11175791 : (K28Cubic.c1 : ZMod 1175791) ≠ 0 := by decide
theorem hpExp1175791 : ¬ 1175791 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1175791 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1175803 : Nat.Prime 1175803 := by norm_num
theorem hc11175803 : (K28Cubic.c1 : ZMod 1175803) ≠ 0 := by decide
theorem hpExp1175803 : ¬ 1175803 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1175803 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1175819 : Nat.Prime 1175819 := by norm_num
theorem hc11175819 : (K28Cubic.c1 : ZMod 1175819) ≠ 0 := by decide
theorem hpExp1175819 : ¬ 1175819 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1175819 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1175821 : Nat.Prime 1175821 := by norm_num
theorem hc11175821 : (K28Cubic.c1 : ZMod 1175821) ≠ 0 := by decide
theorem hpExp1175821 : ¬ 1175821 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1175821 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1175849 : Nat.Prime 1175849 := by norm_num
theorem hc11175849 : (K28Cubic.c1 : ZMod 1175849) ≠ 0 := by decide
theorem hpExp1175849 : ¬ 1175849 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1175849 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1175857 : Nat.Prime 1175857 := by norm_num
theorem hc11175857 : (K28Cubic.c1 : ZMod 1175857) ≠ 0 := by decide
theorem hpExp1175857 : ¬ 1175857 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1175857 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1175887 : Nat.Prime 1175887 := by norm_num
theorem hc11175887 : (K28Cubic.c1 : ZMod 1175887) ≠ 0 := by decide
theorem hpExp1175887 : ¬ 1175887 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1175887 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1175899 : Nat.Prime 1175899 := by norm_num
theorem hc11175899 : (K28Cubic.c1 : ZMod 1175899) ≠ 0 := by decide
theorem hpExp1175899 : ¬ 1175899 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1175899 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1175927 : Nat.Prime 1175927 := by norm_num
theorem hc11175927 : (K28Cubic.c1 : ZMod 1175927) ≠ 0 := by decide
theorem hpExp1175927 : ¬ 1175927 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1175927 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1175939 : Nat.Prime 1175939 := by norm_num
theorem hc11175939 : (K28Cubic.c1 : ZMod 1175939) ≠ 0 := by decide
theorem hpExp1175939 : ¬ 1175939 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1175939 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1175953 : Nat.Prime 1175953 := by norm_num
theorem hc11175953 : (K28Cubic.c1 : ZMod 1175953) ≠ 0 := by decide
theorem hpExp1175953 : ¬ 1175953 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1175953 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1175959 : Nat.Prime 1175959 := by norm_num
theorem hc11175959 : (K28Cubic.c1 : ZMod 1175959) ≠ 0 := by decide
theorem hpExp1175959 : ¬ 1175959 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1175959 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1175963 : Nat.Prime 1175963 := by norm_num
theorem hc11175963 : (K28Cubic.c1 : ZMod 1175963) ≠ 0 := by decide
theorem hpExp1175963 : ¬ 1175963 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1175963 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1175989 : Nat.Prime 1175989 := by norm_num
theorem hc11175989 : (K28Cubic.c1 : ZMod 1175989) ≠ 0 := by decide
theorem hpExp1175989 : ¬ 1175989 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1175989 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1176023 : Nat.Prime 1176023 := by norm_num
theorem hc11176023 : (K28Cubic.c1 : ZMod 1176023) ≠ 0 := by decide
theorem hpExp1176023 : ¬ 1176023 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1176023 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1176029 : Nat.Prime 1176029 := by norm_num
theorem hc11176029 : (K28Cubic.c1 : ZMod 1176029) ≠ 0 := by decide
theorem hpExp1176029 : ¬ 1176029 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1176029 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1176041 : Nat.Prime 1176041 := by norm_num
theorem hc11176041 : (K28Cubic.c1 : ZMod 1176041) ≠ 0 := by decide
theorem hpExp1176041 : ¬ 1176041 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1176041 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1176061 : Nat.Prime 1176061 := by norm_num
theorem hc11176061 : (K28Cubic.c1 : ZMod 1176061) ≠ 0 := by decide
theorem hpExp1176061 : ¬ 1176061 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1176061 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1176083 : Nat.Prime 1176083 := by norm_num
theorem hc11176083 : (K28Cubic.c1 : ZMod 1176083) ≠ 0 := by decide
theorem hpExp1176083 : ¬ 1176083 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1176083 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1176113 : Nat.Prime 1176113 := by norm_num
theorem hc11176113 : (K28Cubic.c1 : ZMod 1176113) ≠ 0 := by decide
theorem hpExp1176113 : ¬ 1176113 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1176113 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1176137 : Nat.Prime 1176137 := by norm_num
theorem hc11176137 : (K28Cubic.c1 : ZMod 1176137) ≠ 0 := by decide
theorem hpExp1176137 : ¬ 1176137 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1176137 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1176163 : Nat.Prime 1176163 := by norm_num
theorem hc11176163 : (K28Cubic.c1 : ZMod 1176163) ≠ 0 := by decide
theorem hpExp1176163 : ¬ 1176163 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1176163 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1176173 : Nat.Prime 1176173 := by norm_num
theorem hc11176173 : (K28Cubic.c1 : ZMod 1176173) ≠ 0 := by decide
theorem hpExp1176173 : ¬ 1176173 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1176173 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1176221 : Nat.Prime 1176221 := by norm_num
theorem hc11176221 : (K28Cubic.c1 : ZMod 1176221) ≠ 0 := by decide
theorem hpExp1176221 : ¬ 1176221 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1176221 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1176223 : Nat.Prime 1176223 := by norm_num
theorem hc11176223 : (K28Cubic.c1 : ZMod 1176223) ≠ 0 := by decide
theorem hpExp1176223 : ¬ 1176223 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1176223 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1176239 : Nat.Prime 1176239 := by norm_num
theorem hc11176239 : (K28Cubic.c1 : ZMod 1176239) ≠ 0 := by decide
theorem hpExp1176239 : ¬ 1176239 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1176239 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1176277 : Nat.Prime 1176277 := by norm_num
theorem hc11176277 : (K28Cubic.c1 : ZMod 1176277) ≠ 0 := by decide
theorem hpExp1176277 : ¬ 1176277 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1176277 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1176293 : Nat.Prime 1176293 := by norm_num
theorem hc11176293 : (K28Cubic.c1 : ZMod 1176293) ≠ 0 := by decide
theorem hpExp1176293 : ¬ 1176293 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1176293 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1176323 : Nat.Prime 1176323 := by norm_num
theorem hc11176323 : (K28Cubic.c1 : ZMod 1176323) ≠ 0 := by decide
theorem hpExp1176323 : ¬ 1176323 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1176323 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1176353 : Nat.Prime 1176353 := by norm_num
theorem hc11176353 : (K28Cubic.c1 : ZMod 1176353) ≠ 0 := by decide
theorem hpExp1176353 : ¬ 1176353 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1176353 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1176367 : Nat.Prime 1176367 := by norm_num
theorem hc11176367 : (K28Cubic.c1 : ZMod 1176367) ≠ 0 := by decide
theorem hpExp1176367 : ¬ 1176367 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1176367 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1176421 : Nat.Prime 1176421 := by norm_num
theorem hc11176421 : (K28Cubic.c1 : ZMod 1176421) ≠ 0 := by decide
theorem hpExp1176421 : ¬ 1176421 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1176421 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1176433 : Nat.Prime 1176433 := by norm_num
theorem hc11176433 : (K28Cubic.c1 : ZMod 1176433) ≠ 0 := by decide
theorem hpExp1176433 : ¬ 1176433 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1176433 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1176463 : Nat.Prime 1176463 := by norm_num
theorem hc11176463 : (K28Cubic.c1 : ZMod 1176463) ≠ 0 := by decide
theorem hpExp1176463 : ¬ 1176463 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1176463 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1176529 : Nat.Prime 1176529 := by norm_num
theorem hc11176529 : (K28Cubic.c1 : ZMod 1176529) ≠ 0 := by decide
theorem hpExp1176529 : ¬ 1176529 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1176529 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1176533 : Nat.Prime 1176533 := by norm_num
theorem hc11176533 : (K28Cubic.c1 : ZMod 1176533) ≠ 0 := by decide
theorem hpExp1176533 : ¬ 1176533 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1176533 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1176557 : Nat.Prime 1176557 := by norm_num
theorem hc11176557 : (K28Cubic.c1 : ZMod 1176557) ≠ 0 := by decide
theorem hpExp1176557 : ¬ 1176557 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1176557 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1176589 : Nat.Prime 1176589 := by norm_num
theorem hc11176589 : (K28Cubic.c1 : ZMod 1176589) ≠ 0 := by decide
theorem hpExp1176589 : ¬ 1176589 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1176589 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1176601 : Nat.Prime 1176601 := by norm_num
theorem hc11176601 : (K28Cubic.c1 : ZMod 1176601) ≠ 0 := by decide
theorem hpExp1176601 : ¬ 1176601 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1176601 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1176631 : Nat.Prime 1176631 := by norm_num
theorem hc11176631 : (K28Cubic.c1 : ZMod 1176631) ≠ 0 := by decide
theorem hpExp1176631 : ¬ 1176631 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1176631 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1176641 : Nat.Prime 1176641 := by norm_num
theorem hc11176641 : (K28Cubic.c1 : ZMod 1176641) ≠ 0 := by decide
theorem hpExp1176641 : ¬ 1176641 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1176641 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1176671 : Nat.Prime 1176671 := by norm_num
theorem hc11176671 : (K28Cubic.c1 : ZMod 1176671) ≠ 0 := by decide
theorem hpExp1176671 : ¬ 1176671 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1176671 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1176673 : Nat.Prime 1176673 := by norm_num
theorem hc11176673 : (K28Cubic.c1 : ZMod 1176673) ≠ 0 := by decide
theorem hpExp1176673 : ¬ 1176673 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1176673 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1176713 : Nat.Prime 1176713 := by norm_num
theorem hc11176713 : (K28Cubic.c1 : ZMod 1176713) ≠ 0 := by decide
theorem hpExp1176713 : ¬ 1176713 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1176713 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1176737 : Nat.Prime 1176737 := by norm_num
theorem hc11176737 : (K28Cubic.c1 : ZMod 1176737) ≠ 0 := by decide
theorem hpExp1176737 : ¬ 1176737 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1176737 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1176779 : Nat.Prime 1176779 := by norm_num
theorem hc11176779 : (K28Cubic.c1 : ZMod 1176779) ≠ 0 := by decide
theorem hpExp1176779 : ¬ 1176779 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1176779 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1176827 : Nat.Prime 1176827 := by norm_num
theorem hc11176827 : (K28Cubic.c1 : ZMod 1176827) ≠ 0 := by decide
theorem hpExp1176827 : ¬ 1176827 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1176827 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1176869 : Nat.Prime 1176869 := by norm_num
theorem hc11176869 : (K28Cubic.c1 : ZMod 1176869) ≠ 0 := by decide
theorem hpExp1176869 : ¬ 1176869 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1176869 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1176871 : Nat.Prime 1176871 := by norm_num
theorem hc11176871 : (K28Cubic.c1 : ZMod 1176871) ≠ 0 := by decide
theorem hpExp1176871 : ¬ 1176871 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1176871 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1176881 : Nat.Prime 1176881 := by norm_num
theorem hc11176881 : (K28Cubic.c1 : ZMod 1176881) ≠ 0 := by decide
theorem hpExp1176881 : ¬ 1176881 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1176881 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1176911 : Nat.Prime 1176911 := by norm_num
theorem hc11176911 : (K28Cubic.c1 : ZMod 1176911) ≠ 0 := by decide
theorem hpExp1176911 : ¬ 1176911 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1176911 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1176937 : Nat.Prime 1176937 := by norm_num
theorem hc11176937 : (K28Cubic.c1 : ZMod 1176937) ≠ 0 := by decide
theorem hpExp1176937 : ¬ 1176937 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1176937 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1176943 : Nat.Prime 1176943 := by norm_num
theorem hc11176943 : (K28Cubic.c1 : ZMod 1176943) ≠ 0 := by decide
theorem hpExp1176943 : ¬ 1176943 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1176943 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1176949 : Nat.Prime 1176949 := by norm_num
theorem hc11176949 : (K28Cubic.c1 : ZMod 1176949) ≠ 0 := by decide
theorem hpExp1176949 : ¬ 1176949 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1176949 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1176983 : Nat.Prime 1176983 := by norm_num
theorem hc11176983 : (K28Cubic.c1 : ZMod 1176983) ≠ 0 := by decide
theorem hpExp1176983 : ¬ 1176983 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1176983 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1177009 : Nat.Prime 1177009 := by norm_num
theorem hc11177009 : (K28Cubic.c1 : ZMod 1177009) ≠ 0 := by decide
theorem hpExp1177009 : ¬ 1177009 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1177009 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1177027 : Nat.Prime 1177027 := by norm_num
theorem hc11177027 : (K28Cubic.c1 : ZMod 1177027) ≠ 0 := by decide
theorem hpExp1177027 : ¬ 1177027 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1177027 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1177093 : Nat.Prime 1177093 := by norm_num
theorem hc11177093 : (K28Cubic.c1 : ZMod 1177093) ≠ 0 := by decide
theorem hpExp1177093 : ¬ 1177093 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1177093 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1177103 : Nat.Prime 1177103 := by norm_num
theorem hc11177103 : (K28Cubic.c1 : ZMod 1177103) ≠ 0 := by decide
theorem hpExp1177103 : ¬ 1177103 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1177103 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1177129 : Nat.Prime 1177129 := by norm_num
theorem hc11177129 : (K28Cubic.c1 : ZMod 1177129) ≠ 0 := by decide
theorem hpExp1177129 : ¬ 1177129 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1177129 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1177147 : Nat.Prime 1177147 := by norm_num
theorem hc11177147 : (K28Cubic.c1 : ZMod 1177147) ≠ 0 := by decide
theorem hpExp1177147 : ¬ 1177147 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1177147 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1177157 : Nat.Prime 1177157 := by norm_num
theorem hc11177157 : (K28Cubic.c1 : ZMod 1177157) ≠ 0 := by decide
theorem hpExp1177157 : ¬ 1177157 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1177157 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1177171 : Nat.Prime 1177171 := by norm_num
theorem hc11177171 : (K28Cubic.c1 : ZMod 1177171) ≠ 0 := by decide
theorem hpExp1177171 : ¬ 1177171 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1177171 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1177201 : Nat.Prime 1177201 := by norm_num
theorem hc11177201 : (K28Cubic.c1 : ZMod 1177201) ≠ 0 := by decide
theorem hpExp1177201 : ¬ 1177201 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1177201 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1177207 : Nat.Prime 1177207 := by norm_num
theorem hc11177207 : (K28Cubic.c1 : ZMod 1177207) ≠ 0 := by decide
theorem hpExp1177207 : ¬ 1177207 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1177207 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1177219 : Nat.Prime 1177219 := by norm_num
theorem hc11177219 : (K28Cubic.c1 : ZMod 1177219) ≠ 0 := by decide
theorem hpExp1177219 : ¬ 1177219 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1177219 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1177223 : Nat.Prime 1177223 := by norm_num
theorem hc11177223 : (K28Cubic.c1 : ZMod 1177223) ≠ 0 := by decide
theorem hpExp1177223 : ¬ 1177223 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1177223 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1177237 : Nat.Prime 1177237 := by norm_num
theorem hc11177237 : (K28Cubic.c1 : ZMod 1177237) ≠ 0 := by decide
theorem hpExp1177237 : ¬ 1177237 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1177237 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1177247 : Nat.Prime 1177247 := by norm_num
theorem hc11177247 : (K28Cubic.c1 : ZMod 1177247) ≠ 0 := by decide
theorem hpExp1177247 : ¬ 1177247 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1177247 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1177331 : Nat.Prime 1177331 := by norm_num
theorem hc11177331 : (K28Cubic.c1 : ZMod 1177331) ≠ 0 := by decide
theorem hpExp1177331 : ¬ 1177331 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1177331 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1177427 : Nat.Prime 1177427 := by norm_num
theorem hc11177427 : (K28Cubic.c1 : ZMod 1177427) ≠ 0 := by decide
theorem hpExp1177427 : ¬ 1177427 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1177427 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1177433 : Nat.Prime 1177433 := by norm_num
theorem hc11177433 : (K28Cubic.c1 : ZMod 1177433) ≠ 0 := by decide
theorem hpExp1177433 : ¬ 1177433 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1177433 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1177447 : Nat.Prime 1177447 := by norm_num
theorem hc11177447 : (K28Cubic.c1 : ZMod 1177447) ≠ 0 := by decide
theorem hpExp1177447 : ¬ 1177447 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1177447 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1177453 : Nat.Prime 1177453 := by norm_num
theorem hc11177453 : (K28Cubic.c1 : ZMod 1177453) ≠ 0 := by decide
theorem hpExp1177453 : ¬ 1177453 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1177453 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1177459 : Nat.Prime 1177459 := by norm_num
theorem hc11177459 : (K28Cubic.c1 : ZMod 1177459) ≠ 0 := by decide
theorem hpExp1177459 : ¬ 1177459 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1177459 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1177489 : Nat.Prime 1177489 := by norm_num
theorem hc11177489 : (K28Cubic.c1 : ZMod 1177489) ≠ 0 := by decide
theorem hpExp1177489 : ¬ 1177489 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1177489 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1177499 : Nat.Prime 1177499 := by norm_num
theorem hc11177499 : (K28Cubic.c1 : ZMod 1177499) ≠ 0 := by decide
theorem hpExp1177499 : ¬ 1177499 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1177499 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1177507 : Nat.Prime 1177507 := by norm_num
theorem hc11177507 : (K28Cubic.c1 : ZMod 1177507) ≠ 0 := by decide
theorem hpExp1177507 : ¬ 1177507 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1177507 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1177513 : Nat.Prime 1177513 := by norm_num
theorem hc11177513 : (K28Cubic.c1 : ZMod 1177513) ≠ 0 := by decide
theorem hpExp1177513 : ¬ 1177513 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1177513 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1177529 : Nat.Prime 1177529 := by norm_num
theorem hc11177529 : (K28Cubic.c1 : ZMod 1177529) ≠ 0 := by decide
theorem hpExp1177529 : ¬ 1177529 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1177529 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1177609 : Nat.Prime 1177609 := by norm_num
theorem hc11177609 : (K28Cubic.c1 : ZMod 1177609) ≠ 0 := by decide
theorem hpExp1177609 : ¬ 1177609 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1177609 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1177619 : Nat.Prime 1177619 := by norm_num
theorem hc11177619 : (K28Cubic.c1 : ZMod 1177619) ≠ 0 := by decide
theorem hpExp1177619 : ¬ 1177619 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1177619 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1177621 : Nat.Prime 1177621 := by norm_num
theorem hc11177621 : (K28Cubic.c1 : ZMod 1177621) ≠ 0 := by decide
theorem hpExp1177621 : ¬ 1177621 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1177621 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block90880

/-- Raw-root certificates 90880 through 91135; original columns are stored explicitly. -/
def cert90880 : Fin 256 → RootCert := ![
  { original := ⟨90897, by norm_num⟩, p := 1174021, hp := Block90880.hp1174021, r := 1001280, t := 45036, hrt := by decide, hc1 := Block90880.hc11174021, hpExp := Block90880.hpExp1174021, ht := by decide },
  { original := ⟨90898, by norm_num⟩, p := 1174027, hp := Block90880.hp1174027, r := 390083, t := 761944, hrt := by decide, hc1 := Block90880.hc11174027, hpExp := Block90880.hpExp1174027, ht := by decide },
  { original := ⟨90899, by norm_num⟩, p := 1174031, hp := Block90880.hp1174031, r := 713652, t := 688927, hrt := by decide, hc1 := Block90880.hc11174031, hpExp := Block90880.hpExp1174031, ht := by decide },
  { original := ⟨90900, by norm_num⟩, p := 1174031, hp := Block90880.hp1174031, r := 785598, t := 1169024, hrt := by decide, hc1 := Block90880.hc11174031, hpExp := Block90880.hpExp1174031, ht := by decide },
  { original := ⟨90901, by norm_num⟩, p := 1174031, hp := Block90880.hp1174031, r := 1104218, t := 490111, hrt := by decide, hc1 := Block90880.hc11174031, hpExp := Block90880.hpExp1174031, ht := by decide },
  { original := ⟨90902, by norm_num⟩, p := 1174049, hp := Block90880.hp1174049, r := 113237, t := 372987, hrt := by decide, hc1 := Block90880.hc11174049, hpExp := Block90880.hpExp1174049, ht := by decide },
  { original := ⟨90903, by norm_num⟩, p := 1174073, hp := Block90880.hp1174073, r := 707016, t := 28618, hrt := by decide, hc1 := Block90880.hc11174073, hpExp := Block90880.hpExp1174073, ht := by decide },
  { original := ⟨90904, by norm_num⟩, p := 1174079, hp := Block90880.hp1174079, r := 102489, t := 1129546, hrt := by decide, hc1 := Block90880.hc11174079, hpExp := Block90880.hpExp1174079, ht := by decide },
  { original := ⟨90905, by norm_num⟩, p := 1174079, hp := Block90880.hp1174079, r := 570141, t := 1017295, hrt := by decide, hc1 := Block90880.hc11174079, hpExp := Block90880.hpExp1174079, ht := by decide },
  { original := ⟨90906, by norm_num⟩, p := 1174079, hp := Block90880.hp1174079, r := 964015, t := 201317, hrt := by decide, hc1 := Block90880.hc11174079, hpExp := Block90880.hpExp1174079, ht := by decide },
  { original := ⟨90907, by norm_num⟩, p := 1174093, hp := Block90880.hp1174093, r := 53860, t := 100560, hrt := by decide, hc1 := Block90880.hc11174093, hpExp := Block90880.hpExp1174093, ht := by decide },
  { original := ⟨90908, by norm_num⟩, p := 1174093, hp := Block90880.hp1174093, r := 409567, t := 302070, hrt := by decide, hc1 := Block90880.hc11174093, hpExp := Block90880.hpExp1174093, ht := by decide },
  { original := ⟨90909, by norm_num⟩, p := 1174093, hp := Block90880.hp1174093, r := 946429, t := 771463, hrt := by decide, hc1 := Block90880.hc11174093, hpExp := Block90880.hpExp1174093, ht := by decide },
  { original := ⟨90910, by norm_num⟩, p := 1174099, hp := Block90880.hp1174099, r := 241120, t := 998136, hrt := by decide, hc1 := Block90880.hc11174099, hpExp := Block90880.hpExp1174099, ht := by decide },
  { original := ⟨90911, by norm_num⟩, p := 1174141, hp := Block90880.hp1174141, r := 259326, t := 227146, hrt := by decide, hc1 := Block90880.hc11174141, hpExp := Block90880.hpExp1174141, ht := by decide },
  { original := ⟨90912, by norm_num⟩, p := 1174163, hp := Block90880.hp1174163, r := 18243, t := 425246, hrt := by decide, hc1 := Block90880.hc11174163, hpExp := Block90880.hpExp1174163, ht := by decide },
  { original := ⟨90913, by norm_num⟩, p := 1174163, hp := Block90880.hp1174163, r := 263301, t := 495781, hrt := by decide, hc1 := Block90880.hc11174163, hpExp := Block90880.hpExp1174163, ht := by decide },
  { original := ⟨90914, by norm_num⟩, p := 1174163, hp := Block90880.hp1174163, r := 606434, t := 253136, hrt := by decide, hc1 := Block90880.hc11174163, hpExp := Block90880.hpExp1174163, ht := by decide },
  { original := ⟨90915, by norm_num⟩, p := 1174171, hp := Block90880.hp1174171, r := 842980, t := 893578, hrt := by decide, hc1 := Block90880.hc11174171, hpExp := Block90880.hpExp1174171, ht := by decide },
  { original := ⟨90916, by norm_num⟩, p := 1174193, hp := Block90880.hp1174193, r := 1112366, t := 1080749, hrt := by decide, hc1 := Block90880.hc11174193, hpExp := Block90880.hpExp1174193, ht := by decide },
  { original := ⟨90917, by norm_num⟩, p := 1174213, hp := Block90880.hp1174213, r := 774349, t := 697039, hrt := by decide, hc1 := Block90880.hc11174213, hpExp := Block90880.hpExp1174213, ht := by decide },
  { original := ⟨90918, by norm_num⟩, p := 1174237, hp := Block90880.hp1174237, r := 1149792, t := 1142348, hrt := by decide, hc1 := Block90880.hc11174237, hpExp := Block90880.hpExp1174237, ht := by decide },
  { original := ⟨90919, by norm_num⟩, p := 1174267, hp := Block90880.hp1174267, r := 741404, t := 1058345, hrt := by decide, hc1 := Block90880.hc11174267, hpExp := Block90880.hpExp1174267, ht := by decide },
  { original := ⟨90920, by norm_num⟩, p := 1174273, hp := Block90880.hp1174273, r := 161626, t := 461546, hrt := by decide, hc1 := Block90880.hc11174273, hpExp := Block90880.hpExp1174273, ht := by decide },
  { original := ⟨90921, by norm_num⟩, p := 1174301, hp := Block90880.hp1174301, r := 49234, t := 218402, hrt := by decide, hc1 := Block90880.hc11174301, hpExp := Block90880.hpExp1174301, ht := by decide },
  { original := ⟨90922, by norm_num⟩, p := 1174301, hp := Block90880.hp1174301, r := 118035, t := 1123148, hrt := by decide, hc1 := Block90880.hc11174301, hpExp := Block90880.hpExp1174301, ht := by decide },
  { original := ⟨90923, by norm_num⟩, p := 1174301, hp := Block90880.hp1174301, r := 923785, t := 1007052, hrt := by decide, hc1 := Block90880.hc11174301, hpExp := Block90880.hpExp1174301, ht := by decide },
  { original := ⟨90924, by norm_num⟩, p := 1174307, hp := Block90880.hp1174307, r := 560219, t := 994532, hrt := by decide, hc1 := Block90880.hc11174307, hpExp := Block90880.hpExp1174307, ht := by decide },
  { original := ⟨90925, by norm_num⟩, p := 1174331, hp := Block90880.hp1174331, r := 614307, t := 384229, hrt := by decide, hc1 := Block90880.hc11174331, hpExp := Block90880.hpExp1174331, ht := by decide },
  { original := ⟨90926, by norm_num⟩, p := 1174331, hp := Block90880.hp1174331, r := 1091749, t := 667700, hrt := by decide, hc1 := Block90880.hc11174331, hpExp := Block90880.hpExp1174331, ht := by decide },
  { original := ⟨90927, by norm_num⟩, p := 1174331, hp := Block90880.hp1174331, r := 1116008, t := 122402, hrt := by decide, hc1 := Block90880.hc11174331, hpExp := Block90880.hpExp1174331, ht := by decide },
  { original := ⟨90928, by norm_num⟩, p := 1174337, hp := Block90880.hp1174337, r := 537431, t := 1094487, hrt := by decide, hc1 := Block90880.hc11174337, hpExp := Block90880.hpExp1174337, ht := by decide },
  { original := ⟨90929, by norm_num⟩, p := 1174339, hp := Block90880.hp1174339, r := 789041, t := 693729, hrt := by decide, hc1 := Block90880.hc11174339, hpExp := Block90880.hpExp1174339, ht := by decide },
  { original := ⟨90930, by norm_num⟩, p := 1174361, hp := Block90880.hp1174361, r := 285830, t := 21454, hrt := by decide, hc1 := Block90880.hc11174361, hpExp := Block90880.hpExp1174361, ht := by decide },
  { original := ⟨90931, by norm_num⟩, p := 1174361, hp := Block90880.hp1174361, r := 481694, t := 848549, hrt := by decide, hc1 := Block90880.hc11174361, hpExp := Block90880.hpExp1174361, ht := by decide },
  { original := ⟨90932, by norm_num⟩, p := 1174361, hp := Block90880.hp1174361, r := 954447, t := 304358, hrt := by decide, hc1 := Block90880.hc11174361, hpExp := Block90880.hpExp1174361, ht := by decide },
  { original := ⟨90933, by norm_num⟩, p := 1174387, hp := Block90880.hp1174387, r := 438390, t := 654654, hrt := by decide, hc1 := Block90880.hc11174387, hpExp := Block90880.hpExp1174387, ht := by decide },
  { original := ⟨90934, by norm_num⟩, p := 1174399, hp := Block90880.hp1174399, r := 795835, t := 1000742, hrt := by decide, hc1 := Block90880.hc11174399, hpExp := Block90880.hpExp1174399, ht := by decide },
  { original := ⟨90935, by norm_num⟩, p := 1174423, hp := Block90880.hp1174423, r := 409503, t := 1173829, hrt := by decide, hc1 := Block90880.hc11174423, hpExp := Block90880.hpExp1174423, ht := by decide },
  { original := ⟨90936, by norm_num⟩, p := 1174469, hp := Block90880.hp1174469, r := 158984, t := 259433, hrt := by decide, hc1 := Block90880.hc11174469, hpExp := Block90880.hpExp1174469, ht := by decide },
  { original := ⟨90937, by norm_num⟩, p := 1174469, hp := Block90880.hp1174469, r := 375705, t := 321728, hrt := by decide, hc1 := Block90880.hc11174469, hpExp := Block90880.hpExp1174469, ht := by decide },
  { original := ⟨90938, by norm_num⟩, p := 1174469, hp := Block90880.hp1174469, r := 1167334, t := 593308, hrt := by decide, hc1 := Block90880.hc11174469, hpExp := Block90880.hpExp1174469, ht := by decide },
  { original := ⟨90939, by norm_num⟩, p := 1174477, hp := Block90880.hp1174477, r := 115788, t := 447400, hrt := by decide, hc1 := Block90880.hc11174477, hpExp := Block90880.hpExp1174477, ht := by decide },
  { original := ⟨90940, by norm_num⟩, p := 1174477, hp := Block90880.hp1174477, r := 531156, t := 972961, hrt := by decide, hc1 := Block90880.hc11174477, hpExp := Block90880.hpExp1174477, ht := by decide },
  { original := ⟨90941, by norm_num⟩, p := 1174477, hp := Block90880.hp1174477, r := 588507, t := 928593, hrt := by decide, hc1 := Block90880.hc11174477, hpExp := Block90880.hpExp1174477, ht := by decide },
  { original := ⟨90942, by norm_num⟩, p := 1174487, hp := Block90880.hp1174487, r := 190128, t := 432869, hrt := by decide, hc1 := Block90880.hc11174487, hpExp := Block90880.hpExp1174487, ht := by decide },
  { original := ⟨90943, by norm_num⟩, p := 1174487, hp := Block90880.hp1174487, r := 662391, t := 1138263, hrt := by decide, hc1 := Block90880.hc11174487, hpExp := Block90880.hpExp1174487, ht := by decide },
  { original := ⟨90944, by norm_num⟩, p := 1174487, hp := Block90880.hp1174487, r := 756729, t := 777842, hrt := by decide, hc1 := Block90880.hc11174487, hpExp := Block90880.hpExp1174487, ht := by decide },
  { original := ⟨90945, by norm_num⟩, p := 1174507, hp := Block90880.hp1174507, r := 299738, t := 492769, hrt := by decide, hc1 := Block90880.hc11174507, hpExp := Block90880.hpExp1174507, ht := by decide },
  { original := ⟨90946, by norm_num⟩, p := 1174507, hp := Block90880.hp1174507, r := 681274, t := 50962, hrt := by decide, hc1 := Block90880.hc11174507, hpExp := Block90880.hpExp1174507, ht := by decide },
  { original := ⟨90947, by norm_num⟩, p := 1174507, hp := Block90880.hp1174507, r := 1137290, t := 630776, hrt := by decide, hc1 := Block90880.hc11174507, hpExp := Block90880.hpExp1174507, ht := by decide },
  { original := ⟨90948, by norm_num⟩, p := 1174519, hp := Block90880.hp1174519, r := 622440, t := 25567, hrt := by decide, hc1 := Block90880.hc11174519, hpExp := Block90880.hpExp1174519, ht := by decide },
  { original := ⟨90949, by norm_num⟩, p := 1174583, hp := Block90880.hp1174583, r := 2333, t := 751754, hrt := by decide, hc1 := Block90880.hc11174583, hpExp := Block90880.hpExp1174583, ht := by decide },
  { original := ⟨90950, by norm_num⟩, p := 1174601, hp := Block90880.hp1174601, r := 273842, t := 880384, hrt := by decide, hc1 := Block90880.hc11174601, hpExp := Block90880.hpExp1174601, ht := by decide },
  { original := ⟨90951, by norm_num⟩, p := 1174601, hp := Block90880.hp1174601, r := 304421, t := 341692, hrt := by decide, hc1 := Block90880.hc11174601, hpExp := Block90880.hpExp1174601, ht := by decide },
  { original := ⟨90952, by norm_num⟩, p := 1174601, hp := Block90880.hp1174601, r := 1109368, t := 1127126, hrt := by decide, hc1 := Block90880.hc11174601, hpExp := Block90880.hpExp1174601, ht := by decide },
  { original := ⟨90953, by norm_num⟩, p := 1174603, hp := Block90880.hp1174603, r := 40606, t := 779183, hrt := by decide, hc1 := Block90880.hc11174603, hpExp := Block90880.hpExp1174603, ht := by decide },
  { original := ⟨90954, by norm_num⟩, p := 1174627, hp := Block90880.hp1174627, r := 452153, t := 835213, hrt := by decide, hc1 := Block90880.hc11174627, hpExp := Block90880.hpExp1174627, ht := by decide },
  { original := ⟨90955, by norm_num⟩, p := 1174681, hp := Block90880.hp1174681, r := 569394, t := 766504, hrt := by decide, hc1 := Block90880.hc11174681, hpExp := Block90880.hpExp1174681, ht := by decide },
  { original := ⟨90956, by norm_num⟩, p := 1174687, hp := Block90880.hp1174687, r := 7908, t := 46846, hrt := by decide, hc1 := Block90880.hc11174687, hpExp := Block90880.hpExp1174687, ht := by decide },
  { original := ⟨90957, by norm_num⟩, p := 1174687, hp := Block90880.hp1174687, r := 198470, t := 629865, hrt := by decide, hc1 := Block90880.hc11174687, hpExp := Block90880.hpExp1174687, ht := by decide },
  { original := ⟨90958, by norm_num⟩, p := 1174687, hp := Block90880.hp1174687, r := 1072732, t := 497976, hrt := by decide, hc1 := Block90880.hc11174687, hpExp := Block90880.hpExp1174687, ht := by decide },
  { original := ⟨90959, by norm_num⟩, p := 1174709, hp := Block90880.hp1174709, r := 175891, t := 926999, hrt := by decide, hc1 := Block90880.hc11174709, hpExp := Block90880.hpExp1174709, ht := by decide },
  { original := ⟨90960, by norm_num⟩, p := 1174721, hp := Block90880.hp1174721, r := 420359, t := 960237, hrt := by decide, hc1 := Block90880.hc11174721, hpExp := Block90880.hpExp1174721, ht := by decide },
  { original := ⟨90961, by norm_num⟩, p := 1174727, hp := Block90880.hp1174727, r := 105730, t := 550113, hrt := by decide, hc1 := Block90880.hc11174727, hpExp := Block90880.hpExp1174727, ht := by decide },
  { original := ⟨90962, by norm_num⟩, p := 1174727, hp := Block90880.hp1174727, r := 598809, t := 334651, hrt := by decide, hc1 := Block90880.hc11174727, hpExp := Block90880.hpExp1174727, ht := by decide },
  { original := ⟨90963, by norm_num⟩, p := 1174727, hp := Block90880.hp1174727, r := 756121, t := 289963, hrt := by decide, hc1 := Block90880.hc11174727, hpExp := Block90880.hpExp1174727, ht := by decide },
  { original := ⟨90964, by norm_num⟩, p := 1174739, hp := Block90880.hp1174739, r := 717382, t := 584860, hrt := by decide, hc1 := Block90880.hc11174739, hpExp := Block90880.hpExp1174739, ht := by decide },
  { original := ⟨90965, by norm_num⟩, p := 1174763, hp := Block90880.hp1174763, r := 328884, t := 53587, hrt := by decide, hc1 := Block90880.hc11174763, hpExp := Block90880.hpExp1174763, ht := by decide },
  { original := ⟨90966, by norm_num⟩, p := 1174763, hp := Block90880.hp1174763, r := 434381, t := 28458, hrt := by decide, hc1 := Block90880.hc11174763, hpExp := Block90880.hpExp1174763, ht := by decide },
  { original := ⟨90967, by norm_num⟩, p := 1174763, hp := Block90880.hp1174763, r := 606768, t := 1092718, hrt := by decide, hc1 := Block90880.hc11174763, hpExp := Block90880.hpExp1174763, ht := by decide },
  { original := ⟨90968, by norm_num⟩, p := 1174769, hp := Block90880.hp1174769, r := 951502, t := 284664, hrt := by decide, hc1 := Block90880.hc11174769, hpExp := Block90880.hpExp1174769, ht := by decide },
  { original := ⟨90969, by norm_num⟩, p := 1174783, hp := Block90880.hp1174783, r := 870251, t := 123083, hrt := by decide, hc1 := Block90880.hc11174783, hpExp := Block90880.hpExp1174783, ht := by decide },
  { original := ⟨90970, by norm_num⟩, p := 1174793, hp := Block90880.hp1174793, r := 642007, t := 494533, hrt := by decide, hc1 := Block90880.hc11174793, hpExp := Block90880.hpExp1174793, ht := by decide },
  { original := ⟨90971, by norm_num⟩, p := 1174801, hp := Block90880.hp1174801, r := 819875, t := 513905, hrt := by decide, hc1 := Block90880.hc11174801, hpExp := Block90880.hpExp1174801, ht := by decide },
  { original := ⟨90972, by norm_num⟩, p := 1174829, hp := Block90880.hp1174829, r := 159225, t := 1110931, hrt := by decide, hc1 := Block90880.hc11174829, hpExp := Block90880.hpExp1174829, ht := by decide },
  { original := ⟨90973, by norm_num⟩, p := 1174847, hp := Block90880.hp1174847, r := 387460, t := 555751, hrt := by decide, hc1 := Block90880.hc11174847, hpExp := Block90880.hpExp1174847, ht := by decide },
  { original := ⟨90974, by norm_num⟩, p := 1174847, hp := Block90880.hp1174847, r := 817959, t := 949405, hrt := by decide, hc1 := Block90880.hc11174847, hpExp := Block90880.hpExp1174847, ht := by decide },
  { original := ⟨90975, by norm_num⟩, p := 1174847, hp := Block90880.hp1174847, r := 988529, t := 844538, hrt := by decide, hc1 := Block90880.hc11174847, hpExp := Block90880.hpExp1174847, ht := by decide },
  { original := ⟨90976, by norm_num⟩, p := 1174879, hp := Block90880.hp1174879, r := 936596, t := 905242, hrt := by decide, hc1 := Block90880.hc11174879, hpExp := Block90880.hpExp1174879, ht := by decide },
  { original := ⟨90977, by norm_num⟩, p := 1174883, hp := Block90880.hp1174883, r := 957792, t := 84950, hrt := by decide, hc1 := Block90880.hc11174883, hpExp := Block90880.hpExp1174883, ht := by decide },
  { original := ⟨90978, by norm_num⟩, p := 1174891, hp := Block90880.hp1174891, r := 403112, t := 941511, hrt := by decide, hc1 := Block90880.hc11174891, hpExp := Block90880.hpExp1174891, ht := by decide },
  { original := ⟨90979, by norm_num⟩, p := 1174919, hp := Block90880.hp1174919, r := 190687, t := 860112, hrt := by decide, hc1 := Block90880.hc11174919, hpExp := Block90880.hpExp1174919, ht := by decide },
  { original := ⟨90980, by norm_num⟩, p := 1174919, hp := Block90880.hp1174919, r := 846151, t := 832124, hrt := by decide, hc1 := Block90880.hc11174919, hpExp := Block90880.hpExp1174919, ht := by decide },
  { original := ⟨90981, by norm_num⟩, p := 1174919, hp := Block90880.hp1174919, r := 1127512, t := 657602, hrt := by decide, hc1 := Block90880.hc11174919, hpExp := Block90880.hpExp1174919, ht := by decide },
  { original := ⟨90982, by norm_num⟩, p := 1174949, hp := Block90880.hp1174949, r := 193258, t := 800670, hrt := by decide, hc1 := Block90880.hc11174949, hpExp := Block90880.hpExp1174949, ht := by decide },
  { original := ⟨90983, by norm_num⟩, p := 1174949, hp := Block90880.hp1174949, r := 436007, t := 1103524, hrt := by decide, hc1 := Block90880.hc11174949, hpExp := Block90880.hpExp1174949, ht := by decide },
  { original := ⟨90984, by norm_num⟩, p := 1174949, hp := Block90880.hp1174949, r := 846754, t := 445704, hrt := by decide, hc1 := Block90880.hc11174949, hpExp := Block90880.hpExp1174949, ht := by decide },
  { original := ⟨90985, by norm_num⟩, p := 1174951, hp := Block90880.hp1174951, r := 316994, t := 451612, hrt := by decide, hc1 := Block90880.hc11174951, hpExp := Block90880.hpExp1174951, ht := by decide },
  { original := ⟨90986, by norm_num⟩, p := 1174969, hp := Block90880.hp1174969, r := 524624, t := 1173224, hrt := by decide, hc1 := Block90880.hc11174969, hpExp := Block90880.hpExp1174969, ht := by decide },
  { original := ⟨90987, by norm_num⟩, p := 1175003, hp := Block90880.hp1175003, r := 114975, t := 488457, hrt := by decide, hc1 := Block90880.hc11175003, hpExp := Block90880.hpExp1175003, ht := by decide },
  { original := ⟨90988, by norm_num⟩, p := 1175003, hp := Block90880.hp1175003, r := 821707, t := 325310, hrt := by decide, hc1 := Block90880.hc11175003, hpExp := Block90880.hpExp1175003, ht := by decide },
  { original := ⟨90989, by norm_num⟩, p := 1175003, hp := Block90880.hp1175003, r := 998364, t := 361236, hrt := by decide, hc1 := Block90880.hc11175003, hpExp := Block90880.hpExp1175003, ht := by decide },
  { original := ⟨90990, by norm_num⟩, p := 1175029, hp := Block90880.hp1175029, r := 630991, t := 67356, hrt := by decide, hc1 := Block90880.hc11175029, hpExp := Block90880.hpExp1175029, ht := by decide },
  { original := ⟨90991, by norm_num⟩, p := 1175107, hp := Block90880.hp1175107, r := 850117, t := 415672, hrt := by decide, hc1 := Block90880.hc11175107, hpExp := Block90880.hpExp1175107, ht := by decide },
  { original := ⟨90992, by norm_num⟩, p := 1175173, hp := Block90880.hp1175173, r := 352017, t := 767682, hrt := by decide, hc1 := Block90880.hc11175173, hpExp := Block90880.hpExp1175173, ht := by decide },
  { original := ⟨90993, by norm_num⟩, p := 1175173, hp := Block90880.hp1175173, r := 563653, t := 702435, hrt := by decide, hc1 := Block90880.hc11175173, hpExp := Block90880.hpExp1175173, ht := by decide },
  { original := ⟨90994, by norm_num⟩, p := 1175173, hp := Block90880.hp1175173, r := 1100515, t := 880229, hrt := by decide, hc1 := Block90880.hc11175173, hpExp := Block90880.hpExp1175173, ht := by decide },
  { original := ⟨90995, by norm_num⟩, p := 1175191, hp := Block90880.hp1175191, r := 296179, t := 817381, hrt := by decide, hc1 := Block90880.hc11175191, hpExp := Block90880.hpExp1175191, ht := by decide },
  { original := ⟨90996, by norm_num⟩, p := 1175243, hp := Block90880.hp1175243, r := 7964, t := 659497, hrt := by decide, hc1 := Block90880.hc11175243, hpExp := Block90880.hpExp1175243, ht := by decide },
  { original := ⟨90997, by norm_num⟩, p := 1175243, hp := Block90880.hp1175243, r := 779465, t := 1039363, hrt := by decide, hc1 := Block90880.hc11175243, hpExp := Block90880.hpExp1175243, ht := by decide },
  { original := ⟨90998, by norm_num⟩, p := 1175243, hp := Block90880.hp1175243, r := 1113639, t := 651626, hrt := by decide, hc1 := Block90880.hc11175243, hpExp := Block90880.hpExp1175243, ht := by decide },
  { original := ⟨90999, by norm_num⟩, p := 1175249, hp := Block90880.hp1175249, r := 301523, t := 522062, hrt := by decide, hc1 := Block90880.hc11175249, hpExp := Block90880.hpExp1175249, ht := by decide },
  { original := ⟨91000, by norm_num⟩, p := 1175257, hp := Block90880.hp1175257, r := 820227, t := 383438, hrt := by decide, hc1 := Block90880.hc11175257, hpExp := Block90880.hpExp1175257, ht := by decide },
  { original := ⟨91001, by norm_num⟩, p := 1175267, hp := Block90880.hp1175267, r := 745593, t := 17781, hrt := by decide, hc1 := Block90880.hc11175267, hpExp := Block90880.hpExp1175267, ht := by decide },
  { original := ⟨91002, by norm_num⟩, p := 1175351, hp := Block90880.hp1175351, r := 166420, t := 425762, hrt := by decide, hc1 := Block90880.hc11175351, hpExp := Block90880.hpExp1175351, ht := by decide },
  { original := ⟨91003, by norm_num⟩, p := 1175353, hp := Block90880.hp1175353, r := 629382, t := 427272, hrt := by decide, hc1 := Block90880.hc11175353, hpExp := Block90880.hpExp1175353, ht := by decide },
  { original := ⟨91004, by norm_num⟩, p := 1175371, hp := Block90880.hp1175371, r := 629898, t := 289557, hrt := by decide, hc1 := Block90880.hc11175371, hpExp := Block90880.hpExp1175371, ht := by decide },
  { original := ⟨91005, by norm_num⟩, p := 1175389, hp := Block90880.hp1175389, r := 515600, t := 889414, hrt := by decide, hc1 := Block90880.hc11175389, hpExp := Block90880.hpExp1175389, ht := by decide },
  { original := ⟨91006, by norm_num⟩, p := 1175437, hp := Block90880.hp1175437, r := 909190, t := 321411, hrt := by decide, hc1 := Block90880.hc11175437, hpExp := Block90880.hpExp1175437, ht := by decide },
  { original := ⟨91007, by norm_num⟩, p := 1175479, hp := Block90880.hp1175479, r := 97903, t := 870025, hrt := by decide, hc1 := Block90880.hc11175479, hpExp := Block90880.hpExp1175479, ht := by decide },
  { original := ⟨91008, by norm_num⟩, p := 1175483, hp := Block90880.hp1175483, r := 110699, t := 914332, hrt := by decide, hc1 := Block90880.hc11175483, hpExp := Block90880.hpExp1175483, ht := by decide },
  { original := ⟨91009, by norm_num⟩, p := 1175561, hp := Block90880.hp1175561, r := 481730, t := 706741, hrt := by decide, hc1 := Block90880.hc11175561, hpExp := Block90880.hpExp1175561, ht := by decide },
  { original := ⟨91010, by norm_num⟩, p := 1175569, hp := Block90880.hp1175569, r := 274442, t := 743369, hrt := by decide, hc1 := Block90880.hc11175569, hpExp := Block90880.hpExp1175569, ht := by decide },
  { original := ⟨91011, by norm_num⟩, p := 1175591, hp := Block90880.hp1175591, r := 24906, t := 1097508, hrt := by decide, hc1 := Block90880.hc11175591, hpExp := Block90880.hpExp1175591, ht := by decide },
  { original := ⟨91012, by norm_num⟩, p := 1175591, hp := Block90880.hp1175591, r := 465107, t := 813475, hrt := by decide, hc1 := Block90880.hc11175591, hpExp := Block90880.hpExp1175591, ht := by decide },
  { original := ⟨91013, by norm_num⟩, p := 1175591, hp := Block90880.hp1175591, r := 1157758, t := 440199, hrt := by decide, hc1 := Block90880.hc11175591, hpExp := Block90880.hpExp1175591, ht := by decide },
  { original := ⟨91014, by norm_num⟩, p := 1175617, hp := Block90880.hp1175617, r := 37325, t := 534196, hrt := by decide, hc1 := Block90880.hc11175617, hpExp := Block90880.hpExp1175617, ht := by decide },
  { original := ⟨91015, by norm_num⟩, p := 1175617, hp := Block90880.hp1175617, r := 625861, t := 578050, hrt := by decide, hc1 := Block90880.hc11175617, hpExp := Block90880.hpExp1175617, ht := by decide },
  { original := ⟨91016, by norm_num⟩, p := 1175617, hp := Block90880.hp1175617, r := 1039662, t := 63371, hrt := by decide, hc1 := Block90880.hc11175617, hpExp := Block90880.hpExp1175617, ht := by decide },
  { original := ⟨91017, by norm_num⟩, p := 1175627, hp := Block90880.hp1175627, r := 292236, t := 896228, hrt := by decide, hc1 := Block90880.hc11175627, hpExp := Block90880.hpExp1175627, ht := by decide },
  { original := ⟨91018, by norm_num⟩, p := 1175651, hp := Block90880.hp1175651, r := 24660, t := 660453, hrt := by decide, hc1 := Block90880.hc11175651, hpExp := Block90880.hpExp1175651, ht := by decide },
  { original := ⟨91019, by norm_num⟩, p := 1175677, hp := Block90880.hp1175677, r := 251788, t := 516069, hrt := by decide, hc1 := Block90880.hc11175677, hpExp := Block90880.hpExp1175677, ht := by decide },
  { original := ⟨91020, by norm_num⟩, p := 1175683, hp := Block90880.hp1175683, r := 797972, t := 103481, hrt := by decide, hc1 := Block90880.hc11175683, hpExp := Block90880.hpExp1175683, ht := by decide },
  { original := ⟨91021, by norm_num⟩, p := 1175687, hp := Block90880.hp1175687, r := 1026269, t := 605079, hrt := by decide, hc1 := Block90880.hc11175687, hpExp := Block90880.hpExp1175687, ht := by decide },
  { original := ⟨91022, by norm_num⟩, p := 1175711, hp := Block90880.hp1175711, r := 482095, t := 264644, hrt := by decide, hc1 := Block90880.hc11175711, hpExp := Block90880.hpExp1175711, ht := by decide },
  { original := ⟨91023, by norm_num⟩, p := 1175717, hp := Block90880.hp1175717, r := 475650, t := 29154, hrt := by decide, hc1 := Block90880.hc11175717, hpExp := Block90880.hpExp1175717, ht := by decide },
  { original := ⟨91024, by norm_num⟩, p := 1175743, hp := Block90880.hp1175743, r := 590218, t := 735802, hrt := by decide, hc1 := Block90880.hc11175743, hpExp := Block90880.hpExp1175743, ht := by decide },
  { original := ⟨91025, by norm_num⟩, p := 1175791, hp := Block90880.hp1175791, r := 332788, t := 1041075, hrt := by decide, hc1 := Block90880.hc11175791, hpExp := Block90880.hpExp1175791, ht := by decide },
  { original := ⟨91026, by norm_num⟩, p := 1175791, hp := Block90880.hp1175791, r := 863663, t := 1019065, hrt := by decide, hc1 := Block90880.hc11175791, hpExp := Block90880.hpExp1175791, ht := by decide },
  { original := ⟨91027, by norm_num⟩, p := 1175791, hp := Block90880.hp1175791, r := 1050107, t := 291442, hrt := by decide, hc1 := Block90880.hc11175791, hpExp := Block90880.hpExp1175791, ht := by decide },
  { original := ⟨91028, by norm_num⟩, p := 1175803, hp := Block90880.hp1175803, r := 673052, t := 1124417, hrt := by decide, hc1 := Block90880.hc11175803, hpExp := Block90880.hpExp1175803, ht := by decide },
  { original := ⟨91029, by norm_num⟩, p := 1175819, hp := Block90880.hp1175819, r := 290237, t := 392932, hrt := by decide, hc1 := Block90880.hc11175819, hpExp := Block90880.hpExp1175819, ht := by decide },
  { original := ⟨91030, by norm_num⟩, p := 1175821, hp := Block90880.hp1175821, r := 973376, t := 431623, hrt := by decide, hc1 := Block90880.hc11175821, hpExp := Block90880.hpExp1175821, ht := by decide },
  { original := ⟨91031, by norm_num⟩, p := 1175849, hp := Block90880.hp1175849, r := 142487, t := 1096020, hrt := by decide, hc1 := Block90880.hc11175849, hpExp := Block90880.hpExp1175849, ht := by decide },
  { original := ⟨91032, by norm_num⟩, p := 1175857, hp := Block90880.hp1175857, r := 585837, t := 1083510, hrt := by decide, hc1 := Block90880.hc11175857, hpExp := Block90880.hpExp1175857, ht := by decide },
  { original := ⟨91033, by norm_num⟩, p := 1175887, hp := Block90880.hp1175887, r := 925758, t := 1044793, hrt := by decide, hc1 := Block90880.hc11175887, hpExp := Block90880.hpExp1175887, ht := by decide },
  { original := ⟨91034, by norm_num⟩, p := 1175899, hp := Block90880.hp1175899, r := 835305, t := 919650, hrt := by decide, hc1 := Block90880.hc11175899, hpExp := Block90880.hpExp1175899, ht := by decide },
  { original := ⟨91035, by norm_num⟩, p := 1175927, hp := Block90880.hp1175927, r := 514421, t := 1086710, hrt := by decide, hc1 := Block90880.hc11175927, hpExp := Block90880.hpExp1175927, ht := by decide },
  { original := ⟨91036, by norm_num⟩, p := 1175939, hp := Block90880.hp1175939, r := 170834, t := 358924, hrt := by decide, hc1 := Block90880.hc11175939, hpExp := Block90880.hpExp1175939, ht := by decide },
  { original := ⟨91037, by norm_num⟩, p := 1175953, hp := Block90880.hp1175953, r := 670691, t := 231459, hrt := by decide, hc1 := Block90880.hc11175953, hpExp := Block90880.hpExp1175953, ht := by decide },
  { original := ⟨91038, by norm_num⟩, p := 1175959, hp := Block90880.hp1175959, r := 1017292, t := 126452, hrt := by decide, hc1 := Block90880.hc11175959, hpExp := Block90880.hpExp1175959, ht := by decide },
  { original := ⟨91039, by norm_num⟩, p := 1175963, hp := Block90880.hp1175963, r := 182114, t := 386591, hrt := by decide, hc1 := Block90880.hc11175963, hpExp := Block90880.hpExp1175963, ht := by decide },
  { original := ⟨91040, by norm_num⟩, p := 1175963, hp := Block90880.hp1175963, r := 549354, t := 503314, hrt := by decide, hc1 := Block90880.hc11175963, hpExp := Block90880.hpExp1175963, ht := by decide },
  { original := ⟨91041, by norm_num⟩, p := 1175963, hp := Block90880.hp1175963, r := 599853, t := 286058, hrt := by decide, hc1 := Block90880.hc11175963, hpExp := Block90880.hpExp1175963, ht := by decide },
  { original := ⟨91042, by norm_num⟩, p := 1175989, hp := Block90880.hp1175989, r := 708837, t := 317570, hrt := by decide, hc1 := Block90880.hc11175989, hpExp := Block90880.hpExp1175989, ht := by decide },
  { original := ⟨91043, by norm_num⟩, p := 1176023, hp := Block90880.hp1176023, r := 450472, t := 1035394, hrt := by decide, hc1 := Block90880.hc11176023, hpExp := Block90880.hpExp1176023, ht := by decide },
  { original := ⟨91044, by norm_num⟩, p := 1176029, hp := Block90880.hp1176029, r := 118382, t := 325313, hrt := by decide, hc1 := Block90880.hc11176029, hpExp := Block90880.hpExp1176029, ht := by decide },
  { original := ⟨91045, by norm_num⟩, p := 1176041, hp := Block90880.hp1176041, r := 677637, t := 399822, hrt := by decide, hc1 := Block90880.hc11176041, hpExp := Block90880.hpExp1176041, ht := by decide },
  { original := ⟨91046, by norm_num⟩, p := 1176061, hp := Block90880.hp1176061, r := 365402, t := 643065, hrt := by decide, hc1 := Block90880.hc11176061, hpExp := Block90880.hpExp1176061, ht := by decide },
  { original := ⟨91047, by norm_num⟩, p := 1176083, hp := Block90880.hp1176083, r := 371705, t := 482521, hrt := by decide, hc1 := Block90880.hc11176083, hpExp := Block90880.hpExp1176083, ht := by decide },
  { original := ⟨91048, by norm_num⟩, p := 1176113, hp := Block90880.hp1176113, r := 672694, t := 390249, hrt := by decide, hc1 := Block90880.hc11176113, hpExp := Block90880.hpExp1176113, ht := by decide },
  { original := ⟨91049, by norm_num⟩, p := 1176137, hp := Block90880.hp1176137, r := 336702, t := 343864, hrt := by decide, hc1 := Block90880.hc11176137, hpExp := Block90880.hpExp1176137, ht := by decide },
  { original := ⟨91050, by norm_num⟩, p := 1176137, hp := Block90880.hp1176137, r := 727362, t := 551744, hrt := by decide, hc1 := Block90880.hc11176137, hpExp := Block90880.hpExp1176137, ht := by decide },
  { original := ⟨91051, by norm_num⟩, p := 1176137, hp := Block90880.hp1176137, r := 853273, t := 280529, hrt := by decide, hc1 := Block90880.hc11176137, hpExp := Block90880.hpExp1176137, ht := by decide },
  { original := ⟨91052, by norm_num⟩, p := 1176163, hp := Block90880.hp1176163, r := 327964, t := 300861, hrt := by decide, hc1 := Block90880.hc11176163, hpExp := Block90880.hpExp1176163, ht := by decide },
  { original := ⟨91053, by norm_num⟩, p := 1176163, hp := Block90880.hp1176163, r := 350147, t := 270897, hrt := by decide, hc1 := Block90880.hc11176163, hpExp := Block90880.hpExp1176163, ht := by decide },
  { original := ⟨91054, by norm_num⟩, p := 1176163, hp := Block90880.hp1176163, r := 508958, t := 604405, hrt := by decide, hc1 := Block90880.hc11176163, hpExp := Block90880.hpExp1176163, ht := by decide },
  { original := ⟨91055, by norm_num⟩, p := 1176173, hp := Block90880.hp1176173, r := 627676, t := 123084, hrt := by decide, hc1 := Block90880.hc11176173, hpExp := Block90880.hpExp1176173, ht := by decide },
  { original := ⟨91056, by norm_num⟩, p := 1176221, hp := Block90880.hp1176221, r := 465475, t := 873115, hrt := by decide, hc1 := Block90880.hc11176221, hpExp := Block90880.hpExp1176221, ht := by decide },
  { original := ⟨91057, by norm_num⟩, p := 1176223, hp := Block90880.hp1176223, r := 1169585, t := 804901, hrt := by decide, hc1 := Block90880.hc11176223, hpExp := Block90880.hpExp1176223, ht := by decide },
  { original := ⟨91058, by norm_num⟩, p := 1176239, hp := Block90880.hp1176239, r := 80800, t := 157406, hrt := by decide, hc1 := Block90880.hc11176239, hpExp := Block90880.hpExp1176239, ht := by decide },
  { original := ⟨91059, by norm_num⟩, p := 1176277, hp := Block90880.hp1176277, r := 458501, t := 217891, hrt := by decide, hc1 := Block90880.hc11176277, hpExp := Block90880.hpExp1176277, ht := by decide },
  { original := ⟨91060, by norm_num⟩, p := 1176293, hp := Block90880.hp1176293, r := 158233, t := 196244, hrt := by decide, hc1 := Block90880.hc11176293, hpExp := Block90880.hpExp1176293, ht := by decide },
  { original := ⟨91061, by norm_num⟩, p := 1176323, hp := Block90880.hp1176323, r := 1113535, t := 871654, hrt := by decide, hc1 := Block90880.hc11176323, hpExp := Block90880.hpExp1176323, ht := by decide },
  { original := ⟨91062, by norm_num⟩, p := 1176353, hp := Block90880.hp1176353, r := 187077, t := 868582, hrt := by decide, hc1 := Block90880.hc11176353, hpExp := Block90880.hpExp1176353, ht := by decide },
  { original := ⟨91063, by norm_num⟩, p := 1176353, hp := Block90880.hp1176353, r := 409945, t := 896383, hrt := by decide, hc1 := Block90880.hc11176353, hpExp := Block90880.hpExp1176353, ht := by decide },
  { original := ⟨91064, by norm_num⟩, p := 1176353, hp := Block90880.hp1176353, r := 809920, t := 587741, hrt := by decide, hc1 := Block90880.hc11176353, hpExp := Block90880.hpExp1176353, ht := by decide },
  { original := ⟨91065, by norm_num⟩, p := 1176367, hp := Block90880.hp1176367, r := 102719, t := 40411, hrt := by decide, hc1 := Block90880.hc11176367, hpExp := Block90880.hpExp1176367, ht := by decide },
  { original := ⟨91066, by norm_num⟩, p := 1176367, hp := Block90880.hp1176367, r := 195238, t := 537536, hrt := by decide, hc1 := Block90880.hc11176367, hpExp := Block90880.hpExp1176367, ht := by decide },
  { original := ⟨91067, by norm_num⟩, p := 1176367, hp := Block90880.hp1176367, r := 379991, t := 598420, hrt := by decide, hc1 := Block90880.hc11176367, hpExp := Block90880.hpExp1176367, ht := by decide },
  { original := ⟨91068, by norm_num⟩, p := 1176421, hp := Block90880.hp1176421, r := 595543, t := 12405, hrt := by decide, hc1 := Block90880.hc11176421, hpExp := Block90880.hpExp1176421, ht := by decide },
  { original := ⟨91069, by norm_num⟩, p := 1176433, hp := Block90880.hp1176433, r := 1064994, t := 672359, hrt := by decide, hc1 := Block90880.hc11176433, hpExp := Block90880.hpExp1176433, ht := by decide },
  { original := ⟨91070, by norm_num⟩, p := 1176463, hp := Block90880.hp1176463, r := 197390, t := 162069, hrt := by decide, hc1 := Block90880.hc11176463, hpExp := Block90880.hpExp1176463, ht := by decide },
  { original := ⟨91071, by norm_num⟩, p := 1176463, hp := Block90880.hp1176463, r := 478072, t := 273133, hrt := by decide, hc1 := Block90880.hc11176463, hpExp := Block90880.hpExp1176463, ht := by decide },
  { original := ⟨91072, by norm_num⟩, p := 1176463, hp := Block90880.hp1176463, r := 713129, t := 741261, hrt := by decide, hc1 := Block90880.hc11176463, hpExp := Block90880.hpExp1176463, ht := by decide },
  { original := ⟨91073, by norm_num⟩, p := 1176529, hp := Block90880.hp1176529, r := 688316, t := 101911, hrt := by decide, hc1 := Block90880.hc11176529, hpExp := Block90880.hpExp1176529, ht := by decide },
  { original := ⟨91074, by norm_num⟩, p := 1176533, hp := Block90880.hp1176533, r := 458981, t := 532372, hrt := by decide, hc1 := Block90880.hc11176533, hpExp := Block90880.hpExp1176533, ht := by decide },
  { original := ⟨91075, by norm_num⟩, p := 1176557, hp := Block90880.hp1176557, r := 268464, t := 1159161, hrt := by decide, hc1 := Block90880.hc11176557, hpExp := Block90880.hpExp1176557, ht := by decide },
  { original := ⟨91076, by norm_num⟩, p := 1176557, hp := Block90880.hp1176557, r := 571132, t := 713705, hrt := by decide, hc1 := Block90880.hc11176557, hpExp := Block90880.hpExp1176557, ht := by decide },
  { original := ⟨91077, by norm_num⟩, p := 1176557, hp := Block90880.hp1176557, r := 580082, t := 480248, hrt := by decide, hc1 := Block90880.hc11176557, hpExp := Block90880.hpExp1176557, ht := by decide },
  { original := ⟨91078, by norm_num⟩, p := 1176589, hp := Block90880.hp1176589, r := 670503, t := 161585, hrt := by decide, hc1 := Block90880.hc11176589, hpExp := Block90880.hpExp1176589, ht := by decide },
  { original := ⟨91079, by norm_num⟩, p := 1176601, hp := Block90880.hp1176601, r := 990675, t := 764630, hrt := by decide, hc1 := Block90880.hc11176601, hpExp := Block90880.hpExp1176601, ht := by decide },
  { original := ⟨91080, by norm_num⟩, p := 1176631, hp := Block90880.hp1176631, r := 764866, t := 1025237, hrt := by decide, hc1 := Block90880.hc11176631, hpExp := Block90880.hpExp1176631, ht := by decide },
  { original := ⟨91081, by norm_num⟩, p := 1176641, hp := Block90880.hp1176641, r := 964068, t := 806630, hrt := by decide, hc1 := Block90880.hc11176641, hpExp := Block90880.hpExp1176641, ht := by decide },
  { original := ⟨91082, by norm_num⟩, p := 1176671, hp := Block90880.hp1176671, r := 580094, t := 482356, hrt := by decide, hc1 := Block90880.hc11176671, hpExp := Block90880.hpExp1176671, ht := by decide },
  { original := ⟨91083, by norm_num⟩, p := 1176673, hp := Block90880.hp1176673, r := 92138, t := 812935, hrt := by decide, hc1 := Block90880.hc11176673, hpExp := Block90880.hpExp1176673, ht := by decide },
  { original := ⟨91084, by norm_num⟩, p := 1176713, hp := Block90880.hp1176713, r := 375892, t := 960429, hrt := by decide, hc1 := Block90880.hc11176713, hpExp := Block90880.hpExp1176713, ht := by decide },
  { original := ⟨91085, by norm_num⟩, p := 1176737, hp := Block90880.hp1176737, r := 33765, t := 657430, hrt := by decide, hc1 := Block90880.hc11176737, hpExp := Block90880.hpExp1176737, ht := by decide },
  { original := ⟨91086, by norm_num⟩, p := 1176737, hp := Block90880.hp1176737, r := 82855, t := 688123, hrt := by decide, hc1 := Block90880.hc11176737, hpExp := Block90880.hpExp1176737, ht := by decide },
  { original := ⟨91087, by norm_num⟩, p := 1176737, hp := Block90880.hp1176737, r := 86345, t := 1007921, hrt := by decide, hc1 := Block90880.hc11176737, hpExp := Block90880.hpExp1176737, ht := by decide },
  { original := ⟨91088, by norm_num⟩, p := 1176779, hp := Block90880.hp1176779, r := 12940, t := 362568, hrt := by decide, hc1 := Block90880.hc11176779, hpExp := Block90880.hpExp1176779, ht := by decide },
  { original := ⟨91089, by norm_num⟩, p := 1176779, hp := Block90880.hp1176779, r := 93104, t := 599345, hrt := by decide, hc1 := Block90880.hc11176779, hpExp := Block90880.hpExp1176779, ht := by decide },
  { original := ⟨91090, by norm_num⟩, p := 1176779, hp := Block90880.hp1176779, r := 682568, t := 214866, hrt := by decide, hc1 := Block90880.hc11176779, hpExp := Block90880.hpExp1176779, ht := by decide },
  { original := ⟨91091, by norm_num⟩, p := 1176827, hp := Block90880.hp1176827, r := 1133198, t := 407900, hrt := by decide, hc1 := Block90880.hc11176827, hpExp := Block90880.hpExp1176827, ht := by decide },
  { original := ⟨91092, by norm_num⟩, p := 1176869, hp := Block90880.hp1176869, r := 566524, t := 95495, hrt := by decide, hc1 := Block90880.hc11176869, hpExp := Block90880.hpExp1176869, ht := by decide },
  { original := ⟨91093, by norm_num⟩, p := 1176871, hp := Block90880.hp1176871, r := 351025, t := 811794, hrt := by decide, hc1 := Block90880.hc11176871, hpExp := Block90880.hpExp1176871, ht := by decide },
  { original := ⟨91094, by norm_num⟩, p := 1176881, hp := Block90880.hp1176881, r := 659552, t := 341554, hrt := by decide, hc1 := Block90880.hc11176881, hpExp := Block90880.hpExp1176881, ht := by decide },
  { original := ⟨91095, by norm_num⟩, p := 1176911, hp := Block90880.hp1176911, r := 228347, t := 715544, hrt := by decide, hc1 := Block90880.hc11176911, hpExp := Block90880.hpExp1176911, ht := by decide },
  { original := ⟨91096, by norm_num⟩, p := 1176911, hp := Block90880.hp1176911, r := 378995, t := 375732, hrt := by decide, hc1 := Block90880.hc11176911, hpExp := Block90880.hpExp1176911, ht := by decide },
  { original := ⟨91097, by norm_num⟩, p := 1176911, hp := Block90880.hp1176911, r := 834799, t := 85635, hrt := by decide, hc1 := Block90880.hc11176911, hpExp := Block90880.hpExp1176911, ht := by decide },
  { original := ⟨91098, by norm_num⟩, p := 1176937, hp := Block90880.hp1176937, r := 904934, t := 498928, hrt := by decide, hc1 := Block90880.hc11176937, hpExp := Block90880.hpExp1176937, ht := by decide },
  { original := ⟨91099, by norm_num⟩, p := 1176943, hp := Block90880.hp1176943, r := 1107451, t := 328317, hrt := by decide, hc1 := Block90880.hc11176943, hpExp := Block90880.hpExp1176943, ht := by decide },
  { original := ⟨91100, by norm_num⟩, p := 1176949, hp := Block90880.hp1176949, r := 291136, t := 1103211, hrt := by decide, hc1 := Block90880.hc11176949, hpExp := Block90880.hpExp1176949, ht := by decide },
  { original := ⟨91101, by norm_num⟩, p := 1176949, hp := Block90880.hp1176949, r := 805367, t := 953036, hrt := by decide, hc1 := Block90880.hc11176949, hpExp := Block90880.hpExp1176949, ht := by decide },
  { original := ⟨91102, by norm_num⟩, p := 1176949, hp := Block90880.hp1176949, r := 813674, t := 297651, hrt := by decide, hc1 := Block90880.hc11176949, hpExp := Block90880.hpExp1176949, ht := by decide },
  { original := ⟨91103, by norm_num⟩, p := 1176983, hp := Block90880.hp1176983, r := 771041, t := 259228, hrt := by decide, hc1 := Block90880.hc11176983, hpExp := Block90880.hpExp1176983, ht := by decide },
  { original := ⟨91104, by norm_num⟩, p := 1176983, hp := Block90880.hp1176983, r := 875610, t := 1010822, hrt := by decide, hc1 := Block90880.hc11176983, hpExp := Block90880.hpExp1176983, ht := by decide },
  { original := ⟨91105, by norm_num⟩, p := 1176983, hp := Block90880.hp1176983, r := 935844, t := 1083916, hrt := by decide, hc1 := Block90880.hc11176983, hpExp := Block90880.hpExp1176983, ht := by decide },
  { original := ⟨91106, by norm_num⟩, p := 1177009, hp := Block90880.hp1177009, r := 446278, t := 197923, hrt := by decide, hc1 := Block90880.hc11177009, hpExp := Block90880.hpExp1177009, ht := by decide },
  { original := ⟨91107, by norm_num⟩, p := 1177027, hp := Block90880.hp1177027, r := 714311, t := 789121, hrt := by decide, hc1 := Block90880.hc11177027, hpExp := Block90880.hpExp1177027, ht := by decide },
  { original := ⟨91108, by norm_num⟩, p := 1177093, hp := Block90880.hp1177093, r := 469180, t := 885894, hrt := by decide, hc1 := Block90880.hc11177093, hpExp := Block90880.hpExp1177093, ht := by decide },
  { original := ⟨91109, by norm_num⟩, p := 1177093, hp := Block90880.hp1177093, r := 736201, t := 552853, hrt := by decide, hc1 := Block90880.hc11177093, hpExp := Block90880.hpExp1177093, ht := by decide },
  { original := ⟨91110, by norm_num⟩, p := 1177093, hp := Block90880.hp1177093, r := 1089650, t := 915439, hrt := by decide, hc1 := Block90880.hc11177093, hpExp := Block90880.hpExp1177093, ht := by decide },
  { original := ⟨91111, by norm_num⟩, p := 1177103, hp := Block90880.hp1177103, r := 435579, t := 1007893, hrt := by decide, hc1 := Block90880.hc11177103, hpExp := Block90880.hpExp1177103, ht := by decide },
  { original := ⟨91112, by norm_num⟩, p := 1177129, hp := Block90880.hp1177129, r := 231913, t := 564379, hrt := by decide, hc1 := Block90880.hc11177129, hpExp := Block90880.hpExp1177129, ht := by decide },
  { original := ⟨91113, by norm_num⟩, p := 1177129, hp := Block90880.hp1177129, r := 1028496, t := 985955, hrt := by decide, hc1 := Block90880.hc11177129, hpExp := Block90880.hpExp1177129, ht := by decide },
  { original := ⟨91114, by norm_num⟩, p := 1177129, hp := Block90880.hp1177129, r := 1125915, t := 803924, hrt := by decide, hc1 := Block90880.hc11177129, hpExp := Block90880.hpExp1177129, ht := by decide },
  { original := ⟨91115, by norm_num⟩, p := 1177147, hp := Block90880.hp1177147, r := 109236, t := 594878, hrt := by decide, hc1 := Block90880.hc11177147, hpExp := Block90880.hpExp1177147, ht := by decide },
  { original := ⟨91116, by norm_num⟩, p := 1177157, hp := Block90880.hp1177157, r := 18386, t := 890560, hrt := by decide, hc1 := Block90880.hc11177157, hpExp := Block90880.hpExp1177157, ht := by decide },
  { original := ⟨91117, by norm_num⟩, p := 1177157, hp := Block90880.hp1177157, r := 821966, t := 1003404, hrt := by decide, hc1 := Block90880.hc11177157, hpExp := Block90880.hpExp1177157, ht := by decide },
  { original := ⟨91118, by norm_num⟩, p := 1177157, hp := Block90880.hp1177157, r := 995999, t := 460350, hrt := by decide, hc1 := Block90880.hc11177157, hpExp := Block90880.hpExp1177157, ht := by decide },
  { original := ⟨91119, by norm_num⟩, p := 1177171, hp := Block90880.hp1177171, r := 490870, t := 1073244, hrt := by decide, hc1 := Block90880.hc11177171, hpExp := Block90880.hpExp1177171, ht := by decide },
  { original := ⟨91120, by norm_num⟩, p := 1177201, hp := Block90880.hp1177201, r := 801270, t := 412234, hrt := by decide, hc1 := Block90880.hc11177201, hpExp := Block90880.hpExp1177201, ht := by decide },
  { original := ⟨91121, by norm_num⟩, p := 1177207, hp := Block90880.hp1177207, r := 37661, t := 853465, hrt := by decide, hc1 := Block90880.hc11177207, hpExp := Block90880.hpExp1177207, ht := by decide },
  { original := ⟨91122, by norm_num⟩, p := 1177207, hp := Block90880.hp1177207, r := 115294, t := 1147050, hrt := by decide, hc1 := Block90880.hc11177207, hpExp := Block90880.hpExp1177207, ht := by decide },
  { original := ⟨91123, by norm_num⟩, p := 1177207, hp := Block90880.hp1177207, r := 971813, t := 353899, hrt := by decide, hc1 := Block90880.hc11177207, hpExp := Block90880.hpExp1177207, ht := by decide },
  { original := ⟨91124, by norm_num⟩, p := 1177219, hp := Block90880.hp1177219, r := 459182, t := 692266, hrt := by decide, hc1 := Block90880.hc11177219, hpExp := Block90880.hpExp1177219, ht := by decide },
  { original := ⟨91125, by norm_num⟩, p := 1177223, hp := Block90880.hp1177223, r := 900096, t := 929198, hrt := by decide, hc1 := Block90880.hc11177223, hpExp := Block90880.hpExp1177223, ht := by decide },
  { original := ⟨91126, by norm_num⟩, p := 1177237, hp := Block90880.hp1177237, r := 1109253, t := 1050535, hrt := by decide, hc1 := Block90880.hc11177237, hpExp := Block90880.hpExp1177237, ht := by decide },
  { original := ⟨91127, by norm_num⟩, p := 1177247, hp := Block90880.hp1177247, r := 291160, t := 996714, hrt := by decide, hc1 := Block90880.hc11177247, hpExp := Block90880.hpExp1177247, ht := by decide },
  { original := ⟨91128, by norm_num⟩, p := 1177331, hp := Block90880.hp1177331, r := 54804, t := 404768, hrt := by decide, hc1 := Block90880.hc11177331, hpExp := Block90880.hpExp1177331, ht := by decide },
  { original := ⟨91129, by norm_num⟩, p := 1177331, hp := Block90880.hp1177331, r := 360795, t := 277808, hrt := by decide, hc1 := Block90880.hc11177331, hpExp := Block90880.hpExp1177331, ht := by decide },
  { original := ⟨91130, by norm_num⟩, p := 1177331, hp := Block90880.hp1177331, r := 455215, t := 494755, hrt := by decide, hc1 := Block90880.hc11177331, hpExp := Block90880.hpExp1177331, ht := by decide },
  { original := ⟨91131, by norm_num⟩, p := 1177427, hp := Block90880.hp1177427, r := 56954, t := 20504, hrt := by decide, hc1 := Block90880.hc11177427, hpExp := Block90880.hpExp1177427, ht := by decide },
  { original := ⟨91132, by norm_num⟩, p := 1177427, hp := Block90880.hp1177427, r := 758493, t := 838263, hrt := by decide, hc1 := Block90880.hc11177427, hpExp := Block90880.hpExp1177427, ht := by decide },
  { original := ⟨91133, by norm_num⟩, p := 1177427, hp := Block90880.hp1177427, r := 1046459, t := 318660, hrt := by decide, hc1 := Block90880.hc11177427, hpExp := Block90880.hpExp1177427, ht := by decide },
  { original := ⟨91134, by norm_num⟩, p := 1177433, hp := Block90880.hp1177433, r := 1100329, t := 1122066, hrt := by decide, hc1 := Block90880.hc11177433, hpExp := Block90880.hpExp1177433, ht := by decide },
  { original := ⟨91135, by norm_num⟩, p := 1177447, hp := Block90880.hp1177447, r := 308994, t := 188535, hrt := by decide, hc1 := Block90880.hc11177447, hpExp := Block90880.hpExp1177447, ht := by decide },
  { original := ⟨91136, by norm_num⟩, p := 1177447, hp := Block90880.hp1177447, r := 605724, t := 147961, hrt := by decide, hc1 := Block90880.hc11177447, hpExp := Block90880.hpExp1177447, ht := by decide },
  { original := ⟨91137, by norm_num⟩, p := 1177447, hp := Block90880.hp1177447, r := 1150908, t := 840951, hrt := by decide, hc1 := Block90880.hc11177447, hpExp := Block90880.hpExp1177447, ht := by decide },
  { original := ⟨91138, by norm_num⟩, p := 1177453, hp := Block90880.hp1177453, r := 887305, t := 247684, hrt := by decide, hc1 := Block90880.hc11177453, hpExp := Block90880.hpExp1177453, ht := by decide },
  { original := ⟨91139, by norm_num⟩, p := 1177459, hp := Block90880.hp1177459, r := 503337, t := 76592, hrt := by decide, hc1 := Block90880.hc11177459, hpExp := Block90880.hpExp1177459, ht := by decide },
  { original := ⟨91140, by norm_num⟩, p := 1177489, hp := Block90880.hp1177489, r := 1168056, t := 463216, hrt := by decide, hc1 := Block90880.hc11177489, hpExp := Block90880.hpExp1177489, ht := by decide },
  { original := ⟨91141, by norm_num⟩, p := 1177499, hp := Block90880.hp1177499, r := 839227, t := 986813, hrt := by decide, hc1 := Block90880.hc11177499, hpExp := Block90880.hpExp1177499, ht := by decide },
  { original := ⟨91142, by norm_num⟩, p := 1177507, hp := Block90880.hp1177507, r := 1173700, t := 289582, hrt := by decide, hc1 := Block90880.hc11177507, hpExp := Block90880.hpExp1177507, ht := by decide },
  { original := ⟨91143, by norm_num⟩, p := 1177513, hp := Block90880.hp1177513, r := 383352, t := 713322, hrt := by decide, hc1 := Block90880.hc11177513, hpExp := Block90880.hpExp1177513, ht := by decide },
  { original := ⟨91144, by norm_num⟩, p := 1177513, hp := Block90880.hp1177513, r := 512682, t := 232721, hrt := by decide, hc1 := Block90880.hc11177513, hpExp := Block90880.hpExp1177513, ht := by decide },
  { original := ⟨91145, by norm_num⟩, p := 1177513, hp := Block90880.hp1177513, r := 822430, t := 231470, hrt := by decide, hc1 := Block90880.hc11177513, hpExp := Block90880.hpExp1177513, ht := by decide },
  { original := ⟨91146, by norm_num⟩, p := 1177529, hp := Block90880.hp1177529, r := 145230, t := 876428, hrt := by decide, hc1 := Block90880.hc11177529, hpExp := Block90880.hpExp1177529, ht := by decide },
  { original := ⟨91147, by norm_num⟩, p := 1177529, hp := Block90880.hp1177529, r := 892206, t := 1068122, hrt := by decide, hc1 := Block90880.hc11177529, hpExp := Block90880.hpExp1177529, ht := by decide },
  { original := ⟨91148, by norm_num⟩, p := 1177529, hp := Block90880.hp1177529, r := 963368, t := 410508, hrt := by decide, hc1 := Block90880.hc11177529, hpExp := Block90880.hpExp1177529, ht := by decide },
  { original := ⟨91149, by norm_num⟩, p := 1177609, hp := Block90880.hp1177609, r := 473210, t := 714605, hrt := by decide, hc1 := Block90880.hc11177609, hpExp := Block90880.hpExp1177609, ht := by decide },
  { original := ⟨91150, by norm_num⟩, p := 1177619, hp := Block90880.hp1177619, r := 747255, t := 604888, hrt := by decide, hc1 := Block90880.hc11177619, hpExp := Block90880.hpExp1177619, ht := by decide },
  { original := ⟨91151, by norm_num⟩, p := 1177621, hp := Block90880.hp1177621, r := 548926, t := 922181, hrt := by decide, hc1 := Block90880.hc11177621, hpExp := Block90880.hpExp1177621, ht := by decide },
  { original := ⟨91152, by norm_num⟩, p := 1177621, hp := Block90880.hp1177621, r := 596314, t := 995356, hrt := by decide, hc1 := Block90880.hc11177621, hpExp := Block90880.hpExp1177621, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime90880 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert90880 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert90880_original : CertSeq 90880 cert90880 := by intro i; fin_cases i <;> rfl

theorem cert90880_rawRoot (i : Fin 256) : rawEval (cert90880 i).p (cert90880 i).r = 0 := by
  exact cert_rawRoot (cert90880 i)

@[simp] theorem prime90880_absNorm (i : Fin 256) :
    (prime90880 i).asIdeal.absNorm = (cert90880 i).p := by
  simp [prime90880]

@[simp] theorem prime90880_inertiaDeg (i : Fin 256) :
    (prime90880 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime90880]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert90880_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert90880_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime90880_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime90880_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
