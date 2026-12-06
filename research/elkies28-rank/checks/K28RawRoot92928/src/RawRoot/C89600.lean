import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block89600
theorem hp1155733 : Nat.Prime 1155733 := by norm_num
theorem hc11155733 : (K28Cubic.c1 : ZMod 1155733) ≠ 0 := by decide
theorem hpExp1155733 : ¬ 1155733 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1155733 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1155841 : Nat.Prime 1155841 := by norm_num
theorem hc11155841 : (K28Cubic.c1 : ZMod 1155841) ≠ 0 := by decide
theorem hpExp1155841 : ¬ 1155841 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1155841 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1155851 : Nat.Prime 1155851 := by norm_num
theorem hc11155851 : (K28Cubic.c1 : ZMod 1155851) ≠ 0 := by decide
theorem hpExp1155851 : ¬ 1155851 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1155851 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1155859 : Nat.Prime 1155859 := by norm_num
theorem hc11155859 : (K28Cubic.c1 : ZMod 1155859) ≠ 0 := by decide
theorem hpExp1155859 : ¬ 1155859 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1155859 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1155899 : Nat.Prime 1155899 := by norm_num
theorem hc11155899 : (K28Cubic.c1 : ZMod 1155899) ≠ 0 := by decide
theorem hpExp1155899 : ¬ 1155899 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1155899 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1155901 : Nat.Prime 1155901 := by norm_num
theorem hc11155901 : (K28Cubic.c1 : ZMod 1155901) ≠ 0 := by decide
theorem hpExp1155901 : ¬ 1155901 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1155901 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1155919 : Nat.Prime 1155919 := by norm_num
theorem hc11155919 : (K28Cubic.c1 : ZMod 1155919) ≠ 0 := by decide
theorem hpExp1155919 : ¬ 1155919 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1155919 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1155937 : Nat.Prime 1155937 := by norm_num
theorem hc11155937 : (K28Cubic.c1 : ZMod 1155937) ≠ 0 := by decide
theorem hpExp1155937 : ¬ 1155937 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1155937 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1155943 : Nat.Prime 1155943 := by norm_num
theorem hc11155943 : (K28Cubic.c1 : ZMod 1155943) ≠ 0 := by decide
theorem hpExp1155943 : ¬ 1155943 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1155943 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1155953 : Nat.Prime 1155953 := by norm_num
theorem hc11155953 : (K28Cubic.c1 : ZMod 1155953) ≠ 0 := by decide
theorem hpExp1155953 : ¬ 1155953 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1155953 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1155967 : Nat.Prime 1155967 := by norm_num
theorem hc11155967 : (K28Cubic.c1 : ZMod 1155967) ≠ 0 := by decide
theorem hpExp1155967 : ¬ 1155967 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1155967 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1155971 : Nat.Prime 1155971 := by norm_num
theorem hc11155971 : (K28Cubic.c1 : ZMod 1155971) ≠ 0 := by decide
theorem hpExp1155971 : ¬ 1155971 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1155971 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1155977 : Nat.Prime 1155977 := by norm_num
theorem hc11155977 : (K28Cubic.c1 : ZMod 1155977) ≠ 0 := by decide
theorem hpExp1155977 : ¬ 1155977 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1155977 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1155997 : Nat.Prime 1155997 := by norm_num
theorem hc11155997 : (K28Cubic.c1 : ZMod 1155997) ≠ 0 := by decide
theorem hpExp1155997 : ¬ 1155997 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1155997 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1156009 : Nat.Prime 1156009 := by norm_num
theorem hc11156009 : (K28Cubic.c1 : ZMod 1156009) ≠ 0 := by decide
theorem hpExp1156009 : ¬ 1156009 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1156009 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1156019 : Nat.Prime 1156019 := by norm_num
theorem hc11156019 : (K28Cubic.c1 : ZMod 1156019) ≠ 0 := by decide
theorem hpExp1156019 : ¬ 1156019 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1156019 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1156031 : Nat.Prime 1156031 := by norm_num
theorem hc11156031 : (K28Cubic.c1 : ZMod 1156031) ≠ 0 := by decide
theorem hpExp1156031 : ¬ 1156031 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1156031 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1156033 : Nat.Prime 1156033 := by norm_num
theorem hc11156033 : (K28Cubic.c1 : ZMod 1156033) ≠ 0 := by decide
theorem hpExp1156033 : ¬ 1156033 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1156033 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1156037 : Nat.Prime 1156037 := by norm_num
theorem hc11156037 : (K28Cubic.c1 : ZMod 1156037) ≠ 0 := by decide
theorem hpExp1156037 : ¬ 1156037 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1156037 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1156087 : Nat.Prime 1156087 := by norm_num
theorem hc11156087 : (K28Cubic.c1 : ZMod 1156087) ≠ 0 := by decide
theorem hpExp1156087 : ¬ 1156087 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1156087 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1156097 : Nat.Prime 1156097 := by norm_num
theorem hc11156097 : (K28Cubic.c1 : ZMod 1156097) ≠ 0 := by decide
theorem hpExp1156097 : ¬ 1156097 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1156097 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1156109 : Nat.Prime 1156109 := by norm_num
theorem hc11156109 : (K28Cubic.c1 : ZMod 1156109) ≠ 0 := by decide
theorem hpExp1156109 : ¬ 1156109 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1156109 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1156157 : Nat.Prime 1156157 := by norm_num
theorem hc11156157 : (K28Cubic.c1 : ZMod 1156157) ≠ 0 := by decide
theorem hpExp1156157 : ¬ 1156157 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1156157 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1156229 : Nat.Prime 1156229 := by norm_num
theorem hc11156229 : (K28Cubic.c1 : ZMod 1156229) ≠ 0 := by decide
theorem hpExp1156229 : ¬ 1156229 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1156229 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1156231 : Nat.Prime 1156231 := by norm_num
theorem hc11156231 : (K28Cubic.c1 : ZMod 1156231) ≠ 0 := by decide
theorem hpExp1156231 : ¬ 1156231 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1156231 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1156249 : Nat.Prime 1156249 := by norm_num
theorem hc11156249 : (K28Cubic.c1 : ZMod 1156249) ≠ 0 := by decide
theorem hpExp1156249 : ¬ 1156249 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1156249 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1156261 : Nat.Prime 1156261 := by norm_num
theorem hc11156261 : (K28Cubic.c1 : ZMod 1156261) ≠ 0 := by decide
theorem hpExp1156261 : ¬ 1156261 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1156261 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1156271 : Nat.Prime 1156271 := by norm_num
theorem hc11156271 : (K28Cubic.c1 : ZMod 1156271) ≠ 0 := by decide
theorem hpExp1156271 : ¬ 1156271 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1156271 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1156291 : Nat.Prime 1156291 := by norm_num
theorem hc11156291 : (K28Cubic.c1 : ZMod 1156291) ≠ 0 := by decide
theorem hpExp1156291 : ¬ 1156291 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1156291 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1156297 : Nat.Prime 1156297 := by norm_num
theorem hc11156297 : (K28Cubic.c1 : ZMod 1156297) ≠ 0 := by decide
theorem hpExp1156297 : ¬ 1156297 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1156297 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1156307 : Nat.Prime 1156307 := by norm_num
theorem hc11156307 : (K28Cubic.c1 : ZMod 1156307) ≠ 0 := by decide
theorem hpExp1156307 : ¬ 1156307 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1156307 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1156327 : Nat.Prime 1156327 := by norm_num
theorem hc11156327 : (K28Cubic.c1 : ZMod 1156327) ≠ 0 := by decide
theorem hpExp1156327 : ¬ 1156327 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1156327 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1156333 : Nat.Prime 1156333 := by norm_num
theorem hc11156333 : (K28Cubic.c1 : ZMod 1156333) ≠ 0 := by decide
theorem hpExp1156333 : ¬ 1156333 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1156333 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1156367 : Nat.Prime 1156367 := by norm_num
theorem hc11156367 : (K28Cubic.c1 : ZMod 1156367) ≠ 0 := by decide
theorem hpExp1156367 : ¬ 1156367 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1156367 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1156369 : Nat.Prime 1156369 := by norm_num
theorem hc11156369 : (K28Cubic.c1 : ZMod 1156369) ≠ 0 := by decide
theorem hpExp1156369 : ¬ 1156369 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1156369 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1156387 : Nat.Prime 1156387 := by norm_num
theorem hc11156387 : (K28Cubic.c1 : ZMod 1156387) ≠ 0 := by decide
theorem hpExp1156387 : ¬ 1156387 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1156387 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1156429 : Nat.Prime 1156429 := by norm_num
theorem hc11156429 : (K28Cubic.c1 : ZMod 1156429) ≠ 0 := by decide
theorem hpExp1156429 : ¬ 1156429 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1156429 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1156451 : Nat.Prime 1156451 := by norm_num
theorem hc11156451 : (K28Cubic.c1 : ZMod 1156451) ≠ 0 := by decide
theorem hpExp1156451 : ¬ 1156451 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1156451 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1156453 : Nat.Prime 1156453 := by norm_num
theorem hc11156453 : (K28Cubic.c1 : ZMod 1156453) ≠ 0 := by decide
theorem hpExp1156453 : ¬ 1156453 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1156453 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1156483 : Nat.Prime 1156483 := by norm_num
theorem hc11156483 : (K28Cubic.c1 : ZMod 1156483) ≠ 0 := by decide
theorem hpExp1156483 : ¬ 1156483 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1156483 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1156501 : Nat.Prime 1156501 := by norm_num
theorem hc11156501 : (K28Cubic.c1 : ZMod 1156501) ≠ 0 := by decide
theorem hpExp1156501 : ¬ 1156501 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1156501 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1156537 : Nat.Prime 1156537 := by norm_num
theorem hc11156537 : (K28Cubic.c1 : ZMod 1156537) ≠ 0 := by decide
theorem hpExp1156537 : ¬ 1156537 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1156537 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1156541 : Nat.Prime 1156541 := by norm_num
theorem hc11156541 : (K28Cubic.c1 : ZMod 1156541) ≠ 0 := by decide
theorem hpExp1156541 : ¬ 1156541 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1156541 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1156553 : Nat.Prime 1156553 := by norm_num
theorem hc11156553 : (K28Cubic.c1 : ZMod 1156553) ≠ 0 := by decide
theorem hpExp1156553 : ¬ 1156553 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1156553 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1156567 : Nat.Prime 1156567 := by norm_num
theorem hc11156567 : (K28Cubic.c1 : ZMod 1156567) ≠ 0 := by decide
theorem hpExp1156567 : ¬ 1156567 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1156567 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1156591 : Nat.Prime 1156591 := by norm_num
theorem hc11156591 : (K28Cubic.c1 : ZMod 1156591) ≠ 0 := by decide
theorem hpExp1156591 : ¬ 1156591 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1156591 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1156613 : Nat.Prime 1156613 := by norm_num
theorem hc11156613 : (K28Cubic.c1 : ZMod 1156613) ≠ 0 := by decide
theorem hpExp1156613 : ¬ 1156613 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1156613 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1156627 : Nat.Prime 1156627 := by norm_num
theorem hc11156627 : (K28Cubic.c1 : ZMod 1156627) ≠ 0 := by decide
theorem hpExp1156627 : ¬ 1156627 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1156627 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1156633 : Nat.Prime 1156633 := by norm_num
theorem hc11156633 : (K28Cubic.c1 : ZMod 1156633) ≠ 0 := by decide
theorem hpExp1156633 : ¬ 1156633 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1156633 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1156709 : Nat.Prime 1156709 := by norm_num
theorem hc11156709 : (K28Cubic.c1 : ZMod 1156709) ≠ 0 := by decide
theorem hpExp1156709 : ¬ 1156709 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1156709 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1156711 : Nat.Prime 1156711 := by norm_num
theorem hc11156711 : (K28Cubic.c1 : ZMod 1156711) ≠ 0 := by decide
theorem hpExp1156711 : ¬ 1156711 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1156711 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1156721 : Nat.Prime 1156721 := by norm_num
theorem hc11156721 : (K28Cubic.c1 : ZMod 1156721) ≠ 0 := by decide
theorem hpExp1156721 : ¬ 1156721 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1156721 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1156747 : Nat.Prime 1156747 := by norm_num
theorem hc11156747 : (K28Cubic.c1 : ZMod 1156747) ≠ 0 := by decide
theorem hpExp1156747 : ¬ 1156747 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1156747 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1156751 : Nat.Prime 1156751 := by norm_num
theorem hc11156751 : (K28Cubic.c1 : ZMod 1156751) ≠ 0 := by decide
theorem hpExp1156751 : ¬ 1156751 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1156751 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1156769 : Nat.Prime 1156769 := by norm_num
theorem hc11156769 : (K28Cubic.c1 : ZMod 1156769) ≠ 0 := by decide
theorem hpExp1156769 : ¬ 1156769 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1156769 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1156783 : Nat.Prime 1156783 := by norm_num
theorem hc11156783 : (K28Cubic.c1 : ZMod 1156783) ≠ 0 := by decide
theorem hpExp1156783 : ¬ 1156783 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1156783 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1156801 : Nat.Prime 1156801 := by norm_num
theorem hc11156801 : (K28Cubic.c1 : ZMod 1156801) ≠ 0 := by decide
theorem hpExp1156801 : ¬ 1156801 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1156801 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1156807 : Nat.Prime 1156807 := by norm_num
theorem hc11156807 : (K28Cubic.c1 : ZMod 1156807) ≠ 0 := by decide
theorem hpExp1156807 : ¬ 1156807 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1156807 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1156819 : Nat.Prime 1156819 := by norm_num
theorem hc11156819 : (K28Cubic.c1 : ZMod 1156819) ≠ 0 := by decide
theorem hpExp1156819 : ¬ 1156819 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1156819 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1156847 : Nat.Prime 1156847 := by norm_num
theorem hc11156847 : (K28Cubic.c1 : ZMod 1156847) ≠ 0 := by decide
theorem hpExp1156847 : ¬ 1156847 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1156847 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1156873 : Nat.Prime 1156873 := by norm_num
theorem hc11156873 : (K28Cubic.c1 : ZMod 1156873) ≠ 0 := by decide
theorem hpExp1156873 : ¬ 1156873 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1156873 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1156927 : Nat.Prime 1156927 := by norm_num
theorem hc11156927 : (K28Cubic.c1 : ZMod 1156927) ≠ 0 := by decide
theorem hpExp1156927 : ¬ 1156927 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1156927 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1156949 : Nat.Prime 1156949 := by norm_num
theorem hc11156949 : (K28Cubic.c1 : ZMod 1156949) ≠ 0 := by decide
theorem hpExp1156949 : ¬ 1156949 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1156949 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1156963 : Nat.Prime 1156963 := by norm_num
theorem hc11156963 : (K28Cubic.c1 : ZMod 1156963) ≠ 0 := by decide
theorem hpExp1156963 : ¬ 1156963 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1156963 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1156997 : Nat.Prime 1156997 := by norm_num
theorem hc11156997 : (K28Cubic.c1 : ZMod 1156997) ≠ 0 := by decide
theorem hpExp1156997 : ¬ 1156997 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1156997 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1157033 : Nat.Prime 1157033 := by norm_num
theorem hc11157033 : (K28Cubic.c1 : ZMod 1157033) ≠ 0 := by decide
theorem hpExp1157033 : ¬ 1157033 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1157033 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1157053 : Nat.Prime 1157053 := by norm_num
theorem hc11157053 : (K28Cubic.c1 : ZMod 1157053) ≠ 0 := by decide
theorem hpExp1157053 : ¬ 1157053 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1157053 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1157059 : Nat.Prime 1157059 := by norm_num
theorem hc11157059 : (K28Cubic.c1 : ZMod 1157059) ≠ 0 := by decide
theorem hpExp1157059 : ¬ 1157059 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1157059 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1157063 : Nat.Prime 1157063 := by norm_num
theorem hc11157063 : (K28Cubic.c1 : ZMod 1157063) ≠ 0 := by decide
theorem hpExp1157063 : ¬ 1157063 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1157063 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1157069 : Nat.Prime 1157069 := by norm_num
theorem hc11157069 : (K28Cubic.c1 : ZMod 1157069) ≠ 0 := by decide
theorem hpExp1157069 : ¬ 1157069 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1157069 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1157099 : Nat.Prime 1157099 := by norm_num
theorem hc11157099 : (K28Cubic.c1 : ZMod 1157099) ≠ 0 := by decide
theorem hpExp1157099 : ¬ 1157099 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1157099 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1157111 : Nat.Prime 1157111 := by norm_num
theorem hc11157111 : (K28Cubic.c1 : ZMod 1157111) ≠ 0 := by decide
theorem hpExp1157111 : ¬ 1157111 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1157111 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1157159 : Nat.Prime 1157159 := by norm_num
theorem hc11157159 : (K28Cubic.c1 : ZMod 1157159) ≠ 0 := by decide
theorem hpExp1157159 : ¬ 1157159 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1157159 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1157179 : Nat.Prime 1157179 := by norm_num
theorem hc11157179 : (K28Cubic.c1 : ZMod 1157179) ≠ 0 := by decide
theorem hpExp1157179 : ¬ 1157179 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1157179 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1157183 : Nat.Prime 1157183 := by norm_num
theorem hc11157183 : (K28Cubic.c1 : ZMod 1157183) ≠ 0 := by decide
theorem hpExp1157183 : ¬ 1157183 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1157183 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1157209 : Nat.Prime 1157209 := by norm_num
theorem hc11157209 : (K28Cubic.c1 : ZMod 1157209) ≠ 0 := by decide
theorem hpExp1157209 : ¬ 1157209 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1157209 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1157213 : Nat.Prime 1157213 := by norm_num
theorem hc11157213 : (K28Cubic.c1 : ZMod 1157213) ≠ 0 := by decide
theorem hpExp1157213 : ¬ 1157213 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1157213 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1157227 : Nat.Prime 1157227 := by norm_num
theorem hc11157227 : (K28Cubic.c1 : ZMod 1157227) ≠ 0 := by decide
theorem hpExp1157227 : ¬ 1157227 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1157227 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1157243 : Nat.Prime 1157243 := by norm_num
theorem hc11157243 : (K28Cubic.c1 : ZMod 1157243) ≠ 0 := by decide
theorem hpExp1157243 : ¬ 1157243 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1157243 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1157263 : Nat.Prime 1157263 := by norm_num
theorem hc11157263 : (K28Cubic.c1 : ZMod 1157263) ≠ 0 := by decide
theorem hpExp1157263 : ¬ 1157263 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1157263 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1157293 : Nat.Prime 1157293 := by norm_num
theorem hc11157293 : (K28Cubic.c1 : ZMod 1157293) ≠ 0 := by decide
theorem hpExp1157293 : ¬ 1157293 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1157293 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1157327 : Nat.Prime 1157327 := by norm_num
theorem hc11157327 : (K28Cubic.c1 : ZMod 1157327) ≠ 0 := by decide
theorem hpExp1157327 : ¬ 1157327 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1157327 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1157333 : Nat.Prime 1157333 := by norm_num
theorem hc11157333 : (K28Cubic.c1 : ZMod 1157333) ≠ 0 := by decide
theorem hpExp1157333 : ¬ 1157333 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1157333 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1157339 : Nat.Prime 1157339 := by norm_num
theorem hc11157339 : (K28Cubic.c1 : ZMod 1157339) ≠ 0 := by decide
theorem hpExp1157339 : ¬ 1157339 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1157339 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1157357 : Nat.Prime 1157357 := by norm_num
theorem hc11157357 : (K28Cubic.c1 : ZMod 1157357) ≠ 0 := by decide
theorem hpExp1157357 : ¬ 1157357 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1157357 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1157363 : Nat.Prime 1157363 := by norm_num
theorem hc11157363 : (K28Cubic.c1 : ZMod 1157363) ≠ 0 := by decide
theorem hpExp1157363 : ¬ 1157363 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1157363 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1157393 : Nat.Prime 1157393 := by norm_num
theorem hc11157393 : (K28Cubic.c1 : ZMod 1157393) ≠ 0 := by decide
theorem hpExp1157393 : ¬ 1157393 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1157393 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1157449 : Nat.Prime 1157449 := by norm_num
theorem hc11157449 : (K28Cubic.c1 : ZMod 1157449) ≠ 0 := by decide
theorem hpExp1157449 : ¬ 1157449 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1157449 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1157503 : Nat.Prime 1157503 := by norm_num
theorem hc11157503 : (K28Cubic.c1 : ZMod 1157503) ≠ 0 := by decide
theorem hpExp1157503 : ¬ 1157503 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1157503 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1157557 : Nat.Prime 1157557 := by norm_num
theorem hc11157557 : (K28Cubic.c1 : ZMod 1157557) ≠ 0 := by decide
theorem hpExp1157557 : ¬ 1157557 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1157557 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1157579 : Nat.Prime 1157579 := by norm_num
theorem hc11157579 : (K28Cubic.c1 : ZMod 1157579) ≠ 0 := by decide
theorem hpExp1157579 : ¬ 1157579 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1157579 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1157609 : Nat.Prime 1157609 := by norm_num
theorem hc11157609 : (K28Cubic.c1 : ZMod 1157609) ≠ 0 := by decide
theorem hpExp1157609 : ¬ 1157609 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1157609 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1157627 : Nat.Prime 1157627 := by norm_num
theorem hc11157627 : (K28Cubic.c1 : ZMod 1157627) ≠ 0 := by decide
theorem hpExp1157627 : ¬ 1157627 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1157627 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1157669 : Nat.Prime 1157669 := by norm_num
theorem hc11157669 : (K28Cubic.c1 : ZMod 1157669) ≠ 0 := by decide
theorem hpExp1157669 : ¬ 1157669 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1157669 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1157699 : Nat.Prime 1157699 := by norm_num
theorem hc11157699 : (K28Cubic.c1 : ZMod 1157699) ≠ 0 := by decide
theorem hpExp1157699 : ¬ 1157699 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1157699 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1157711 : Nat.Prime 1157711 := by norm_num
theorem hc11157711 : (K28Cubic.c1 : ZMod 1157711) ≠ 0 := by decide
theorem hpExp1157711 : ¬ 1157711 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1157711 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1157713 : Nat.Prime 1157713 := by norm_num
theorem hc11157713 : (K28Cubic.c1 : ZMod 1157713) ≠ 0 := by decide
theorem hpExp1157713 : ¬ 1157713 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1157713 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1157759 : Nat.Prime 1157759 := by norm_num
theorem hc11157759 : (K28Cubic.c1 : ZMod 1157759) ≠ 0 := by decide
theorem hpExp1157759 : ¬ 1157759 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1157759 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1157771 : Nat.Prime 1157771 := by norm_num
theorem hc11157771 : (K28Cubic.c1 : ZMod 1157771) ≠ 0 := by decide
theorem hpExp1157771 : ¬ 1157771 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1157771 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1157773 : Nat.Prime 1157773 := by norm_num
theorem hc11157773 : (K28Cubic.c1 : ZMod 1157773) ≠ 0 := by decide
theorem hpExp1157773 : ¬ 1157773 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1157773 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1157791 : Nat.Prime 1157791 := by norm_num
theorem hc11157791 : (K28Cubic.c1 : ZMod 1157791) ≠ 0 := by decide
theorem hpExp1157791 : ¬ 1157791 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1157791 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1157831 : Nat.Prime 1157831 := by norm_num
theorem hc11157831 : (K28Cubic.c1 : ZMod 1157831) ≠ 0 := by decide
theorem hpExp1157831 : ¬ 1157831 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1157831 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1157833 : Nat.Prime 1157833 := by norm_num
theorem hc11157833 : (K28Cubic.c1 : ZMod 1157833) ≠ 0 := by decide
theorem hpExp1157833 : ¬ 1157833 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1157833 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1157837 : Nat.Prime 1157837 := by norm_num
theorem hc11157837 : (K28Cubic.c1 : ZMod 1157837) ≠ 0 := by decide
theorem hpExp1157837 : ¬ 1157837 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1157837 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1157851 : Nat.Prime 1157851 := by norm_num
theorem hc11157851 : (K28Cubic.c1 : ZMod 1157851) ≠ 0 := by decide
theorem hpExp1157851 : ¬ 1157851 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1157851 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1157869 : Nat.Prime 1157869 := by norm_num
theorem hc11157869 : (K28Cubic.c1 : ZMod 1157869) ≠ 0 := by decide
theorem hpExp1157869 : ¬ 1157869 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1157869 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1157873 : Nat.Prime 1157873 := by norm_num
theorem hc11157873 : (K28Cubic.c1 : ZMod 1157873) ≠ 0 := by decide
theorem hpExp1157873 : ¬ 1157873 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1157873 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1157899 : Nat.Prime 1157899 := by norm_num
theorem hc11157899 : (K28Cubic.c1 : ZMod 1157899) ≠ 0 := by decide
theorem hpExp1157899 : ¬ 1157899 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1157899 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1157929 : Nat.Prime 1157929 := by norm_num
theorem hc11157929 : (K28Cubic.c1 : ZMod 1157929) ≠ 0 := by decide
theorem hpExp1157929 : ¬ 1157929 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1157929 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1157953 : Nat.Prime 1157953 := by norm_num
theorem hc11157953 : (K28Cubic.c1 : ZMod 1157953) ≠ 0 := by decide
theorem hpExp1157953 : ¬ 1157953 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1157953 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1157969 : Nat.Prime 1157969 := by norm_num
theorem hc11157969 : (K28Cubic.c1 : ZMod 1157969) ≠ 0 := by decide
theorem hpExp1157969 : ¬ 1157969 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1157969 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1157977 : Nat.Prime 1157977 := by norm_num
theorem hc11157977 : (K28Cubic.c1 : ZMod 1157977) ≠ 0 := by decide
theorem hpExp1157977 : ¬ 1157977 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1157977 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1157987 : Nat.Prime 1157987 := by norm_num
theorem hc11157987 : (K28Cubic.c1 : ZMod 1157987) ≠ 0 := by decide
theorem hpExp1157987 : ¬ 1157987 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1157987 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1158007 : Nat.Prime 1158007 := by norm_num
theorem hc11158007 : (K28Cubic.c1 : ZMod 1158007) ≠ 0 := by decide
theorem hpExp1158007 : ¬ 1158007 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1158007 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1158077 : Nat.Prime 1158077 := by norm_num
theorem hc11158077 : (K28Cubic.c1 : ZMod 1158077) ≠ 0 := by decide
theorem hpExp1158077 : ¬ 1158077 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1158077 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1158121 : Nat.Prime 1158121 := by norm_num
theorem hc11158121 : (K28Cubic.c1 : ZMod 1158121) ≠ 0 := by decide
theorem hpExp1158121 : ¬ 1158121 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1158121 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1158133 : Nat.Prime 1158133 := by norm_num
theorem hc11158133 : (K28Cubic.c1 : ZMod 1158133) ≠ 0 := by decide
theorem hpExp1158133 : ¬ 1158133 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1158133 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1158139 : Nat.Prime 1158139 := by norm_num
theorem hc11158139 : (K28Cubic.c1 : ZMod 1158139) ≠ 0 := by decide
theorem hpExp1158139 : ¬ 1158139 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1158139 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1158161 : Nat.Prime 1158161 := by norm_num
theorem hc11158161 : (K28Cubic.c1 : ZMod 1158161) ≠ 0 := by decide
theorem hpExp1158161 : ¬ 1158161 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1158161 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1158187 : Nat.Prime 1158187 := by norm_num
theorem hc11158187 : (K28Cubic.c1 : ZMod 1158187) ≠ 0 := by decide
theorem hpExp1158187 : ¬ 1158187 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1158187 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1158197 : Nat.Prime 1158197 := by norm_num
theorem hc11158197 : (K28Cubic.c1 : ZMod 1158197) ≠ 0 := by decide
theorem hpExp1158197 : ¬ 1158197 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1158197 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1158217 : Nat.Prime 1158217 := by norm_num
theorem hc11158217 : (K28Cubic.c1 : ZMod 1158217) ≠ 0 := by decide
theorem hpExp1158217 : ¬ 1158217 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1158217 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1158247 : Nat.Prime 1158247 := by norm_num
theorem hc11158247 : (K28Cubic.c1 : ZMod 1158247) ≠ 0 := by decide
theorem hpExp1158247 : ¬ 1158247 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1158247 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1158251 : Nat.Prime 1158251 := by norm_num
theorem hc11158251 : (K28Cubic.c1 : ZMod 1158251) ≠ 0 := by decide
theorem hpExp1158251 : ¬ 1158251 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1158251 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1158263 : Nat.Prime 1158263 := by norm_num
theorem hc11158263 : (K28Cubic.c1 : ZMod 1158263) ≠ 0 := by decide
theorem hpExp1158263 : ¬ 1158263 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1158263 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1158271 : Nat.Prime 1158271 := by norm_num
theorem hc11158271 : (K28Cubic.c1 : ZMod 1158271) ≠ 0 := by decide
theorem hpExp1158271 : ¬ 1158271 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1158271 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1158301 : Nat.Prime 1158301 := by norm_num
theorem hc11158301 : (K28Cubic.c1 : ZMod 1158301) ≠ 0 := by decide
theorem hpExp1158301 : ¬ 1158301 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1158301 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1158317 : Nat.Prime 1158317 := by norm_num
theorem hc11158317 : (K28Cubic.c1 : ZMod 1158317) ≠ 0 := by decide
theorem hpExp1158317 : ¬ 1158317 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1158317 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1158341 : Nat.Prime 1158341 := by norm_num
theorem hc11158341 : (K28Cubic.c1 : ZMod 1158341) ≠ 0 := by decide
theorem hpExp1158341 : ¬ 1158341 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1158341 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1158361 : Nat.Prime 1158361 := by norm_num
theorem hc11158361 : (K28Cubic.c1 : ZMod 1158361) ≠ 0 := by decide
theorem hpExp1158361 : ¬ 1158361 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1158361 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1158389 : Nat.Prime 1158389 := by norm_num
theorem hc11158389 : (K28Cubic.c1 : ZMod 1158389) ≠ 0 := by decide
theorem hpExp1158389 : ¬ 1158389 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1158389 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1158401 : Nat.Prime 1158401 := by norm_num
theorem hc11158401 : (K28Cubic.c1 : ZMod 1158401) ≠ 0 := by decide
theorem hpExp1158401 : ¬ 1158401 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1158401 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1158407 : Nat.Prime 1158407 := by norm_num
theorem hc11158407 : (K28Cubic.c1 : ZMod 1158407) ≠ 0 := by decide
theorem hpExp1158407 : ¬ 1158407 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1158407 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1158419 : Nat.Prime 1158419 := by norm_num
theorem hc11158419 : (K28Cubic.c1 : ZMod 1158419) ≠ 0 := by decide
theorem hpExp1158419 : ¬ 1158419 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1158419 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1158457 : Nat.Prime 1158457 := by norm_num
theorem hc11158457 : (K28Cubic.c1 : ZMod 1158457) ≠ 0 := by decide
theorem hpExp1158457 : ¬ 1158457 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1158457 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1158461 : Nat.Prime 1158461 := by norm_num
theorem hc11158461 : (K28Cubic.c1 : ZMod 1158461) ≠ 0 := by decide
theorem hpExp1158461 : ¬ 1158461 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1158461 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1158473 : Nat.Prime 1158473 := by norm_num
theorem hc11158473 : (K28Cubic.c1 : ZMod 1158473) ≠ 0 := by decide
theorem hpExp1158473 : ¬ 1158473 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1158473 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1158481 : Nat.Prime 1158481 := by norm_num
theorem hc11158481 : (K28Cubic.c1 : ZMod 1158481) ≠ 0 := by decide
theorem hpExp1158481 : ¬ 1158481 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1158481 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1158491 : Nat.Prime 1158491 := by norm_num
theorem hc11158491 : (K28Cubic.c1 : ZMod 1158491) ≠ 0 := by decide
theorem hpExp1158491 : ¬ 1158491 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1158491 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1158523 : Nat.Prime 1158523 := by norm_num
theorem hc11158523 : (K28Cubic.c1 : ZMod 1158523) ≠ 0 := by decide
theorem hpExp1158523 : ¬ 1158523 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1158523 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1158529 : Nat.Prime 1158529 := by norm_num
theorem hc11158529 : (K28Cubic.c1 : ZMod 1158529) ≠ 0 := by decide
theorem hpExp1158529 : ¬ 1158529 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1158529 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1158539 : Nat.Prime 1158539 := by norm_num
theorem hc11158539 : (K28Cubic.c1 : ZMod 1158539) ≠ 0 := by decide
theorem hpExp1158539 : ¬ 1158539 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1158539 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1158541 : Nat.Prime 1158541 := by norm_num
theorem hc11158541 : (K28Cubic.c1 : ZMod 1158541) ≠ 0 := by decide
theorem hpExp1158541 : ¬ 1158541 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1158541 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1158551 : Nat.Prime 1158551 := by norm_num
theorem hc11158551 : (K28Cubic.c1 : ZMod 1158551) ≠ 0 := by decide
theorem hpExp1158551 : ¬ 1158551 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1158551 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1158569 : Nat.Prime 1158569 := by norm_num
theorem hc11158569 : (K28Cubic.c1 : ZMod 1158569) ≠ 0 := by decide
theorem hpExp1158569 : ¬ 1158569 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1158569 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1158593 : Nat.Prime 1158593 := by norm_num
theorem hc11158593 : (K28Cubic.c1 : ZMod 1158593) ≠ 0 := by decide
theorem hpExp1158593 : ¬ 1158593 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1158593 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1158613 : Nat.Prime 1158613 := by norm_num
theorem hc11158613 : (K28Cubic.c1 : ZMod 1158613) ≠ 0 := by decide
theorem hpExp1158613 : ¬ 1158613 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1158613 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1158617 : Nat.Prime 1158617 := by norm_num
theorem hc11158617 : (K28Cubic.c1 : ZMod 1158617) ≠ 0 := by decide
theorem hpExp1158617 : ¬ 1158617 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1158617 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1158629 : Nat.Prime 1158629 := by norm_num
theorem hc11158629 : (K28Cubic.c1 : ZMod 1158629) ≠ 0 := by decide
theorem hpExp1158629 : ¬ 1158629 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1158629 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1158679 : Nat.Prime 1158679 := by norm_num
theorem hc11158679 : (K28Cubic.c1 : ZMod 1158679) ≠ 0 := by decide
theorem hpExp1158679 : ¬ 1158679 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1158679 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1158683 : Nat.Prime 1158683 := by norm_num
theorem hc11158683 : (K28Cubic.c1 : ZMod 1158683) ≠ 0 := by decide
theorem hpExp1158683 : ¬ 1158683 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1158683 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1158713 : Nat.Prime 1158713 := by norm_num
theorem hc11158713 : (K28Cubic.c1 : ZMod 1158713) ≠ 0 := by decide
theorem hpExp1158713 : ¬ 1158713 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1158713 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1158719 : Nat.Prime 1158719 := by norm_num
theorem hc11158719 : (K28Cubic.c1 : ZMod 1158719) ≠ 0 := by decide
theorem hpExp1158719 : ¬ 1158719 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1158719 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1158757 : Nat.Prime 1158757 := by norm_num
theorem hc11158757 : (K28Cubic.c1 : ZMod 1158757) ≠ 0 := by decide
theorem hpExp1158757 : ¬ 1158757 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1158757 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1158761 : Nat.Prime 1158761 := by norm_num
theorem hc11158761 : (K28Cubic.c1 : ZMod 1158761) ≠ 0 := by decide
theorem hpExp1158761 : ¬ 1158761 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1158761 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1158769 : Nat.Prime 1158769 := by norm_num
theorem hc11158769 : (K28Cubic.c1 : ZMod 1158769) ≠ 0 := by decide
theorem hpExp1158769 : ¬ 1158769 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1158769 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1158799 : Nat.Prime 1158799 := by norm_num
theorem hc11158799 : (K28Cubic.c1 : ZMod 1158799) ≠ 0 := by decide
theorem hpExp1158799 : ¬ 1158799 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1158799 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1158821 : Nat.Prime 1158821 := by norm_num
theorem hc11158821 : (K28Cubic.c1 : ZMod 1158821) ≠ 0 := by decide
theorem hpExp1158821 : ¬ 1158821 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1158821 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1158827 : Nat.Prime 1158827 := by norm_num
theorem hc11158827 : (K28Cubic.c1 : ZMod 1158827) ≠ 0 := by decide
theorem hpExp1158827 : ¬ 1158827 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1158827 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1158841 : Nat.Prime 1158841 := by norm_num
theorem hc11158841 : (K28Cubic.c1 : ZMod 1158841) ≠ 0 := by decide
theorem hpExp1158841 : ¬ 1158841 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1158841 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1158847 : Nat.Prime 1158847 := by norm_num
theorem hc11158847 : (K28Cubic.c1 : ZMod 1158847) ≠ 0 := by decide
theorem hpExp1158847 : ¬ 1158847 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1158847 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1158863 : Nat.Prime 1158863 := by norm_num
theorem hc11158863 : (K28Cubic.c1 : ZMod 1158863) ≠ 0 := by decide
theorem hpExp1158863 : ¬ 1158863 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1158863 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1158881 : Nat.Prime 1158881 := by norm_num
theorem hc11158881 : (K28Cubic.c1 : ZMod 1158881) ≠ 0 := by decide
theorem hpExp1158881 : ¬ 1158881 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1158881 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1158887 : Nat.Prime 1158887 := by norm_num
theorem hc11158887 : (K28Cubic.c1 : ZMod 1158887) ≠ 0 := by decide
theorem hpExp1158887 : ¬ 1158887 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1158887 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1158923 : Nat.Prime 1158923 := by norm_num
theorem hc11158923 : (K28Cubic.c1 : ZMod 1158923) ≠ 0 := by decide
theorem hpExp1158923 : ¬ 1158923 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1158923 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1158953 : Nat.Prime 1158953 := by norm_num
theorem hc11158953 : (K28Cubic.c1 : ZMod 1158953) ≠ 0 := by decide
theorem hpExp1158953 : ¬ 1158953 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1158953 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1158961 : Nat.Prime 1158961 := by norm_num
theorem hc11158961 : (K28Cubic.c1 : ZMod 1158961) ≠ 0 := by decide
theorem hpExp1158961 : ¬ 1158961 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1158961 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1158991 : Nat.Prime 1158991 := by norm_num
theorem hc11158991 : (K28Cubic.c1 : ZMod 1158991) ≠ 0 := by decide
theorem hpExp1158991 : ¬ 1158991 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1158991 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1159001 : Nat.Prime 1159001 := by norm_num
theorem hc11159001 : (K28Cubic.c1 : ZMod 1159001) ≠ 0 := by decide
theorem hpExp1159001 : ¬ 1159001 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1159001 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1159027 : Nat.Prime 1159027 := by norm_num
theorem hc11159027 : (K28Cubic.c1 : ZMod 1159027) ≠ 0 := by decide
theorem hpExp1159027 : ¬ 1159027 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1159027 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1159031 : Nat.Prime 1159031 := by norm_num
theorem hc11159031 : (K28Cubic.c1 : ZMod 1159031) ≠ 0 := by decide
theorem hpExp1159031 : ¬ 1159031 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1159031 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1159049 : Nat.Prime 1159049 := by norm_num
theorem hc11159049 : (K28Cubic.c1 : ZMod 1159049) ≠ 0 := by decide
theorem hpExp1159049 : ¬ 1159049 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1159049 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1159079 : Nat.Prime 1159079 := by norm_num
theorem hc11159079 : (K28Cubic.c1 : ZMod 1159079) ≠ 0 := by decide
theorem hpExp1159079 : ¬ 1159079 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1159079 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1159087 : Nat.Prime 1159087 := by norm_num
theorem hc11159087 : (K28Cubic.c1 : ZMod 1159087) ≠ 0 := by decide
theorem hpExp1159087 : ¬ 1159087 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1159087 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1159091 : Nat.Prime 1159091 := by norm_num
theorem hc11159091 : (K28Cubic.c1 : ZMod 1159091) ≠ 0 := by decide
theorem hpExp1159091 : ¬ 1159091 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1159091 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1159139 : Nat.Prime 1159139 := by norm_num
theorem hc11159139 : (K28Cubic.c1 : ZMod 1159139) ≠ 0 := by decide
theorem hpExp1159139 : ¬ 1159139 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1159139 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block89600

/-- Raw-root certificates 89600 through 89855; original columns are stored explicitly. -/
def cert89600 : Fin 256 → RootCert := ![
  { original := ⟨89617, by norm_num⟩, p := 1155733, hp := Block89600.hp1155733, r := 983235, t := 60844, hrt := by decide, hc1 := Block89600.hc11155733, hpExp := Block89600.hpExp1155733, ht := by decide },
  { original := ⟨89618, by norm_num⟩, p := 1155841, hp := Block89600.hp1155841, r := 438382, t := 756878, hrt := by decide, hc1 := Block89600.hc11155841, hpExp := Block89600.hpExp1155841, ht := by decide },
  { original := ⟨89619, by norm_num⟩, p := 1155851, hp := Block89600.hp1155851, r := 1017976, t := 582155, hrt := by decide, hc1 := Block89600.hc11155851, hpExp := Block89600.hpExp1155851, ht := by decide },
  { original := ⟨89620, by norm_num⟩, p := 1155859, hp := Block89600.hp1155859, r := 1073657, t := 695720, hrt := by decide, hc1 := Block89600.hc11155859, hpExp := Block89600.hpExp1155859, ht := by decide },
  { original := ⟨89621, by norm_num⟩, p := 1155899, hp := Block89600.hp1155899, r := 775201, t := 371399, hrt := by decide, hc1 := Block89600.hc11155899, hpExp := Block89600.hpExp1155899, ht := by decide },
  { original := ⟨89622, by norm_num⟩, p := 1155901, hp := Block89600.hp1155901, r := 844272, t := 319090, hrt := by decide, hc1 := Block89600.hc11155901, hpExp := Block89600.hpExp1155901, ht := by decide },
  { original := ⟨89623, by norm_num⟩, p := 1155919, hp := Block89600.hp1155919, r := 72632, t := 32195, hrt := by decide, hc1 := Block89600.hc11155919, hpExp := Block89600.hpExp1155919, ht := by decide },
  { original := ⟨89624, by norm_num⟩, p := 1155919, hp := Block89600.hp1155919, r := 457383, t := 80625, hrt := by decide, hc1 := Block89600.hc11155919, hpExp := Block89600.hpExp1155919, ht := by decide },
  { original := ⟨89625, by norm_num⟩, p := 1155919, hp := Block89600.hp1155919, r := 512906, t := 1043099, hrt := by decide, hc1 := Block89600.hc11155919, hpExp := Block89600.hpExp1155919, ht := by decide },
  { original := ⟨89626, by norm_num⟩, p := 1155937, hp := Block89600.hp1155937, r := 256387, t := 749841, hrt := by decide, hc1 := Block89600.hc11155937, hpExp := Block89600.hpExp1155937, ht := by decide },
  { original := ⟨89627, by norm_num⟩, p := 1155943, hp := Block89600.hp1155943, r := 109018, t := 219832, hrt := by decide, hc1 := Block89600.hc11155943, hpExp := Block89600.hpExp1155943, ht := by decide },
  { original := ⟨89628, by norm_num⟩, p := 1155953, hp := Block89600.hp1155953, r := 679970, t := 293705, hrt := by decide, hc1 := Block89600.hc11155953, hpExp := Block89600.hpExp1155953, ht := by decide },
  { original := ⟨89629, by norm_num⟩, p := 1155967, hp := Block89600.hp1155967, r := 683070, t := 7202, hrt := by decide, hc1 := Block89600.hc11155967, hpExp := Block89600.hpExp1155967, ht := by decide },
  { original := ⟨89630, by norm_num⟩, p := 1155967, hp := Block89600.hp1155967, r := 907425, t := 31570, hrt := by decide, hc1 := Block89600.hc11155967, hpExp := Block89600.hpExp1155967, ht := by decide },
  { original := ⟨89631, by norm_num⟩, p := 1155967, hp := Block89600.hp1155967, r := 1100674, t := 1117195, hrt := by decide, hc1 := Block89600.hc11155967, hpExp := Block89600.hpExp1155967, ht := by decide },
  { original := ⟨89632, by norm_num⟩, p := 1155971, hp := Block89600.hp1155971, r := 807159, t := 560930, hrt := by decide, hc1 := Block89600.hc11155971, hpExp := Block89600.hpExp1155971, ht := by decide },
  { original := ⟨89633, by norm_num⟩, p := 1155977, hp := Block89600.hp1155977, r := 649613, t := 843292, hrt := by decide, hc1 := Block89600.hc11155977, hpExp := Block89600.hpExp1155977, ht := by decide },
  { original := ⟨89634, by norm_num⟩, p := 1155997, hp := Block89600.hp1155997, r := 758648, t := 263558, hrt := by decide, hc1 := Block89600.hc11155997, hpExp := Block89600.hpExp1155997, ht := by decide },
  { original := ⟨89635, by norm_num⟩, p := 1156009, hp := Block89600.hp1156009, r := 127448, t := 476666, hrt := by decide, hc1 := Block89600.hc11156009, hpExp := Block89600.hpExp1156009, ht := by decide },
  { original := ⟨89636, by norm_num⟩, p := 1156019, hp := Block89600.hp1156019, r := 602561, t := 906712, hrt := by decide, hc1 := Block89600.hc11156019, hpExp := Block89600.hpExp1156019, ht := by decide },
  { original := ⟨89637, by norm_num⟩, p := 1156031, hp := Block89600.hp1156031, r := 809310, t := 840770, hrt := by decide, hc1 := Block89600.hc11156031, hpExp := Block89600.hpExp1156031, ht := by decide },
  { original := ⟨89638, by norm_num⟩, p := 1156033, hp := Block89600.hp1156033, r := 963547, t := 257769, hrt := by decide, hc1 := Block89600.hc11156033, hpExp := Block89600.hpExp1156033, ht := by decide },
  { original := ⟨89639, by norm_num⟩, p := 1156037, hp := Block89600.hp1156037, r := 683553, t := 1036037, hrt := by decide, hc1 := Block89600.hc11156037, hpExp := Block89600.hpExp1156037, ht := by decide },
  { original := ⟨89640, by norm_num⟩, p := 1156087, hp := Block89600.hp1156087, r := 364545, t := 704802, hrt := by decide, hc1 := Block89600.hc11156087, hpExp := Block89600.hpExp1156087, ht := by decide },
  { original := ⟨89641, by norm_num⟩, p := 1156087, hp := Block89600.hp1156087, r := 417042, t := 625435, hrt := by decide, hc1 := Block89600.hc11156087, hpExp := Block89600.hpExp1156087, ht := by decide },
  { original := ⟨89642, by norm_num⟩, p := 1156087, hp := Block89600.hp1156087, r := 703322, t := 981937, hrt := by decide, hc1 := Block89600.hc11156087, hpExp := Block89600.hpExp1156087, ht := by decide },
  { original := ⟨89643, by norm_num⟩, p := 1156097, hp := Block89600.hp1156097, r := 60170, t := 108259, hrt := by decide, hc1 := Block89600.hc11156097, hpExp := Block89600.hpExp1156097, ht := by decide },
  { original := ⟨89644, by norm_num⟩, p := 1156109, hp := Block89600.hp1156109, r := 538551, t := 381186, hrt := by decide, hc1 := Block89600.hc11156109, hpExp := Block89600.hpExp1156109, ht := by decide },
  { original := ⟨89645, by norm_num⟩, p := 1156157, hp := Block89600.hp1156157, r := 28423, t := 1093699, hrt := by decide, hc1 := Block89600.hc11156157, hpExp := Block89600.hpExp1156157, ht := by decide },
  { original := ⟨89646, by norm_num⟩, p := 1156229, hp := Block89600.hp1156229, r := 732107, t := 897256, hrt := by decide, hc1 := Block89600.hc11156229, hpExp := Block89600.hpExp1156229, ht := by decide },
  { original := ⟨89647, by norm_num⟩, p := 1156231, hp := Block89600.hp1156231, r := 780882, t := 513691, hrt := by decide, hc1 := Block89600.hc11156231, hpExp := Block89600.hpExp1156231, ht := by decide },
  { original := ⟨89648, by norm_num⟩, p := 1156249, hp := Block89600.hp1156249, r := 963681, t := 655718, hrt := by decide, hc1 := Block89600.hc11156249, hpExp := Block89600.hpExp1156249, ht := by decide },
  { original := ⟨89649, by norm_num⟩, p := 1156261, hp := Block89600.hp1156261, r := 133841, t := 437199, hrt := by decide, hc1 := Block89600.hc11156261, hpExp := Block89600.hpExp1156261, ht := by decide },
  { original := ⟨89650, by norm_num⟩, p := 1156261, hp := Block89600.hp1156261, r := 215152, t := 814404, hrt := by decide, hc1 := Block89600.hc11156261, hpExp := Block89600.hpExp1156261, ht := by decide },
  { original := ⟨89651, by norm_num⟩, p := 1156261, hp := Block89600.hp1156261, r := 726544, t := 1060919, hrt := by decide, hc1 := Block89600.hc11156261, hpExp := Block89600.hpExp1156261, ht := by decide },
  { original := ⟨89652, by norm_num⟩, p := 1156271, hp := Block89600.hp1156271, r := 945424, t := 121144, hrt := by decide, hc1 := Block89600.hc11156271, hpExp := Block89600.hpExp1156271, ht := by decide },
  { original := ⟨89653, by norm_num⟩, p := 1156291, hp := Block89600.hp1156291, r := 456219, t := 683545, hrt := by decide, hc1 := Block89600.hc11156291, hpExp := Block89600.hpExp1156291, ht := by decide },
  { original := ⟨89654, by norm_num⟩, p := 1156297, hp := Block89600.hp1156297, r := 194446, t := 572469, hrt := by decide, hc1 := Block89600.hc11156297, hpExp := Block89600.hpExp1156297, ht := by decide },
  { original := ⟨89655, by norm_num⟩, p := 1156297, hp := Block89600.hp1156297, r := 319053, t := 774278, hrt := by decide, hc1 := Block89600.hc11156297, hpExp := Block89600.hpExp1156297, ht := by decide },
  { original := ⟨89656, by norm_num⟩, p := 1156297, hp := Block89600.hp1156297, r := 487426, t := 965847, hrt := by decide, hc1 := Block89600.hc11156297, hpExp := Block89600.hpExp1156297, ht := by decide },
  { original := ⟨89657, by norm_num⟩, p := 1156307, hp := Block89600.hp1156307, r := 521433, t := 1049633, hrt := by decide, hc1 := Block89600.hc11156307, hpExp := Block89600.hpExp1156307, ht := by decide },
  { original := ⟨89658, by norm_num⟩, p := 1156327, hp := Block89600.hp1156327, r := 396898, t := 977156, hrt := by decide, hc1 := Block89600.hc11156327, hpExp := Block89600.hpExp1156327, ht := by decide },
  { original := ⟨89659, by norm_num⟩, p := 1156333, hp := Block89600.hp1156333, r := 414125, t := 962403, hrt := by decide, hc1 := Block89600.hc11156333, hpExp := Block89600.hpExp1156333, ht := by decide },
  { original := ⟨89660, by norm_num⟩, p := 1156367, hp := Block89600.hp1156367, r := 834797, t := 543653, hrt := by decide, hc1 := Block89600.hc11156367, hpExp := Block89600.hpExp1156367, ht := by decide },
  { original := ⟨89661, by norm_num⟩, p := 1156369, hp := Block89600.hp1156369, r := 974244, t := 1119058, hrt := by decide, hc1 := Block89600.hc11156369, hpExp := Block89600.hpExp1156369, ht := by decide },
  { original := ⟨89662, by norm_num⟩, p := 1156387, hp := Block89600.hp1156387, r := 136203, t := 86078, hrt := by decide, hc1 := Block89600.hc11156387, hpExp := Block89600.hpExp1156387, ht := by decide },
  { original := ⟨89663, by norm_num⟩, p := 1156429, hp := Block89600.hp1156429, r := 2275, t := 264481, hrt := by decide, hc1 := Block89600.hc11156429, hpExp := Block89600.hpExp1156429, ht := by decide },
  { original := ⟨89664, by norm_num⟩, p := 1156451, hp := Block89600.hp1156451, r := 872001, t := 793218, hrt := by decide, hc1 := Block89600.hc11156451, hpExp := Block89600.hpExp1156451, ht := by decide },
  { original := ⟨89665, by norm_num⟩, p := 1156453, hp := Block89600.hp1156453, r := 549177, t := 268466, hrt := by decide, hc1 := Block89600.hc11156453, hpExp := Block89600.hpExp1156453, ht := by decide },
  { original := ⟨89666, by norm_num⟩, p := 1156483, hp := Block89600.hp1156483, r := 220691, t := 897254, hrt := by decide, hc1 := Block89600.hc11156483, hpExp := Block89600.hpExp1156483, ht := by decide },
  { original := ⟨89667, by norm_num⟩, p := 1156483, hp := Block89600.hp1156483, r := 337697, t := 975518, hrt := by decide, hc1 := Block89600.hc11156483, hpExp := Block89600.hpExp1156483, ht := by decide },
  { original := ⟨89668, by norm_num⟩, p := 1156483, hp := Block89600.hp1156483, r := 887850, t := 440194, hrt := by decide, hc1 := Block89600.hc11156483, hpExp := Block89600.hpExp1156483, ht := by decide },
  { original := ⟨89669, by norm_num⟩, p := 1156501, hp := Block89600.hp1156501, r := 880827, t := 258583, hrt := by decide, hc1 := Block89600.hc11156501, hpExp := Block89600.hpExp1156501, ht := by decide },
  { original := ⟨89670, by norm_num⟩, p := 1156537, hp := Block89600.hp1156537, r := 259892, t := 416522, hrt := by decide, hc1 := Block89600.hc11156537, hpExp := Block89600.hpExp1156537, ht := by decide },
  { original := ⟨89671, by norm_num⟩, p := 1156541, hp := Block89600.hp1156541, r := 714163, t := 1015089, hrt := by decide, hc1 := Block89600.hc11156541, hpExp := Block89600.hpExp1156541, ht := by decide },
  { original := ⟨89672, by norm_num⟩, p := 1156553, hp := Block89600.hp1156553, r := 743366, t := 640128, hrt := by decide, hc1 := Block89600.hc11156553, hpExp := Block89600.hpExp1156553, ht := by decide },
  { original := ⟨89673, by norm_num⟩, p := 1156553, hp := Block89600.hp1156553, r := 1001841, t := 174751, hrt := by decide, hc1 := Block89600.hc11156553, hpExp := Block89600.hpExp1156553, ht := by decide },
  { original := ⟨89674, by norm_num⟩, p := 1156553, hp := Block89600.hp1156553, r := 1053888, t := 341674, hrt := by decide, hc1 := Block89600.hc11156553, hpExp := Block89600.hpExp1156553, ht := by decide },
  { original := ⟨89675, by norm_num⟩, p := 1156567, hp := Block89600.hp1156567, r := 111441, t := 188859, hrt := by decide, hc1 := Block89600.hc11156567, hpExp := Block89600.hpExp1156567, ht := by decide },
  { original := ⟨89676, by norm_num⟩, p := 1156591, hp := Block89600.hp1156591, r := 852148, t := 417324, hrt := by decide, hc1 := Block89600.hc11156591, hpExp := Block89600.hpExp1156591, ht := by decide },
  { original := ⟨89677, by norm_num⟩, p := 1156613, hp := Block89600.hp1156613, r := 613822, t := 869593, hrt := by decide, hc1 := Block89600.hc11156613, hpExp := Block89600.hpExp1156613, ht := by decide },
  { original := ⟨89678, by norm_num⟩, p := 1156627, hp := Block89600.hp1156627, r := 594031, t := 845860, hrt := by decide, hc1 := Block89600.hc11156627, hpExp := Block89600.hpExp1156627, ht := by decide },
  { original := ⟨89679, by norm_num⟩, p := 1156633, hp := Block89600.hp1156633, r := 30725, t := 297714, hrt := by decide, hc1 := Block89600.hc11156633, hpExp := Block89600.hpExp1156633, ht := by decide },
  { original := ⟨89680, by norm_num⟩, p := 1156633, hp := Block89600.hp1156633, r := 442365, t := 1143417, hrt := by decide, hc1 := Block89600.hc11156633, hpExp := Block89600.hpExp1156633, ht := by decide },
  { original := ⟨89681, by norm_num⟩, p := 1156633, hp := Block89600.hp1156633, r := 994653, t := 872135, hrt := by decide, hc1 := Block89600.hc11156633, hpExp := Block89600.hpExp1156633, ht := by decide },
  { original := ⟨89682, by norm_num⟩, p := 1156709, hp := Block89600.hp1156709, r := 1104965, t := 524233, hrt := by decide, hc1 := Block89600.hc11156709, hpExp := Block89600.hpExp1156709, ht := by decide },
  { original := ⟨89683, by norm_num⟩, p := 1156711, hp := Block89600.hp1156711, r := 97144, t := 557766, hrt := by decide, hc1 := Block89600.hc11156711, hpExp := Block89600.hpExp1156711, ht := by decide },
  { original := ⟨89684, by norm_num⟩, p := 1156711, hp := Block89600.hp1156711, r := 480475, t := 91883, hrt := by decide, hc1 := Block89600.hc11156711, hpExp := Block89600.hpExp1156711, ht := by decide },
  { original := ⟨89685, by norm_num⟩, p := 1156711, hp := Block89600.hp1156711, r := 691076, t := 507062, hrt := by decide, hc1 := Block89600.hc11156711, hpExp := Block89600.hpExp1156711, ht := by decide },
  { original := ⟨89686, by norm_num⟩, p := 1156721, hp := Block89600.hp1156721, r := 605965, t := 934258, hrt := by decide, hc1 := Block89600.hc11156721, hpExp := Block89600.hpExp1156721, ht := by decide },
  { original := ⟨89687, by norm_num⟩, p := 1156747, hp := Block89600.hp1156747, r := 61429, t := 67447, hrt := by decide, hc1 := Block89600.hc11156747, hpExp := Block89600.hpExp1156747, ht := by decide },
  { original := ⟨89688, by norm_num⟩, p := 1156751, hp := Block89600.hp1156751, r := 293966, t := 715513, hrt := by decide, hc1 := Block89600.hc11156751, hpExp := Block89600.hpExp1156751, ht := by decide },
  { original := ⟨89689, by norm_num⟩, p := 1156751, hp := Block89600.hp1156751, r := 740181, t := 35395, hrt := by decide, hc1 := Block89600.hc11156751, hpExp := Block89600.hpExp1156751, ht := by decide },
  { original := ⟨89690, by norm_num⟩, p := 1156751, hp := Block89600.hp1156751, r := 841087, t := 405843, hrt := by decide, hc1 := Block89600.hc11156751, hpExp := Block89600.hpExp1156751, ht := by decide },
  { original := ⟨89691, by norm_num⟩, p := 1156769, hp := Block89600.hp1156769, r := 548296, t := 590539, hrt := by decide, hc1 := Block89600.hc11156769, hpExp := Block89600.hpExp1156769, ht := by decide },
  { original := ⟨89692, by norm_num⟩, p := 1156769, hp := Block89600.hp1156769, r := 904257, t := 846751, hrt := by decide, hc1 := Block89600.hc11156769, hpExp := Block89600.hpExp1156769, ht := by decide },
  { original := ⟨89693, by norm_num⟩, p := 1156769, hp := Block89600.hp1156769, r := 946046, t := 876248, hrt := by decide, hc1 := Block89600.hc11156769, hpExp := Block89600.hpExp1156769, ht := by decide },
  { original := ⟨89694, by norm_num⟩, p := 1156783, hp := Block89600.hp1156783, r := 445990, t := 555070, hrt := by decide, hc1 := Block89600.hc11156783, hpExp := Block89600.hpExp1156783, ht := by decide },
  { original := ⟨89695, by norm_num⟩, p := 1156801, hp := Block89600.hp1156801, r := 597528, t := 642213, hrt := by decide, hc1 := Block89600.hc11156801, hpExp := Block89600.hpExp1156801, ht := by decide },
  { original := ⟨89696, by norm_num⟩, p := 1156807, hp := Block89600.hp1156807, r := 140310, t := 381739, hrt := by decide, hc1 := Block89600.hc11156807, hpExp := Block89600.hpExp1156807, ht := by decide },
  { original := ⟨89697, by norm_num⟩, p := 1156819, hp := Block89600.hp1156819, r := 613287, t := 523735, hrt := by decide, hc1 := Block89600.hc11156819, hpExp := Block89600.hpExp1156819, ht := by decide },
  { original := ⟨89698, by norm_num⟩, p := 1156847, hp := Block89600.hp1156847, r := 295967, t := 80977, hrt := by decide, hc1 := Block89600.hc11156847, hpExp := Block89600.hpExp1156847, ht := by decide },
  { original := ⟨89699, by norm_num⟩, p := 1156873, hp := Block89600.hp1156873, r := 153058, t := 224657, hrt := by decide, hc1 := Block89600.hc11156873, hpExp := Block89600.hpExp1156873, ht := by decide },
  { original := ⟨89700, by norm_num⟩, p := 1156927, hp := Block89600.hp1156927, r := 4597, t := 374402, hrt := by decide, hc1 := Block89600.hc11156927, hpExp := Block89600.hpExp1156927, ht := by decide },
  { original := ⟨89701, by norm_num⟩, p := 1156949, hp := Block89600.hp1156949, r := 221909, t := 137664, hrt := by decide, hc1 := Block89600.hc11156949, hpExp := Block89600.hpExp1156949, ht := by decide },
  { original := ⟨89702, by norm_num⟩, p := 1156963, hp := Block89600.hp1156963, r := 733730, t := 221276, hrt := by decide, hc1 := Block89600.hc11156963, hpExp := Block89600.hpExp1156963, ht := by decide },
  { original := ⟨89703, by norm_num⟩, p := 1156997, hp := Block89600.hp1156997, r := 228926, t := 1019274, hrt := by decide, hc1 := Block89600.hc11156997, hpExp := Block89600.hpExp1156997, ht := by decide },
  { original := ⟨89704, by norm_num⟩, p := 1157033, hp := Block89600.hp1157033, r := 109606, t := 887976, hrt := by decide, hc1 := Block89600.hc11157033, hpExp := Block89600.hpExp1157033, ht := by decide },
  { original := ⟨89705, by norm_num⟩, p := 1157053, hp := Block89600.hp1157053, r := 482690, t := 666629, hrt := by decide, hc1 := Block89600.hc11157053, hpExp := Block89600.hpExp1157053, ht := by decide },
  { original := ⟨89706, by norm_num⟩, p := 1157059, hp := Block89600.hp1157059, r := 98847, t := 719426, hrt := by decide, hc1 := Block89600.hc11157059, hpExp := Block89600.hpExp1157059, ht := by decide },
  { original := ⟨89707, by norm_num⟩, p := 1157063, hp := Block89600.hp1157063, r := 899040, t := 842118, hrt := by decide, hc1 := Block89600.hc11157063, hpExp := Block89600.hpExp1157063, ht := by decide },
  { original := ⟨89708, by norm_num⟩, p := 1157069, hp := Block89600.hp1157069, r := 933750, t := 70607, hrt := by decide, hc1 := Block89600.hc11157069, hpExp := Block89600.hpExp1157069, ht := by decide },
  { original := ⟨89709, by norm_num⟩, p := 1157099, hp := Block89600.hp1157099, r := 47081, t := 85594, hrt := by decide, hc1 := Block89600.hc11157099, hpExp := Block89600.hpExp1157099, ht := by decide },
  { original := ⟨89710, by norm_num⟩, p := 1157099, hp := Block89600.hp1157099, r := 89469, t := 465769, hrt := by decide, hc1 := Block89600.hc11157099, hpExp := Block89600.hpExp1157099, ht := by decide },
  { original := ⟨89711, by norm_num⟩, p := 1157099, hp := Block89600.hp1157099, r := 196827, t := 605736, hrt := by decide, hc1 := Block89600.hc11157099, hpExp := Block89600.hpExp1157099, ht := by decide },
  { original := ⟨89712, by norm_num⟩, p := 1157111, hp := Block89600.hp1157111, r := 364896, t := 280276, hrt := by decide, hc1 := Block89600.hc11157111, hpExp := Block89600.hpExp1157111, ht := by decide },
  { original := ⟨89713, by norm_num⟩, p := 1157159, hp := Block89600.hp1157159, r := 1113488, t := 1051528, hrt := by decide, hc1 := Block89600.hc11157159, hpExp := Block89600.hpExp1157159, ht := by decide },
  { original := ⟨89714, by norm_num⟩, p := 1157179, hp := Block89600.hp1157179, r := 785830, t := 563418, hrt := by decide, hc1 := Block89600.hc11157179, hpExp := Block89600.hpExp1157179, ht := by decide },
  { original := ⟨89715, by norm_num⟩, p := 1157183, hp := Block89600.hp1157183, r := 126972, t := 101758, hrt := by decide, hc1 := Block89600.hc11157183, hpExp := Block89600.hpExp1157183, ht := by decide },
  { original := ⟨89716, by norm_num⟩, p := 1157209, hp := Block89600.hp1157209, r := 752197, t := 443981, hrt := by decide, hc1 := Block89600.hc11157209, hpExp := Block89600.hpExp1157209, ht := by decide },
  { original := ⟨89717, by norm_num⟩, p := 1157213, hp := Block89600.hp1157213, r := 110576, t := 187990, hrt := by decide, hc1 := Block89600.hc11157213, hpExp := Block89600.hpExp1157213, ht := by decide },
  { original := ⟨89718, by norm_num⟩, p := 1157227, hp := Block89600.hp1157227, r := 786648, t := 301287, hrt := by decide, hc1 := Block89600.hc11157227, hpExp := Block89600.hpExp1157227, ht := by decide },
  { original := ⟨89719, by norm_num⟩, p := 1157243, hp := Block89600.hp1157243, r := 439932, t := 57492, hrt := by decide, hc1 := Block89600.hc11157243, hpExp := Block89600.hpExp1157243, ht := by decide },
  { original := ⟨89720, by norm_num⟩, p := 1157263, hp := Block89600.hp1157263, r := 323125, t := 302155, hrt := by decide, hc1 := Block89600.hc11157263, hpExp := Block89600.hpExp1157263, ht := by decide },
  { original := ⟨89721, by norm_num⟩, p := 1157293, hp := Block89600.hp1157293, r := 14, t := 220946, hrt := by decide, hc1 := Block89600.hc11157293, hpExp := Block89600.hpExp1157293, ht := by decide },
  { original := ⟨89722, by norm_num⟩, p := 1157293, hp := Block89600.hp1157293, r := 140223, t := 252662, hrt := by decide, hc1 := Block89600.hc11157293, hpExp := Block89600.hpExp1157293, ht := by decide },
  { original := ⟨89723, by norm_num⟩, p := 1157293, hp := Block89600.hp1157293, r := 569794, t := 683685, hrt := by decide, hc1 := Block89600.hc11157293, hpExp := Block89600.hpExp1157293, ht := by decide },
  { original := ⟨89724, by norm_num⟩, p := 1157327, hp := Block89600.hp1157327, r := 42015, t := 818000, hrt := by decide, hc1 := Block89600.hc11157327, hpExp := Block89600.hpExp1157327, ht := by decide },
  { original := ⟨89725, by norm_num⟩, p := 1157333, hp := Block89600.hp1157333, r := 81536, t := 454056, hrt := by decide, hc1 := Block89600.hc11157333, hpExp := Block89600.hpExp1157333, ht := by decide },
  { original := ⟨89726, by norm_num⟩, p := 1157333, hp := Block89600.hp1157333, r := 710685, t := 790726, hrt := by decide, hc1 := Block89600.hc11157333, hpExp := Block89600.hpExp1157333, ht := by decide },
  { original := ⟨89727, by norm_num⟩, p := 1157333, hp := Block89600.hp1157333, r := 1112339, t := 1069884, hrt := by decide, hc1 := Block89600.hc11157333, hpExp := Block89600.hpExp1157333, ht := by decide },
  { original := ⟨89728, by norm_num⟩, p := 1157339, hp := Block89600.hp1157339, r := 223067, t := 273566, hrt := by decide, hc1 := Block89600.hc11157339, hpExp := Block89600.hpExp1157339, ht := by decide },
  { original := ⟨89729, by norm_num⟩, p := 1157339, hp := Block89600.hp1157339, r := 447807, t := 649373, hrt := by decide, hc1 := Block89600.hc11157339, hpExp := Block89600.hpExp1157339, ht := by decide },
  { original := ⟨89730, by norm_num⟩, p := 1157339, hp := Block89600.hp1157339, r := 692709, t := 234400, hrt := by decide, hc1 := Block89600.hc11157339, hpExp := Block89600.hpExp1157339, ht := by decide },
  { original := ⟨89731, by norm_num⟩, p := 1157357, hp := Block89600.hp1157357, r := 954091, t := 126707, hrt := by decide, hc1 := Block89600.hc11157357, hpExp := Block89600.hpExp1157357, ht := by decide },
  { original := ⟨89732, by norm_num⟩, p := 1157363, hp := Block89600.hp1157363, r := 181828, t := 88697, hrt := by decide, hc1 := Block89600.hc11157363, hpExp := Block89600.hpExp1157363, ht := by decide },
  { original := ⟨89733, by norm_num⟩, p := 1157363, hp := Block89600.hp1157363, r := 600174, t := 442456, hrt := by decide, hc1 := Block89600.hc11157363, hpExp := Block89600.hpExp1157363, ht := by decide },
  { original := ⟨89734, by norm_num⟩, p := 1157363, hp := Block89600.hp1157363, r := 702198, t := 626210, hrt := by decide, hc1 := Block89600.hc11157363, hpExp := Block89600.hpExp1157363, ht := by decide },
  { original := ⟨89735, by norm_num⟩, p := 1157393, hp := Block89600.hp1157393, r := 398596, t := 927626, hrt := by decide, hc1 := Block89600.hc11157393, hpExp := Block89600.hpExp1157393, ht := by decide },
  { original := ⟨89736, by norm_num⟩, p := 1157449, hp := Block89600.hp1157449, r := 122946, t := 894824, hrt := by decide, hc1 := Block89600.hc11157449, hpExp := Block89600.hpExp1157449, ht := by decide },
  { original := ⟨89737, by norm_num⟩, p := 1157449, hp := Block89600.hp1157449, r := 229238, t := 97842, hrt := by decide, hc1 := Block89600.hc11157449, hpExp := Block89600.hpExp1157449, ht := by decide },
  { original := ⟨89738, by norm_num⟩, p := 1157449, hp := Block89600.hp1157449, r := 436501, t := 164783, hrt := by decide, hc1 := Block89600.hc11157449, hpExp := Block89600.hpExp1157449, ht := by decide },
  { original := ⟨89739, by norm_num⟩, p := 1157503, hp := Block89600.hp1157503, r := 634372, t := 215524, hrt := by decide, hc1 := Block89600.hc11157503, hpExp := Block89600.hpExp1157503, ht := by decide },
  { original := ⟨89740, by norm_num⟩, p := 1157557, hp := Block89600.hp1157557, r := 416681, t := 926566, hrt := by decide, hc1 := Block89600.hc11157557, hpExp := Block89600.hpExp1157557, ht := by decide },
  { original := ⟨89741, by norm_num⟩, p := 1157579, hp := Block89600.hp1157579, r := 527910, t := 981101, hrt := by decide, hc1 := Block89600.hc11157579, hpExp := Block89600.hpExp1157579, ht := by decide },
  { original := ⟨89742, by norm_num⟩, p := 1157609, hp := Block89600.hp1157609, r := 762489, t := 15588, hrt := by decide, hc1 := Block89600.hc11157609, hpExp := Block89600.hpExp1157609, ht := by decide },
  { original := ⟨89743, by norm_num⟩, p := 1157627, hp := Block89600.hp1157627, r := 439651, t := 801493, hrt := by decide, hc1 := Block89600.hc11157627, hpExp := Block89600.hpExp1157627, ht := by decide },
  { original := ⟨89744, by norm_num⟩, p := 1157669, hp := Block89600.hp1157669, r := 386107, t := 998043, hrt := by decide, hc1 := Block89600.hc11157669, hpExp := Block89600.hpExp1157669, ht := by decide },
  { original := ⟨89745, by norm_num⟩, p := 1157699, hp := Block89600.hp1157699, r := 941540, t := 334509, hrt := by decide, hc1 := Block89600.hc11157699, hpExp := Block89600.hpExp1157699, ht := by decide },
  { original := ⟨89746, by norm_num⟩, p := 1157711, hp := Block89600.hp1157711, r := 172894, t := 344566, hrt := by decide, hc1 := Block89600.hc11157711, hpExp := Block89600.hpExp1157711, ht := by decide },
  { original := ⟨89747, by norm_num⟩, p := 1157713, hp := Block89600.hp1157713, r := 491261, t := 391148, hrt := by decide, hc1 := Block89600.hc11157713, hpExp := Block89600.hpExp1157713, ht := by decide },
  { original := ⟨89748, by norm_num⟩, p := 1157759, hp := Block89600.hp1157759, r := 546216, t := 1077769, hrt := by decide, hc1 := Block89600.hc11157759, hpExp := Block89600.hpExp1157759, ht := by decide },
  { original := ⟨89749, by norm_num⟩, p := 1157771, hp := Block89600.hp1157771, r := 330140, t := 768112, hrt := by decide, hc1 := Block89600.hc11157771, hpExp := Block89600.hpExp1157771, ht := by decide },
  { original := ⟨89750, by norm_num⟩, p := 1157773, hp := Block89600.hp1157773, r := 622015, t := 382010, hrt := by decide, hc1 := Block89600.hc11157773, hpExp := Block89600.hpExp1157773, ht := by decide },
  { original := ⟨89751, by norm_num⟩, p := 1157773, hp := Block89600.hp1157773, r := 1015515, t := 537536, hrt := by decide, hc1 := Block89600.hc11157773, hpExp := Block89600.hpExp1157773, ht := by decide },
  { original := ⟨89752, by norm_num⟩, p := 1157773, hp := Block89600.hp1157773, r := 1075455, t := 238227, hrt := by decide, hc1 := Block89600.hc11157773, hpExp := Block89600.hpExp1157773, ht := by decide },
  { original := ⟨89753, by norm_num⟩, p := 1157791, hp := Block89600.hp1157791, r := 754989, t := 270393, hrt := by decide, hc1 := Block89600.hc11157791, hpExp := Block89600.hpExp1157791, ht := by decide },
  { original := ⟨89754, by norm_num⟩, p := 1157831, hp := Block89600.hp1157831, r := 1068650, t := 22198, hrt := by decide, hc1 := Block89600.hc11157831, hpExp := Block89600.hpExp1157831, ht := by decide },
  { original := ⟨89755, by norm_num⟩, p := 1157833, hp := Block89600.hp1157833, r := 323315, t := 392082, hrt := by decide, hc1 := Block89600.hc11157833, hpExp := Block89600.hpExp1157833, ht := by decide },
  { original := ⟨89756, by norm_num⟩, p := 1157837, hp := Block89600.hp1157837, r := 510892, t := 380032, hrt := by decide, hc1 := Block89600.hc11157837, hpExp := Block89600.hpExp1157837, ht := by decide },
  { original := ⟨89757, by norm_num⟩, p := 1157851, hp := Block89600.hp1157851, r := 594837, t := 318142, hrt := by decide, hc1 := Block89600.hc11157851, hpExp := Block89600.hpExp1157851, ht := by decide },
  { original := ⟨89758, by norm_num⟩, p := 1157851, hp := Block89600.hp1157851, r := 771795, t := 138705, hrt := by decide, hc1 := Block89600.hc11157851, hpExp := Block89600.hpExp1157851, ht := by decide },
  { original := ⟨89759, by norm_num⟩, p := 1157851, hp := Block89600.hp1157851, r := 928983, t := 701004, hrt := by decide, hc1 := Block89600.hc11157851, hpExp := Block89600.hpExp1157851, ht := by decide },
  { original := ⟨89760, by norm_num⟩, p := 1157869, hp := Block89600.hp1157869, r := 191305, t := 846367, hrt := by decide, hc1 := Block89600.hc11157869, hpExp := Block89600.hpExp1157869, ht := by decide },
  { original := ⟨89761, by norm_num⟩, p := 1157869, hp := Block89600.hp1157869, r := 304343, t := 511700, hrt := by decide, hc1 := Block89600.hc11157869, hpExp := Block89600.hpExp1157869, ht := by decide },
  { original := ⟨89762, by norm_num⟩, p := 1157869, hp := Block89600.hp1157869, r := 388902, t := 957671, hrt := by decide, hc1 := Block89600.hc11157869, hpExp := Block89600.hpExp1157869, ht := by decide },
  { original := ⟨89763, by norm_num⟩, p := 1157873, hp := Block89600.hp1157873, r := 499183, t := 167353, hrt := by decide, hc1 := Block89600.hc11157873, hpExp := Block89600.hpExp1157873, ht := by decide },
  { original := ⟨89764, by norm_num⟩, p := 1157873, hp := Block89600.hp1157873, r := 711510, t := 1140216, hrt := by decide, hc1 := Block89600.hc11157873, hpExp := Block89600.hpExp1157873, ht := by decide },
  { original := ⟨89765, by norm_num⟩, p := 1157873, hp := Block89600.hp1157873, r := 935386, t := 1008177, hrt := by decide, hc1 := Block89600.hc11157873, hpExp := Block89600.hpExp1157873, ht := by decide },
  { original := ⟨89766, by norm_num⟩, p := 1157899, hp := Block89600.hp1157899, r := 478128, t := 388852, hrt := by decide, hc1 := Block89600.hc11157899, hpExp := Block89600.hpExp1157899, ht := by decide },
  { original := ⟨89767, by norm_num⟩, p := 1157929, hp := Block89600.hp1157929, r := 493038, t := 546779, hrt := by decide, hc1 := Block89600.hc11157929, hpExp := Block89600.hpExp1157929, ht := by decide },
  { original := ⟨89768, by norm_num⟩, p := 1157953, hp := Block89600.hp1157953, r := 282018, t := 904032, hrt := by decide, hc1 := Block89600.hc11157953, hpExp := Block89600.hpExp1157953, ht := by decide },
  { original := ⟨89769, by norm_num⟩, p := 1157969, hp := Block89600.hp1157969, r := 270181, t := 1083464, hrt := by decide, hc1 := Block89600.hc11157969, hpExp := Block89600.hpExp1157969, ht := by decide },
  { original := ⟨89770, by norm_num⟩, p := 1157977, hp := Block89600.hp1157977, r := 264662, t := 747399, hrt := by decide, hc1 := Block89600.hc11157977, hpExp := Block89600.hpExp1157977, ht := by decide },
  { original := ⟨89771, by norm_num⟩, p := 1157987, hp := Block89600.hp1157987, r := 131323, t := 25838, hrt := by decide, hc1 := Block89600.hc11157987, hpExp := Block89600.hpExp1157987, ht := by decide },
  { original := ⟨89772, by norm_num⟩, p := 1158007, hp := Block89600.hp1158007, r := 1059426, t := 659975, hrt := by decide, hc1 := Block89600.hc11158007, hpExp := Block89600.hpExp1158007, ht := by decide },
  { original := ⟨89773, by norm_num⟩, p := 1158077, hp := Block89600.hp1158077, r := 599301, t := 432212, hrt := by decide, hc1 := Block89600.hc11158077, hpExp := Block89600.hpExp1158077, ht := by decide },
  { original := ⟨89774, by norm_num⟩, p := 1158121, hp := Block89600.hp1158121, r := 14409, t := 134470, hrt := by decide, hc1 := Block89600.hc11158121, hpExp := Block89600.hpExp1158121, ht := by decide },
  { original := ⟨89775, by norm_num⟩, p := 1158121, hp := Block89600.hp1158121, r := 49371, t := 1138410, hrt := by decide, hc1 := Block89600.hc11158121, hpExp := Block89600.hpExp1158121, ht := by decide },
  { original := ⟨89776, by norm_num⟩, p := 1158121, hp := Block89600.hp1158121, r := 1038247, t := 1043362, hrt := by decide, hc1 := Block89600.hc11158121, hpExp := Block89600.hpExp1158121, ht := by decide },
  { original := ⟨89777, by norm_num⟩, p := 1158133, hp := Block89600.hp1158133, r := 688326, t := 579478, hrt := by decide, hc1 := Block89600.hc11158133, hpExp := Block89600.hpExp1158133, ht := by decide },
  { original := ⟨89778, by norm_num⟩, p := 1158139, hp := Block89600.hp1158139, r := 11474, t := 592330, hrt := by decide, hc1 := Block89600.hc11158139, hpExp := Block89600.hpExp1158139, ht := by decide },
  { original := ⟨89779, by norm_num⟩, p := 1158139, hp := Block89600.hp1158139, r := 783993, t := 406138, hrt := by decide, hc1 := Block89600.hc11158139, hpExp := Block89600.hpExp1158139, ht := by decide },
  { original := ⟨89780, by norm_num⟩, p := 1158139, hp := Block89600.hp1158139, r := 871492, t := 159671, hrt := by decide, hc1 := Block89600.hc11158139, hpExp := Block89600.hpExp1158139, ht := by decide },
  { original := ⟨89781, by norm_num⟩, p := 1158161, hp := Block89600.hp1158161, r := 676196, t := 821007, hrt := by decide, hc1 := Block89600.hc11158161, hpExp := Block89600.hpExp1158161, ht := by decide },
  { original := ⟨89782, by norm_num⟩, p := 1158187, hp := Block89600.hp1158187, r := 888239, t := 126306, hrt := by decide, hc1 := Block89600.hc11158187, hpExp := Block89600.hpExp1158187, ht := by decide },
  { original := ⟨89783, by norm_num⟩, p := 1158197, hp := Block89600.hp1158197, r := 271144, t := 1026840, hrt := by decide, hc1 := Block89600.hc11158197, hpExp := Block89600.hpExp1158197, ht := by decide },
  { original := ⟨89784, by norm_num⟩, p := 1158217, hp := Block89600.hp1158217, r := 466565, t := 275122, hrt := by decide, hc1 := Block89600.hc11158217, hpExp := Block89600.hpExp1158217, ht := by decide },
  { original := ⟨89785, by norm_num⟩, p := 1158217, hp := Block89600.hp1158217, r := 1062882, t := 808260, hrt := by decide, hc1 := Block89600.hc11158217, hpExp := Block89600.hpExp1158217, ht := by decide },
  { original := ⟨89786, by norm_num⟩, p := 1158217, hp := Block89600.hp1158217, r := 1073339, t := 74835, hrt := by decide, hc1 := Block89600.hc11158217, hpExp := Block89600.hpExp1158217, ht := by decide },
  { original := ⟨89787, by norm_num⟩, p := 1158247, hp := Block89600.hp1158247, r := 561555, t := 48110, hrt := by decide, hc1 := Block89600.hc11158247, hpExp := Block89600.hpExp1158247, ht := by decide },
  { original := ⟨89788, by norm_num⟩, p := 1158251, hp := Block89600.hp1158251, r := 213308, t := 60337, hrt := by decide, hc1 := Block89600.hc11158251, hpExp := Block89600.hpExp1158251, ht := by decide },
  { original := ⟨89789, by norm_num⟩, p := 1158263, hp := Block89600.hp1158263, r := 1075931, t := 347455, hrt := by decide, hc1 := Block89600.hc11158263, hpExp := Block89600.hpExp1158263, ht := by decide },
  { original := ⟨89790, by norm_num⟩, p := 1158271, hp := Block89600.hp1158271, r := 196398, t := 507296, hrt := by decide, hc1 := Block89600.hc11158271, hpExp := Block89600.hpExp1158271, ht := by decide },
  { original := ⟨89791, by norm_num⟩, p := 1158301, hp := Block89600.hp1158301, r := 1003112, t := 664543, hrt := by decide, hc1 := Block89600.hc11158301, hpExp := Block89600.hpExp1158301, ht := by decide },
  { original := ⟨89792, by norm_num⟩, p := 1158317, hp := Block89600.hp1158317, r := 475102, t := 805160, hrt := by decide, hc1 := Block89600.hc11158317, hpExp := Block89600.hpExp1158317, ht := by decide },
  { original := ⟨89793, by norm_num⟩, p := 1158341, hp := Block89600.hp1158341, r := 319447, t := 695894, hrt := by decide, hc1 := Block89600.hc11158341, hpExp := Block89600.hpExp1158341, ht := by decide },
  { original := ⟨89794, by norm_num⟩, p := 1158341, hp := Block89600.hp1158341, r := 422882, t := 470300, hrt := by decide, hc1 := Block89600.hc11158341, hpExp := Block89600.hpExp1158341, ht := by decide },
  { original := ⟨89795, by norm_num⟩, p := 1158341, hp := Block89600.hp1158341, r := 940617, t := 1150488, hrt := by decide, hc1 := Block89600.hc11158341, hpExp := Block89600.hpExp1158341, ht := by decide },
  { original := ⟨89796, by norm_num⟩, p := 1158361, hp := Block89600.hp1158361, r := 147944, t := 1007250, hrt := by decide, hc1 := Block89600.hc11158361, hpExp := Block89600.hpExp1158361, ht := by decide },
  { original := ⟨89797, by norm_num⟩, p := 1158361, hp := Block89600.hp1158361, r := 411592, t := 267472, hrt := by decide, hc1 := Block89600.hc11158361, hpExp := Block89600.hpExp1158361, ht := by decide },
  { original := ⟨89798, by norm_num⟩, p := 1158361, hp := Block89600.hp1158361, r := 575850, t := 1042000, hrt := by decide, hc1 := Block89600.hc11158361, hpExp := Block89600.hpExp1158361, ht := by decide },
  { original := ⟨89799, by norm_num⟩, p := 1158389, hp := Block89600.hp1158389, r := 535798, t := 358213, hrt := by decide, hc1 := Block89600.hc11158389, hpExp := Block89600.hpExp1158389, ht := by decide },
  { original := ⟨89800, by norm_num⟩, p := 1158401, hp := Block89600.hp1158401, r := 70687, t := 700674, hrt := by decide, hc1 := Block89600.hc11158401, hpExp := Block89600.hpExp1158401, ht := by decide },
  { original := ⟨89801, by norm_num⟩, p := 1158401, hp := Block89600.hp1158401, r := 920515, t := 971604, hrt := by decide, hc1 := Block89600.hc11158401, hpExp := Block89600.hpExp1158401, ht := by decide },
  { original := ⟨89802, by norm_num⟩, p := 1158401, hp := Block89600.hp1158401, r := 923025, t := 644524, hrt := by decide, hc1 := Block89600.hc11158401, hpExp := Block89600.hpExp1158401, ht := by decide },
  { original := ⟨89803, by norm_num⟩, p := 1158407, hp := Block89600.hp1158407, r := 892881, t := 672127, hrt := by decide, hc1 := Block89600.hc11158407, hpExp := Block89600.hpExp1158407, ht := by decide },
  { original := ⟨89804, by norm_num⟩, p := 1158419, hp := Block89600.hp1158419, r := 1109843, t := 877748, hrt := by decide, hc1 := Block89600.hc11158419, hpExp := Block89600.hpExp1158419, ht := by decide },
  { original := ⟨89805, by norm_num⟩, p := 1158457, hp := Block89600.hp1158457, r := 918602, t := 1047110, hrt := by decide, hc1 := Block89600.hc11158457, hpExp := Block89600.hpExp1158457, ht := by decide },
  { original := ⟨89806, by norm_num⟩, p := 1158461, hp := Block89600.hp1158461, r := 123274, t := 781024, hrt := by decide, hc1 := Block89600.hc11158461, hpExp := Block89600.hpExp1158461, ht := by decide },
  { original := ⟨89807, by norm_num⟩, p := 1158473, hp := Block89600.hp1158473, r := 1129779, t := 554409, hrt := by decide, hc1 := Block89600.hc11158473, hpExp := Block89600.hpExp1158473, ht := by decide },
  { original := ⟨89808, by norm_num⟩, p := 1158481, hp := Block89600.hp1158481, r := 229642, t := 376136, hrt := by decide, hc1 := Block89600.hc11158481, hpExp := Block89600.hpExp1158481, ht := by decide },
  { original := ⟨89809, by norm_num⟩, p := 1158481, hp := Block89600.hp1158481, r := 433688, t := 844406, hrt := by decide, hc1 := Block89600.hc11158481, hpExp := Block89600.hpExp1158481, ht := by decide },
  { original := ⟨89810, by norm_num⟩, p := 1158481, hp := Block89600.hp1158481, r := 870475, t := 1096420, hrt := by decide, hc1 := Block89600.hc11158481, hpExp := Block89600.hpExp1158481, ht := by decide },
  { original := ⟨89811, by norm_num⟩, p := 1158491, hp := Block89600.hp1158491, r := 261946, t := 340054, hrt := by decide, hc1 := Block89600.hc11158491, hpExp := Block89600.hpExp1158491, ht := by decide },
  { original := ⟨89812, by norm_num⟩, p := 1158523, hp := Block89600.hp1158523, r := 188118, t := 1062151, hrt := by decide, hc1 := Block89600.hc11158523, hpExp := Block89600.hpExp1158523, ht := by decide },
  { original := ⟨89813, by norm_num⟩, p := 1158529, hp := Block89600.hp1158529, r := 206795, t := 336748, hrt := by decide, hc1 := Block89600.hc11158529, hpExp := Block89600.hpExp1158529, ht := by decide },
  { original := ⟨89814, by norm_num⟩, p := 1158539, hp := Block89600.hp1158539, r := 721760, t := 211202, hrt := by decide, hc1 := Block89600.hc11158539, hpExp := Block89600.hpExp1158539, ht := by decide },
  { original := ⟨89815, by norm_num⟩, p := 1158541, hp := Block89600.hp1158541, r := 266411, t := 1125662, hrt := by decide, hc1 := Block89600.hc11158541, hpExp := Block89600.hpExp1158541, ht := by decide },
  { original := ⟨89816, by norm_num⟩, p := 1158551, hp := Block89600.hp1158551, r := 831572, t := 1010501, hrt := by decide, hc1 := Block89600.hc11158551, hpExp := Block89600.hpExp1158551, ht := by decide },
  { original := ⟨89817, by norm_num⟩, p := 1158569, hp := Block89600.hp1158569, r := 948921, t := 876596, hrt := by decide, hc1 := Block89600.hc11158569, hpExp := Block89600.hpExp1158569, ht := by decide },
  { original := ⟨89818, by norm_num⟩, p := 1158569, hp := Block89600.hp1158569, r := 976840, t := 588892, hrt := by decide, hc1 := Block89600.hc11158569, hpExp := Block89600.hpExp1158569, ht := by decide },
  { original := ⟨89819, by norm_num⟩, p := 1158569, hp := Block89600.hp1158569, r := 1148928, t := 851650, hrt := by decide, hc1 := Block89600.hc11158569, hpExp := Block89600.hpExp1158569, ht := by decide },
  { original := ⟨89820, by norm_num⟩, p := 1158593, hp := Block89600.hp1158593, r := 1141299, t := 624642, hrt := by decide, hc1 := Block89600.hc11158593, hpExp := Block89600.hpExp1158593, ht := by decide },
  { original := ⟨89821, by norm_num⟩, p := 1158613, hp := Block89600.hp1158613, r := 746148, t := 432184, hrt := by decide, hc1 := Block89600.hc11158613, hpExp := Block89600.hpExp1158613, ht := by decide },
  { original := ⟨89822, by norm_num⟩, p := 1158617, hp := Block89600.hp1158617, r := 153438, t := 521181, hrt := by decide, hc1 := Block89600.hc11158617, hpExp := Block89600.hpExp1158617, ht := by decide },
  { original := ⟨89823, by norm_num⟩, p := 1158617, hp := Block89600.hp1158617, r := 183509, t := 654687, hrt := by decide, hc1 := Block89600.hc11158617, hpExp := Block89600.hpExp1158617, ht := by decide },
  { original := ⟨89824, by norm_num⟩, p := 1158617, hp := Block89600.hp1158617, r := 1037674, t := 1141366, hrt := by decide, hc1 := Block89600.hc11158617, hpExp := Block89600.hpExp1158617, ht := by decide },
  { original := ⟨89825, by norm_num⟩, p := 1158629, hp := Block89600.hp1158629, r := 805651, t := 378018, hrt := by decide, hc1 := Block89600.hc11158629, hpExp := Block89600.hpExp1158629, ht := by decide },
  { original := ⟨89826, by norm_num⟩, p := 1158679, hp := Block89600.hp1158679, r := 1140976, t := 660778, hrt := by decide, hc1 := Block89600.hc11158679, hpExp := Block89600.hpExp1158679, ht := by decide },
  { original := ⟨89827, by norm_num⟩, p := 1158683, hp := Block89600.hp1158683, r := 740002, t := 307630, hrt := by decide, hc1 := Block89600.hc11158683, hpExp := Block89600.hpExp1158683, ht := by decide },
  { original := ⟨89828, by norm_num⟩, p := 1158713, hp := Block89600.hp1158713, r := 33794, t := 776086, hrt := by decide, hc1 := Block89600.hc11158713, hpExp := Block89600.hpExp1158713, ht := by decide },
  { original := ⟨89829, by norm_num⟩, p := 1158713, hp := Block89600.hp1158713, r := 79497, t := 1154799, hrt := by decide, hc1 := Block89600.hc11158713, hpExp := Block89600.hpExp1158713, ht := by decide },
  { original := ⟨89830, by norm_num⟩, p := 1158713, hp := Block89600.hp1158713, r := 116196, t := 386541, hrt := by decide, hc1 := Block89600.hc11158713, hpExp := Block89600.hpExp1158713, ht := by decide },
  { original := ⟨89831, by norm_num⟩, p := 1158719, hp := Block89600.hp1158719, r := 964906, t := 215970, hrt := by decide, hc1 := Block89600.hc11158719, hpExp := Block89600.hpExp1158719, ht := by decide },
  { original := ⟨89832, by norm_num⟩, p := 1158757, hp := Block89600.hp1158757, r := 294690, t := 276263, hrt := by decide, hc1 := Block89600.hc11158757, hpExp := Block89600.hpExp1158757, ht := by decide },
  { original := ⟨89833, by norm_num⟩, p := 1158761, hp := Block89600.hp1158761, r := 134132, t := 65331, hrt := by decide, hc1 := Block89600.hc11158761, hpExp := Block89600.hpExp1158761, ht := by decide },
  { original := ⟨89834, by norm_num⟩, p := 1158761, hp := Block89600.hp1158761, r := 219678, t := 229188, hrt := by decide, hc1 := Block89600.hc11158761, hpExp := Block89600.hpExp1158761, ht := by decide },
  { original := ⟨89835, by norm_num⟩, p := 1158761, hp := Block89600.hp1158761, r := 698686, t := 864242, hrt := by decide, hc1 := Block89600.hc11158761, hpExp := Block89600.hpExp1158761, ht := by decide },
  { original := ⟨89836, by norm_num⟩, p := 1158769, hp := Block89600.hp1158769, r := 749191, t := 1080457, hrt := by decide, hc1 := Block89600.hc11158769, hpExp := Block89600.hpExp1158769, ht := by decide },
  { original := ⟨89837, by norm_num⟩, p := 1158799, hp := Block89600.hp1158799, r := 645020, t := 727382, hrt := by decide, hc1 := Block89600.hc11158799, hpExp := Block89600.hpExp1158799, ht := by decide },
  { original := ⟨89838, by norm_num⟩, p := 1158821, hp := Block89600.hp1158821, r := 785281, t := 1038868, hrt := by decide, hc1 := Block89600.hc11158821, hpExp := Block89600.hpExp1158821, ht := by decide },
  { original := ⟨89839, by norm_num⟩, p := 1158827, hp := Block89600.hp1158827, r := 146845, t := 792674, hrt := by decide, hc1 := Block89600.hc11158827, hpExp := Block89600.hpExp1158827, ht := by decide },
  { original := ⟨89840, by norm_num⟩, p := 1158827, hp := Block89600.hp1158827, r := 214545, t := 833886, hrt := by decide, hc1 := Block89600.hc11158827, hpExp := Block89600.hpExp1158827, ht := by decide },
  { original := ⟨89841, by norm_num⟩, p := 1158827, hp := Block89600.hp1158827, r := 386798, t := 691094, hrt := by decide, hc1 := Block89600.hc11158827, hpExp := Block89600.hpExp1158827, ht := by decide },
  { original := ⟨89842, by norm_num⟩, p := 1158841, hp := Block89600.hp1158841, r := 1086693, t := 44790, hrt := by decide, hc1 := Block89600.hc11158841, hpExp := Block89600.hpExp1158841, ht := by decide },
  { original := ⟨89843, by norm_num⟩, p := 1158847, hp := Block89600.hp1158847, r := 732888, t := 1077090, hrt := by decide, hc1 := Block89600.hc11158847, hpExp := Block89600.hpExp1158847, ht := by decide },
  { original := ⟨89844, by norm_num⟩, p := 1158847, hp := Block89600.hp1158847, r := 874479, t := 209298, hrt := by decide, hc1 := Block89600.hc11158847, hpExp := Block89600.hpExp1158847, ht := by decide },
  { original := ⟨89845, by norm_num⟩, p := 1158847, hp := Block89600.hp1158847, r := 971852, t := 1031306, hrt := by decide, hc1 := Block89600.hc11158847, hpExp := Block89600.hpExp1158847, ht := by decide },
  { original := ⟨89846, by norm_num⟩, p := 1158863, hp := Block89600.hp1158863, r := 270330, t := 509476, hrt := by decide, hc1 := Block89600.hc11158863, hpExp := Block89600.hpExp1158863, ht := by decide },
  { original := ⟨89847, by norm_num⟩, p := 1158881, hp := Block89600.hp1158881, r := 362245, t := 645900, hrt := by decide, hc1 := Block89600.hc11158881, hpExp := Block89600.hpExp1158881, ht := by decide },
  { original := ⟨89848, by norm_num⟩, p := 1158881, hp := Block89600.hp1158881, r := 466934, t := 109664, hrt := by decide, hc1 := Block89600.hc11158881, hpExp := Block89600.hpExp1158881, ht := by decide },
  { original := ⟨89849, by norm_num⟩, p := 1158881, hp := Block89600.hp1158881, r := 602311, t := 403317, hrt := by decide, hc1 := Block89600.hc11158881, hpExp := Block89600.hpExp1158881, ht := by decide },
  { original := ⟨89850, by norm_num⟩, p := 1158887, hp := Block89600.hp1158887, r := 685453, t := 7338, hrt := by decide, hc1 := Block89600.hc11158887, hpExp := Block89600.hpExp1158887, ht := by decide },
  { original := ⟨89851, by norm_num⟩, p := 1158887, hp := Block89600.hp1158887, r := 1082498, t := 139048, hrt := by decide, hc1 := Block89600.hc11158887, hpExp := Block89600.hpExp1158887, ht := by decide },
  { original := ⟨89852, by norm_num⟩, p := 1158887, hp := Block89600.hp1158887, r := 1157268, t := 1012501, hrt := by decide, hc1 := Block89600.hc11158887, hpExp := Block89600.hpExp1158887, ht := by decide },
  { original := ⟨89853, by norm_num⟩, p := 1158923, hp := Block89600.hp1158923, r := 54748, t := 863392, hrt := by decide, hc1 := Block89600.hc11158923, hpExp := Block89600.hpExp1158923, ht := by decide },
  { original := ⟨89854, by norm_num⟩, p := 1158953, hp := Block89600.hp1158953, r := 198808, t := 668967, hrt := by decide, hc1 := Block89600.hc11158953, hpExp := Block89600.hpExp1158953, ht := by decide },
  { original := ⟨89855, by norm_num⟩, p := 1158961, hp := Block89600.hp1158961, r := 13257, t := 1004456, hrt := by decide, hc1 := Block89600.hc11158961, hpExp := Block89600.hpExp1158961, ht := by decide },
  { original := ⟨89856, by norm_num⟩, p := 1158961, hp := Block89600.hp1158961, r := 291940, t := 1124564, hrt := by decide, hc1 := Block89600.hc11158961, hpExp := Block89600.hpExp1158961, ht := by decide },
  { original := ⟨89857, by norm_num⟩, p := 1158961, hp := Block89600.hp1158961, r := 426696, t := 188902, hrt := by decide, hc1 := Block89600.hc11158961, hpExp := Block89600.hpExp1158961, ht := by decide },
  { original := ⟨89858, by norm_num⟩, p := 1158991, hp := Block89600.hp1158991, r := 558496, t := 781300, hrt := by decide, hc1 := Block89600.hc11158991, hpExp := Block89600.hpExp1158991, ht := by decide },
  { original := ⟨89859, by norm_num⟩, p := 1158991, hp := Block89600.hp1158991, r := 780827, t := 854604, hrt := by decide, hc1 := Block89600.hc11158991, hpExp := Block89600.hpExp1158991, ht := by decide },
  { original := ⟨89860, by norm_num⟩, p := 1158991, hp := Block89600.hp1158991, r := 1011507, t := 682078, hrt := by decide, hc1 := Block89600.hc11158991, hpExp := Block89600.hpExp1158991, ht := by decide },
  { original := ⟨89861, by norm_num⟩, p := 1159001, hp := Block89600.hp1159001, r := 460355, t := 1115210, hrt := by decide, hc1 := Block89600.hc11159001, hpExp := Block89600.hpExp1159001, ht := by decide },
  { original := ⟨89862, by norm_num⟩, p := 1159027, hp := Block89600.hp1159027, r := 57474, t := 563762, hrt := by decide, hc1 := Block89600.hc11159027, hpExp := Block89600.hpExp1159027, ht := by decide },
  { original := ⟨89863, by norm_num⟩, p := 1159027, hp := Block89600.hp1159027, r := 325201, t := 545309, hrt := by decide, hc1 := Block89600.hc11159027, hpExp := Block89600.hpExp1159027, ht := by decide },
  { original := ⟨89864, by norm_num⟩, p := 1159027, hp := Block89600.hp1159027, r := 1101216, t := 49956, hrt := by decide, hc1 := Block89600.hc11159027, hpExp := Block89600.hpExp1159027, ht := by decide },
  { original := ⟨89865, by norm_num⟩, p := 1159031, hp := Block89600.hp1159031, r := 567316, t := 976950, hrt := by decide, hc1 := Block89600.hc11159031, hpExp := Block89600.hpExp1159031, ht := by decide },
  { original := ⟨89866, by norm_num⟩, p := 1159049, hp := Block89600.hp1159049, r := 1023486, t := 73849, hrt := by decide, hc1 := Block89600.hc11159049, hpExp := Block89600.hpExp1159049, ht := by decide },
  { original := ⟨89867, by norm_num⟩, p := 1159079, hp := Block89600.hp1159079, r := 36394, t := 1110173, hrt := by decide, hc1 := Block89600.hc11159079, hpExp := Block89600.hpExp1159079, ht := by decide },
  { original := ⟨89868, by norm_num⟩, p := 1159087, hp := Block89600.hp1159087, r := 99519, t := 1020778, hrt := by decide, hc1 := Block89600.hc11159087, hpExp := Block89600.hpExp1159087, ht := by decide },
  { original := ⟨89869, by norm_num⟩, p := 1159087, hp := Block89600.hp1159087, r := 256163, t := 912111, hrt := by decide, hc1 := Block89600.hc11159087, hpExp := Block89600.hpExp1159087, ht := by decide },
  { original := ⟨89870, by norm_num⟩, p := 1159087, hp := Block89600.hp1159087, r := 674740, t := 385285, hrt := by decide, hc1 := Block89600.hc11159087, hpExp := Block89600.hpExp1159087, ht := by decide },
  { original := ⟨89871, by norm_num⟩, p := 1159091, hp := Block89600.hp1159091, r := 101485, t := 625450, hrt := by decide, hc1 := Block89600.hc11159091, hpExp := Block89600.hpExp1159091, ht := by decide },
  { original := ⟨89872, by norm_num⟩, p := 1159139, hp := Block89600.hp1159139, r := 339665, t := 668116, hrt := by decide, hc1 := Block89600.hc11159139, hpExp := Block89600.hpExp1159139, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime89600 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert89600 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert89600_original : CertSeq 89600 cert89600 := by intro i; fin_cases i <;> rfl

theorem cert89600_rawRoot (i : Fin 256) : rawEval (cert89600 i).p (cert89600 i).r = 0 := by
  exact cert_rawRoot (cert89600 i)

@[simp] theorem prime89600_absNorm (i : Fin 256) :
    (prime89600 i).asIdeal.absNorm = (cert89600 i).p := by
  simp [prime89600]

@[simp] theorem prime89600_inertiaDeg (i : Fin 256) :
    (prime89600 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime89600]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert89600_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert89600_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime89600_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime89600_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
