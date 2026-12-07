import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block40448
theorem hp487073 : Nat.Prime 487073 := by norm_num
theorem hc1487073 : (K28Cubic.c1 : ZMod 487073) ≠ 0 := by decide
theorem hpExp487073 : ¬ 487073 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 487073 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp487079 : Nat.Prime 487079 := by norm_num
theorem hc1487079 : (K28Cubic.c1 : ZMod 487079) ≠ 0 := by decide
theorem hpExp487079 : ¬ 487079 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 487079 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp487093 : Nat.Prime 487093 := by norm_num
theorem hc1487093 : (K28Cubic.c1 : ZMod 487093) ≠ 0 := by decide
theorem hpExp487093 : ¬ 487093 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 487093 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp487099 : Nat.Prime 487099 := by norm_num
theorem hc1487099 : (K28Cubic.c1 : ZMod 487099) ≠ 0 := by decide
theorem hpExp487099 : ¬ 487099 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 487099 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp487111 : Nat.Prime 487111 := by norm_num
theorem hc1487111 : (K28Cubic.c1 : ZMod 487111) ≠ 0 := by decide
theorem hpExp487111 : ¬ 487111 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 487111 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp487133 : Nat.Prime 487133 := by norm_num
theorem hc1487133 : (K28Cubic.c1 : ZMod 487133) ≠ 0 := by decide
theorem hpExp487133 : ¬ 487133 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 487133 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp487177 : Nat.Prime 487177 := by norm_num
theorem hc1487177 : (K28Cubic.c1 : ZMod 487177) ≠ 0 := by decide
theorem hpExp487177 : ¬ 487177 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 487177 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp487211 : Nat.Prime 487211 := by norm_num
theorem hc1487211 : (K28Cubic.c1 : ZMod 487211) ≠ 0 := by decide
theorem hpExp487211 : ¬ 487211 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 487211 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp487219 : Nat.Prime 487219 := by norm_num
theorem hc1487219 : (K28Cubic.c1 : ZMod 487219) ≠ 0 := by decide
theorem hpExp487219 : ¬ 487219 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 487219 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp487247 : Nat.Prime 487247 := by norm_num
theorem hc1487247 : (K28Cubic.c1 : ZMod 487247) ≠ 0 := by decide
theorem hpExp487247 : ¬ 487247 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 487247 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp487261 : Nat.Prime 487261 := by norm_num
theorem hc1487261 : (K28Cubic.c1 : ZMod 487261) ≠ 0 := by decide
theorem hpExp487261 : ¬ 487261 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 487261 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp487303 : Nat.Prime 487303 := by norm_num
theorem hc1487303 : (K28Cubic.c1 : ZMod 487303) ≠ 0 := by decide
theorem hpExp487303 : ¬ 487303 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 487303 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp487307 : Nat.Prime 487307 := by norm_num
theorem hc1487307 : (K28Cubic.c1 : ZMod 487307) ≠ 0 := by decide
theorem hpExp487307 : ¬ 487307 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 487307 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp487313 : Nat.Prime 487313 := by norm_num
theorem hc1487313 : (K28Cubic.c1 : ZMod 487313) ≠ 0 := by decide
theorem hpExp487313 : ¬ 487313 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 487313 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp487363 : Nat.Prime 487363 := by norm_num
theorem hc1487363 : (K28Cubic.c1 : ZMod 487363) ≠ 0 := by decide
theorem hpExp487363 : ¬ 487363 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 487363 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp487381 : Nat.Prime 487381 := by norm_num
theorem hc1487381 : (K28Cubic.c1 : ZMod 487381) ≠ 0 := by decide
theorem hpExp487381 : ¬ 487381 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 487381 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp487397 : Nat.Prime 487397 := by norm_num
theorem hc1487397 : (K28Cubic.c1 : ZMod 487397) ≠ 0 := by decide
theorem hpExp487397 : ¬ 487397 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 487397 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp487423 : Nat.Prime 487423 := by norm_num
theorem hc1487423 : (K28Cubic.c1 : ZMod 487423) ≠ 0 := by decide
theorem hpExp487423 : ¬ 487423 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 487423 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp487427 : Nat.Prime 487427 := by norm_num
theorem hc1487427 : (K28Cubic.c1 : ZMod 487427) ≠ 0 := by decide
theorem hpExp487427 : ¬ 487427 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 487427 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp487429 : Nat.Prime 487429 := by norm_num
theorem hc1487429 : (K28Cubic.c1 : ZMod 487429) ≠ 0 := by decide
theorem hpExp487429 : ¬ 487429 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 487429 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp487447 : Nat.Prime 487447 := by norm_num
theorem hc1487447 : (K28Cubic.c1 : ZMod 487447) ≠ 0 := by decide
theorem hpExp487447 : ¬ 487447 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 487447 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp487457 : Nat.Prime 487457 := by norm_num
theorem hc1487457 : (K28Cubic.c1 : ZMod 487457) ≠ 0 := by decide
theorem hpExp487457 : ¬ 487457 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 487457 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp487469 : Nat.Prime 487469 := by norm_num
theorem hc1487469 : (K28Cubic.c1 : ZMod 487469) ≠ 0 := by decide
theorem hpExp487469 : ¬ 487469 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 487469 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp487471 : Nat.Prime 487471 := by norm_num
theorem hc1487471 : (K28Cubic.c1 : ZMod 487471) ≠ 0 := by decide
theorem hpExp487471 : ¬ 487471 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 487471 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp487489 : Nat.Prime 487489 := by norm_num
theorem hc1487489 : (K28Cubic.c1 : ZMod 487489) ≠ 0 := by decide
theorem hpExp487489 : ¬ 487489 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 487489 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp487507 : Nat.Prime 487507 := by norm_num
theorem hc1487507 : (K28Cubic.c1 : ZMod 487507) ≠ 0 := by decide
theorem hpExp487507 : ¬ 487507 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 487507 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp487561 : Nat.Prime 487561 := by norm_num
theorem hc1487561 : (K28Cubic.c1 : ZMod 487561) ≠ 0 := by decide
theorem hpExp487561 : ¬ 487561 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 487561 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp487603 : Nat.Prime 487603 := by norm_num
theorem hc1487603 : (K28Cubic.c1 : ZMod 487603) ≠ 0 := by decide
theorem hpExp487603 : ¬ 487603 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 487603 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp487607 : Nat.Prime 487607 := by norm_num
theorem hc1487607 : (K28Cubic.c1 : ZMod 487607) ≠ 0 := by decide
theorem hpExp487607 : ¬ 487607 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 487607 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp487637 : Nat.Prime 487637 := by norm_num
theorem hc1487637 : (K28Cubic.c1 : ZMod 487637) ≠ 0 := by decide
theorem hpExp487637 : ¬ 487637 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 487637 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp487649 : Nat.Prime 487649 := by norm_num
theorem hc1487649 : (K28Cubic.c1 : ZMod 487649) ≠ 0 := by decide
theorem hpExp487649 : ¬ 487649 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 487649 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp487651 : Nat.Prime 487651 := by norm_num
theorem hc1487651 : (K28Cubic.c1 : ZMod 487651) ≠ 0 := by decide
theorem hpExp487651 : ¬ 487651 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 487651 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp487691 : Nat.Prime 487691 := by norm_num
theorem hc1487691 : (K28Cubic.c1 : ZMod 487691) ≠ 0 := by decide
theorem hpExp487691 : ¬ 487691 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 487691 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp487703 : Nat.Prime 487703 := by norm_num
theorem hc1487703 : (K28Cubic.c1 : ZMod 487703) ≠ 0 := by decide
theorem hpExp487703 : ¬ 487703 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 487703 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp487733 : Nat.Prime 487733 := by norm_num
theorem hc1487733 : (K28Cubic.c1 : ZMod 487733) ≠ 0 := by decide
theorem hpExp487733 : ¬ 487733 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 487733 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp487741 : Nat.Prime 487741 := by norm_num
theorem hc1487741 : (K28Cubic.c1 : ZMod 487741) ≠ 0 := by decide
theorem hpExp487741 : ¬ 487741 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 487741 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp487757 : Nat.Prime 487757 := by norm_num
theorem hc1487757 : (K28Cubic.c1 : ZMod 487757) ≠ 0 := by decide
theorem hpExp487757 : ¬ 487757 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 487757 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp487783 : Nat.Prime 487783 := by norm_num
theorem hc1487783 : (K28Cubic.c1 : ZMod 487783) ≠ 0 := by decide
theorem hpExp487783 : ¬ 487783 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 487783 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp487793 : Nat.Prime 487793 := by norm_num
theorem hc1487793 : (K28Cubic.c1 : ZMod 487793) ≠ 0 := by decide
theorem hpExp487793 : ¬ 487793 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 487793 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp487811 : Nat.Prime 487811 := by norm_num
theorem hc1487811 : (K28Cubic.c1 : ZMod 487811) ≠ 0 := by decide
theorem hpExp487811 : ¬ 487811 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 487811 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp487819 : Nat.Prime 487819 := by norm_num
theorem hc1487819 : (K28Cubic.c1 : ZMod 487819) ≠ 0 := by decide
theorem hpExp487819 : ¬ 487819 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 487819 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp487829 : Nat.Prime 487829 := by norm_num
theorem hc1487829 : (K28Cubic.c1 : ZMod 487829) ≠ 0 := by decide
theorem hpExp487829 : ¬ 487829 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 487829 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp487831 : Nat.Prime 487831 := by norm_num
theorem hc1487831 : (K28Cubic.c1 : ZMod 487831) ≠ 0 := by decide
theorem hpExp487831 : ¬ 487831 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 487831 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp487873 : Nat.Prime 487873 := by norm_num
theorem hc1487873 : (K28Cubic.c1 : ZMod 487873) ≠ 0 := by decide
theorem hpExp487873 : ¬ 487873 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 487873 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp487933 : Nat.Prime 487933 := by norm_num
theorem hc1487933 : (K28Cubic.c1 : ZMod 487933) ≠ 0 := by decide
theorem hpExp487933 : ¬ 487933 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 487933 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp487973 : Nat.Prime 487973 := by norm_num
theorem hc1487973 : (K28Cubic.c1 : ZMod 487973) ≠ 0 := by decide
theorem hpExp487973 : ¬ 487973 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 487973 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp487979 : Nat.Prime 487979 := by norm_num
theorem hc1487979 : (K28Cubic.c1 : ZMod 487979) ≠ 0 := by decide
theorem hpExp487979 : ¬ 487979 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 487979 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp488009 : Nat.Prime 488009 := by norm_num
theorem hc1488009 : (K28Cubic.c1 : ZMod 488009) ≠ 0 := by decide
theorem hpExp488009 : ¬ 488009 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 488009 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp488011 : Nat.Prime 488011 := by norm_num
theorem hc1488011 : (K28Cubic.c1 : ZMod 488011) ≠ 0 := by decide
theorem hpExp488011 : ¬ 488011 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 488011 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp488021 : Nat.Prime 488021 := by norm_num
theorem hc1488021 : (K28Cubic.c1 : ZMod 488021) ≠ 0 := by decide
theorem hpExp488021 : ¬ 488021 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 488021 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp488069 : Nat.Prime 488069 := by norm_num
theorem hc1488069 : (K28Cubic.c1 : ZMod 488069) ≠ 0 := by decide
theorem hpExp488069 : ¬ 488069 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 488069 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp488149 : Nat.Prime 488149 := by norm_num
theorem hc1488149 : (K28Cubic.c1 : ZMod 488149) ≠ 0 := by decide
theorem hpExp488149 : ¬ 488149 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 488149 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp488161 : Nat.Prime 488161 := by norm_num
theorem hc1488161 : (K28Cubic.c1 : ZMod 488161) ≠ 0 := by decide
theorem hpExp488161 : ¬ 488161 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 488161 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp488197 : Nat.Prime 488197 := by norm_num
theorem hc1488197 : (K28Cubic.c1 : ZMod 488197) ≠ 0 := by decide
theorem hpExp488197 : ¬ 488197 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 488197 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp488203 : Nat.Prime 488203 := by norm_num
theorem hc1488203 : (K28Cubic.c1 : ZMod 488203) ≠ 0 := by decide
theorem hpExp488203 : ¬ 488203 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 488203 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp488207 : Nat.Prime 488207 := by norm_num
theorem hc1488207 : (K28Cubic.c1 : ZMod 488207) ≠ 0 := by decide
theorem hpExp488207 : ¬ 488207 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 488207 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp488227 : Nat.Prime 488227 := by norm_num
theorem hc1488227 : (K28Cubic.c1 : ZMod 488227) ≠ 0 := by decide
theorem hpExp488227 : ¬ 488227 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 488227 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp488231 : Nat.Prime 488231 := by norm_num
theorem hc1488231 : (K28Cubic.c1 : ZMod 488231) ≠ 0 := by decide
theorem hpExp488231 : ¬ 488231 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 488231 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp488239 : Nat.Prime 488239 := by norm_num
theorem hc1488239 : (K28Cubic.c1 : ZMod 488239) ≠ 0 := by decide
theorem hpExp488239 : ¬ 488239 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 488239 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp488261 : Nat.Prime 488261 := by norm_num
theorem hc1488261 : (K28Cubic.c1 : ZMod 488261) ≠ 0 := by decide
theorem hpExp488261 : ¬ 488261 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 488261 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp488263 : Nat.Prime 488263 := by norm_num
theorem hc1488263 : (K28Cubic.c1 : ZMod 488263) ≠ 0 := by decide
theorem hpExp488263 : ¬ 488263 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 488263 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp488287 : Nat.Prime 488287 := by norm_num
theorem hc1488287 : (K28Cubic.c1 : ZMod 488287) ≠ 0 := by decide
theorem hpExp488287 : ¬ 488287 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 488287 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp488303 : Nat.Prime 488303 := by norm_num
theorem hc1488303 : (K28Cubic.c1 : ZMod 488303) ≠ 0 := by decide
theorem hpExp488303 : ¬ 488303 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 488303 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp488309 : Nat.Prime 488309 := by norm_num
theorem hc1488309 : (K28Cubic.c1 : ZMod 488309) ≠ 0 := by decide
theorem hpExp488309 : ¬ 488309 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 488309 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp488333 : Nat.Prime 488333 := by norm_num
theorem hc1488333 : (K28Cubic.c1 : ZMod 488333) ≠ 0 := by decide
theorem hpExp488333 : ¬ 488333 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 488333 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp488339 : Nat.Prime 488339 := by norm_num
theorem hc1488339 : (K28Cubic.c1 : ZMod 488339) ≠ 0 := by decide
theorem hpExp488339 : ¬ 488339 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 488339 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp488353 : Nat.Prime 488353 := by norm_num
theorem hc1488353 : (K28Cubic.c1 : ZMod 488353) ≠ 0 := by decide
theorem hpExp488353 : ¬ 488353 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 488353 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp488381 : Nat.Prime 488381 := by norm_num
theorem hc1488381 : (K28Cubic.c1 : ZMod 488381) ≠ 0 := by decide
theorem hpExp488381 : ¬ 488381 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 488381 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp488399 : Nat.Prime 488399 := by norm_num
theorem hc1488399 : (K28Cubic.c1 : ZMod 488399) ≠ 0 := by decide
theorem hpExp488399 : ¬ 488399 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 488399 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp488401 : Nat.Prime 488401 := by norm_num
theorem hc1488401 : (K28Cubic.c1 : ZMod 488401) ≠ 0 := by decide
theorem hpExp488401 : ¬ 488401 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 488401 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp488407 : Nat.Prime 488407 := by norm_num
theorem hc1488407 : (K28Cubic.c1 : ZMod 488407) ≠ 0 := by decide
theorem hpExp488407 : ¬ 488407 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 488407 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp488417 : Nat.Prime 488417 := by norm_num
theorem hc1488417 : (K28Cubic.c1 : ZMod 488417) ≠ 0 := by decide
theorem hpExp488417 : ¬ 488417 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 488417 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp488419 : Nat.Prime 488419 := by norm_num
theorem hc1488419 : (K28Cubic.c1 : ZMod 488419) ≠ 0 := by decide
theorem hpExp488419 : ¬ 488419 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 488419 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp488441 : Nat.Prime 488441 := by norm_num
theorem hc1488441 : (K28Cubic.c1 : ZMod 488441) ≠ 0 := by decide
theorem hpExp488441 : ¬ 488441 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 488441 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp488459 : Nat.Prime 488459 := by norm_num
theorem hc1488459 : (K28Cubic.c1 : ZMod 488459) ≠ 0 := by decide
theorem hpExp488459 : ¬ 488459 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 488459 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp488473 : Nat.Prime 488473 := by norm_num
theorem hc1488473 : (K28Cubic.c1 : ZMod 488473) ≠ 0 := by decide
theorem hpExp488473 : ¬ 488473 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 488473 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp488539 : Nat.Prime 488539 := by norm_num
theorem hc1488539 : (K28Cubic.c1 : ZMod 488539) ≠ 0 := by decide
theorem hpExp488539 : ¬ 488539 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 488539 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp488603 : Nat.Prime 488603 := by norm_num
theorem hc1488603 : (K28Cubic.c1 : ZMod 488603) ≠ 0 := by decide
theorem hpExp488603 : ¬ 488603 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 488603 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp488611 : Nat.Prime 488611 := by norm_num
theorem hc1488611 : (K28Cubic.c1 : ZMod 488611) ≠ 0 := by decide
theorem hpExp488611 : ¬ 488611 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 488611 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp488617 : Nat.Prime 488617 := by norm_num
theorem hc1488617 : (K28Cubic.c1 : ZMod 488617) ≠ 0 := by decide
theorem hpExp488617 : ¬ 488617 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 488617 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp488627 : Nat.Prime 488627 := by norm_num
theorem hc1488627 : (K28Cubic.c1 : ZMod 488627) ≠ 0 := by decide
theorem hpExp488627 : ¬ 488627 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 488627 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp488633 : Nat.Prime 488633 := by norm_num
theorem hc1488633 : (K28Cubic.c1 : ZMod 488633) ≠ 0 := by decide
theorem hpExp488633 : ¬ 488633 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 488633 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp488641 : Nat.Prime 488641 := by norm_num
theorem hc1488641 : (K28Cubic.c1 : ZMod 488641) ≠ 0 := by decide
theorem hpExp488641 : ¬ 488641 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 488641 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp488651 : Nat.Prime 488651 := by norm_num
theorem hc1488651 : (K28Cubic.c1 : ZMod 488651) ≠ 0 := by decide
theorem hpExp488651 : ¬ 488651 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 488651 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp488689 : Nat.Prime 488689 := by norm_num
theorem hc1488689 : (K28Cubic.c1 : ZMod 488689) ≠ 0 := by decide
theorem hpExp488689 : ¬ 488689 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 488689 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp488701 : Nat.Prime 488701 := by norm_num
theorem hc1488701 : (K28Cubic.c1 : ZMod 488701) ≠ 0 := by decide
theorem hpExp488701 : ¬ 488701 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 488701 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp488711 : Nat.Prime 488711 := by norm_num
theorem hc1488711 : (K28Cubic.c1 : ZMod 488711) ≠ 0 := by decide
theorem hpExp488711 : ¬ 488711 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 488711 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp488723 : Nat.Prime 488723 := by norm_num
theorem hc1488723 : (K28Cubic.c1 : ZMod 488723) ≠ 0 := by decide
theorem hpExp488723 : ¬ 488723 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 488723 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp488743 : Nat.Prime 488743 := by norm_num
theorem hc1488743 : (K28Cubic.c1 : ZMod 488743) ≠ 0 := by decide
theorem hpExp488743 : ¬ 488743 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 488743 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp488749 : Nat.Prime 488749 := by norm_num
theorem hc1488749 : (K28Cubic.c1 : ZMod 488749) ≠ 0 := by decide
theorem hpExp488749 : ¬ 488749 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 488749 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp488779 : Nat.Prime 488779 := by norm_num
theorem hc1488779 : (K28Cubic.c1 : ZMod 488779) ≠ 0 := by decide
theorem hpExp488779 : ¬ 488779 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 488779 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp488791 : Nat.Prime 488791 := by norm_num
theorem hc1488791 : (K28Cubic.c1 : ZMod 488791) ≠ 0 := by decide
theorem hpExp488791 : ¬ 488791 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 488791 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp488797 : Nat.Prime 488797 := by norm_num
theorem hc1488797 : (K28Cubic.c1 : ZMod 488797) ≠ 0 := by decide
theorem hpExp488797 : ¬ 488797 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 488797 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp488821 : Nat.Prime 488821 := by norm_num
theorem hc1488821 : (K28Cubic.c1 : ZMod 488821) ≠ 0 := by decide
theorem hpExp488821 : ¬ 488821 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 488821 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp488833 : Nat.Prime 488833 := by norm_num
theorem hc1488833 : (K28Cubic.c1 : ZMod 488833) ≠ 0 := by decide
theorem hpExp488833 : ¬ 488833 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 488833 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp488879 : Nat.Prime 488879 := by norm_num
theorem hc1488879 : (K28Cubic.c1 : ZMod 488879) ≠ 0 := by decide
theorem hpExp488879 : ¬ 488879 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 488879 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp488893 : Nat.Prime 488893 := by norm_num
theorem hc1488893 : (K28Cubic.c1 : ZMod 488893) ≠ 0 := by decide
theorem hpExp488893 : ¬ 488893 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 488893 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp488897 : Nat.Prime 488897 := by norm_num
theorem hc1488897 : (K28Cubic.c1 : ZMod 488897) ≠ 0 := by decide
theorem hpExp488897 : ¬ 488897 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 488897 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp488947 : Nat.Prime 488947 := by norm_num
theorem hc1488947 : (K28Cubic.c1 : ZMod 488947) ≠ 0 := by decide
theorem hpExp488947 : ¬ 488947 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 488947 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp488959 : Nat.Prime 488959 := by norm_num
theorem hc1488959 : (K28Cubic.c1 : ZMod 488959) ≠ 0 := by decide
theorem hpExp488959 : ¬ 488959 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 488959 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp488981 : Nat.Prime 488981 := by norm_num
theorem hc1488981 : (K28Cubic.c1 : ZMod 488981) ≠ 0 := by decide
theorem hpExp488981 : ¬ 488981 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 488981 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp488993 : Nat.Prime 488993 := by norm_num
theorem hc1488993 : (K28Cubic.c1 : ZMod 488993) ≠ 0 := by decide
theorem hpExp488993 : ¬ 488993 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 488993 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp489001 : Nat.Prime 489001 := by norm_num
theorem hc1489001 : (K28Cubic.c1 : ZMod 489001) ≠ 0 := by decide
theorem hpExp489001 : ¬ 489001 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 489001 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp489011 : Nat.Prime 489011 := by norm_num
theorem hc1489011 : (K28Cubic.c1 : ZMod 489011) ≠ 0 := by decide
theorem hpExp489011 : ¬ 489011 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 489011 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp489019 : Nat.Prime 489019 := by norm_num
theorem hc1489019 : (K28Cubic.c1 : ZMod 489019) ≠ 0 := by decide
theorem hpExp489019 : ¬ 489019 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 489019 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp489053 : Nat.Prime 489053 := by norm_num
theorem hc1489053 : (K28Cubic.c1 : ZMod 489053) ≠ 0 := by decide
theorem hpExp489053 : ¬ 489053 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 489053 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp489109 : Nat.Prime 489109 := by norm_num
theorem hc1489109 : (K28Cubic.c1 : ZMod 489109) ≠ 0 := by decide
theorem hpExp489109 : ¬ 489109 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 489109 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp489113 : Nat.Prime 489113 := by norm_num
theorem hc1489113 : (K28Cubic.c1 : ZMod 489113) ≠ 0 := by decide
theorem hpExp489113 : ¬ 489113 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 489113 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp489157 : Nat.Prime 489157 := by norm_num
theorem hc1489157 : (K28Cubic.c1 : ZMod 489157) ≠ 0 := by decide
theorem hpExp489157 : ¬ 489157 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 489157 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp489161 : Nat.Prime 489161 := by norm_num
theorem hc1489161 : (K28Cubic.c1 : ZMod 489161) ≠ 0 := by decide
theorem hpExp489161 : ¬ 489161 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 489161 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp489179 : Nat.Prime 489179 := by norm_num
theorem hc1489179 : (K28Cubic.c1 : ZMod 489179) ≠ 0 := by decide
theorem hpExp489179 : ¬ 489179 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 489179 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp489191 : Nat.Prime 489191 := by norm_num
theorem hc1489191 : (K28Cubic.c1 : ZMod 489191) ≠ 0 := by decide
theorem hpExp489191 : ¬ 489191 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 489191 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp489197 : Nat.Prime 489197 := by norm_num
theorem hc1489197 : (K28Cubic.c1 : ZMod 489197) ≠ 0 := by decide
theorem hpExp489197 : ¬ 489197 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 489197 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp489217 : Nat.Prime 489217 := by norm_num
theorem hc1489217 : (K28Cubic.c1 : ZMod 489217) ≠ 0 := by decide
theorem hpExp489217 : ¬ 489217 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 489217 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp489241 : Nat.Prime 489241 := by norm_num
theorem hc1489241 : (K28Cubic.c1 : ZMod 489241) ≠ 0 := by decide
theorem hpExp489241 : ¬ 489241 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 489241 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp489257 : Nat.Prime 489257 := by norm_num
theorem hc1489257 : (K28Cubic.c1 : ZMod 489257) ≠ 0 := by decide
theorem hpExp489257 : ¬ 489257 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 489257 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp489263 : Nat.Prime 489263 := by norm_num
theorem hc1489263 : (K28Cubic.c1 : ZMod 489263) ≠ 0 := by decide
theorem hpExp489263 : ¬ 489263 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 489263 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp489283 : Nat.Prime 489283 := by norm_num
theorem hc1489283 : (K28Cubic.c1 : ZMod 489283) ≠ 0 := by decide
theorem hpExp489283 : ¬ 489283 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 489283 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp489329 : Nat.Prime 489329 := by norm_num
theorem hc1489329 : (K28Cubic.c1 : ZMod 489329) ≠ 0 := by decide
theorem hpExp489329 : ¬ 489329 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 489329 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp489361 : Nat.Prime 489361 := by norm_num
theorem hc1489361 : (K28Cubic.c1 : ZMod 489361) ≠ 0 := by decide
theorem hpExp489361 : ¬ 489361 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 489361 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp489367 : Nat.Prime 489367 := by norm_num
theorem hc1489367 : (K28Cubic.c1 : ZMod 489367) ≠ 0 := by decide
theorem hpExp489367 : ¬ 489367 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 489367 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp489389 : Nat.Prime 489389 := by norm_num
theorem hc1489389 : (K28Cubic.c1 : ZMod 489389) ≠ 0 := by decide
theorem hpExp489389 : ¬ 489389 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 489389 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp489439 : Nat.Prime 489439 := by norm_num
theorem hc1489439 : (K28Cubic.c1 : ZMod 489439) ≠ 0 := by decide
theorem hpExp489439 : ¬ 489439 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 489439 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp489449 : Nat.Prime 489449 := by norm_num
theorem hc1489449 : (K28Cubic.c1 : ZMod 489449) ≠ 0 := by decide
theorem hpExp489449 : ¬ 489449 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 489449 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp489457 : Nat.Prime 489457 := by norm_num
theorem hc1489457 : (K28Cubic.c1 : ZMod 489457) ≠ 0 := by decide
theorem hpExp489457 : ¬ 489457 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 489457 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp489479 : Nat.Prime 489479 := by norm_num
theorem hc1489479 : (K28Cubic.c1 : ZMod 489479) ≠ 0 := by decide
theorem hpExp489479 : ¬ 489479 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 489479 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp489487 : Nat.Prime 489487 := by norm_num
theorem hc1489487 : (K28Cubic.c1 : ZMod 489487) ≠ 0 := by decide
theorem hpExp489487 : ¬ 489487 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 489487 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp489493 : Nat.Prime 489493 := by norm_num
theorem hc1489493 : (K28Cubic.c1 : ZMod 489493) ≠ 0 := by decide
theorem hpExp489493 : ¬ 489493 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 489493 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp489539 : Nat.Prime 489539 := by norm_num
theorem hc1489539 : (K28Cubic.c1 : ZMod 489539) ≠ 0 := by decide
theorem hpExp489539 : ¬ 489539 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 489539 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp489571 : Nat.Prime 489571 := by norm_num
theorem hc1489571 : (K28Cubic.c1 : ZMod 489571) ≠ 0 := by decide
theorem hpExp489571 : ¬ 489571 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 489571 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp489613 : Nat.Prime 489613 := by norm_num
theorem hc1489613 : (K28Cubic.c1 : ZMod 489613) ≠ 0 := by decide
theorem hpExp489613 : ¬ 489613 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 489613 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp489631 : Nat.Prime 489631 := by norm_num
theorem hc1489631 : (K28Cubic.c1 : ZMod 489631) ≠ 0 := by decide
theorem hpExp489631 : ¬ 489631 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 489631 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp489653 : Nat.Prime 489653 := by norm_num
theorem hc1489653 : (K28Cubic.c1 : ZMod 489653) ≠ 0 := by decide
theorem hpExp489653 : ¬ 489653 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 489653 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp489673 : Nat.Prime 489673 := by norm_num
theorem hc1489673 : (K28Cubic.c1 : ZMod 489673) ≠ 0 := by decide
theorem hpExp489673 : ¬ 489673 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 489673 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp489689 : Nat.Prime 489689 := by norm_num
theorem hc1489689 : (K28Cubic.c1 : ZMod 489689) ≠ 0 := by decide
theorem hpExp489689 : ¬ 489689 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 489689 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp489691 : Nat.Prime 489691 := by norm_num
theorem hc1489691 : (K28Cubic.c1 : ZMod 489691) ≠ 0 := by decide
theorem hpExp489691 : ¬ 489691 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 489691 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp489761 : Nat.Prime 489761 := by norm_num
theorem hc1489761 : (K28Cubic.c1 : ZMod 489761) ≠ 0 := by decide
theorem hpExp489761 : ¬ 489761 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 489761 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp489793 : Nat.Prime 489793 := by norm_num
theorem hc1489793 : (K28Cubic.c1 : ZMod 489793) ≠ 0 := by decide
theorem hpExp489793 : ¬ 489793 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 489793 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp489803 : Nat.Prime 489803 := by norm_num
theorem hc1489803 : (K28Cubic.c1 : ZMod 489803) ≠ 0 := by decide
theorem hpExp489803 : ¬ 489803 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 489803 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp489817 : Nat.Prime 489817 := by norm_num
theorem hc1489817 : (K28Cubic.c1 : ZMod 489817) ≠ 0 := by decide
theorem hpExp489817 : ¬ 489817 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 489817 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp489823 : Nat.Prime 489823 := by norm_num
theorem hc1489823 : (K28Cubic.c1 : ZMod 489823) ≠ 0 := by decide
theorem hpExp489823 : ¬ 489823 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 489823 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp489833 : Nat.Prime 489833 := by norm_num
theorem hc1489833 : (K28Cubic.c1 : ZMod 489833) ≠ 0 := by decide
theorem hpExp489833 : ¬ 489833 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 489833 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp489847 : Nat.Prime 489847 := by norm_num
theorem hc1489847 : (K28Cubic.c1 : ZMod 489847) ≠ 0 := by decide
theorem hpExp489847 : ¬ 489847 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 489847 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp489851 : Nat.Prime 489851 := by norm_num
theorem hc1489851 : (K28Cubic.c1 : ZMod 489851) ≠ 0 := by decide
theorem hpExp489851 : ¬ 489851 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 489851 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp489869 : Nat.Prime 489869 := by norm_num
theorem hc1489869 : (K28Cubic.c1 : ZMod 489869) ≠ 0 := by decide
theorem hpExp489869 : ¬ 489869 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 489869 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp489871 : Nat.Prime 489871 := by norm_num
theorem hc1489871 : (K28Cubic.c1 : ZMod 489871) ≠ 0 := by decide
theorem hpExp489871 : ¬ 489871 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 489871 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp489887 : Nat.Prime 489887 := by norm_num
theorem hc1489887 : (K28Cubic.c1 : ZMod 489887) ≠ 0 := by decide
theorem hpExp489887 : ¬ 489887 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 489887 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp489901 : Nat.Prime 489901 := by norm_num
theorem hc1489901 : (K28Cubic.c1 : ZMod 489901) ≠ 0 := by decide
theorem hpExp489901 : ¬ 489901 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 489901 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp489913 : Nat.Prime 489913 := by norm_num
theorem hc1489913 : (K28Cubic.c1 : ZMod 489913) ≠ 0 := by decide
theorem hpExp489913 : ¬ 489913 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 489913 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp489941 : Nat.Prime 489941 := by norm_num
theorem hc1489941 : (K28Cubic.c1 : ZMod 489941) ≠ 0 := by decide
theorem hpExp489941 : ¬ 489941 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 489941 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp489959 : Nat.Prime 489959 := by norm_num
theorem hc1489959 : (K28Cubic.c1 : ZMod 489959) ≠ 0 := by decide
theorem hpExp489959 : ¬ 489959 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 489959 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp489961 : Nat.Prime 489961 := by norm_num
theorem hc1489961 : (K28Cubic.c1 : ZMod 489961) ≠ 0 := by decide
theorem hpExp489961 : ¬ 489961 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 489961 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp489977 : Nat.Prime 489977 := by norm_num
theorem hc1489977 : (K28Cubic.c1 : ZMod 489977) ≠ 0 := by decide
theorem hpExp489977 : ¬ 489977 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 489977 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp489989 : Nat.Prime 489989 := by norm_num
theorem hc1489989 : (K28Cubic.c1 : ZMod 489989) ≠ 0 := by decide
theorem hpExp489989 : ¬ 489989 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 489989 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp490003 : Nat.Prime 490003 := by norm_num
theorem hc1490003 : (K28Cubic.c1 : ZMod 490003) ≠ 0 := by decide
theorem hpExp490003 : ¬ 490003 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 490003 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp490019 : Nat.Prime 490019 := by norm_num
theorem hc1490019 : (K28Cubic.c1 : ZMod 490019) ≠ 0 := by decide
theorem hpExp490019 : ¬ 490019 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 490019 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp490031 : Nat.Prime 490031 := by norm_num
theorem hc1490031 : (K28Cubic.c1 : ZMod 490031) ≠ 0 := by decide
theorem hpExp490031 : ¬ 490031 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 490031 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp490057 : Nat.Prime 490057 := by norm_num
theorem hc1490057 : (K28Cubic.c1 : ZMod 490057) ≠ 0 := by decide
theorem hpExp490057 : ¬ 490057 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 490057 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp490097 : Nat.Prime 490097 := by norm_num
theorem hc1490097 : (K28Cubic.c1 : ZMod 490097) ≠ 0 := by decide
theorem hpExp490097 : ¬ 490097 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 490097 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp490111 : Nat.Prime 490111 := by norm_num
theorem hc1490111 : (K28Cubic.c1 : ZMod 490111) ≠ 0 := by decide
theorem hpExp490111 : ¬ 490111 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 490111 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp490117 : Nat.Prime 490117 := by norm_num
theorem hc1490117 : (K28Cubic.c1 : ZMod 490117) ≠ 0 := by decide
theorem hpExp490117 : ¬ 490117 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 490117 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp490121 : Nat.Prime 490121 := by norm_num
theorem hc1490121 : (K28Cubic.c1 : ZMod 490121) ≠ 0 := by decide
theorem hpExp490121 : ¬ 490121 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 490121 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp490151 : Nat.Prime 490151 := by norm_num
theorem hc1490151 : (K28Cubic.c1 : ZMod 490151) ≠ 0 := by decide
theorem hpExp490151 : ¬ 490151 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 490151 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp490169 : Nat.Prime 490169 := by norm_num
theorem hc1490169 : (K28Cubic.c1 : ZMod 490169) ≠ 0 := by decide
theorem hpExp490169 : ¬ 490169 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 490169 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp490183 : Nat.Prime 490183 := by norm_num
theorem hc1490183 : (K28Cubic.c1 : ZMod 490183) ≠ 0 := by decide
theorem hpExp490183 : ¬ 490183 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 490183 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp490241 : Nat.Prime 490241 := by norm_num
theorem hc1490241 : (K28Cubic.c1 : ZMod 490241) ≠ 0 := by decide
theorem hpExp490241 : ¬ 490241 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 490241 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp490247 : Nat.Prime 490247 := by norm_num
theorem hc1490247 : (K28Cubic.c1 : ZMod 490247) ≠ 0 := by decide
theorem hpExp490247 : ¬ 490247 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 490247 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp490249 : Nat.Prime 490249 := by norm_num
theorem hc1490249 : (K28Cubic.c1 : ZMod 490249) ≠ 0 := by decide
theorem hpExp490249 : ¬ 490249 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 490249 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp490267 : Nat.Prime 490267 := by norm_num
theorem hc1490267 : (K28Cubic.c1 : ZMod 490267) ≠ 0 := by decide
theorem hpExp490267 : ¬ 490267 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 490267 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp490271 : Nat.Prime 490271 := by norm_num
theorem hc1490271 : (K28Cubic.c1 : ZMod 490271) ≠ 0 := by decide
theorem hpExp490271 : ¬ 490271 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 490271 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp490277 : Nat.Prime 490277 := by norm_num
theorem hc1490277 : (K28Cubic.c1 : ZMod 490277) ≠ 0 := by decide
theorem hpExp490277 : ¬ 490277 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 490277 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp490283 : Nat.Prime 490283 := by norm_num
theorem hc1490283 : (K28Cubic.c1 : ZMod 490283) ≠ 0 := by decide
theorem hpExp490283 : ¬ 490283 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 490283 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp490309 : Nat.Prime 490309 := by norm_num
theorem hc1490309 : (K28Cubic.c1 : ZMod 490309) ≠ 0 := by decide
theorem hpExp490309 : ¬ 490309 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 490309 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp490367 : Nat.Prime 490367 := by norm_num
theorem hc1490367 : (K28Cubic.c1 : ZMod 490367) ≠ 0 := by decide
theorem hpExp490367 : ¬ 490367 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 490367 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp490393 : Nat.Prime 490393 := by norm_num
theorem hc1490393 : (K28Cubic.c1 : ZMod 490393) ≠ 0 := by decide
theorem hpExp490393 : ¬ 490393 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 490393 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp490417 : Nat.Prime 490417 := by norm_num
theorem hc1490417 : (K28Cubic.c1 : ZMod 490417) ≠ 0 := by decide
theorem hpExp490417 : ¬ 490417 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 490417 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp490453 : Nat.Prime 490453 := by norm_num
theorem hc1490453 : (K28Cubic.c1 : ZMod 490453) ≠ 0 := by decide
theorem hpExp490453 : ¬ 490453 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 490453 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp490493 : Nat.Prime 490493 := by norm_num
theorem hc1490493 : (K28Cubic.c1 : ZMod 490493) ≠ 0 := by decide
theorem hpExp490493 : ¬ 490493 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 490493 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp490499 : Nat.Prime 490499 := by norm_num
theorem hc1490499 : (K28Cubic.c1 : ZMod 490499) ≠ 0 := by decide
theorem hpExp490499 : ¬ 490499 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 490499 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp490519 : Nat.Prime 490519 := by norm_num
theorem hc1490519 : (K28Cubic.c1 : ZMod 490519) ≠ 0 := by decide
theorem hpExp490519 : ¬ 490519 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 490519 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp490543 : Nat.Prime 490543 := by norm_num
theorem hc1490543 : (K28Cubic.c1 : ZMod 490543) ≠ 0 := by decide
theorem hpExp490543 : ¬ 490543 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 490543 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp490549 : Nat.Prime 490549 := by norm_num
theorem hc1490549 : (K28Cubic.c1 : ZMod 490549) ≠ 0 := by decide
theorem hpExp490549 : ¬ 490549 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 490549 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp490573 : Nat.Prime 490573 := by norm_num
theorem hc1490573 : (K28Cubic.c1 : ZMod 490573) ≠ 0 := by decide
theorem hpExp490573 : ¬ 490573 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 490573 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp490577 : Nat.Prime 490577 := by norm_num
theorem hc1490577 : (K28Cubic.c1 : ZMod 490577) ≠ 0 := by decide
theorem hpExp490577 : ¬ 490577 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 490577 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block40448

/-- Raw-root certificates 40448 through 40703; original columns are stored explicitly. -/
def cert40448 : Fin 256 → RootCert := ![
  { original := ⟨40465, by norm_num⟩, p := 487073, hp := Block40448.hp487073, r := 211102, t := 118464, hrt := by decide, hc1 := Block40448.hc1487073, hpExp := Block40448.hpExp487073, ht := by decide },
  { original := ⟨40466, by norm_num⟩, p := 487079, hp := Block40448.hp487079, r := 467488, t := 143712, hrt := by decide, hc1 := Block40448.hc1487079, hpExp := Block40448.hpExp487079, ht := by decide },
  { original := ⟨40467, by norm_num⟩, p := 487093, hp := Block40448.hp487093, r := 4912, t := 270542, hrt := by decide, hc1 := Block40448.hc1487093, hpExp := Block40448.hpExp487093, ht := by decide },
  { original := ⟨40468, by norm_num⟩, p := 487093, hp := Block40448.hp487093, r := 241410, t := 338500, hrt := by decide, hc1 := Block40448.hc1487093, hpExp := Block40448.hpExp487093, ht := by decide },
  { original := ⟨40469, by norm_num⟩, p := 487093, hp := Block40448.hp487093, r := 295987, t := 365144, hrt := by decide, hc1 := Block40448.hc1487093, hpExp := Block40448.hpExp487093, ht := by decide },
  { original := ⟨40470, by norm_num⟩, p := 487099, hp := Block40448.hp487099, r := 64353, t := 391477, hrt := by decide, hc1 := Block40448.hc1487099, hpExp := Block40448.hpExp487099, ht := by decide },
  { original := ⟨40471, by norm_num⟩, p := 487111, hp := Block40448.hp487111, r := 368495, t := 55714, hrt := by decide, hc1 := Block40448.hc1487111, hpExp := Block40448.hpExp487111, ht := by decide },
  { original := ⟨40472, by norm_num⟩, p := 487133, hp := Block40448.hp487133, r := 225248, t := 412722, hrt := by decide, hc1 := Block40448.hc1487133, hpExp := Block40448.hpExp487133, ht := by decide },
  { original := ⟨40473, by norm_num⟩, p := 487177, hp := Block40448.hp487177, r := 478719, t := 201333, hrt := by decide, hc1 := Block40448.hc1487177, hpExp := Block40448.hpExp487177, ht := by decide },
  { original := ⟨40474, by norm_num⟩, p := 487211, hp := Block40448.hp487211, r := 287473, t := 155046, hrt := by decide, hc1 := Block40448.hc1487211, hpExp := Block40448.hpExp487211, ht := by decide },
  { original := ⟨40475, by norm_num⟩, p := 487219, hp := Block40448.hp487219, r := 178553, t := 419743, hrt := by decide, hc1 := Block40448.hc1487219, hpExp := Block40448.hpExp487219, ht := by decide },
  { original := ⟨40476, by norm_num⟩, p := 487219, hp := Block40448.hp487219, r := 393264, t := 281679, hrt := by decide, hc1 := Block40448.hc1487219, hpExp := Block40448.hpExp487219, ht := by decide },
  { original := ⟨40477, by norm_num⟩, p := 487219, hp := Block40448.hp487219, r := 435663, t := 273016, hrt := by decide, hc1 := Block40448.hc1487219, hpExp := Block40448.hpExp487219, ht := by decide },
  { original := ⟨40478, by norm_num⟩, p := 487247, hp := Block40448.hp487247, r := 36006, t := 311784, hrt := by decide, hc1 := Block40448.hc1487247, hpExp := Block40448.hpExp487247, ht := by decide },
  { original := ⟨40479, by norm_num⟩, p := 487261, hp := Block40448.hp487261, r := 280274, t := 181150, hrt := by decide, hc1 := Block40448.hc1487261, hpExp := Block40448.hpExp487261, ht := by decide },
  { original := ⟨40480, by norm_num⟩, p := 487303, hp := Block40448.hp487303, r := 430031, t := 356690, hrt := by decide, hc1 := Block40448.hc1487303, hpExp := Block40448.hpExp487303, ht := by decide },
  { original := ⟨40481, by norm_num⟩, p := 487307, hp := Block40448.hp487307, r := 195716, t := 422019, hrt := by decide, hc1 := Block40448.hc1487307, hpExp := Block40448.hpExp487307, ht := by decide },
  { original := ⟨40482, by norm_num⟩, p := 487313, hp := Block40448.hp487313, r := 50444, t := 152439, hrt := by decide, hc1 := Block40448.hc1487313, hpExp := Block40448.hpExp487313, ht := by decide },
  { original := ⟨40483, by norm_num⟩, p := 487363, hp := Block40448.hp487363, r := 322556, t := 308340, hrt := by decide, hc1 := Block40448.hc1487363, hpExp := Block40448.hpExp487363, ht := by decide },
  { original := ⟨40484, by norm_num⟩, p := 487381, hp := Block40448.hp487381, r := 172071, t := 279882, hrt := by decide, hc1 := Block40448.hc1487381, hpExp := Block40448.hpExp487381, ht := by decide },
  { original := ⟨40485, by norm_num⟩, p := 487397, hp := Block40448.hp487397, r := 422916, t := 26587, hrt := by decide, hc1 := Block40448.hc1487397, hpExp := Block40448.hpExp487397, ht := by decide },
  { original := ⟨40486, by norm_num⟩, p := 487423, hp := Block40448.hp487423, r := 201513, t := 88592, hrt := by decide, hc1 := Block40448.hc1487423, hpExp := Block40448.hpExp487423, ht := by decide },
  { original := ⟨40487, by norm_num⟩, p := 487423, hp := Block40448.hp487423, r := 306780, t := 245739, hrt := by decide, hc1 := Block40448.hc1487423, hpExp := Block40448.hpExp487423, ht := by decide },
  { original := ⟨40488, by norm_num⟩, p := 487423, hp := Block40448.hp487423, r := 448442, t := 153092, hrt := by decide, hc1 := Block40448.hc1487423, hpExp := Block40448.hpExp487423, ht := by decide },
  { original := ⟨40489, by norm_num⟩, p := 487427, hp := Block40448.hp487427, r := 161925, t := 322399, hrt := by decide, hc1 := Block40448.hc1487427, hpExp := Block40448.hpExp487427, ht := by decide },
  { original := ⟨40490, by norm_num⟩, p := 487429, hp := Block40448.hp487429, r := 69840, t := 207170, hrt := by decide, hc1 := Block40448.hc1487429, hpExp := Block40448.hpExp487429, ht := by decide },
  { original := ⟨40491, by norm_num⟩, p := 487447, hp := Block40448.hp487447, r := 383190, t := 416062, hrt := by decide, hc1 := Block40448.hc1487447, hpExp := Block40448.hpExp487447, ht := by decide },
  { original := ⟨40492, by norm_num⟩, p := 487457, hp := Block40448.hp487457, r := 4211, t := 464200, hrt := by decide, hc1 := Block40448.hc1487457, hpExp := Block40448.hpExp487457, ht := by decide },
  { original := ⟨40493, by norm_num⟩, p := 487457, hp := Block40448.hp487457, r := 75597, t := 56205, hrt := by decide, hc1 := Block40448.hc1487457, hpExp := Block40448.hpExp487457, ht := by decide },
  { original := ⟨40494, by norm_num⟩, p := 487457, hp := Block40448.hp487457, r := 103766, t := 454509, hrt := by decide, hc1 := Block40448.hc1487457, hpExp := Block40448.hpExp487457, ht := by decide },
  { original := ⟨40495, by norm_num⟩, p := 487469, hp := Block40448.hp487469, r := 141663, t := 65005, hrt := by decide, hc1 := Block40448.hc1487469, hpExp := Block40448.hpExp487469, ht := by decide },
  { original := ⟨40496, by norm_num⟩, p := 487471, hp := Block40448.hp487471, r := 65739, t := 172942, hrt := by decide, hc1 := Block40448.hc1487471, hpExp := Block40448.hpExp487471, ht := by decide },
  { original := ⟨40497, by norm_num⟩, p := 487489, hp := Block40448.hp487489, r := 154256, t := 476733, hrt := by decide, hc1 := Block40448.hc1487489, hpExp := Block40448.hpExp487489, ht := by decide },
  { original := ⟨40498, by norm_num⟩, p := 487507, hp := Block40448.hp487507, r := 342667, t := 340916, hrt := by decide, hc1 := Block40448.hc1487507, hpExp := Block40448.hpExp487507, ht := by decide },
  { original := ⟨40499, by norm_num⟩, p := 487561, hp := Block40448.hp487561, r := 451186, t := 89327, hrt := by decide, hc1 := Block40448.hc1487561, hpExp := Block40448.hpExp487561, ht := by decide },
  { original := ⟨40500, by norm_num⟩, p := 487603, hp := Block40448.hp487603, r := 245117, t := 48193, hrt := by decide, hc1 := Block40448.hc1487603, hpExp := Block40448.hpExp487603, ht := by decide },
  { original := ⟨40501, by norm_num⟩, p := 487607, hp := Block40448.hp487607, r := 215541, t := 61275, hrt := by decide, hc1 := Block40448.hc1487607, hpExp := Block40448.hpExp487607, ht := by decide },
  { original := ⟨40502, by norm_num⟩, p := 487637, hp := Block40448.hp487637, r := 232897, t := 303595, hrt := by decide, hc1 := Block40448.hc1487637, hpExp := Block40448.hpExp487637, ht := by decide },
  { original := ⟨40503, by norm_num⟩, p := 487649, hp := Block40448.hp487649, r := 361016, t := 292520, hrt := by decide, hc1 := Block40448.hc1487649, hpExp := Block40448.hpExp487649, ht := by decide },
  { original := ⟨40504, by norm_num⟩, p := 487651, hp := Block40448.hp487651, r := 219722, t := 10526, hrt := by decide, hc1 := Block40448.hc1487651, hpExp := Block40448.hpExp487651, ht := by decide },
  { original := ⟨40505, by norm_num⟩, p := 487691, hp := Block40448.hp487691, r := 291351, t := 116410, hrt := by decide, hc1 := Block40448.hc1487691, hpExp := Block40448.hpExp487691, ht := by decide },
  { original := ⟨40506, by norm_num⟩, p := 487703, hp := Block40448.hp487703, r := 319157, t := 463083, hrt := by decide, hc1 := Block40448.hc1487703, hpExp := Block40448.hpExp487703, ht := by decide },
  { original := ⟨40507, by norm_num⟩, p := 487733, hp := Block40448.hp487733, r := 246999, t := 353551, hrt := by decide, hc1 := Block40448.hc1487733, hpExp := Block40448.hpExp487733, ht := by decide },
  { original := ⟨40508, by norm_num⟩, p := 487741, hp := Block40448.hp487741, r := 126873, t := 443180, hrt := by decide, hc1 := Block40448.hc1487741, hpExp := Block40448.hpExp487741, ht := by decide },
  { original := ⟨40509, by norm_num⟩, p := 487741, hp := Block40448.hp487741, r := 193990, t := 126976, hrt := by decide, hc1 := Block40448.hc1487741, hpExp := Block40448.hpExp487741, ht := by decide },
  { original := ⟨40510, by norm_num⟩, p := 487741, hp := Block40448.hp487741, r := 261142, t := 405326, hrt := by decide, hc1 := Block40448.hc1487741, hpExp := Block40448.hpExp487741, ht := by decide },
  { original := ⟨40511, by norm_num⟩, p := 487757, hp := Block40448.hp487757, r := 110401, t := 464871, hrt := by decide, hc1 := Block40448.hc1487757, hpExp := Block40448.hpExp487757, ht := by decide },
  { original := ⟨40512, by norm_num⟩, p := 487783, hp := Block40448.hp487783, r := 183816, t := 150809, hrt := by decide, hc1 := Block40448.hc1487783, hpExp := Block40448.hpExp487783, ht := by decide },
  { original := ⟨40513, by norm_num⟩, p := 487793, hp := Block40448.hp487793, r := 252879, t := 444260, hrt := by decide, hc1 := Block40448.hc1487793, hpExp := Block40448.hpExp487793, ht := by decide },
  { original := ⟨40514, by norm_num⟩, p := 487811, hp := Block40448.hp487811, r := 392025, t := 277576, hrt := by decide, hc1 := Block40448.hc1487811, hpExp := Block40448.hpExp487811, ht := by decide },
  { original := ⟨40515, by norm_num⟩, p := 487819, hp := Block40448.hp487819, r := 118399, t := 38199, hrt := by decide, hc1 := Block40448.hc1487819, hpExp := Block40448.hpExp487819, ht := by decide },
  { original := ⟨40516, by norm_num⟩, p := 487829, hp := Block40448.hp487829, r := 267275, t := 256171, hrt := by decide, hc1 := Block40448.hc1487829, hpExp := Block40448.hpExp487829, ht := by decide },
  { original := ⟨40517, by norm_num⟩, p := 487831, hp := Block40448.hp487831, r := 347063, t := 1747, hrt := by decide, hc1 := Block40448.hc1487831, hpExp := Block40448.hpExp487831, ht := by decide },
  { original := ⟨40518, by norm_num⟩, p := 487873, hp := Block40448.hp487873, r := 314294, t := 474861, hrt := by decide, hc1 := Block40448.hc1487873, hpExp := Block40448.hpExp487873, ht := by decide },
  { original := ⟨40519, by norm_num⟩, p := 487933, hp := Block40448.hp487933, r := 81737, t := 228229, hrt := by decide, hc1 := Block40448.hc1487933, hpExp := Block40448.hpExp487933, ht := by decide },
  { original := ⟨40520, by norm_num⟩, p := 487973, hp := Block40448.hp487973, r := 148144, t := 460769, hrt := by decide, hc1 := Block40448.hc1487973, hpExp := Block40448.hpExp487973, ht := by decide },
  { original := ⟨40521, by norm_num⟩, p := 487973, hp := Block40448.hp487973, r := 335019, t := 410327, hrt := by decide, hc1 := Block40448.hc1487973, hpExp := Block40448.hpExp487973, ht := by decide },
  { original := ⟨40522, by norm_num⟩, p := 487973, hp := Block40448.hp487973, r := 395607, t := 104850, hrt := by decide, hc1 := Block40448.hc1487973, hpExp := Block40448.hpExp487973, ht := by decide },
  { original := ⟨40523, by norm_num⟩, p := 487979, hp := Block40448.hp487979, r := 480841, t := 387905, hrt := by decide, hc1 := Block40448.hc1487979, hpExp := Block40448.hpExp487979, ht := by decide },
  { original := ⟨40524, by norm_num⟩, p := 488009, hp := Block40448.hp488009, r := 54739, t := 364149, hrt := by decide, hc1 := Block40448.hc1488009, hpExp := Block40448.hpExp488009, ht := by decide },
  { original := ⟨40525, by norm_num⟩, p := 488011, hp := Block40448.hp488011, r := 53048, t := 452300, hrt := by decide, hc1 := Block40448.hc1488011, hpExp := Block40448.hpExp488011, ht := by decide },
  { original := ⟨40526, by norm_num⟩, p := 488021, hp := Block40448.hp488021, r := 94535, t := 354726, hrt := by decide, hc1 := Block40448.hc1488021, hpExp := Block40448.hpExp488021, ht := by decide },
  { original := ⟨40527, by norm_num⟩, p := 488021, hp := Block40448.hp488021, r := 150745, t := 121692, hrt := by decide, hc1 := Block40448.hc1488021, hpExp := Block40448.hpExp488021, ht := by decide },
  { original := ⟨40528, by norm_num⟩, p := 488021, hp := Block40448.hp488021, r := 178711, t := 11603, hrt := by decide, hc1 := Block40448.hc1488021, hpExp := Block40448.hpExp488021, ht := by decide },
  { original := ⟨40529, by norm_num⟩, p := 488069, hp := Block40448.hp488069, r := 26048, t := 29694, hrt := by decide, hc1 := Block40448.hc1488069, hpExp := Block40448.hpExp488069, ht := by decide },
  { original := ⟨40530, by norm_num⟩, p := 488149, hp := Block40448.hp488149, r := 70005, t := 465620, hrt := by decide, hc1 := Block40448.hc1488149, hpExp := Block40448.hpExp488149, ht := by decide },
  { original := ⟨40531, by norm_num⟩, p := 488149, hp := Block40448.hp488149, r := 136404, t := 477900, hrt := by decide, hc1 := Block40448.hc1488149, hpExp := Block40448.hpExp488149, ht := by decide },
  { original := ⟨40532, by norm_num⟩, p := 488149, hp := Block40448.hp488149, r := 320677, t := 32778, hrt := by decide, hc1 := Block40448.hc1488149, hpExp := Block40448.hpExp488149, ht := by decide },
  { original := ⟨40533, by norm_num⟩, p := 488161, hp := Block40448.hp488161, r := 56483, t := 1164, hrt := by decide, hc1 := Block40448.hc1488161, hpExp := Block40448.hpExp488161, ht := by decide },
  { original := ⟨40534, by norm_num⟩, p := 488161, hp := Block40448.hp488161, r := 83764, t := 135794, hrt := by decide, hc1 := Block40448.hc1488161, hpExp := Block40448.hpExp488161, ht := by decide },
  { original := ⟨40535, by norm_num⟩, p := 488161, hp := Block40448.hp488161, r := 186194, t := 351203, hrt := by decide, hc1 := Block40448.hc1488161, hpExp := Block40448.hpExp488161, ht := by decide },
  { original := ⟨40536, by norm_num⟩, p := 488197, hp := Block40448.hp488197, r := 286262, t := 161616, hrt := by decide, hc1 := Block40448.hc1488197, hpExp := Block40448.hpExp488197, ht := by decide },
  { original := ⟨40537, by norm_num⟩, p := 488197, hp := Block40448.hp488197, r := 319976, t := 387121, hrt := by decide, hc1 := Block40448.hc1488197, hpExp := Block40448.hpExp488197, ht := by decide },
  { original := ⟨40538, by norm_num⟩, p := 488197, hp := Block40448.hp488197, r := 464705, t := 427657, hrt := by decide, hc1 := Block40448.hc1488197, hpExp := Block40448.hpExp488197, ht := by decide },
  { original := ⟨40539, by norm_num⟩, p := 488203, hp := Block40448.hp488203, r := 158209, t := 327813, hrt := by decide, hc1 := Block40448.hc1488203, hpExp := Block40448.hpExp488203, ht := by decide },
  { original := ⟨40540, by norm_num⟩, p := 488207, hp := Block40448.hp488207, r := 114955, t := 23735, hrt := by decide, hc1 := Block40448.hc1488207, hpExp := Block40448.hpExp488207, ht := by decide },
  { original := ⟨40541, by norm_num⟩, p := 488227, hp := Block40448.hp488227, r := 243209, t := 182137, hrt := by decide, hc1 := Block40448.hc1488227, hpExp := Block40448.hpExp488227, ht := by decide },
  { original := ⟨40542, by norm_num⟩, p := 488231, hp := Block40448.hp488231, r := 421243, t := 392562, hrt := by decide, hc1 := Block40448.hc1488231, hpExp := Block40448.hpExp488231, ht := by decide },
  { original := ⟨40543, by norm_num⟩, p := 488239, hp := Block40448.hp488239, r := 277844, t := 481482, hrt := by decide, hc1 := Block40448.hc1488239, hpExp := Block40448.hpExp488239, ht := by decide },
  { original := ⟨40544, by norm_num⟩, p := 488261, hp := Block40448.hp488261, r := 24704, t := 126910, hrt := by decide, hc1 := Block40448.hc1488261, hpExp := Block40448.hpExp488261, ht := by decide },
  { original := ⟨40545, by norm_num⟩, p := 488263, hp := Block40448.hp488263, r := 127620, t := 79093, hrt := by decide, hc1 := Block40448.hc1488263, hpExp := Block40448.hpExp488263, ht := by decide },
  { original := ⟨40546, by norm_num⟩, p := 488287, hp := Block40448.hp488287, r := 224778, t := 440920, hrt := by decide, hc1 := Block40448.hc1488287, hpExp := Block40448.hpExp488287, ht := by decide },
  { original := ⟨40547, by norm_num⟩, p := 488287, hp := Block40448.hp488287, r := 321804, t := 157807, hrt := by decide, hc1 := Block40448.hc1488287, hpExp := Block40448.hpExp488287, ht := by decide },
  { original := ⟨40548, by norm_num⟩, p := 488287, hp := Block40448.hp488287, r := 322055, t := 377847, hrt := by decide, hc1 := Block40448.hc1488287, hpExp := Block40448.hpExp488287, ht := by decide },
  { original := ⟨40549, by norm_num⟩, p := 488303, hp := Block40448.hp488303, r := 6206, t := 138088, hrt := by decide, hc1 := Block40448.hc1488303, hpExp := Block40448.hpExp488303, ht := by decide },
  { original := ⟨40550, by norm_num⟩, p := 488309, hp := Block40448.hp488309, r := 205671, t := 300722, hrt := by decide, hc1 := Block40448.hc1488309, hpExp := Block40448.hpExp488309, ht := by decide },
  { original := ⟨40551, by norm_num⟩, p := 488333, hp := Block40448.hp488333, r := 247886, t := 422199, hrt := by decide, hc1 := Block40448.hc1488333, hpExp := Block40448.hpExp488333, ht := by decide },
  { original := ⟨40552, by norm_num⟩, p := 488333, hp := Block40448.hp488333, r := 262862, t := 226164, hrt := by decide, hc1 := Block40448.hc1488333, hpExp := Block40448.hpExp488333, ht := by decide },
  { original := ⟨40553, by norm_num⟩, p := 488333, hp := Block40448.hp488333, r := 416113, t := 328303, hrt := by decide, hc1 := Block40448.hc1488333, hpExp := Block40448.hpExp488333, ht := by decide },
  { original := ⟨40554, by norm_num⟩, p := 488339, hp := Block40448.hp488339, r := 430858, t := 267126, hrt := by decide, hc1 := Block40448.hc1488339, hpExp := Block40448.hpExp488339, ht := by decide },
  { original := ⟨40555, by norm_num⟩, p := 488353, hp := Block40448.hp488353, r := 241765, t := 181998, hrt := by decide, hc1 := Block40448.hc1488353, hpExp := Block40448.hpExp488353, ht := by decide },
  { original := ⟨40556, by norm_num⟩, p := 488381, hp := Block40448.hp488381, r := 2167, t := 383840, hrt := by decide, hc1 := Block40448.hc1488381, hpExp := Block40448.hpExp488381, ht := by decide },
  { original := ⟨40557, by norm_num⟩, p := 488381, hp := Block40448.hp488381, r := 320174, t := 99647, hrt := by decide, hc1 := Block40448.hc1488381, hpExp := Block40448.hpExp488381, ht := by decide },
  { original := ⟨40558, by norm_num⟩, p := 488381, hp := Block40448.hp488381, r := 402302, t := 4894, hrt := by decide, hc1 := Block40448.hc1488381, hpExp := Block40448.hpExp488381, ht := by decide },
  { original := ⟨40559, by norm_num⟩, p := 488399, hp := Block40448.hp488399, r := 92325, t := 453529, hrt := by decide, hc1 := Block40448.hc1488399, hpExp := Block40448.hpExp488399, ht := by decide },
  { original := ⟨40560, by norm_num⟩, p := 488399, hp := Block40448.hp488399, r := 343260, t := 2666, hrt := by decide, hc1 := Block40448.hc1488399, hpExp := Block40448.hpExp488399, ht := by decide },
  { original := ⟨40561, by norm_num⟩, p := 488399, hp := Block40448.hp488399, r := 483034, t := 32204, hrt := by decide, hc1 := Block40448.hc1488399, hpExp := Block40448.hpExp488399, ht := by decide },
  { original := ⟨40562, by norm_num⟩, p := 488401, hp := Block40448.hp488401, r := 441104, t := 34597, hrt := by decide, hc1 := Block40448.hc1488401, hpExp := Block40448.hpExp488401, ht := by decide },
  { original := ⟨40563, by norm_num⟩, p := 488407, hp := Block40448.hp488407, r := 127056, t := 474597, hrt := by decide, hc1 := Block40448.hc1488407, hpExp := Block40448.hpExp488407, ht := by decide },
  { original := ⟨40564, by norm_num⟩, p := 488417, hp := Block40448.hp488417, r := 96947, t := 72706, hrt := by decide, hc1 := Block40448.hc1488417, hpExp := Block40448.hpExp488417, ht := by decide },
  { original := ⟨40565, by norm_num⟩, p := 488417, hp := Block40448.hp488417, r := 171323, t := 53593, hrt := by decide, hc1 := Block40448.hc1488417, hpExp := Block40448.hpExp488417, ht := by decide },
  { original := ⟨40566, by norm_num⟩, p := 488417, hp := Block40448.hp488417, r := 234056, t := 362118, hrt := by decide, hc1 := Block40448.hc1488417, hpExp := Block40448.hpExp488417, ht := by decide },
  { original := ⟨40567, by norm_num⟩, p := 488419, hp := Block40448.hp488419, r := 159810, t := 53148, hrt := by decide, hc1 := Block40448.hc1488419, hpExp := Block40448.hpExp488419, ht := by decide },
  { original := ⟨40568, by norm_num⟩, p := 488441, hp := Block40448.hp488441, r := 28118, t := 186484, hrt := by decide, hc1 := Block40448.hc1488441, hpExp := Block40448.hpExp488441, ht := by decide },
  { original := ⟨40569, by norm_num⟩, p := 488459, hp := Block40448.hp488459, r := 273986, t := 111162, hrt := by decide, hc1 := Block40448.hc1488459, hpExp := Block40448.hpExp488459, ht := by decide },
  { original := ⟨40570, by norm_num⟩, p := 488473, hp := Block40448.hp488473, r := 209651, t := 260192, hrt := by decide, hc1 := Block40448.hc1488473, hpExp := Block40448.hpExp488473, ht := by decide },
  { original := ⟨40571, by norm_num⟩, p := 488473, hp := Block40448.hp488473, r := 385389, t := 378608, hrt := by decide, hc1 := Block40448.hc1488473, hpExp := Block40448.hpExp488473, ht := by decide },
  { original := ⟨40572, by norm_num⟩, p := 488473, hp := Block40448.hp488473, r := 399707, t := 338146, hrt := by decide, hc1 := Block40448.hc1488473, hpExp := Block40448.hpExp488473, ht := by decide },
  { original := ⟨40573, by norm_num⟩, p := 488539, hp := Block40448.hp488539, r := 89871, t := 245852, hrt := by decide, hc1 := Block40448.hc1488539, hpExp := Block40448.hpExp488539, ht := by decide },
  { original := ⟨40574, by norm_num⟩, p := 488603, hp := Block40448.hp488603, r := 441231, t := 404726, hrt := by decide, hc1 := Block40448.hc1488603, hpExp := Block40448.hpExp488603, ht := by decide },
  { original := ⟨40575, by norm_num⟩, p := 488611, hp := Block40448.hp488611, r := 335781, t := 380198, hrt := by decide, hc1 := Block40448.hc1488611, hpExp := Block40448.hpExp488611, ht := by decide },
  { original := ⟨40576, by norm_num⟩, p := 488617, hp := Block40448.hp488617, r := 179926, t := 481425, hrt := by decide, hc1 := Block40448.hc1488617, hpExp := Block40448.hpExp488617, ht := by decide },
  { original := ⟨40577, by norm_num⟩, p := 488627, hp := Block40448.hp488627, r := 422478, t := 282091, hrt := by decide, hc1 := Block40448.hc1488627, hpExp := Block40448.hpExp488627, ht := by decide },
  { original := ⟨40578, by norm_num⟩, p := 488633, hp := Block40448.hp488633, r := 188781, t := 127561, hrt := by decide, hc1 := Block40448.hc1488633, hpExp := Block40448.hpExp488633, ht := by decide },
  { original := ⟨40579, by norm_num⟩, p := 488633, hp := Block40448.hp488633, r := 279116, t := 323682, hrt := by decide, hc1 := Block40448.hc1488633, hpExp := Block40448.hpExp488633, ht := by decide },
  { original := ⟨40580, by norm_num⟩, p := 488633, hp := Block40448.hp488633, r := 299141, t := 37390, hrt := by decide, hc1 := Block40448.hc1488633, hpExp := Block40448.hpExp488633, ht := by decide },
  { original := ⟨40581, by norm_num⟩, p := 488641, hp := Block40448.hp488641, r := 71603, t := 340417, hrt := by decide, hc1 := Block40448.hc1488641, hpExp := Block40448.hpExp488641, ht := by decide },
  { original := ⟨40582, by norm_num⟩, p := 488641, hp := Block40448.hp488641, r := 185080, t := 70401, hrt := by decide, hc1 := Block40448.hc1488641, hpExp := Block40448.hpExp488641, ht := by decide },
  { original := ⟨40583, by norm_num⟩, p := 488641, hp := Block40448.hp488641, r := 300889, t := 77823, hrt := by decide, hc1 := Block40448.hc1488641, hpExp := Block40448.hpExp488641, ht := by decide },
  { original := ⟨40584, by norm_num⟩, p := 488651, hp := Block40448.hp488651, r := 25887, t := 162129, hrt := by decide, hc1 := Block40448.hc1488651, hpExp := Block40448.hpExp488651, ht := by decide },
  { original := ⟨40585, by norm_num⟩, p := 488689, hp := Block40448.hp488689, r := 322762, t := 45908, hrt := by decide, hc1 := Block40448.hc1488689, hpExp := Block40448.hpExp488689, ht := by decide },
  { original := ⟨40586, by norm_num⟩, p := 488701, hp := Block40448.hp488701, r := 205657, t := 18741, hrt := by decide, hc1 := Block40448.hc1488701, hpExp := Block40448.hpExp488701, ht := by decide },
  { original := ⟨40587, by norm_num⟩, p := 488711, hp := Block40448.hp488711, r := 457921, t := 91154, hrt := by decide, hc1 := Block40448.hc1488711, hpExp := Block40448.hpExp488711, ht := by decide },
  { original := ⟨40588, by norm_num⟩, p := 488723, hp := Block40448.hp488723, r := 91585, t := 425709, hrt := by decide, hc1 := Block40448.hc1488723, hpExp := Block40448.hpExp488723, ht := by decide },
  { original := ⟨40589, by norm_num⟩, p := 488723, hp := Block40448.hp488723, r := 95813, t := 450277, hrt := by decide, hc1 := Block40448.hc1488723, hpExp := Block40448.hpExp488723, ht := by decide },
  { original := ⟨40590, by norm_num⟩, p := 488723, hp := Block40448.hp488723, r := 351918, t := 101460, hrt := by decide, hc1 := Block40448.hc1488723, hpExp := Block40448.hpExp488723, ht := by decide },
  { original := ⟨40591, by norm_num⟩, p := 488743, hp := Block40448.hp488743, r := 40296, t := 30388, hrt := by decide, hc1 := Block40448.hc1488743, hpExp := Block40448.hpExp488743, ht := by decide },
  { original := ⟨40592, by norm_num⟩, p := 488743, hp := Block40448.hp488743, r := 233866, t := 371586, hrt := by decide, hc1 := Block40448.hc1488743, hpExp := Block40448.hpExp488743, ht := by decide },
  { original := ⟨40593, by norm_num⟩, p := 488743, hp := Block40448.hp488743, r := 403114, t := 86769, hrt := by decide, hc1 := Block40448.hc1488743, hpExp := Block40448.hpExp488743, ht := by decide },
  { original := ⟨40594, by norm_num⟩, p := 488749, hp := Block40448.hp488749, r := 253343, t := 234326, hrt := by decide, hc1 := Block40448.hc1488749, hpExp := Block40448.hpExp488749, ht := by decide },
  { original := ⟨40595, by norm_num⟩, p := 488779, hp := Block40448.hp488779, r := 363766, t := 178761, hrt := by decide, hc1 := Block40448.hc1488779, hpExp := Block40448.hpExp488779, ht := by decide },
  { original := ⟨40596, by norm_num⟩, p := 488791, hp := Block40448.hp488791, r := 8642, t := 285297, hrt := by decide, hc1 := Block40448.hc1488791, hpExp := Block40448.hpExp488791, ht := by decide },
  { original := ⟨40597, by norm_num⟩, p := 488797, hp := Block40448.hp488797, r := 323000, t := 257369, hrt := by decide, hc1 := Block40448.hc1488797, hpExp := Block40448.hpExp488797, ht := by decide },
  { original := ⟨40598, by norm_num⟩, p := 488821, hp := Block40448.hp488821, r := 47710, t := 178222, hrt := by decide, hc1 := Block40448.hc1488821, hpExp := Block40448.hpExp488821, ht := by decide },
  { original := ⟨40599, by norm_num⟩, p := 488833, hp := Block40448.hp488833, r := 388334, t := 236983, hrt := by decide, hc1 := Block40448.hc1488833, hpExp := Block40448.hpExp488833, ht := by decide },
  { original := ⟨40600, by norm_num⟩, p := 488879, hp := Block40448.hp488879, r := 96595, t := 9881, hrt := by decide, hc1 := Block40448.hc1488879, hpExp := Block40448.hpExp488879, ht := by decide },
  { original := ⟨40601, by norm_num⟩, p := 488879, hp := Block40448.hp488879, r := 233400, t := 411485, hrt := by decide, hc1 := Block40448.hc1488879, hpExp := Block40448.hpExp488879, ht := by decide },
  { original := ⟨40602, by norm_num⟩, p := 488879, hp := Block40448.hp488879, r := 368903, t := 67513, hrt := by decide, hc1 := Block40448.hc1488879, hpExp := Block40448.hpExp488879, ht := by decide },
  { original := ⟨40603, by norm_num⟩, p := 488893, hp := Block40448.hp488893, r := 135672, t := 7864, hrt := by decide, hc1 := Block40448.hc1488893, hpExp := Block40448.hpExp488893, ht := by decide },
  { original := ⟨40604, by norm_num⟩, p := 488897, hp := Block40448.hp488897, r := 83166, t := 362063, hrt := by decide, hc1 := Block40448.hc1488897, hpExp := Block40448.hpExp488897, ht := by decide },
  { original := ⟨40605, by norm_num⟩, p := 488947, hp := Block40448.hp488947, r := 68100, t := 96447, hrt := by decide, hc1 := Block40448.hc1488947, hpExp := Block40448.hpExp488947, ht := by decide },
  { original := ⟨40606, by norm_num⟩, p := 488959, hp := Block40448.hp488959, r := 3529, t := 17711, hrt := by decide, hc1 := Block40448.hc1488959, hpExp := Block40448.hpExp488959, ht := by decide },
  { original := ⟨40607, by norm_num⟩, p := 488981, hp := Block40448.hp488981, r := 259766, t := 354061, hrt := by decide, hc1 := Block40448.hc1488981, hpExp := Block40448.hpExp488981, ht := by decide },
  { original := ⟨40608, by norm_num⟩, p := 488993, hp := Block40448.hp488993, r := 181872, t := 128086, hrt := by decide, hc1 := Block40448.hc1488993, hpExp := Block40448.hpExp488993, ht := by decide },
  { original := ⟨40609, by norm_num⟩, p := 489001, hp := Block40448.hp489001, r := 335557, t := 212824, hrt := by decide, hc1 := Block40448.hc1489001, hpExp := Block40448.hpExp489001, ht := by decide },
  { original := ⟨40610, by norm_num⟩, p := 489011, hp := Block40448.hp489011, r := 425699, t := 214226, hrt := by decide, hc1 := Block40448.hc1489011, hpExp := Block40448.hpExp489011, ht := by decide },
  { original := ⟨40611, by norm_num⟩, p := 489019, hp := Block40448.hp489019, r := 202505, t := 23774, hrt := by decide, hc1 := Block40448.hc1489019, hpExp := Block40448.hpExp489019, ht := by decide },
  { original := ⟨40612, by norm_num⟩, p := 489053, hp := Block40448.hp489053, r := 239543, t := 237985, hrt := by decide, hc1 := Block40448.hc1489053, hpExp := Block40448.hpExp489053, ht := by decide },
  { original := ⟨40613, by norm_num⟩, p := 489109, hp := Block40448.hp489109, r := 28927, t := 87259, hrt := by decide, hc1 := Block40448.hc1489109, hpExp := Block40448.hpExp489109, ht := by decide },
  { original := ⟨40614, by norm_num⟩, p := 489113, hp := Block40448.hp489113, r := 256369, t := 373319, hrt := by decide, hc1 := Block40448.hc1489113, hpExp := Block40448.hpExp489113, ht := by decide },
  { original := ⟨40615, by norm_num⟩, p := 489113, hp := Block40448.hp489113, r := 422036, t := 351952, hrt := by decide, hc1 := Block40448.hc1489113, hpExp := Block40448.hpExp489113, ht := by decide },
  { original := ⟨40616, by norm_num⟩, p := 489113, hp := Block40448.hp489113, r := 480893, t := 252955, hrt := by decide, hc1 := Block40448.hc1489113, hpExp := Block40448.hpExp489113, ht := by decide },
  { original := ⟨40617, by norm_num⟩, p := 489157, hp := Block40448.hp489157, r := 3154, t := 167866, hrt := by decide, hc1 := Block40448.hc1489157, hpExp := Block40448.hpExp489157, ht := by decide },
  { original := ⟨40618, by norm_num⟩, p := 489157, hp := Block40448.hp489157, r := 137494, t := 483229, hrt := by decide, hc1 := Block40448.hc1489157, hpExp := Block40448.hpExp489157, ht := by decide },
  { original := ⟨40619, by norm_num⟩, p := 489157, hp := Block40448.hp489157, r := 252672, t := 327219, hrt := by decide, hc1 := Block40448.hc1489157, hpExp := Block40448.hpExp489157, ht := by decide },
  { original := ⟨40620, by norm_num⟩, p := 489161, hp := Block40448.hp489161, r := 375224, t := 45862, hrt := by decide, hc1 := Block40448.hc1489161, hpExp := Block40448.hpExp489161, ht := by decide },
  { original := ⟨40621, by norm_num⟩, p := 489179, hp := Block40448.hp489179, r := 30625, t := 172045, hrt := by decide, hc1 := Block40448.hc1489179, hpExp := Block40448.hpExp489179, ht := by decide },
  { original := ⟨40622, by norm_num⟩, p := 489179, hp := Block40448.hp489179, r := 291952, t := 19874, hrt := by decide, hc1 := Block40448.hc1489179, hpExp := Block40448.hpExp489179, ht := by decide },
  { original := ⟨40623, by norm_num⟩, p := 489179, hp := Block40448.hp489179, r := 371226, t := 297260, hrt := by decide, hc1 := Block40448.hc1489179, hpExp := Block40448.hpExp489179, ht := by decide },
  { original := ⟨40624, by norm_num⟩, p := 489191, hp := Block40448.hp489191, r := 245711, t := 202106, hrt := by decide, hc1 := Block40448.hc1489191, hpExp := Block40448.hpExp489191, ht := by decide },
  { original := ⟨40625, by norm_num⟩, p := 489197, hp := Block40448.hp489197, r := 24175, t := 186818, hrt := by decide, hc1 := Block40448.hc1489197, hpExp := Block40448.hpExp489197, ht := by decide },
  { original := ⟨40626, by norm_num⟩, p := 489217, hp := Block40448.hp489217, r := 423512, t := 306378, hrt := by decide, hc1 := Block40448.hc1489217, hpExp := Block40448.hpExp489217, ht := by decide },
  { original := ⟨40627, by norm_num⟩, p := 489241, hp := Block40448.hp489241, r := 186369, t := 434175, hrt := by decide, hc1 := Block40448.hc1489241, hpExp := Block40448.hpExp489241, ht := by decide },
  { original := ⟨40628, by norm_num⟩, p := 489257, hp := Block40448.hp489257, r := 404982, t := 310420, hrt := by decide, hc1 := Block40448.hc1489257, hpExp := Block40448.hpExp489257, ht := by decide },
  { original := ⟨40629, by norm_num⟩, p := 489263, hp := Block40448.hp489263, r := 402771, t := 379642, hrt := by decide, hc1 := Block40448.hc1489263, hpExp := Block40448.hpExp489263, ht := by decide },
  { original := ⟨40630, by norm_num⟩, p := 489283, hp := Block40448.hp489283, r := 679, t := 187426, hrt := by decide, hc1 := Block40448.hc1489283, hpExp := Block40448.hpExp489283, ht := by decide },
  { original := ⟨40631, by norm_num⟩, p := 489283, hp := Block40448.hp489283, r := 9676, t := 436, hrt := by decide, hc1 := Block40448.hc1489283, hpExp := Block40448.hpExp489283, ht := by decide },
  { original := ⟨40632, by norm_num⟩, p := 489283, hp := Block40448.hp489283, r := 151446, t := 301421, hrt := by decide, hc1 := Block40448.hc1489283, hpExp := Block40448.hpExp489283, ht := by decide },
  { original := ⟨40633, by norm_num⟩, p := 489329, hp := Block40448.hp489329, r := 419884, t := 463666, hrt := by decide, hc1 := Block40448.hc1489329, hpExp := Block40448.hpExp489329, ht := by decide },
  { original := ⟨40634, by norm_num⟩, p := 489361, hp := Block40448.hp489361, r := 258687, t := 479536, hrt := by decide, hc1 := Block40448.hc1489361, hpExp := Block40448.hpExp489361, ht := by decide },
  { original := ⟨40635, by norm_num⟩, p := 489367, hp := Block40448.hp489367, r := 190758, t := 308282, hrt := by decide, hc1 := Block40448.hc1489367, hpExp := Block40448.hpExp489367, ht := by decide },
  { original := ⟨40636, by norm_num⟩, p := 489389, hp := Block40448.hp489389, r := 34304, t := 145748, hrt := by decide, hc1 := Block40448.hc1489389, hpExp := Block40448.hpExp489389, ht := by decide },
  { original := ⟨40637, by norm_num⟩, p := 489439, hp := Block40448.hp489439, r := 360139, t := 21645, hrt := by decide, hc1 := Block40448.hc1489439, hpExp := Block40448.hpExp489439, ht := by decide },
  { original := ⟨40638, by norm_num⟩, p := 489449, hp := Block40448.hp489449, r := 253821, t := 423628, hrt := by decide, hc1 := Block40448.hc1489449, hpExp := Block40448.hpExp489449, ht := by decide },
  { original := ⟨40639, by norm_num⟩, p := 489457, hp := Block40448.hp489457, r := 188721, t := 473109, hrt := by decide, hc1 := Block40448.hc1489457, hpExp := Block40448.hpExp489457, ht := by decide },
  { original := ⟨40640, by norm_num⟩, p := 489479, hp := Block40448.hp489479, r := 124417, t := 348856, hrt := by decide, hc1 := Block40448.hc1489479, hpExp := Block40448.hpExp489479, ht := by decide },
  { original := ⟨40641, by norm_num⟩, p := 489487, hp := Block40448.hp489487, r := 377831, t := 123795, hrt := by decide, hc1 := Block40448.hc1489487, hpExp := Block40448.hpExp489487, ht := by decide },
  { original := ⟨40642, by norm_num⟩, p := 489493, hp := Block40448.hp489493, r := 58595, t := 93721, hrt := by decide, hc1 := Block40448.hc1489493, hpExp := Block40448.hpExp489493, ht := by decide },
  { original := ⟨40643, by norm_num⟩, p := 489539, hp := Block40448.hp489539, r := 38293, t := 215635, hrt := by decide, hc1 := Block40448.hc1489539, hpExp := Block40448.hpExp489539, ht := by decide },
  { original := ⟨40644, by norm_num⟩, p := 489539, hp := Block40448.hp489539, r := 187827, t := 125540, hrt := by decide, hc1 := Block40448.hc1489539, hpExp := Block40448.hpExp489539, ht := by decide },
  { original := ⟨40645, by norm_num⟩, p := 489539, hp := Block40448.hp489539, r := 259345, t := 148364, hrt := by decide, hc1 := Block40448.hc1489539, hpExp := Block40448.hpExp489539, ht := by decide },
  { original := ⟨40646, by norm_num⟩, p := 489571, hp := Block40448.hp489571, r := 7890, t := 119663, hrt := by decide, hc1 := Block40448.hc1489571, hpExp := Block40448.hpExp489571, ht := by decide },
  { original := ⟨40647, by norm_num⟩, p := 489571, hp := Block40448.hp489571, r := 165687, t := 433026, hrt := by decide, hc1 := Block40448.hc1489571, hpExp := Block40448.hpExp489571, ht := by decide },
  { original := ⟨40648, by norm_num⟩, p := 489571, hp := Block40448.hp489571, r := 456759, t := 426453, hrt := by decide, hc1 := Block40448.hc1489571, hpExp := Block40448.hpExp489571, ht := by decide },
  { original := ⟨40649, by norm_num⟩, p := 489613, hp := Block40448.hp489613, r := 383689, t := 3446, hrt := by decide, hc1 := Block40448.hc1489613, hpExp := Block40448.hpExp489613, ht := by decide },
  { original := ⟨40650, by norm_num⟩, p := 489631, hp := Block40448.hp489631, r := 25846, t := 475978, hrt := by decide, hc1 := Block40448.hc1489631, hpExp := Block40448.hpExp489631, ht := by decide },
  { original := ⟨40651, by norm_num⟩, p := 489653, hp := Block40448.hp489653, r := 93931, t := 122286, hrt := by decide, hc1 := Block40448.hc1489653, hpExp := Block40448.hpExp489653, ht := by decide },
  { original := ⟨40652, by norm_num⟩, p := 489653, hp := Block40448.hp489653, r := 278653, t := 118137, hrt := by decide, hc1 := Block40448.hc1489653, hpExp := Block40448.hpExp489653, ht := by decide },
  { original := ⟨40653, by norm_num⟩, p := 489653, hp := Block40448.hp489653, r := 294238, t := 249230, hrt := by decide, hc1 := Block40448.hc1489653, hpExp := Block40448.hpExp489653, ht := by decide },
  { original := ⟨40654, by norm_num⟩, p := 489673, hp := Block40448.hp489673, r := 133196, t := 413921, hrt := by decide, hc1 := Block40448.hc1489673, hpExp := Block40448.hpExp489673, ht := by decide },
  { original := ⟨40655, by norm_num⟩, p := 489689, hp := Block40448.hp489689, r := 356456, t := 406753, hrt := by decide, hc1 := Block40448.hc1489689, hpExp := Block40448.hpExp489689, ht := by decide },
  { original := ⟨40656, by norm_num⟩, p := 489691, hp := Block40448.hp489691, r := 93222, t := 487907, hrt := by decide, hc1 := Block40448.hc1489691, hpExp := Block40448.hpExp489691, ht := by decide },
  { original := ⟨40657, by norm_num⟩, p := 489761, hp := Block40448.hp489761, r := 289675, t := 160611, hrt := by decide, hc1 := Block40448.hc1489761, hpExp := Block40448.hpExp489761, ht := by decide },
  { original := ⟨40658, by norm_num⟩, p := 489793, hp := Block40448.hp489793, r := 27732, t := 318654, hrt := by decide, hc1 := Block40448.hc1489793, hpExp := Block40448.hpExp489793, ht := by decide },
  { original := ⟨40659, by norm_num⟩, p := 489803, hp := Block40448.hp489803, r := 196641, t := 67038, hrt := by decide, hc1 := Block40448.hc1489803, hpExp := Block40448.hpExp489803, ht := by decide },
  { original := ⟨40660, by norm_num⟩, p := 489803, hp := Block40448.hp489803, r := 400514, t := 402368, hrt := by decide, hc1 := Block40448.hc1489803, hpExp := Block40448.hpExp489803, ht := by decide },
  { original := ⟨40661, by norm_num⟩, p := 489803, hp := Block40448.hp489803, r := 440655, t := 20397, hrt := by decide, hc1 := Block40448.hc1489803, hpExp := Block40448.hpExp489803, ht := by decide },
  { original := ⟨40662, by norm_num⟩, p := 489817, hp := Block40448.hp489817, r := 105235, t := 295304, hrt := by decide, hc1 := Block40448.hc1489817, hpExp := Block40448.hpExp489817, ht := by decide },
  { original := ⟨40663, by norm_num⟩, p := 489817, hp := Block40448.hp489817, r := 387899, t := 44223, hrt := by decide, hc1 := Block40448.hc1489817, hpExp := Block40448.hpExp489817, ht := by decide },
  { original := ⟨40664, by norm_num⟩, p := 489817, hp := Block40448.hp489817, r := 468624, t := 150290, hrt := by decide, hc1 := Block40448.hc1489817, hpExp := Block40448.hpExp489817, ht := by decide },
  { original := ⟨40665, by norm_num⟩, p := 489823, hp := Block40448.hp489823, r := 212865, t := 420191, hrt := by decide, hc1 := Block40448.hc1489823, hpExp := Block40448.hpExp489823, ht := by decide },
  { original := ⟨40666, by norm_num⟩, p := 489833, hp := Block40448.hp489833, r := 212134, t := 56393, hrt := by decide, hc1 := Block40448.hc1489833, hpExp := Block40448.hpExp489833, ht := by decide },
  { original := ⟨40667, by norm_num⟩, p := 489847, hp := Block40448.hp489847, r := 339244, t := 179476, hrt := by decide, hc1 := Block40448.hc1489847, hpExp := Block40448.hpExp489847, ht := by decide },
  { original := ⟨40668, by norm_num⟩, p := 489851, hp := Block40448.hp489851, r := 53670, t := 330863, hrt := by decide, hc1 := Block40448.hc1489851, hpExp := Block40448.hpExp489851, ht := by decide },
  { original := ⟨40669, by norm_num⟩, p := 489869, hp := Block40448.hp489869, r := 165741, t := 342790, hrt := by decide, hc1 := Block40448.hc1489869, hpExp := Block40448.hpExp489869, ht := by decide },
  { original := ⟨40670, by norm_num⟩, p := 489869, hp := Block40448.hp489869, r := 294622, t := 155563, hrt := by decide, hc1 := Block40448.hc1489869, hpExp := Block40448.hpExp489869, ht := by decide },
  { original := ⟨40671, by norm_num⟩, p := 489869, hp := Block40448.hp489869, r := 372918, t := 481385, hrt := by decide, hc1 := Block40448.hc1489869, hpExp := Block40448.hpExp489869, ht := by decide },
  { original := ⟨40672, by norm_num⟩, p := 489871, hp := Block40448.hp489871, r := 60379, t := 216164, hrt := by decide, hc1 := Block40448.hc1489871, hpExp := Block40448.hpExp489871, ht := by decide },
  { original := ⟨40673, by norm_num⟩, p := 489887, hp := Block40448.hp489887, r := 218738, t := 121812, hrt := by decide, hc1 := Block40448.hc1489887, hpExp := Block40448.hpExp489887, ht := by decide },
  { original := ⟨40674, by norm_num⟩, p := 489887, hp := Block40448.hp489887, r := 472923, t := 298002, hrt := by decide, hc1 := Block40448.hc1489887, hpExp := Block40448.hpExp489887, ht := by decide },
  { original := ⟨40675, by norm_num⟩, p := 489887, hp := Block40448.hp489887, r := 481600, t := 70073, hrt := by decide, hc1 := Block40448.hc1489887, hpExp := Block40448.hpExp489887, ht := by decide },
  { original := ⟨40676, by norm_num⟩, p := 489901, hp := Block40448.hp489901, r := 282833, t := 246722, hrt := by decide, hc1 := Block40448.hc1489901, hpExp := Block40448.hpExp489901, ht := by decide },
  { original := ⟨40677, by norm_num⟩, p := 489913, hp := Block40448.hp489913, r := 111806, t := 50764, hrt := by decide, hc1 := Block40448.hc1489913, hpExp := Block40448.hpExp489913, ht := by decide },
  { original := ⟨40678, by norm_num⟩, p := 489941, hp := Block40448.hp489941, r := 278615, t := 20864, hrt := by decide, hc1 := Block40448.hc1489941, hpExp := Block40448.hpExp489941, ht := by decide },
  { original := ⟨40679, by norm_num⟩, p := 489959, hp := Block40448.hp489959, r := 373028, t := 198634, hrt := by decide, hc1 := Block40448.hc1489959, hpExp := Block40448.hpExp489959, ht := by decide },
  { original := ⟨40680, by norm_num⟩, p := 489961, hp := Block40448.hp489961, r := 384625, t := 278940, hrt := by decide, hc1 := Block40448.hc1489961, hpExp := Block40448.hpExp489961, ht := by decide },
  { original := ⟨40681, by norm_num⟩, p := 489977, hp := Block40448.hp489977, r := 451340, t := 11795, hrt := by decide, hc1 := Block40448.hc1489977, hpExp := Block40448.hpExp489977, ht := by decide },
  { original := ⟨40682, by norm_num⟩, p := 489989, hp := Block40448.hp489989, r := 174259, t := 21566, hrt := by decide, hc1 := Block40448.hc1489989, hpExp := Block40448.hpExp489989, ht := by decide },
  { original := ⟨40683, by norm_num⟩, p := 490003, hp := Block40448.hp490003, r := 10132, t := 202233, hrt := by decide, hc1 := Block40448.hc1490003, hpExp := Block40448.hpExp490003, ht := by decide },
  { original := ⟨40684, by norm_num⟩, p := 490003, hp := Block40448.hp490003, r := 67695, t := 72280, hrt := by decide, hc1 := Block40448.hc1490003, hpExp := Block40448.hpExp490003, ht := by decide },
  { original := ⟨40685, by norm_num⟩, p := 490003, hp := Block40448.hp490003, r := 261578, t := 215490, hrt := by decide, hc1 := Block40448.hc1490003, hpExp := Block40448.hpExp490003, ht := by decide },
  { original := ⟨40686, by norm_num⟩, p := 490019, hp := Block40448.hp490019, r := 19578, t := 274086, hrt := by decide, hc1 := Block40448.hc1490019, hpExp := Block40448.hpExp490019, ht := by decide },
  { original := ⟨40687, by norm_num⟩, p := 490031, hp := Block40448.hp490031, r := 66712, t := 164576, hrt := by decide, hc1 := Block40448.hc1490031, hpExp := Block40448.hpExp490031, ht := by decide },
  { original := ⟨40688, by norm_num⟩, p := 490057, hp := Block40448.hp490057, r := 223756, t := 171043, hrt := by decide, hc1 := Block40448.hc1490057, hpExp := Block40448.hpExp490057, ht := by decide },
  { original := ⟨40689, by norm_num⟩, p := 490097, hp := Block40448.hp490097, r := 376064, t := 293822, hrt := by decide, hc1 := Block40448.hc1490097, hpExp := Block40448.hpExp490097, ht := by decide },
  { original := ⟨40690, by norm_num⟩, p := 490111, hp := Block40448.hp490111, r := 341371, t := 52567, hrt := by decide, hc1 := Block40448.hc1490111, hpExp := Block40448.hpExp490111, ht := by decide },
  { original := ⟨40691, by norm_num⟩, p := 490117, hp := Block40448.hp490117, r := 277975, t := 409368, hrt := by decide, hc1 := Block40448.hc1490117, hpExp := Block40448.hpExp490117, ht := by decide },
  { original := ⟨40692, by norm_num⟩, p := 490121, hp := Block40448.hp490121, r := 125901, t := 130075, hrt := by decide, hc1 := Block40448.hc1490121, hpExp := Block40448.hpExp490121, ht := by decide },
  { original := ⟨40693, by norm_num⟩, p := 490151, hp := Block40448.hp490151, r := 128197, t := 154065, hrt := by decide, hc1 := Block40448.hc1490151, hpExp := Block40448.hpExp490151, ht := by decide },
  { original := ⟨40694, by norm_num⟩, p := 490169, hp := Block40448.hp490169, r := 429003, t := 47345, hrt := by decide, hc1 := Block40448.hc1490169, hpExp := Block40448.hpExp490169, ht := by decide },
  { original := ⟨40695, by norm_num⟩, p := 490183, hp := Block40448.hp490183, r := 387928, t := 18496, hrt := by decide, hc1 := Block40448.hc1490183, hpExp := Block40448.hpExp490183, ht := by decide },
  { original := ⟨40696, by norm_num⟩, p := 490241, hp := Block40448.hp490241, r := 399690, t := 296301, hrt := by decide, hc1 := Block40448.hc1490241, hpExp := Block40448.hpExp490241, ht := by decide },
  { original := ⟨40697, by norm_num⟩, p := 490247, hp := Block40448.hp490247, r := 485565, t := 174474, hrt := by decide, hc1 := Block40448.hc1490247, hpExp := Block40448.hpExp490247, ht := by decide },
  { original := ⟨40698, by norm_num⟩, p := 490249, hp := Block40448.hp490249, r := 31267, t := 189724, hrt := by decide, hc1 := Block40448.hc1490249, hpExp := Block40448.hpExp490249, ht := by decide },
  { original := ⟨40699, by norm_num⟩, p := 490249, hp := Block40448.hp490249, r := 97646, t := 283992, hrt := by decide, hc1 := Block40448.hc1490249, hpExp := Block40448.hpExp490249, ht := by decide },
  { original := ⟨40700, by norm_num⟩, p := 490249, hp := Block40448.hp490249, r := 365827, t := 16533, hrt := by decide, hc1 := Block40448.hc1490249, hpExp := Block40448.hpExp490249, ht := by decide },
  { original := ⟨40701, by norm_num⟩, p := 490267, hp := Block40448.hp490267, r := 282984, t := 206779, hrt := by decide, hc1 := Block40448.hc1490267, hpExp := Block40448.hpExp490267, ht := by decide },
  { original := ⟨40702, by norm_num⟩, p := 490271, hp := Block40448.hp490271, r := 377685, t := 76265, hrt := by decide, hc1 := Block40448.hc1490271, hpExp := Block40448.hpExp490271, ht := by decide },
  { original := ⟨40703, by norm_num⟩, p := 490277, hp := Block40448.hp490277, r := 319088, t := 437094, hrt := by decide, hc1 := Block40448.hc1490277, hpExp := Block40448.hpExp490277, ht := by decide },
  { original := ⟨40704, by norm_num⟩, p := 490283, hp := Block40448.hp490283, r := 192380, t := 436886, hrt := by decide, hc1 := Block40448.hc1490283, hpExp := Block40448.hpExp490283, ht := by decide },
  { original := ⟨40705, by norm_num⟩, p := 490283, hp := Block40448.hp490283, r := 458135, t := 225034, hrt := by decide, hc1 := Block40448.hc1490283, hpExp := Block40448.hpExp490283, ht := by decide },
  { original := ⟨40706, by norm_num⟩, p := 490283, hp := Block40448.hp490283, r := 479672, t := 318646, hrt := by decide, hc1 := Block40448.hc1490283, hpExp := Block40448.hpExp490283, ht := by decide },
  { original := ⟨40707, by norm_num⟩, p := 490309, hp := Block40448.hp490309, r := 354714, t := 109362, hrt := by decide, hc1 := Block40448.hc1490309, hpExp := Block40448.hpExp490309, ht := by decide },
  { original := ⟨40708, by norm_num⟩, p := 490367, hp := Block40448.hp490367, r := 279049, t := 130636, hrt := by decide, hc1 := Block40448.hc1490367, hpExp := Block40448.hpExp490367, ht := by decide },
  { original := ⟨40709, by norm_num⟩, p := 490393, hp := Block40448.hp490393, r := 20422, t := 321249, hrt := by decide, hc1 := Block40448.hc1490393, hpExp := Block40448.hpExp490393, ht := by decide },
  { original := ⟨40710, by norm_num⟩, p := 490417, hp := Block40448.hp490417, r := 335778, t := 37775, hrt := by decide, hc1 := Block40448.hc1490417, hpExp := Block40448.hpExp490417, ht := by decide },
  { original := ⟨40711, by norm_num⟩, p := 490453, hp := Block40448.hp490453, r := 275954, t := 195229, hrt := by decide, hc1 := Block40448.hc1490453, hpExp := Block40448.hpExp490453, ht := by decide },
  { original := ⟨40712, by norm_num⟩, p := 490493, hp := Block40448.hp490493, r := 251809, t := 445884, hrt := by decide, hc1 := Block40448.hc1490493, hpExp := Block40448.hpExp490493, ht := by decide },
  { original := ⟨40713, by norm_num⟩, p := 490493, hp := Block40448.hp490493, r := 285131, t := 274705, hrt := by decide, hc1 := Block40448.hc1490493, hpExp := Block40448.hpExp490493, ht := by decide },
  { original := ⟨40714, by norm_num⟩, p := 490493, hp := Block40448.hp490493, r := 406202, t := 260397, hrt := by decide, hc1 := Block40448.hc1490493, hpExp := Block40448.hpExp490493, ht := by decide },
  { original := ⟨40715, by norm_num⟩, p := 490499, hp := Block40448.hp490499, r := 328624, t := 428686, hrt := by decide, hc1 := Block40448.hc1490499, hpExp := Block40448.hpExp490499, ht := by decide },
  { original := ⟨40716, by norm_num⟩, p := 490519, hp := Block40448.hp490519, r := 254000, t := 479115, hrt := by decide, hc1 := Block40448.hc1490519, hpExp := Block40448.hpExp490519, ht := by decide },
  { original := ⟨40717, by norm_num⟩, p := 490543, hp := Block40448.hp490543, r := 292450, t := 433496, hrt := by decide, hc1 := Block40448.hc1490543, hpExp := Block40448.hpExp490543, ht := by decide },
  { original := ⟨40718, by norm_num⟩, p := 490549, hp := Block40448.hp490549, r := 444908, t := 88662, hrt := by decide, hc1 := Block40448.hc1490549, hpExp := Block40448.hpExp490549, ht := by decide },
  { original := ⟨40719, by norm_num⟩, p := 490573, hp := Block40448.hp490573, r := 476863, t := 221732, hrt := by decide, hc1 := Block40448.hc1490573, hpExp := Block40448.hpExp490573, ht := by decide },
  { original := ⟨40720, by norm_num⟩, p := 490577, hp := Block40448.hp490577, r := 87246, t := 479038, hrt := by decide, hc1 := Block40448.hc1490577, hpExp := Block40448.hpExp490577, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime40448 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert40448 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert40448_original : CertSeq 40448 cert40448 := by intro i; fin_cases i <;> rfl

theorem cert40448_rawRoot (i : Fin 256) : rawEval (cert40448 i).p (cert40448 i).r = 0 := by
  exact cert_rawRoot (cert40448 i)

@[simp] theorem prime40448_absNorm (i : Fin 256) :
    (prime40448 i).asIdeal.absNorm = (cert40448 i).p := by
  simp [prime40448]

@[simp] theorem prime40448_inertiaDeg (i : Fin 256) :
    (prime40448 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime40448]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert40448_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert40448_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime40448_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime40448_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
