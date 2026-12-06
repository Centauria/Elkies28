import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block88320
theorem hp1137859 : Nat.Prime 1137859 := by norm_num
theorem hc11137859 : (K28Cubic.c1 : ZMod 1137859) ≠ 0 := by decide
theorem hpExp1137859 : ¬ 1137859 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1137859 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1137863 : Nat.Prime 1137863 := by norm_num
theorem hc11137863 : (K28Cubic.c1 : ZMod 1137863) ≠ 0 := by decide
theorem hpExp1137863 : ¬ 1137863 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1137863 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1137869 : Nat.Prime 1137869 := by norm_num
theorem hc11137869 : (K28Cubic.c1 : ZMod 1137869) ≠ 0 := by decide
theorem hpExp1137869 : ¬ 1137869 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1137869 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1137881 : Nat.Prime 1137881 := by norm_num
theorem hc11137881 : (K28Cubic.c1 : ZMod 1137881) ≠ 0 := by decide
theorem hpExp1137881 : ¬ 1137881 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1137881 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1137889 : Nat.Prime 1137889 := by norm_num
theorem hc11137889 : (K28Cubic.c1 : ZMod 1137889) ≠ 0 := by decide
theorem hpExp1137889 : ¬ 1137889 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1137889 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1137919 : Nat.Prime 1137919 := by norm_num
theorem hc11137919 : (K28Cubic.c1 : ZMod 1137919) ≠ 0 := by decide
theorem hpExp1137919 : ¬ 1137919 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1137919 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1137937 : Nat.Prime 1137937 := by norm_num
theorem hc11137937 : (K28Cubic.c1 : ZMod 1137937) ≠ 0 := by decide
theorem hpExp1137937 : ¬ 1137937 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1137937 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1137953 : Nat.Prime 1137953 := by norm_num
theorem hc11137953 : (K28Cubic.c1 : ZMod 1137953) ≠ 0 := by decide
theorem hpExp1137953 : ¬ 1137953 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1137953 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1137959 : Nat.Prime 1137959 := by norm_num
theorem hc11137959 : (K28Cubic.c1 : ZMod 1137959) ≠ 0 := by decide
theorem hpExp1137959 : ¬ 1137959 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1137959 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1137977 : Nat.Prime 1137977 := by norm_num
theorem hc11137977 : (K28Cubic.c1 : ZMod 1137977) ≠ 0 := by decide
theorem hpExp1137977 : ¬ 1137977 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1137977 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1137991 : Nat.Prime 1137991 := by norm_num
theorem hc11137991 : (K28Cubic.c1 : ZMod 1137991) ≠ 0 := by decide
theorem hpExp1137991 : ¬ 1137991 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1137991 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1138061 : Nat.Prime 1138061 := by norm_num
theorem hc11138061 : (K28Cubic.c1 : ZMod 1138061) ≠ 0 := by decide
theorem hpExp1138061 : ¬ 1138061 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1138061 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1138097 : Nat.Prime 1138097 := by norm_num
theorem hc11138097 : (K28Cubic.c1 : ZMod 1138097) ≠ 0 := by decide
theorem hpExp1138097 : ¬ 1138097 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1138097 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1138127 : Nat.Prime 1138127 := by norm_num
theorem hc11138127 : (K28Cubic.c1 : ZMod 1138127) ≠ 0 := by decide
theorem hpExp1138127 : ¬ 1138127 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1138127 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1138147 : Nat.Prime 1138147 := by norm_num
theorem hc11138147 : (K28Cubic.c1 : ZMod 1138147) ≠ 0 := by decide
theorem hpExp1138147 : ¬ 1138147 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1138147 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1138363 : Nat.Prime 1138363 := by norm_num
theorem hc11138363 : (K28Cubic.c1 : ZMod 1138363) ≠ 0 := by decide
theorem hpExp1138363 : ¬ 1138363 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1138363 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1138367 : Nat.Prime 1138367 := by norm_num
theorem hc11138367 : (K28Cubic.c1 : ZMod 1138367) ≠ 0 := by decide
theorem hpExp1138367 : ¬ 1138367 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1138367 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1138411 : Nat.Prime 1138411 := by norm_num
theorem hc11138411 : (K28Cubic.c1 : ZMod 1138411) ≠ 0 := by decide
theorem hpExp1138411 : ¬ 1138411 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1138411 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1138427 : Nat.Prime 1138427 := by norm_num
theorem hc11138427 : (K28Cubic.c1 : ZMod 1138427) ≠ 0 := by decide
theorem hpExp1138427 : ¬ 1138427 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1138427 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1138429 : Nat.Prime 1138429 := by norm_num
theorem hc11138429 : (K28Cubic.c1 : ZMod 1138429) ≠ 0 := by decide
theorem hpExp1138429 : ¬ 1138429 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1138429 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1138433 : Nat.Prime 1138433 := by norm_num
theorem hc11138433 : (K28Cubic.c1 : ZMod 1138433) ≠ 0 := by decide
theorem hpExp1138433 : ¬ 1138433 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1138433 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1138441 : Nat.Prime 1138441 := by norm_num
theorem hc11138441 : (K28Cubic.c1 : ZMod 1138441) ≠ 0 := by decide
theorem hpExp1138441 : ¬ 1138441 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1138441 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1138451 : Nat.Prime 1138451 := by norm_num
theorem hc11138451 : (K28Cubic.c1 : ZMod 1138451) ≠ 0 := by decide
theorem hpExp1138451 : ¬ 1138451 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1138451 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1138483 : Nat.Prime 1138483 := by norm_num
theorem hc11138483 : (K28Cubic.c1 : ZMod 1138483) ≠ 0 := by decide
theorem hpExp1138483 : ¬ 1138483 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1138483 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1138519 : Nat.Prime 1138519 := by norm_num
theorem hc11138519 : (K28Cubic.c1 : ZMod 1138519) ≠ 0 := by decide
theorem hpExp1138519 : ¬ 1138519 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1138519 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1138589 : Nat.Prime 1138589 := by norm_num
theorem hc11138589 : (K28Cubic.c1 : ZMod 1138589) ≠ 0 := by decide
theorem hpExp1138589 : ¬ 1138589 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1138589 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1138637 : Nat.Prime 1138637 := by norm_num
theorem hc11138637 : (K28Cubic.c1 : ZMod 1138637) ≠ 0 := by decide
theorem hpExp1138637 : ¬ 1138637 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1138637 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1138639 : Nat.Prime 1138639 := by norm_num
theorem hc11138639 : (K28Cubic.c1 : ZMod 1138639) ≠ 0 := by decide
theorem hpExp1138639 : ¬ 1138639 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1138639 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1138649 : Nat.Prime 1138649 := by norm_num
theorem hc11138649 : (K28Cubic.c1 : ZMod 1138649) ≠ 0 := by decide
theorem hpExp1138649 : ¬ 1138649 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1138649 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1138667 : Nat.Prime 1138667 := by norm_num
theorem hc11138667 : (K28Cubic.c1 : ZMod 1138667) ≠ 0 := by decide
theorem hpExp1138667 : ¬ 1138667 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1138667 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1138673 : Nat.Prime 1138673 := by norm_num
theorem hc11138673 : (K28Cubic.c1 : ZMod 1138673) ≠ 0 := by decide
theorem hpExp1138673 : ¬ 1138673 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1138673 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1138679 : Nat.Prime 1138679 := by norm_num
theorem hc11138679 : (K28Cubic.c1 : ZMod 1138679) ≠ 0 := by decide
theorem hpExp1138679 : ¬ 1138679 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1138679 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1138681 : Nat.Prime 1138681 := by norm_num
theorem hc11138681 : (K28Cubic.c1 : ZMod 1138681) ≠ 0 := by decide
theorem hpExp1138681 : ¬ 1138681 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1138681 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1138703 : Nat.Prime 1138703 := by norm_num
theorem hc11138703 : (K28Cubic.c1 : ZMod 1138703) ≠ 0 := by decide
theorem hpExp1138703 : ¬ 1138703 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1138703 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1138717 : Nat.Prime 1138717 := by norm_num
theorem hc11138717 : (K28Cubic.c1 : ZMod 1138717) ≠ 0 := by decide
theorem hpExp1138717 : ¬ 1138717 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1138717 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1138729 : Nat.Prime 1138729 := by norm_num
theorem hc11138729 : (K28Cubic.c1 : ZMod 1138729) ≠ 0 := by decide
theorem hpExp1138729 : ¬ 1138729 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1138729 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1138741 : Nat.Prime 1138741 := by norm_num
theorem hc11138741 : (K28Cubic.c1 : ZMod 1138741) ≠ 0 := by decide
theorem hpExp1138741 : ¬ 1138741 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1138741 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1138751 : Nat.Prime 1138751 := by norm_num
theorem hc11138751 : (K28Cubic.c1 : ZMod 1138751) ≠ 0 := by decide
theorem hpExp1138751 : ¬ 1138751 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1138751 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1138757 : Nat.Prime 1138757 := by norm_num
theorem hc11138757 : (K28Cubic.c1 : ZMod 1138757) ≠ 0 := by decide
theorem hpExp1138757 : ¬ 1138757 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1138757 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1138771 : Nat.Prime 1138771 := by norm_num
theorem hc11138771 : (K28Cubic.c1 : ZMod 1138771) ≠ 0 := by decide
theorem hpExp1138771 : ¬ 1138771 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1138771 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1138777 : Nat.Prime 1138777 := by norm_num
theorem hc11138777 : (K28Cubic.c1 : ZMod 1138777) ≠ 0 := by decide
theorem hpExp1138777 : ¬ 1138777 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1138777 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1138793 : Nat.Prime 1138793 := by norm_num
theorem hc11138793 : (K28Cubic.c1 : ZMod 1138793) ≠ 0 := by decide
theorem hpExp1138793 : ¬ 1138793 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1138793 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1138829 : Nat.Prime 1138829 := by norm_num
theorem hc11138829 : (K28Cubic.c1 : ZMod 1138829) ≠ 0 := by decide
theorem hpExp1138829 : ¬ 1138829 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1138829 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1138849 : Nat.Prime 1138849 := by norm_num
theorem hc11138849 : (K28Cubic.c1 : ZMod 1138849) ≠ 0 := by decide
theorem hpExp1138849 : ¬ 1138849 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1138849 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1138867 : Nat.Prime 1138867 := by norm_num
theorem hc11138867 : (K28Cubic.c1 : ZMod 1138867) ≠ 0 := by decide
theorem hpExp1138867 : ¬ 1138867 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1138867 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1138883 : Nat.Prime 1138883 := by norm_num
theorem hc11138883 : (K28Cubic.c1 : ZMod 1138883) ≠ 0 := by decide
theorem hpExp1138883 : ¬ 1138883 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1138883 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1138901 : Nat.Prime 1138901 := by norm_num
theorem hc11138901 : (K28Cubic.c1 : ZMod 1138901) ≠ 0 := by decide
theorem hpExp1138901 : ¬ 1138901 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1138901 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1138919 : Nat.Prime 1138919 := by norm_num
theorem hc11138919 : (K28Cubic.c1 : ZMod 1138919) ≠ 0 := by decide
theorem hpExp1138919 : ¬ 1138919 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1138919 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1138957 : Nat.Prime 1138957 := by norm_num
theorem hc11138957 : (K28Cubic.c1 : ZMod 1138957) ≠ 0 := by decide
theorem hpExp1138957 : ¬ 1138957 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1138957 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1138961 : Nat.Prime 1138961 := by norm_num
theorem hc11138961 : (K28Cubic.c1 : ZMod 1138961) ≠ 0 := by decide
theorem hpExp1138961 : ¬ 1138961 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1138961 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1138967 : Nat.Prime 1138967 := by norm_num
theorem hc11138967 : (K28Cubic.c1 : ZMod 1138967) ≠ 0 := by decide
theorem hpExp1138967 : ¬ 1138967 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1138967 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1138979 : Nat.Prime 1138979 := by norm_num
theorem hc11138979 : (K28Cubic.c1 : ZMod 1138979) ≠ 0 := by decide
theorem hpExp1138979 : ¬ 1138979 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1138979 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1138997 : Nat.Prime 1138997 := by norm_num
theorem hc11138997 : (K28Cubic.c1 : ZMod 1138997) ≠ 0 := by decide
theorem hpExp1138997 : ¬ 1138997 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1138997 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1138999 : Nat.Prime 1138999 := by norm_num
theorem hc11138999 : (K28Cubic.c1 : ZMod 1138999) ≠ 0 := by decide
theorem hpExp1138999 : ¬ 1138999 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1138999 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1139059 : Nat.Prime 1139059 := by norm_num
theorem hc11139059 : (K28Cubic.c1 : ZMod 1139059) ≠ 0 := by decide
theorem hpExp1139059 : ¬ 1139059 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1139059 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1139087 : Nat.Prime 1139087 := by norm_num
theorem hc11139087 : (K28Cubic.c1 : ZMod 1139087) ≠ 0 := by decide
theorem hpExp1139087 : ¬ 1139087 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1139087 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1139143 : Nat.Prime 1139143 := by norm_num
theorem hc11139143 : (K28Cubic.c1 : ZMod 1139143) ≠ 0 := by decide
theorem hpExp1139143 : ¬ 1139143 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1139143 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1139147 : Nat.Prime 1139147 := by norm_num
theorem hc11139147 : (K28Cubic.c1 : ZMod 1139147) ≠ 0 := by decide
theorem hpExp1139147 : ¬ 1139147 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1139147 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1139227 : Nat.Prime 1139227 := by norm_num
theorem hc11139227 : (K28Cubic.c1 : ZMod 1139227) ≠ 0 := by decide
theorem hpExp1139227 : ¬ 1139227 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1139227 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1139239 : Nat.Prime 1139239 := by norm_num
theorem hc11139239 : (K28Cubic.c1 : ZMod 1139239) ≠ 0 := by decide
theorem hpExp1139239 : ¬ 1139239 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1139239 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1139263 : Nat.Prime 1139263 := by norm_num
theorem hc11139263 : (K28Cubic.c1 : ZMod 1139263) ≠ 0 := by decide
theorem hpExp1139263 : ¬ 1139263 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1139263 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1139269 : Nat.Prime 1139269 := by norm_num
theorem hc11139269 : (K28Cubic.c1 : ZMod 1139269) ≠ 0 := by decide
theorem hpExp1139269 : ¬ 1139269 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1139269 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1139273 : Nat.Prime 1139273 := by norm_num
theorem hc11139273 : (K28Cubic.c1 : ZMod 1139273) ≠ 0 := by decide
theorem hpExp1139273 : ¬ 1139273 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1139273 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1139291 : Nat.Prime 1139291 := by norm_num
theorem hc11139291 : (K28Cubic.c1 : ZMod 1139291) ≠ 0 := by decide
theorem hpExp1139291 : ¬ 1139291 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1139291 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1139293 : Nat.Prime 1139293 := by norm_num
theorem hc11139293 : (K28Cubic.c1 : ZMod 1139293) ≠ 0 := by decide
theorem hpExp1139293 : ¬ 1139293 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1139293 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1139309 : Nat.Prime 1139309 := by norm_num
theorem hc11139309 : (K28Cubic.c1 : ZMod 1139309) ≠ 0 := by decide
theorem hpExp1139309 : ¬ 1139309 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1139309 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1139329 : Nat.Prime 1139329 := by norm_num
theorem hc11139329 : (K28Cubic.c1 : ZMod 1139329) ≠ 0 := by decide
theorem hpExp1139329 : ¬ 1139329 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1139329 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1139353 : Nat.Prime 1139353 := by norm_num
theorem hc11139353 : (K28Cubic.c1 : ZMod 1139353) ≠ 0 := by decide
theorem hpExp1139353 : ¬ 1139353 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1139353 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1139393 : Nat.Prime 1139393 := by norm_num
theorem hc11139393 : (K28Cubic.c1 : ZMod 1139393) ≠ 0 := by decide
theorem hpExp1139393 : ¬ 1139393 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1139393 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1139423 : Nat.Prime 1139423 := by norm_num
theorem hc11139423 : (K28Cubic.c1 : ZMod 1139423) ≠ 0 := by decide
theorem hpExp1139423 : ¬ 1139423 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1139423 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1139473 : Nat.Prime 1139473 := by norm_num
theorem hc11139473 : (K28Cubic.c1 : ZMod 1139473) ≠ 0 := by decide
theorem hpExp1139473 : ¬ 1139473 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1139473 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1139483 : Nat.Prime 1139483 := by norm_num
theorem hc11139483 : (K28Cubic.c1 : ZMod 1139483) ≠ 0 := by decide
theorem hpExp1139483 : ¬ 1139483 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1139483 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1139491 : Nat.Prime 1139491 := by norm_num
theorem hc11139491 : (K28Cubic.c1 : ZMod 1139491) ≠ 0 := by decide
theorem hpExp1139491 : ¬ 1139491 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1139491 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1139503 : Nat.Prime 1139503 := by norm_num
theorem hc11139503 : (K28Cubic.c1 : ZMod 1139503) ≠ 0 := by decide
theorem hpExp1139503 : ¬ 1139503 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1139503 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1139519 : Nat.Prime 1139519 := by norm_num
theorem hc11139519 : (K28Cubic.c1 : ZMod 1139519) ≠ 0 := by decide
theorem hpExp1139519 : ¬ 1139519 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1139519 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1139521 : Nat.Prime 1139521 := by norm_num
theorem hc11139521 : (K28Cubic.c1 : ZMod 1139521) ≠ 0 := by decide
theorem hpExp1139521 : ¬ 1139521 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1139521 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1139531 : Nat.Prime 1139531 := by norm_num
theorem hc11139531 : (K28Cubic.c1 : ZMod 1139531) ≠ 0 := by decide
theorem hpExp1139531 : ¬ 1139531 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1139531 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1139539 : Nat.Prime 1139539 := by norm_num
theorem hc11139539 : (K28Cubic.c1 : ZMod 1139539) ≠ 0 := by decide
theorem hpExp1139539 : ¬ 1139539 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1139539 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1139549 : Nat.Prime 1139549 := by norm_num
theorem hc11139549 : (K28Cubic.c1 : ZMod 1139549) ≠ 0 := by decide
theorem hpExp1139549 : ¬ 1139549 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1139549 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1139669 : Nat.Prime 1139669 := by norm_num
theorem hc11139669 : (K28Cubic.c1 : ZMod 1139669) ≠ 0 := by decide
theorem hpExp1139669 : ¬ 1139669 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1139669 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1139681 : Nat.Prime 1139681 := by norm_num
theorem hc11139681 : (K28Cubic.c1 : ZMod 1139681) ≠ 0 := by decide
theorem hpExp1139681 : ¬ 1139681 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1139681 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1139683 : Nat.Prime 1139683 := by norm_num
theorem hc11139683 : (K28Cubic.c1 : ZMod 1139683) ≠ 0 := by decide
theorem hpExp1139683 : ¬ 1139683 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1139683 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1139713 : Nat.Prime 1139713 := by norm_num
theorem hc11139713 : (K28Cubic.c1 : ZMod 1139713) ≠ 0 := by decide
theorem hpExp1139713 : ¬ 1139713 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1139713 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1139717 : Nat.Prime 1139717 := by norm_num
theorem hc11139717 : (K28Cubic.c1 : ZMod 1139717) ≠ 0 := by decide
theorem hpExp1139717 : ¬ 1139717 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1139717 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1139741 : Nat.Prime 1139741 := by norm_num
theorem hc11139741 : (K28Cubic.c1 : ZMod 1139741) ≠ 0 := by decide
theorem hpExp1139741 : ¬ 1139741 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1139741 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1139771 : Nat.Prime 1139771 := by norm_num
theorem hc11139771 : (K28Cubic.c1 : ZMod 1139771) ≠ 0 := by decide
theorem hpExp1139771 : ¬ 1139771 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1139771 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1139819 : Nat.Prime 1139819 := by norm_num
theorem hc11139819 : (K28Cubic.c1 : ZMod 1139819) ≠ 0 := by decide
theorem hpExp1139819 : ¬ 1139819 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1139819 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1139843 : Nat.Prime 1139843 := by norm_num
theorem hc11139843 : (K28Cubic.c1 : ZMod 1139843) ≠ 0 := by decide
theorem hpExp1139843 : ¬ 1139843 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1139843 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1139849 : Nat.Prime 1139849 := by norm_num
theorem hc11139849 : (K28Cubic.c1 : ZMod 1139849) ≠ 0 := by decide
theorem hpExp1139849 : ¬ 1139849 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1139849 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1139851 : Nat.Prime 1139851 := by norm_num
theorem hc11139851 : (K28Cubic.c1 : ZMod 1139851) ≠ 0 := by decide
theorem hpExp1139851 : ¬ 1139851 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1139851 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1139861 : Nat.Prime 1139861 := by norm_num
theorem hc11139861 : (K28Cubic.c1 : ZMod 1139861) ≠ 0 := by decide
theorem hpExp1139861 : ¬ 1139861 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1139861 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1139863 : Nat.Prime 1139863 := by norm_num
theorem hc11139863 : (K28Cubic.c1 : ZMod 1139863) ≠ 0 := by decide
theorem hpExp1139863 : ¬ 1139863 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1139863 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1139869 : Nat.Prime 1139869 := by norm_num
theorem hc11139869 : (K28Cubic.c1 : ZMod 1139869) ≠ 0 := by decide
theorem hpExp1139869 : ¬ 1139869 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1139869 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1139909 : Nat.Prime 1139909 := by norm_num
theorem hc11139909 : (K28Cubic.c1 : ZMod 1139909) ≠ 0 := by decide
theorem hpExp1139909 : ¬ 1139909 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1139909 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1139911 : Nat.Prime 1139911 := by norm_num
theorem hc11139911 : (K28Cubic.c1 : ZMod 1139911) ≠ 0 := by decide
theorem hpExp1139911 : ¬ 1139911 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1139911 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1139917 : Nat.Prime 1139917 := by norm_num
theorem hc11139917 : (K28Cubic.c1 : ZMod 1139917) ≠ 0 := by decide
theorem hpExp1139917 : ¬ 1139917 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1139917 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1139921 : Nat.Prime 1139921 := by norm_num
theorem hc11139921 : (K28Cubic.c1 : ZMod 1139921) ≠ 0 := by decide
theorem hpExp1139921 : ¬ 1139921 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1139921 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1139951 : Nat.Prime 1139951 := by norm_num
theorem hc11139951 : (K28Cubic.c1 : ZMod 1139951) ≠ 0 := by decide
theorem hpExp1139951 : ¬ 1139951 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1139951 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1139959 : Nat.Prime 1139959 := by norm_num
theorem hc11139959 : (K28Cubic.c1 : ZMod 1139959) ≠ 0 := by decide
theorem hpExp1139959 : ¬ 1139959 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1139959 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1140103 : Nat.Prime 1140103 := by norm_num
theorem hc11140103 : (K28Cubic.c1 : ZMod 1140103) ≠ 0 := by decide
theorem hpExp1140103 : ¬ 1140103 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1140103 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1140121 : Nat.Prime 1140121 := by norm_num
theorem hc11140121 : (K28Cubic.c1 : ZMod 1140121) ≠ 0 := by decide
theorem hpExp1140121 : ¬ 1140121 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1140121 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1140137 : Nat.Prime 1140137 := by norm_num
theorem hc11140137 : (K28Cubic.c1 : ZMod 1140137) ≠ 0 := by decide
theorem hpExp1140137 : ¬ 1140137 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1140137 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1140143 : Nat.Prime 1140143 := by norm_num
theorem hc11140143 : (K28Cubic.c1 : ZMod 1140143) ≠ 0 := by decide
theorem hpExp1140143 : ¬ 1140143 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1140143 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1140157 : Nat.Prime 1140157 := by norm_num
theorem hc11140157 : (K28Cubic.c1 : ZMod 1140157) ≠ 0 := by decide
theorem hpExp1140157 : ¬ 1140157 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1140157 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1140233 : Nat.Prime 1140233 := by norm_num
theorem hc11140233 : (K28Cubic.c1 : ZMod 1140233) ≠ 0 := by decide
theorem hpExp1140233 : ¬ 1140233 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1140233 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1140257 : Nat.Prime 1140257 := by norm_num
theorem hc11140257 : (K28Cubic.c1 : ZMod 1140257) ≠ 0 := by decide
theorem hpExp1140257 : ¬ 1140257 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1140257 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1140289 : Nat.Prime 1140289 := by norm_num
theorem hc11140289 : (K28Cubic.c1 : ZMod 1140289) ≠ 0 := by decide
theorem hpExp1140289 : ¬ 1140289 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1140289 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1140311 : Nat.Prime 1140311 := by norm_num
theorem hc11140311 : (K28Cubic.c1 : ZMod 1140311) ≠ 0 := by decide
theorem hpExp1140311 : ¬ 1140311 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1140311 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1140341 : Nat.Prime 1140341 := by norm_num
theorem hc11140341 : (K28Cubic.c1 : ZMod 1140341) ≠ 0 := by decide
theorem hpExp1140341 : ¬ 1140341 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1140341 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1140353 : Nat.Prime 1140353 := by norm_num
theorem hc11140353 : (K28Cubic.c1 : ZMod 1140353) ≠ 0 := by decide
theorem hpExp1140353 : ¬ 1140353 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1140353 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1140371 : Nat.Prime 1140371 := by norm_num
theorem hc11140371 : (K28Cubic.c1 : ZMod 1140371) ≠ 0 := by decide
theorem hpExp1140371 : ¬ 1140371 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1140371 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1140421 : Nat.Prime 1140421 := by norm_num
theorem hc11140421 : (K28Cubic.c1 : ZMod 1140421) ≠ 0 := by decide
theorem hpExp1140421 : ¬ 1140421 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1140421 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1140431 : Nat.Prime 1140431 := by norm_num
theorem hc11140431 : (K28Cubic.c1 : ZMod 1140431) ≠ 0 := by decide
theorem hpExp1140431 : ¬ 1140431 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1140431 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1140439 : Nat.Prime 1140439 := by norm_num
theorem hc11140439 : (K28Cubic.c1 : ZMod 1140439) ≠ 0 := by decide
theorem hpExp1140439 : ¬ 1140439 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1140439 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1140449 : Nat.Prime 1140449 := by norm_num
theorem hc11140449 : (K28Cubic.c1 : ZMod 1140449) ≠ 0 := by decide
theorem hpExp1140449 : ¬ 1140449 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1140449 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1140463 : Nat.Prime 1140463 := by norm_num
theorem hc11140463 : (K28Cubic.c1 : ZMod 1140463) ≠ 0 := by decide
theorem hpExp1140463 : ¬ 1140463 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1140463 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1140487 : Nat.Prime 1140487 := by norm_num
theorem hc11140487 : (K28Cubic.c1 : ZMod 1140487) ≠ 0 := by decide
theorem hpExp1140487 : ¬ 1140487 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1140487 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1140493 : Nat.Prime 1140493 := by norm_num
theorem hc11140493 : (K28Cubic.c1 : ZMod 1140493) ≠ 0 := by decide
theorem hpExp1140493 : ¬ 1140493 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1140493 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1140533 : Nat.Prime 1140533 := by norm_num
theorem hc11140533 : (K28Cubic.c1 : ZMod 1140533) ≠ 0 := by decide
theorem hpExp1140533 : ¬ 1140533 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1140533 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1140539 : Nat.Prime 1140539 := by norm_num
theorem hc11140539 : (K28Cubic.c1 : ZMod 1140539) ≠ 0 := by decide
theorem hpExp1140539 : ¬ 1140539 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1140539 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1140569 : Nat.Prime 1140569 := by norm_num
theorem hc11140569 : (K28Cubic.c1 : ZMod 1140569) ≠ 0 := by decide
theorem hpExp1140569 : ¬ 1140569 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1140569 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1140577 : Nat.Prime 1140577 := by norm_num
theorem hc11140577 : (K28Cubic.c1 : ZMod 1140577) ≠ 0 := by decide
theorem hpExp1140577 : ¬ 1140577 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1140577 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1140611 : Nat.Prime 1140611 := by norm_num
theorem hc11140611 : (K28Cubic.c1 : ZMod 1140611) ≠ 0 := by decide
theorem hpExp1140611 : ¬ 1140611 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1140611 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1140619 : Nat.Prime 1140619 := by norm_num
theorem hc11140619 : (K28Cubic.c1 : ZMod 1140619) ≠ 0 := by decide
theorem hpExp1140619 : ¬ 1140619 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1140619 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1140637 : Nat.Prime 1140637 := by norm_num
theorem hc11140637 : (K28Cubic.c1 : ZMod 1140637) ≠ 0 := by decide
theorem hpExp1140637 : ¬ 1140637 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1140637 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1140677 : Nat.Prime 1140677 := by norm_num
theorem hc11140677 : (K28Cubic.c1 : ZMod 1140677) ≠ 0 := by decide
theorem hpExp1140677 : ¬ 1140677 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1140677 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1140679 : Nat.Prime 1140679 := by norm_num
theorem hc11140679 : (K28Cubic.c1 : ZMod 1140679) ≠ 0 := by decide
theorem hpExp1140679 : ¬ 1140679 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1140679 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1140697 : Nat.Prime 1140697 := by norm_num
theorem hc11140697 : (K28Cubic.c1 : ZMod 1140697) ≠ 0 := by decide
theorem hpExp1140697 : ¬ 1140697 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1140697 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1140721 : Nat.Prime 1140721 := by norm_num
theorem hc11140721 : (K28Cubic.c1 : ZMod 1140721) ≠ 0 := by decide
theorem hpExp1140721 : ¬ 1140721 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1140721 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1140749 : Nat.Prime 1140749 := by norm_num
theorem hc11140749 : (K28Cubic.c1 : ZMod 1140749) ≠ 0 := by decide
theorem hpExp1140749 : ¬ 1140749 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1140749 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1140787 : Nat.Prime 1140787 := by norm_num
theorem hc11140787 : (K28Cubic.c1 : ZMod 1140787) ≠ 0 := by decide
theorem hpExp1140787 : ¬ 1140787 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1140787 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1140803 : Nat.Prime 1140803 := by norm_num
theorem hc11140803 : (K28Cubic.c1 : ZMod 1140803) ≠ 0 := by decide
theorem hpExp1140803 : ¬ 1140803 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1140803 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1140847 : Nat.Prime 1140847 := by norm_num
theorem hc11140847 : (K28Cubic.c1 : ZMod 1140847) ≠ 0 := by decide
theorem hpExp1140847 : ¬ 1140847 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1140847 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1140851 : Nat.Prime 1140851 := by norm_num
theorem hc11140851 : (K28Cubic.c1 : ZMod 1140851) ≠ 0 := by decide
theorem hpExp1140851 : ¬ 1140851 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1140851 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1140859 : Nat.Prime 1140859 := by norm_num
theorem hc11140859 : (K28Cubic.c1 : ZMod 1140859) ≠ 0 := by decide
theorem hpExp1140859 : ¬ 1140859 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1140859 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1140863 : Nat.Prime 1140863 := by norm_num
theorem hc11140863 : (K28Cubic.c1 : ZMod 1140863) ≠ 0 := by decide
theorem hpExp1140863 : ¬ 1140863 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1140863 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1140901 : Nat.Prime 1140901 := by norm_num
theorem hc11140901 : (K28Cubic.c1 : ZMod 1140901) ≠ 0 := by decide
theorem hpExp1140901 : ¬ 1140901 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1140901 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1140913 : Nat.Prime 1140913 := by norm_num
theorem hc11140913 : (K28Cubic.c1 : ZMod 1140913) ≠ 0 := by decide
theorem hpExp1140913 : ¬ 1140913 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1140913 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1140929 : Nat.Prime 1140929 := by norm_num
theorem hc11140929 : (K28Cubic.c1 : ZMod 1140929) ≠ 0 := by decide
theorem hpExp1140929 : ¬ 1140929 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1140929 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1140949 : Nat.Prime 1140949 := by norm_num
theorem hc11140949 : (K28Cubic.c1 : ZMod 1140949) ≠ 0 := by decide
theorem hpExp1140949 : ¬ 1140949 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1140949 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1140959 : Nat.Prime 1140959 := by norm_num
theorem hc11140959 : (K28Cubic.c1 : ZMod 1140959) ≠ 0 := by decide
theorem hpExp1140959 : ¬ 1140959 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1140959 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1140967 : Nat.Prime 1140967 := by norm_num
theorem hc11140967 : (K28Cubic.c1 : ZMod 1140967) ≠ 0 := by decide
theorem hpExp1140967 : ¬ 1140967 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1140967 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1140973 : Nat.Prime 1140973 := by norm_num
theorem hc11140973 : (K28Cubic.c1 : ZMod 1140973) ≠ 0 := by decide
theorem hpExp1140973 : ¬ 1140973 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1140973 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1141013 : Nat.Prime 1141013 := by norm_num
theorem hc11141013 : (K28Cubic.c1 : ZMod 1141013) ≠ 0 := by decide
theorem hpExp1141013 : ¬ 1141013 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1141013 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1141033 : Nat.Prime 1141033 := by norm_num
theorem hc11141033 : (K28Cubic.c1 : ZMod 1141033) ≠ 0 := by decide
theorem hpExp1141033 : ¬ 1141033 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1141033 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1141039 : Nat.Prime 1141039 := by norm_num
theorem hc11141039 : (K28Cubic.c1 : ZMod 1141039) ≠ 0 := by decide
theorem hpExp1141039 : ¬ 1141039 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1141039 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1141061 : Nat.Prime 1141061 := by norm_num
theorem hc11141061 : (K28Cubic.c1 : ZMod 1141061) ≠ 0 := by decide
theorem hpExp1141061 : ¬ 1141061 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1141061 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1141081 : Nat.Prime 1141081 := by norm_num
theorem hc11141081 : (K28Cubic.c1 : ZMod 1141081) ≠ 0 := by decide
theorem hpExp1141081 : ¬ 1141081 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1141081 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1141093 : Nat.Prime 1141093 := by norm_num
theorem hc11141093 : (K28Cubic.c1 : ZMod 1141093) ≠ 0 := by decide
theorem hpExp1141093 : ¬ 1141093 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1141093 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1141097 : Nat.Prime 1141097 := by norm_num
theorem hc11141097 : (K28Cubic.c1 : ZMod 1141097) ≠ 0 := by decide
theorem hpExp1141097 : ¬ 1141097 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1141097 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1141109 : Nat.Prime 1141109 := by norm_num
theorem hc11141109 : (K28Cubic.c1 : ZMod 1141109) ≠ 0 := by decide
theorem hpExp1141109 : ¬ 1141109 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1141109 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1141229 : Nat.Prime 1141229 := by norm_num
theorem hc11141229 : (K28Cubic.c1 : ZMod 1141229) ≠ 0 := by decide
theorem hpExp1141229 : ¬ 1141229 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1141229 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1141241 : Nat.Prime 1141241 := by norm_num
theorem hc11141241 : (K28Cubic.c1 : ZMod 1141241) ≠ 0 := by decide
theorem hpExp1141241 : ¬ 1141241 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1141241 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1141243 : Nat.Prime 1141243 := by norm_num
theorem hc11141243 : (K28Cubic.c1 : ZMod 1141243) ≠ 0 := by decide
theorem hpExp1141243 : ¬ 1141243 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1141243 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1141271 : Nat.Prime 1141271 := by norm_num
theorem hc11141271 : (K28Cubic.c1 : ZMod 1141271) ≠ 0 := by decide
theorem hpExp1141271 : ¬ 1141271 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1141271 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1141289 : Nat.Prime 1141289 := by norm_num
theorem hc11141289 : (K28Cubic.c1 : ZMod 1141289) ≠ 0 := by decide
theorem hpExp1141289 : ¬ 1141289 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1141289 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1141303 : Nat.Prime 1141303 := by norm_num
theorem hc11141303 : (K28Cubic.c1 : ZMod 1141303) ≠ 0 := by decide
theorem hpExp1141303 : ¬ 1141303 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1141303 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1141319 : Nat.Prime 1141319 := by norm_num
theorem hc11141319 : (K28Cubic.c1 : ZMod 1141319) ≠ 0 := by decide
theorem hpExp1141319 : ¬ 1141319 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1141319 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1141321 : Nat.Prime 1141321 := by norm_num
theorem hc11141321 : (K28Cubic.c1 : ZMod 1141321) ≠ 0 := by decide
theorem hpExp1141321 : ¬ 1141321 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1141321 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1141381 : Nat.Prime 1141381 := by norm_num
theorem hc11141381 : (K28Cubic.c1 : ZMod 1141381) ≠ 0 := by decide
theorem hpExp1141381 : ¬ 1141381 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1141381 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1141391 : Nat.Prime 1141391 := by norm_num
theorem hc11141391 : (K28Cubic.c1 : ZMod 1141391) ≠ 0 := by decide
theorem hpExp1141391 : ¬ 1141391 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1141391 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1141417 : Nat.Prime 1141417 := by norm_num
theorem hc11141417 : (K28Cubic.c1 : ZMod 1141417) ≠ 0 := by decide
theorem hpExp1141417 : ¬ 1141417 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1141417 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1141423 : Nat.Prime 1141423 := by norm_num
theorem hc11141423 : (K28Cubic.c1 : ZMod 1141423) ≠ 0 := by decide
theorem hpExp1141423 : ¬ 1141423 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1141423 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1141447 : Nat.Prime 1141447 := by norm_num
theorem hc11141447 : (K28Cubic.c1 : ZMod 1141447) ≠ 0 := by decide
theorem hpExp1141447 : ¬ 1141447 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1141447 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1141453 : Nat.Prime 1141453 := by norm_num
theorem hc11141453 : (K28Cubic.c1 : ZMod 1141453) ≠ 0 := by decide
theorem hpExp1141453 : ¬ 1141453 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1141453 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1141477 : Nat.Prime 1141477 := by norm_num
theorem hc11141477 : (K28Cubic.c1 : ZMod 1141477) ≠ 0 := by decide
theorem hpExp1141477 : ¬ 1141477 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1141477 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1141507 : Nat.Prime 1141507 := by norm_num
theorem hc11141507 : (K28Cubic.c1 : ZMod 1141507) ≠ 0 := by decide
theorem hpExp1141507 : ¬ 1141507 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1141507 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1141531 : Nat.Prime 1141531 := by norm_num
theorem hc11141531 : (K28Cubic.c1 : ZMod 1141531) ≠ 0 := by decide
theorem hpExp1141531 : ¬ 1141531 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1141531 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1141571 : Nat.Prime 1141571 := by norm_num
theorem hc11141571 : (K28Cubic.c1 : ZMod 1141571) ≠ 0 := by decide
theorem hpExp1141571 : ¬ 1141571 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1141571 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1141597 : Nat.Prime 1141597 := by norm_num
theorem hc11141597 : (K28Cubic.c1 : ZMod 1141597) ≠ 0 := by decide
theorem hpExp1141597 : ¬ 1141597 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1141597 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1141631 : Nat.Prime 1141631 := by norm_num
theorem hc11141631 : (K28Cubic.c1 : ZMod 1141631) ≠ 0 := by decide
theorem hpExp1141631 : ¬ 1141631 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1141631 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1141633 : Nat.Prime 1141633 := by norm_num
theorem hc11141633 : (K28Cubic.c1 : ZMod 1141633) ≠ 0 := by decide
theorem hpExp1141633 : ¬ 1141633 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1141633 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1141649 : Nat.Prime 1141649 := by norm_num
theorem hc11141649 : (K28Cubic.c1 : ZMod 1141649) ≠ 0 := by decide
theorem hpExp1141649 : ¬ 1141649 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1141649 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1141661 : Nat.Prime 1141661 := by norm_num
theorem hc11141661 : (K28Cubic.c1 : ZMod 1141661) ≠ 0 := by decide
theorem hpExp1141661 : ¬ 1141661 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1141661 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1141667 : Nat.Prime 1141667 := by norm_num
theorem hc11141667 : (K28Cubic.c1 : ZMod 1141667) ≠ 0 := by decide
theorem hpExp1141667 : ¬ 1141667 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1141667 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1141717 : Nat.Prime 1141717 := by norm_num
theorem hc11141717 : (K28Cubic.c1 : ZMod 1141717) ≠ 0 := by decide
theorem hpExp1141717 : ¬ 1141717 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1141717 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1141813 : Nat.Prime 1141813 := by norm_num
theorem hc11141813 : (K28Cubic.c1 : ZMod 1141813) ≠ 0 := by decide
theorem hpExp1141813 : ¬ 1141813 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1141813 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block88320

/-- Raw-root certificates 88320 through 88575; original columns are stored explicitly. -/
def cert88320 : Fin 256 → RootCert := ![
  { original := ⟨88337, by norm_num⟩, p := 1137859, hp := Block88320.hp1137859, r := 453912, t := 1006244, hrt := by decide, hc1 := Block88320.hc11137859, hpExp := Block88320.hpExp1137859, ht := by decide },
  { original := ⟨88338, by norm_num⟩, p := 1137859, hp := Block88320.hp1137859, r := 1118398, t := 1080200, hrt := by decide, hc1 := Block88320.hc11137859, hpExp := Block88320.hpExp1137859, ht := by decide },
  { original := ⟨88339, by norm_num⟩, p := 1137863, hp := Block88320.hp1137863, r := 780642, t := 230690, hrt := by decide, hc1 := Block88320.hc11137863, hpExp := Block88320.hpExp1137863, ht := by decide },
  { original := ⟨88340, by norm_num⟩, p := 1137869, hp := Block88320.hp1137869, r := 209401, t := 233243, hrt := by decide, hc1 := Block88320.hc11137869, hpExp := Block88320.hpExp1137869, ht := by decide },
  { original := ⟨88341, by norm_num⟩, p := 1137881, hp := Block88320.hp1137881, r := 1845, t := 150241, hrt := by decide, hc1 := Block88320.hc11137881, hpExp := Block88320.hpExp1137881, ht := by decide },
  { original := ⟨88342, by norm_num⟩, p := 1137881, hp := Block88320.hp1137881, r := 247759, t := 35698, hrt := by decide, hc1 := Block88320.hc11137881, hpExp := Block88320.hpExp1137881, ht := by decide },
  { original := ⟨88343, by norm_num⟩, p := 1137881, hp := Block88320.hp1137881, r := 305558, t := 951942, hrt := by decide, hc1 := Block88320.hc11137881, hpExp := Block88320.hpExp1137881, ht := by decide },
  { original := ⟨88344, by norm_num⟩, p := 1137889, hp := Block88320.hp1137889, r := 956410, t := 681803, hrt := by decide, hc1 := Block88320.hc11137889, hpExp := Block88320.hpExp1137889, ht := by decide },
  { original := ⟨88345, by norm_num⟩, p := 1137919, hp := Block88320.hp1137919, r := 284142, t := 853148, hrt := by decide, hc1 := Block88320.hc11137919, hpExp := Block88320.hpExp1137919, ht := by decide },
  { original := ⟨88346, by norm_num⟩, p := 1137937, hp := Block88320.hp1137937, r := 193991, t := 1133036, hrt := by decide, hc1 := Block88320.hc11137937, hpExp := Block88320.hpExp1137937, ht := by decide },
  { original := ⟨88347, by norm_num⟩, p := 1137937, hp := Block88320.hp1137937, r := 273731, t := 318883, hrt := by decide, hc1 := Block88320.hc11137937, hpExp := Block88320.hpExp1137937, ht := by decide },
  { original := ⟨88348, by norm_num⟩, p := 1137937, hp := Block88320.hp1137937, r := 358896, t := 823955, hrt := by decide, hc1 := Block88320.hc11137937, hpExp := Block88320.hpExp1137937, ht := by decide },
  { original := ⟨88349, by norm_num⟩, p := 1137953, hp := Block88320.hp1137953, r := 618709, t := 1098771, hrt := by decide, hc1 := Block88320.hc11137953, hpExp := Block88320.hpExp1137953, ht := by decide },
  { original := ⟨88350, by norm_num⟩, p := 1137959, hp := Block88320.hp1137959, r := 316836, t := 175652, hrt := by decide, hc1 := Block88320.hc11137959, hpExp := Block88320.hpExp1137959, ht := by decide },
  { original := ⟨88351, by norm_num⟩, p := 1137959, hp := Block88320.hp1137959, r := 696893, t := 531792, hrt := by decide, hc1 := Block88320.hc11137959, hpExp := Block88320.hpExp1137959, ht := by decide },
  { original := ⟨88352, by norm_num⟩, p := 1137959, hp := Block88320.hp1137959, r := 916811, t := 430515, hrt := by decide, hc1 := Block88320.hc11137959, hpExp := Block88320.hpExp1137959, ht := by decide },
  { original := ⟨88353, by norm_num⟩, p := 1137977, hp := Block88320.hp1137977, r := 591189, t := 989010, hrt := by decide, hc1 := Block88320.hc11137977, hpExp := Block88320.hpExp1137977, ht := by decide },
  { original := ⟨88354, by norm_num⟩, p := 1137977, hp := Block88320.hp1137977, r := 597965, t := 79835, hrt := by decide, hc1 := Block88320.hc11137977, hpExp := Block88320.hpExp1137977, ht := by decide },
  { original := ⟨88355, by norm_num⟩, p := 1137977, hp := Block88320.hp1137977, r := 1109017, t := 69132, hrt := by decide, hc1 := Block88320.hc11137977, hpExp := Block88320.hpExp1137977, ht := by decide },
  { original := ⟨88356, by norm_num⟩, p := 1137991, hp := Block88320.hp1137991, r := 80766, t := 833093, hrt := by decide, hc1 := Block88320.hc11137991, hpExp := Block88320.hpExp1137991, ht := by decide },
  { original := ⟨88357, by norm_num⟩, p := 1137991, hp := Block88320.hp1137991, r := 402767, t := 537865, hrt := by decide, hc1 := Block88320.hc11137991, hpExp := Block88320.hpExp1137991, ht := by decide },
  { original := ⟨88358, by norm_num⟩, p := 1137991, hp := Block88320.hp1137991, r := 1096287, t := 905024, hrt := by decide, hc1 := Block88320.hc11137991, hpExp := Block88320.hpExp1137991, ht := by decide },
  { original := ⟨88359, by norm_num⟩, p := 1138061, hp := Block88320.hp1138061, r := 668684, t := 289863, hrt := by decide, hc1 := Block88320.hc11138061, hpExp := Block88320.hpExp1138061, ht := by decide },
  { original := ⟨88360, by norm_num⟩, p := 1138061, hp := Block88320.hp1138061, r := 719786, t := 946377, hrt := by decide, hc1 := Block88320.hc11138061, hpExp := Block88320.hpExp1138061, ht := by decide },
  { original := ⟨88361, by norm_num⟩, p := 1138061, hp := Block88320.hp1138061, r := 1056379, t := 1039882, hrt := by decide, hc1 := Block88320.hc11138061, hpExp := Block88320.hpExp1138061, ht := by decide },
  { original := ⟨88362, by norm_num⟩, p := 1138097, hp := Block88320.hp1138097, r := 107777, t := 91884, hrt := by decide, hc1 := Block88320.hc11138097, hpExp := Block88320.hpExp1138097, ht := by decide },
  { original := ⟨88363, by norm_num⟩, p := 1138097, hp := Block88320.hp1138097, r := 315967, t := 1026301, hrt := by decide, hc1 := Block88320.hc11138097, hpExp := Block88320.hpExp1138097, ht := by decide },
  { original := ⟨88364, by norm_num⟩, p := 1138097, hp := Block88320.hp1138097, r := 924503, t := 19912, hrt := by decide, hc1 := Block88320.hc11138097, hpExp := Block88320.hpExp1138097, ht := by decide },
  { original := ⟨88365, by norm_num⟩, p := 1138127, hp := Block88320.hp1138127, r := 78866, t := 262855, hrt := by decide, hc1 := Block88320.hc11138127, hpExp := Block88320.hpExp1138127, ht := by decide },
  { original := ⟨88366, by norm_num⟩, p := 1138147, hp := Block88320.hp1138147, r := 874197, t := 722285, hrt := by decide, hc1 := Block88320.hc11138147, hpExp := Block88320.hpExp1138147, ht := by decide },
  { original := ⟨88367, by norm_num⟩, p := 1138363, hp := Block88320.hp1138363, r := 692467, t := 1113457, hrt := by decide, hc1 := Block88320.hc11138363, hpExp := Block88320.hpExp1138363, ht := by decide },
  { original := ⟨88368, by norm_num⟩, p := 1138367, hp := Block88320.hp1138367, r := 618448, t := 1117543, hrt := by decide, hc1 := Block88320.hc11138367, hpExp := Block88320.hpExp1138367, ht := by decide },
  { original := ⟨88369, by norm_num⟩, p := 1138411, hp := Block88320.hp1138411, r := 844601, t := 320881, hrt := by decide, hc1 := Block88320.hc11138411, hpExp := Block88320.hpExp1138411, ht := by decide },
  { original := ⟨88370, by norm_num⟩, p := 1138427, hp := Block88320.hp1138427, r := 930264, t := 799446, hrt := by decide, hc1 := Block88320.hc11138427, hpExp := Block88320.hpExp1138427, ht := by decide },
  { original := ⟨88371, by norm_num⟩, p := 1138429, hp := Block88320.hp1138429, r := 1024076, t := 181766, hrt := by decide, hc1 := Block88320.hc11138429, hpExp := Block88320.hpExp1138429, ht := by decide },
  { original := ⟨88372, by norm_num⟩, p := 1138433, hp := Block88320.hp1138433, r := 639181, t := 419997, hrt := by decide, hc1 := Block88320.hc11138433, hpExp := Block88320.hpExp1138433, ht := by decide },
  { original := ⟨88373, by norm_num⟩, p := 1138441, hp := Block88320.hp1138441, r := 201894, t := 457470, hrt := by decide, hc1 := Block88320.hc11138441, hpExp := Block88320.hpExp1138441, ht := by decide },
  { original := ⟨88374, by norm_num⟩, p := 1138451, hp := Block88320.hp1138451, r := 145038, t := 1119462, hrt := by decide, hc1 := Block88320.hc11138451, hpExp := Block88320.hpExp1138451, ht := by decide },
  { original := ⟨88375, by norm_num⟩, p := 1138483, hp := Block88320.hp1138483, r := 1057912, t := 502538, hrt := by decide, hc1 := Block88320.hc11138483, hpExp := Block88320.hpExp1138483, ht := by decide },
  { original := ⟨88376, by norm_num⟩, p := 1138519, hp := Block88320.hp1138519, r := 725967, t := 1032985, hrt := by decide, hc1 := Block88320.hc11138519, hpExp := Block88320.hpExp1138519, ht := by decide },
  { original := ⟨88377, by norm_num⟩, p := 1138589, hp := Block88320.hp1138589, r := 786632, t := 1132, hrt := by decide, hc1 := Block88320.hc11138589, hpExp := Block88320.hpExp1138589, ht := by decide },
  { original := ⟨88378, by norm_num⟩, p := 1138637, hp := Block88320.hp1138637, r := 1078595, t := 698892, hrt := by decide, hc1 := Block88320.hc11138637, hpExp := Block88320.hpExp1138637, ht := by decide },
  { original := ⟨88379, by norm_num⟩, p := 1138639, hp := Block88320.hp1138639, r := 242243, t := 526189, hrt := by decide, hc1 := Block88320.hc11138639, hpExp := Block88320.hpExp1138639, ht := by decide },
  { original := ⟨88380, by norm_num⟩, p := 1138639, hp := Block88320.hp1138639, r := 546205, t := 73314, hrt := by decide, hc1 := Block88320.hc11138639, hpExp := Block88320.hpExp1138639, ht := by decide },
  { original := ⟨88381, by norm_num⟩, p := 1138639, hp := Block88320.hp1138639, r := 968344, t := 539136, hrt := by decide, hc1 := Block88320.hc11138639, hpExp := Block88320.hpExp1138639, ht := by decide },
  { original := ⟨88382, by norm_num⟩, p := 1138649, hp := Block88320.hp1138649, r := 462182, t := 782639, hrt := by decide, hc1 := Block88320.hc11138649, hpExp := Block88320.hpExp1138649, ht := by decide },
  { original := ⟨88383, by norm_num⟩, p := 1138667, hp := Block88320.hp1138667, r := 623954, t := 560473, hrt := by decide, hc1 := Block88320.hc11138667, hpExp := Block88320.hpExp1138667, ht := by decide },
  { original := ⟨88384, by norm_num⟩, p := 1138673, hp := Block88320.hp1138673, r := 995987, t := 828049, hrt := by decide, hc1 := Block88320.hc11138673, hpExp := Block88320.hpExp1138673, ht := by decide },
  { original := ⟨88385, by norm_num⟩, p := 1138679, hp := Block88320.hp1138679, r := 158084, t := 309671, hrt := by decide, hc1 := Block88320.hc11138679, hpExp := Block88320.hpExp1138679, ht := by decide },
  { original := ⟨88386, by norm_num⟩, p := 1138681, hp := Block88320.hp1138681, r := 516473, t := 97146, hrt := by decide, hc1 := Block88320.hc11138681, hpExp := Block88320.hpExp1138681, ht := by decide },
  { original := ⟨88387, by norm_num⟩, p := 1138681, hp := Block88320.hp1138681, r := 543865, t := 556907, hrt := by decide, hc1 := Block88320.hc11138681, hpExp := Block88320.hpExp1138681, ht := by decide },
  { original := ⟨88388, by norm_num⟩, p := 1138681, hp := Block88320.hp1138681, r := 606543, t := 484628, hrt := by decide, hc1 := Block88320.hc11138681, hpExp := Block88320.hpExp1138681, ht := by decide },
  { original := ⟨88389, by norm_num⟩, p := 1138703, hp := Block88320.hp1138703, r := 353574, t := 326791, hrt := by decide, hc1 := Block88320.hc11138703, hpExp := Block88320.hpExp1138703, ht := by decide },
  { original := ⟨88390, by norm_num⟩, p := 1138717, hp := Block88320.hp1138717, r := 490075, t := 1040409, hrt := by decide, hc1 := Block88320.hc11138717, hpExp := Block88320.hpExp1138717, ht := by decide },
  { original := ⟨88391, by norm_num⟩, p := 1138729, hp := Block88320.hp1138729, r := 572037, t := 692856, hrt := by decide, hc1 := Block88320.hc11138729, hpExp := Block88320.hpExp1138729, ht := by decide },
  { original := ⟨88392, by norm_num⟩, p := 1138741, hp := Block88320.hp1138741, r := 167714, t := 997215, hrt := by decide, hc1 := Block88320.hc11138741, hpExp := Block88320.hpExp1138741, ht := by decide },
  { original := ⟨88393, by norm_num⟩, p := 1138751, hp := Block88320.hp1138751, r := 170960, t := 98680, hrt := by decide, hc1 := Block88320.hc11138751, hpExp := Block88320.hpExp1138751, ht := by decide },
  { original := ⟨88394, by norm_num⟩, p := 1138751, hp := Block88320.hp1138751, r := 330230, t := 409548, hrt := by decide, hc1 := Block88320.hc11138751, hpExp := Block88320.hpExp1138751, ht := by decide },
  { original := ⟨88395, by norm_num⟩, p := 1138751, hp := Block88320.hp1138751, r := 736429, t := 630523, hrt := by decide, hc1 := Block88320.hc11138751, hpExp := Block88320.hpExp1138751, ht := by decide },
  { original := ⟨88396, by norm_num⟩, p := 1138757, hp := Block88320.hp1138757, r := 1093636, t := 151608, hrt := by decide, hc1 := Block88320.hc11138757, hpExp := Block88320.hpExp1138757, ht := by decide },
  { original := ⟨88397, by norm_num⟩, p := 1138771, hp := Block88320.hp1138771, r := 626734, t := 694537, hrt := by decide, hc1 := Block88320.hc11138771, hpExp := Block88320.hpExp1138771, ht := by decide },
  { original := ⟨88398, by norm_num⟩, p := 1138777, hp := Block88320.hp1138777, r := 84409, t := 702970, hrt := by decide, hc1 := Block88320.hc11138777, hpExp := Block88320.hpExp1138777, ht := by decide },
  { original := ⟨88399, by norm_num⟩, p := 1138777, hp := Block88320.hp1138777, r := 327711, t := 399362, hrt := by decide, hc1 := Block88320.hc11138777, hpExp := Block88320.hpExp1138777, ht := by decide },
  { original := ⟨88400, by norm_num⟩, p := 1138777, hp := Block88320.hp1138777, r := 752768, t := 36445, hrt := by decide, hc1 := Block88320.hc11138777, hpExp := Block88320.hpExp1138777, ht := by decide },
  { original := ⟨88401, by norm_num⟩, p := 1138793, hp := Block88320.hp1138793, r := 988601, t := 980694, hrt := by decide, hc1 := Block88320.hc11138793, hpExp := Block88320.hpExp1138793, ht := by decide },
  { original := ⟨88402, by norm_num⟩, p := 1138829, hp := Block88320.hp1138829, r := 256724, t := 624576, hrt := by decide, hc1 := Block88320.hc11138829, hpExp := Block88320.hpExp1138829, ht := by decide },
  { original := ⟨88403, by norm_num⟩, p := 1138849, hp := Block88320.hp1138849, r := 149810, t := 462271, hrt := by decide, hc1 := Block88320.hc11138849, hpExp := Block88320.hpExp1138849, ht := by decide },
  { original := ⟨88404, by norm_num⟩, p := 1138867, hp := Block88320.hp1138867, r := 872601, t := 11888, hrt := by decide, hc1 := Block88320.hc11138867, hpExp := Block88320.hpExp1138867, ht := by decide },
  { original := ⟨88405, by norm_num⟩, p := 1138883, hp := Block88320.hp1138883, r := 1014517, t := 1108487, hrt := by decide, hc1 := Block88320.hc11138883, hpExp := Block88320.hpExp1138883, ht := by decide },
  { original := ⟨88406, by norm_num⟩, p := 1138901, hp := Block88320.hp1138901, r := 611431, t := 634785, hrt := by decide, hc1 := Block88320.hc11138901, hpExp := Block88320.hpExp1138901, ht := by decide },
  { original := ⟨88407, by norm_num⟩, p := 1138919, hp := Block88320.hp1138919, r := 970183, t := 215867, hrt := by decide, hc1 := Block88320.hc11138919, hpExp := Block88320.hpExp1138919, ht := by decide },
  { original := ⟨88408, by norm_num⟩, p := 1138957, hp := Block88320.hp1138957, r := 305352, t := 723067, hrt := by decide, hc1 := Block88320.hc11138957, hpExp := Block88320.hpExp1138957, ht := by decide },
  { original := ⟨88409, by norm_num⟩, p := 1138961, hp := Block88320.hp1138961, r := 210076, t := 1068460, hrt := by decide, hc1 := Block88320.hc11138961, hpExp := Block88320.hpExp1138961, ht := by decide },
  { original := ⟨88410, by norm_num⟩, p := 1138967, hp := Block88320.hp1138967, r := 182423, t := 952551, hrt := by decide, hc1 := Block88320.hc11138967, hpExp := Block88320.hpExp1138967, ht := by decide },
  { original := ⟨88411, by norm_num⟩, p := 1138979, hp := Block88320.hp1138979, r := 614721, t := 486628, hrt := by decide, hc1 := Block88320.hc11138979, hpExp := Block88320.hpExp1138979, ht := by decide },
  { original := ⟨88412, by norm_num⟩, p := 1138997, hp := Block88320.hp1138997, r := 367696, t := 1090977, hrt := by decide, hc1 := Block88320.hc11138997, hpExp := Block88320.hpExp1138997, ht := by decide },
  { original := ⟨88413, by norm_num⟩, p := 1138999, hp := Block88320.hp1138999, r := 1026372, t := 1119017, hrt := by decide, hc1 := Block88320.hc11138999, hpExp := Block88320.hpExp1138999, ht := by decide },
  { original := ⟨88414, by norm_num⟩, p := 1139059, hp := Block88320.hp1139059, r := 72067, t := 291277, hrt := by decide, hc1 := Block88320.hc11139059, hpExp := Block88320.hpExp1139059, ht := by decide },
  { original := ⟨88415, by norm_num⟩, p := 1139087, hp := Block88320.hp1139087, r := 395149, t := 346801, hrt := by decide, hc1 := Block88320.hc11139087, hpExp := Block88320.hpExp1139087, ht := by decide },
  { original := ⟨88416, by norm_num⟩, p := 1139143, hp := Block88320.hp1139143, r := 754487, t := 420443, hrt := by decide, hc1 := Block88320.hc11139143, hpExp := Block88320.hpExp1139143, ht := by decide },
  { original := ⟨88417, by norm_num⟩, p := 1139147, hp := Block88320.hp1139147, r := 407548, t := 597418, hrt := by decide, hc1 := Block88320.hc11139147, hpExp := Block88320.hpExp1139147, ht := by decide },
  { original := ⟨88418, by norm_num⟩, p := 1139227, hp := Block88320.hp1139227, r := 880728, t := 650305, hrt := by decide, hc1 := Block88320.hc11139227, hpExp := Block88320.hpExp1139227, ht := by decide },
  { original := ⟨88419, by norm_num⟩, p := 1139239, hp := Block88320.hp1139239, r := 266790, t := 837681, hrt := by decide, hc1 := Block88320.hc11139239, hpExp := Block88320.hpExp1139239, ht := by decide },
  { original := ⟨88420, by norm_num⟩, p := 1139263, hp := Block88320.hp1139263, r := 923441, t := 682880, hrt := by decide, hc1 := Block88320.hc11139263, hpExp := Block88320.hpExp1139263, ht := by decide },
  { original := ⟨88421, by norm_num⟩, p := 1139269, hp := Block88320.hp1139269, r := 842755, t := 46180, hrt := by decide, hc1 := Block88320.hc11139269, hpExp := Block88320.hpExp1139269, ht := by decide },
  { original := ⟨88422, by norm_num⟩, p := 1139273, hp := Block88320.hp1139273, r := 1104304, t := 931304, hrt := by decide, hc1 := Block88320.hc11139273, hpExp := Block88320.hpExp1139273, ht := by decide },
  { original := ⟨88423, by norm_num⟩, p := 1139291, hp := Block88320.hp1139291, r := 136351, t := 213346, hrt := by decide, hc1 := Block88320.hc11139291, hpExp := Block88320.hpExp1139291, ht := by decide },
  { original := ⟨88424, by norm_num⟩, p := 1139293, hp := Block88320.hp1139293, r := 615116, t := 838165, hrt := by decide, hc1 := Block88320.hc11139293, hpExp := Block88320.hpExp1139293, ht := by decide },
  { original := ⟨88425, by norm_num⟩, p := 1139309, hp := Block88320.hp1139309, r := 171131, t := 503039, hrt := by decide, hc1 := Block88320.hc11139309, hpExp := Block88320.hpExp1139309, ht := by decide },
  { original := ⟨88426, by norm_num⟩, p := 1139329, hp := Block88320.hp1139329, r := 905385, t := 442223, hrt := by decide, hc1 := Block88320.hc11139329, hpExp := Block88320.hpExp1139329, ht := by decide },
  { original := ⟨88427, by norm_num⟩, p := 1139353, hp := Block88320.hp1139353, r := 244454, t := 825584, hrt := by decide, hc1 := Block88320.hc11139353, hpExp := Block88320.hpExp1139353, ht := by decide },
  { original := ⟨88428, by norm_num⟩, p := 1139353, hp := Block88320.hp1139353, r := 980326, t := 704453, hrt := by decide, hc1 := Block88320.hc11139353, hpExp := Block88320.hpExp1139353, ht := by decide },
  { original := ⟨88429, by norm_num⟩, p := 1139353, hp := Block88320.hp1139353, r := 1113122, t := 748669, hrt := by decide, hc1 := Block88320.hc11139353, hpExp := Block88320.hpExp1139353, ht := by decide },
  { original := ⟨88430, by norm_num⟩, p := 1139393, hp := Block88320.hp1139393, r := 330682, t := 251586, hrt := by decide, hc1 := Block88320.hc11139393, hpExp := Block88320.hpExp1139393, ht := by decide },
  { original := ⟨88431, by norm_num⟩, p := 1139423, hp := Block88320.hp1139423, r := 984141, t := 598636, hrt := by decide, hc1 := Block88320.hc11139423, hpExp := Block88320.hpExp1139423, ht := by decide },
  { original := ⟨88432, by norm_num⟩, p := 1139473, hp := Block88320.hp1139473, r := 299168, t := 751509, hrt := by decide, hc1 := Block88320.hc11139473, hpExp := Block88320.hpExp1139473, ht := by decide },
  { original := ⟨88433, by norm_num⟩, p := 1139483, hp := Block88320.hp1139483, r := 32736, t := 441052, hrt := by decide, hc1 := Block88320.hc11139483, hpExp := Block88320.hpExp1139483, ht := by decide },
  { original := ⟨88434, by norm_num⟩, p := 1139483, hp := Block88320.hp1139483, r := 39830, t := 940797, hrt := by decide, hc1 := Block88320.hc11139483, hpExp := Block88320.hpExp1139483, ht := by decide },
  { original := ⟨88435, by norm_num⟩, p := 1139483, hp := Block88320.hp1139483, r := 61293, t := 897117, hrt := by decide, hc1 := Block88320.hc11139483, hpExp := Block88320.hpExp1139483, ht := by decide },
  { original := ⟨88436, by norm_num⟩, p := 1139491, hp := Block88320.hp1139491, r := 748320, t := 996063, hrt := by decide, hc1 := Block88320.hc11139491, hpExp := Block88320.hpExp1139491, ht := by decide },
  { original := ⟨88437, by norm_num⟩, p := 1139503, hp := Block88320.hp1139503, r := 881625, t := 215883, hrt := by decide, hc1 := Block88320.hc11139503, hpExp := Block88320.hpExp1139503, ht := by decide },
  { original := ⟨88438, by norm_num⟩, p := 1139519, hp := Block88320.hp1139519, r := 62085, t := 810925, hrt := by decide, hc1 := Block88320.hc11139519, hpExp := Block88320.hpExp1139519, ht := by decide },
  { original := ⟨88439, by norm_num⟩, p := 1139519, hp := Block88320.hp1139519, r := 464597, t := 21687, hrt := by decide, hc1 := Block88320.hc11139519, hpExp := Block88320.hpExp1139519, ht := by decide },
  { original := ⟨88440, by norm_num⟩, p := 1139519, hp := Block88320.hp1139519, r := 822858, t := 306907, hrt := by decide, hc1 := Block88320.hc11139519, hpExp := Block88320.hpExp1139519, ht := by decide },
  { original := ⟨88441, by norm_num⟩, p := 1139521, hp := Block88320.hp1139521, r := 6125, t := 984352, hrt := by decide, hc1 := Block88320.hc11139521, hpExp := Block88320.hpExp1139521, ht := by decide },
  { original := ⟨88442, by norm_num⟩, p := 1139531, hp := Block88320.hp1139531, r := 175514, t := 165511, hrt := by decide, hc1 := Block88320.hc11139531, hpExp := Block88320.hpExp1139531, ht := by decide },
  { original := ⟨88443, by norm_num⟩, p := 1139539, hp := Block88320.hp1139539, r := 467983, t := 519148, hrt := by decide, hc1 := Block88320.hc11139539, hpExp := Block88320.hpExp1139539, ht := by decide },
  { original := ⟨88444, by norm_num⟩, p := 1139549, hp := Block88320.hp1139549, r := 163576, t := 367632, hrt := by decide, hc1 := Block88320.hc11139549, hpExp := Block88320.hpExp1139549, ht := by decide },
  { original := ⟨88445, by norm_num⟩, p := 1139549, hp := Block88320.hp1139549, r := 198316, t := 295552, hrt := by decide, hc1 := Block88320.hc11139549, hpExp := Block88320.hpExp1139549, ht := by decide },
  { original := ⟨88446, by norm_num⟩, p := 1139549, hp := Block88320.hp1139549, r := 1128354, t := 476365, hrt := by decide, hc1 := Block88320.hc11139549, hpExp := Block88320.hpExp1139549, ht := by decide },
  { original := ⟨88447, by norm_num⟩, p := 1139669, hp := Block88320.hp1139669, r := 577314, t := 773474, hrt := by decide, hc1 := Block88320.hc11139669, hpExp := Block88320.hpExp1139669, ht := by decide },
  { original := ⟨88448, by norm_num⟩, p := 1139681, hp := Block88320.hp1139681, r := 132611, t := 179961, hrt := by decide, hc1 := Block88320.hc11139681, hpExp := Block88320.hpExp1139681, ht := by decide },
  { original := ⟨88449, by norm_num⟩, p := 1139681, hp := Block88320.hp1139681, r := 206445, t := 819586, hrt := by decide, hc1 := Block88320.hc11139681, hpExp := Block88320.hpExp1139681, ht := by decide },
  { original := ⟨88450, by norm_num⟩, p := 1139681, hp := Block88320.hp1139681, r := 470881, t := 140134, hrt := by decide, hc1 := Block88320.hc11139681, hpExp := Block88320.hpExp1139681, ht := by decide },
  { original := ⟨88451, by norm_num⟩, p := 1139683, hp := Block88320.hp1139683, r := 168432, t := 635360, hrt := by decide, hc1 := Block88320.hc11139683, hpExp := Block88320.hpExp1139683, ht := by decide },
  { original := ⟨88452, by norm_num⟩, p := 1139713, hp := Block88320.hp1139713, r := 713131, t := 354806, hrt := by decide, hc1 := Block88320.hc11139713, hpExp := Block88320.hpExp1139713, ht := by decide },
  { original := ⟨88453, by norm_num⟩, p := 1139717, hp := Block88320.hp1139717, r := 1028373, t := 322448, hrt := by decide, hc1 := Block88320.hc11139717, hpExp := Block88320.hpExp1139717, ht := by decide },
  { original := ⟨88454, by norm_num⟩, p := 1139741, hp := Block88320.hp1139741, r := 1111398, t := 1103291, hrt := by decide, hc1 := Block88320.hc11139741, hpExp := Block88320.hpExp1139741, ht := by decide },
  { original := ⟨88455, by norm_num⟩, p := 1139771, hp := Block88320.hp1139771, r := 620934, t := 778397, hrt := by decide, hc1 := Block88320.hc11139771, hpExp := Block88320.hpExp1139771, ht := by decide },
  { original := ⟨88456, by norm_num⟩, p := 1139771, hp := Block88320.hp1139771, r := 637864, t := 485278, hrt := by decide, hc1 := Block88320.hc11139771, hpExp := Block88320.hpExp1139771, ht := by decide },
  { original := ⟨88457, by norm_num⟩, p := 1139771, hp := Block88320.hp1139771, r := 675670, t := 1015867, hrt := by decide, hc1 := Block88320.hc11139771, hpExp := Block88320.hpExp1139771, ht := by decide },
  { original := ⟨88458, by norm_num⟩, p := 1139819, hp := Block88320.hp1139819, r := 1134156, t := 360308, hrt := by decide, hc1 := Block88320.hc11139819, hpExp := Block88320.hpExp1139819, ht := by decide },
  { original := ⟨88459, by norm_num⟩, p := 1139843, hp := Block88320.hp1139843, r := 885467, t := 70162, hrt := by decide, hc1 := Block88320.hc11139843, hpExp := Block88320.hpExp1139843, ht := by decide },
  { original := ⟨88460, by norm_num⟩, p := 1139849, hp := Block88320.hp1139849, r := 884577, t := 137661, hrt := by decide, hc1 := Block88320.hc11139849, hpExp := Block88320.hpExp1139849, ht := by decide },
  { original := ⟨88461, by norm_num⟩, p := 1139851, hp := Block88320.hp1139851, r := 95067, t := 10066, hrt := by decide, hc1 := Block88320.hc11139851, hpExp := Block88320.hpExp1139851, ht := by decide },
  { original := ⟨88462, by norm_num⟩, p := 1139861, hp := Block88320.hp1139861, r := 655697, t := 720129, hrt := by decide, hc1 := Block88320.hc11139861, hpExp := Block88320.hpExp1139861, ht := by decide },
  { original := ⟨88463, by norm_num⟩, p := 1139863, hp := Block88320.hp1139863, r := 898571, t := 1020328, hrt := by decide, hc1 := Block88320.hc11139863, hpExp := Block88320.hpExp1139863, ht := by decide },
  { original := ⟨88464, by norm_num⟩, p := 1139869, hp := Block88320.hp1139869, r := 89754, t := 268837, hrt := by decide, hc1 := Block88320.hc11139869, hpExp := Block88320.hpExp1139869, ht := by decide },
  { original := ⟨88465, by norm_num⟩, p := 1139869, hp := Block88320.hp1139869, r := 129989, t := 762867, hrt := by decide, hc1 := Block88320.hc11139869, hpExp := Block88320.hpExp1139869, ht := by decide },
  { original := ⟨88466, by norm_num⟩, p := 1139869, hp := Block88320.hp1139869, r := 780068, t := 108165, hrt := by decide, hc1 := Block88320.hc11139869, hpExp := Block88320.hpExp1139869, ht := by decide },
  { original := ⟨88467, by norm_num⟩, p := 1139909, hp := Block88320.hp1139909, r := 690877, t := 596204, hrt := by decide, hc1 := Block88320.hc11139909, hpExp := Block88320.hpExp1139909, ht := by decide },
  { original := ⟨88468, by norm_num⟩, p := 1139911, hp := Block88320.hp1139911, r := 15301, t := 513667, hrt := by decide, hc1 := Block88320.hc11139911, hpExp := Block88320.hpExp1139911, ht := by decide },
  { original := ⟨88469, by norm_num⟩, p := 1139911, hp := Block88320.hp1139911, r := 758817, t := 1074242, hrt := by decide, hc1 := Block88320.hc11139911, hpExp := Block88320.hpExp1139911, ht := by decide },
  { original := ⟨88470, by norm_num⟩, p := 1139911, hp := Block88320.hp1139911, r := 981577, t := 691913, hrt := by decide, hc1 := Block88320.hc11139911, hpExp := Block88320.hpExp1139911, ht := by decide },
  { original := ⟨88471, by norm_num⟩, p := 1139917, hp := Block88320.hp1139917, r := 486343, t := 377757, hrt := by decide, hc1 := Block88320.hc11139917, hpExp := Block88320.hpExp1139917, ht := by decide },
  { original := ⟨88472, by norm_num⟩, p := 1139921, hp := Block88320.hp1139921, r := 576777, t := 232342, hrt := by decide, hc1 := Block88320.hc11139921, hpExp := Block88320.hpExp1139921, ht := by decide },
  { original := ⟨88473, by norm_num⟩, p := 1139921, hp := Block88320.hp1139921, r := 739849, t := 785380, hrt := by decide, hc1 := Block88320.hc11139921, hpExp := Block88320.hpExp1139921, ht := by decide },
  { original := ⟨88474, by norm_num⟩, p := 1139921, hp := Block88320.hp1139921, r := 1063837, t := 122199, hrt := by decide, hc1 := Block88320.hc11139921, hpExp := Block88320.hpExp1139921, ht := by decide },
  { original := ⟨88475, by norm_num⟩, p := 1139951, hp := Block88320.hp1139951, r := 107958, t := 124170, hrt := by decide, hc1 := Block88320.hc11139951, hpExp := Block88320.hpExp1139951, ht := by decide },
  { original := ⟨88476, by norm_num⟩, p := 1139959, hp := Block88320.hp1139959, r := 231954, t := 866827, hrt := by decide, hc1 := Block88320.hc11139959, hpExp := Block88320.hpExp1139959, ht := by decide },
  { original := ⟨88477, by norm_num⟩, p := 1140103, hp := Block88320.hp1140103, r := 773494, t := 539198, hrt := by decide, hc1 := Block88320.hc11140103, hpExp := Block88320.hpExp1140103, ht := by decide },
  { original := ⟨88478, by norm_num⟩, p := 1140121, hp := Block88320.hp1140121, r := 92960, t := 932537, hrt := by decide, hc1 := Block88320.hc11140121, hpExp := Block88320.hpExp1140121, ht := by decide },
  { original := ⟨88479, by norm_num⟩, p := 1140137, hp := Block88320.hp1140137, r := 740942, t := 907665, hrt := by decide, hc1 := Block88320.hc11140137, hpExp := Block88320.hpExp1140137, ht := by decide },
  { original := ⟨88480, by norm_num⟩, p := 1140143, hp := Block88320.hp1140143, r := 587325, t := 986021, hrt := by decide, hc1 := Block88320.hc11140143, hpExp := Block88320.hpExp1140143, ht := by decide },
  { original := ⟨88481, by norm_num⟩, p := 1140157, hp := Block88320.hp1140157, r := 608907, t := 151947, hrt := by decide, hc1 := Block88320.hc11140157, hpExp := Block88320.hpExp1140157, ht := by decide },
  { original := ⟨88482, by norm_num⟩, p := 1140157, hp := Block88320.hp1140157, r := 732680, t := 555811, hrt := by decide, hc1 := Block88320.hc11140157, hpExp := Block88320.hpExp1140157, ht := by decide },
  { original := ⟨88483, by norm_num⟩, p := 1140157, hp := Block88320.hp1140157, r := 751625, t := 432399, hrt := by decide, hc1 := Block88320.hc11140157, hpExp := Block88320.hpExp1140157, ht := by decide },
  { original := ⟨88484, by norm_num⟩, p := 1140233, hp := Block88320.hp1140233, r := 458755, t := 140755, hrt := by decide, hc1 := Block88320.hc11140233, hpExp := Block88320.hpExp1140233, ht := by decide },
  { original := ⟨88485, by norm_num⟩, p := 1140233, hp := Block88320.hp1140233, r := 613634, t := 572433, hrt := by decide, hc1 := Block88320.hc11140233, hpExp := Block88320.hpExp1140233, ht := by decide },
  { original := ⟨88486, by norm_num⟩, p := 1140233, hp := Block88320.hp1140233, r := 1054097, t := 427045, hrt := by decide, hc1 := Block88320.hc11140233, hpExp := Block88320.hpExp1140233, ht := by decide },
  { original := ⟨88487, by norm_num⟩, p := 1140257, hp := Block88320.hp1140257, r := 993340, t := 814927, hrt := by decide, hc1 := Block88320.hc11140257, hpExp := Block88320.hpExp1140257, ht := by decide },
  { original := ⟨88488, by norm_num⟩, p := 1140289, hp := Block88320.hp1140289, r := 866996, t := 395909, hrt := by decide, hc1 := Block88320.hc11140289, hpExp := Block88320.hpExp1140289, ht := by decide },
  { original := ⟨88489, by norm_num⟩, p := 1140311, hp := Block88320.hp1140311, r := 127730, t := 224927, hrt := by decide, hc1 := Block88320.hc11140311, hpExp := Block88320.hpExp1140311, ht := by decide },
  { original := ⟨88490, by norm_num⟩, p := 1140341, hp := Block88320.hp1140341, r := 597949, t := 724685, hrt := by decide, hc1 := Block88320.hc11140341, hpExp := Block88320.hpExp1140341, ht := by decide },
  { original := ⟨88491, by norm_num⟩, p := 1140353, hp := Block88320.hp1140353, r := 523913, t := 70858, hrt := by decide, hc1 := Block88320.hc11140353, hpExp := Block88320.hpExp1140353, ht := by decide },
  { original := ⟨88492, by norm_num⟩, p := 1140353, hp := Block88320.hp1140353, r := 668114, t := 690186, hrt := by decide, hc1 := Block88320.hc11140353, hpExp := Block88320.hpExp1140353, ht := by decide },
  { original := ⟨88493, by norm_num⟩, p := 1140353, hp := Block88320.hp1140353, r := 682236, t := 379309, hrt := by decide, hc1 := Block88320.hc11140353, hpExp := Block88320.hpExp1140353, ht := by decide },
  { original := ⟨88494, by norm_num⟩, p := 1140371, hp := Block88320.hp1140371, r := 1117101, t := 503594, hrt := by decide, hc1 := Block88320.hc11140371, hpExp := Block88320.hpExp1140371, ht := by decide },
  { original := ⟨88495, by norm_num⟩, p := 1140421, hp := Block88320.hp1140421, r := 943227, t := 935876, hrt := by decide, hc1 := Block88320.hc11140421, hpExp := Block88320.hpExp1140421, ht := by decide },
  { original := ⟨88496, by norm_num⟩, p := 1140431, hp := Block88320.hp1140431, r := 444463, t := 147051, hrt := by decide, hc1 := Block88320.hc11140431, hpExp := Block88320.hpExp1140431, ht := by decide },
  { original := ⟨88497, by norm_num⟩, p := 1140431, hp := Block88320.hp1140431, r := 917700, t := 1089217, hrt := by decide, hc1 := Block88320.hc11140431, hpExp := Block88320.hpExp1140431, ht := by decide },
  { original := ⟨88498, by norm_num⟩, p := 1140431, hp := Block88320.hp1140431, r := 1005309, t := 1044594, hrt := by decide, hc1 := Block88320.hc11140431, hpExp := Block88320.hpExp1140431, ht := by decide },
  { original := ⟨88499, by norm_num⟩, p := 1140439, hp := Block88320.hp1140439, r := 198777, t := 829822, hrt := by decide, hc1 := Block88320.hc11140439, hpExp := Block88320.hpExp1140439, ht := by decide },
  { original := ⟨88500, by norm_num⟩, p := 1140449, hp := Block88320.hp1140449, r := 350610, t := 1069756, hrt := by decide, hc1 := Block88320.hc11140449, hpExp := Block88320.hpExp1140449, ht := by decide },
  { original := ⟨88501, by norm_num⟩, p := 1140463, hp := Block88320.hp1140463, r := 530527, t := 903271, hrt := by decide, hc1 := Block88320.hc11140463, hpExp := Block88320.hpExp1140463, ht := by decide },
  { original := ⟨88502, by norm_num⟩, p := 1140487, hp := Block88320.hp1140487, r := 833392, t := 711234, hrt := by decide, hc1 := Block88320.hc11140487, hpExp := Block88320.hpExp1140487, ht := by decide },
  { original := ⟨88503, by norm_num⟩, p := 1140493, hp := Block88320.hp1140493, r := 1139177, t := 96962, hrt := by decide, hc1 := Block88320.hc11140493, hpExp := Block88320.hpExp1140493, ht := by decide },
  { original := ⟨88504, by norm_num⟩, p := 1140533, hp := Block88320.hp1140533, r := 971488, t := 635296, hrt := by decide, hc1 := Block88320.hc11140533, hpExp := Block88320.hpExp1140533, ht := by decide },
  { original := ⟨88505, by norm_num⟩, p := 1140539, hp := Block88320.hp1140539, r := 919256, t := 607538, hrt := by decide, hc1 := Block88320.hc11140539, hpExp := Block88320.hpExp1140539, ht := by decide },
  { original := ⟨88506, by norm_num⟩, p := 1140569, hp := Block88320.hp1140569, r := 740531, t := 717299, hrt := by decide, hc1 := Block88320.hc11140569, hpExp := Block88320.hpExp1140569, ht := by decide },
  { original := ⟨88507, by norm_num⟩, p := 1140577, hp := Block88320.hp1140577, r := 1023974, t := 1078015, hrt := by decide, hc1 := Block88320.hc11140577, hpExp := Block88320.hpExp1140577, ht := by decide },
  { original := ⟨88508, by norm_num⟩, p := 1140611, hp := Block88320.hp1140611, r := 990848, t := 223015, hrt := by decide, hc1 := Block88320.hc11140611, hpExp := Block88320.hpExp1140611, ht := by decide },
  { original := ⟨88509, by norm_num⟩, p := 1140619, hp := Block88320.hp1140619, r := 286944, t := 1037504, hrt := by decide, hc1 := Block88320.hc11140619, hpExp := Block88320.hpExp1140619, ht := by decide },
  { original := ⟨88510, by norm_num⟩, p := 1140619, hp := Block88320.hp1140619, r := 776364, t := 678334, hrt := by decide, hc1 := Block88320.hc11140619, hpExp := Block88320.hpExp1140619, ht := by decide },
  { original := ⟨88511, by norm_num⟩, p := 1140619, hp := Block88320.hp1140619, r := 809925, t := 565400, hrt := by decide, hc1 := Block88320.hc11140619, hpExp := Block88320.hpExp1140619, ht := by decide },
  { original := ⟨88512, by norm_num⟩, p := 1140637, hp := Block88320.hp1140637, r := 28654, t := 763159, hrt := by decide, hc1 := Block88320.hc11140637, hpExp := Block88320.hpExp1140637, ht := by decide },
  { original := ⟨88513, by norm_num⟩, p := 1140677, hp := Block88320.hp1140677, r := 129128, t := 591020, hrt := by decide, hc1 := Block88320.hc11140677, hpExp := Block88320.hpExp1140677, ht := by decide },
  { original := ⟨88514, by norm_num⟩, p := 1140677, hp := Block88320.hp1140677, r := 369717, t := 421570, hrt := by decide, hc1 := Block88320.hc11140677, hpExp := Block88320.hpExp1140677, ht := by decide },
  { original := ⟨88515, by norm_num⟩, p := 1140677, hp := Block88320.hp1140677, r := 801685, t := 128087, hrt := by decide, hc1 := Block88320.hc11140677, hpExp := Block88320.hpExp1140677, ht := by decide },
  { original := ⟨88516, by norm_num⟩, p := 1140679, hp := Block88320.hp1140679, r := 83949, t := 834939, hrt := by decide, hc1 := Block88320.hc11140679, hpExp := Block88320.hpExp1140679, ht := by decide },
  { original := ⟨88517, by norm_num⟩, p := 1140697, hp := Block88320.hp1140697, r := 41817, t := 644665, hrt := by decide, hc1 := Block88320.hc11140697, hpExp := Block88320.hpExp1140697, ht := by decide },
  { original := ⟨88518, by norm_num⟩, p := 1140697, hp := Block88320.hp1140697, r := 321068, t := 1030271, hrt := by decide, hc1 := Block88320.hc11140697, hpExp := Block88320.hpExp1140697, ht := by decide },
  { original := ⟨88519, by norm_num⟩, p := 1140697, hp := Block88320.hp1140697, r := 708711, t := 606458, hrt := by decide, hc1 := Block88320.hc11140697, hpExp := Block88320.hpExp1140697, ht := by decide },
  { original := ⟨88520, by norm_num⟩, p := 1140721, hp := Block88320.hp1140721, r := 290254, t := 1095037, hrt := by decide, hc1 := Block88320.hc11140721, hpExp := Block88320.hpExp1140721, ht := by decide },
  { original := ⟨88521, by norm_num⟩, p := 1140749, hp := Block88320.hp1140749, r := 1006416, t := 156229, hrt := by decide, hc1 := Block88320.hc11140749, hpExp := Block88320.hpExp1140749, ht := by decide },
  { original := ⟨88522, by norm_num⟩, p := 1140787, hp := Block88320.hp1140787, r := 1071947, t := 955988, hrt := by decide, hc1 := Block88320.hc11140787, hpExp := Block88320.hpExp1140787, ht := by decide },
  { original := ⟨88523, by norm_num⟩, p := 1140803, hp := Block88320.hp1140803, r := 299590, t := 1007082, hrt := by decide, hc1 := Block88320.hc11140803, hpExp := Block88320.hpExp1140803, ht := by decide },
  { original := ⟨88524, by norm_num⟩, p := 1140847, hp := Block88320.hp1140847, r := 73061, t := 998373, hrt := by decide, hc1 := Block88320.hc11140847, hpExp := Block88320.hpExp1140847, ht := by decide },
  { original := ⟨88525, by norm_num⟩, p := 1140847, hp := Block88320.hp1140847, r := 718894, t := 431978, hrt := by decide, hc1 := Block88320.hc11140847, hpExp := Block88320.hpExp1140847, ht := by decide },
  { original := ⟨88526, by norm_num⟩, p := 1140847, hp := Block88320.hp1140847, r := 1088419, t := 851343, hrt := by decide, hc1 := Block88320.hc11140847, hpExp := Block88320.hpExp1140847, ht := by decide },
  { original := ⟨88527, by norm_num⟩, p := 1140851, hp := Block88320.hp1140851, r := 832233, t := 957229, hrt := by decide, hc1 := Block88320.hc11140851, hpExp := Block88320.hpExp1140851, ht := by decide },
  { original := ⟨88528, by norm_num⟩, p := 1140859, hp := Block88320.hp1140859, r := 3545, t := 200510, hrt := by decide, hc1 := Block88320.hc11140859, hpExp := Block88320.hpExp1140859, ht := by decide },
  { original := ⟨88529, by norm_num⟩, p := 1140859, hp := Block88320.hp1140859, r := 193232, t := 677523, hrt := by decide, hc1 := Block88320.hc11140859, hpExp := Block88320.hpExp1140859, ht := by decide },
  { original := ⟨88530, by norm_num⟩, p := 1140859, hp := Block88320.hp1140859, r := 213094, t := 262826, hrt := by decide, hc1 := Block88320.hc11140859, hpExp := Block88320.hpExp1140859, ht := by decide },
  { original := ⟨88531, by norm_num⟩, p := 1140863, hp := Block88320.hp1140863, r := 432358, t := 849284, hrt := by decide, hc1 := Block88320.hc11140863, hpExp := Block88320.hpExp1140863, ht := by decide },
  { original := ⟨88532, by norm_num⟩, p := 1140901, hp := Block88320.hp1140901, r := 188102, t := 1013449, hrt := by decide, hc1 := Block88320.hc11140901, hpExp := Block88320.hpExp1140901, ht := by decide },
  { original := ⟨88533, by norm_num⟩, p := 1140913, hp := Block88320.hp1140913, r := 664734, t := 274870, hrt := by decide, hc1 := Block88320.hc11140913, hpExp := Block88320.hpExp1140913, ht := by decide },
  { original := ⟨88534, by norm_num⟩, p := 1140929, hp := Block88320.hp1140929, r := 802897, t := 557728, hrt := by decide, hc1 := Block88320.hc11140929, hpExp := Block88320.hpExp1140929, ht := by decide },
  { original := ⟨88535, by norm_num⟩, p := 1140949, hp := Block88320.hp1140949, r := 134713, t := 350731, hrt := by decide, hc1 := Block88320.hc11140949, hpExp := Block88320.hpExp1140949, ht := by decide },
  { original := ⟨88536, by norm_num⟩, p := 1140959, hp := Block88320.hp1140959, r := 490645, t := 235486, hrt := by decide, hc1 := Block88320.hc11140959, hpExp := Block88320.hpExp1140959, ht := by decide },
  { original := ⟨88537, by norm_num⟩, p := 1140959, hp := Block88320.hp1140959, r := 788510, t := 613749, hrt := by decide, hc1 := Block88320.hc11140959, hpExp := Block88320.hpExp1140959, ht := by decide },
  { original := ⟨88538, by norm_num⟩, p := 1140959, hp := Block88320.hp1140959, r := 920511, t := 291724, hrt := by decide, hc1 := Block88320.hc11140959, hpExp := Block88320.hpExp1140959, ht := by decide },
  { original := ⟨88539, by norm_num⟩, p := 1140967, hp := Block88320.hp1140967, r := 1084199, t := 858425, hrt := by decide, hc1 := Block88320.hc11140967, hpExp := Block88320.hpExp1140967, ht := by decide },
  { original := ⟨88540, by norm_num⟩, p := 1140973, hp := Block88320.hp1140973, r := 998905, t := 148030, hrt := by decide, hc1 := Block88320.hc11140973, hpExp := Block88320.hpExp1140973, ht := by decide },
  { original := ⟨88541, by norm_num⟩, p := 1141013, hp := Block88320.hp1141013, r := 70370, t := 806585, hrt := by decide, hc1 := Block88320.hc11141013, hpExp := Block88320.hpExp1141013, ht := by decide },
  { original := ⟨88542, by norm_num⟩, p := 1141013, hp := Block88320.hp1141013, r := 623010, t := 770720, hrt := by decide, hc1 := Block88320.hc11141013, hpExp := Block88320.hpExp1141013, ht := by decide },
  { original := ⟨88543, by norm_num⟩, p := 1141013, hp := Block88320.hp1141013, r := 995905, t := 704721, hrt := by decide, hc1 := Block88320.hc11141013, hpExp := Block88320.hpExp1141013, ht := by decide },
  { original := ⟨88544, by norm_num⟩, p := 1141033, hp := Block88320.hp1141033, r := 273562, t := 418010, hrt := by decide, hc1 := Block88320.hc11141033, hpExp := Block88320.hpExp1141033, ht := by decide },
  { original := ⟨88545, by norm_num⟩, p := 1141039, hp := Block88320.hp1141039, r := 753481, t := 374454, hrt := by decide, hc1 := Block88320.hc11141039, hpExp := Block88320.hpExp1141039, ht := by decide },
  { original := ⟨88546, by norm_num⟩, p := 1141061, hp := Block88320.hp1141061, r := 479390, t := 772426, hrt := by decide, hc1 := Block88320.hc11141061, hpExp := Block88320.hpExp1141061, ht := by decide },
  { original := ⟨88547, by norm_num⟩, p := 1141081, hp := Block88320.hp1141081, r := 620481, t := 595059, hrt := by decide, hc1 := Block88320.hc11141081, hpExp := Block88320.hpExp1141081, ht := by decide },
  { original := ⟨88548, by norm_num⟩, p := 1141093, hp := Block88320.hp1141093, r := 511132, t := 813999, hrt := by decide, hc1 := Block88320.hc11141093, hpExp := Block88320.hpExp1141093, ht := by decide },
  { original := ⟨88549, by norm_num⟩, p := 1141097, hp := Block88320.hp1141097, r := 359143, t := 1114363, hrt := by decide, hc1 := Block88320.hc11141097, hpExp := Block88320.hpExp1141097, ht := by decide },
  { original := ⟨88550, by norm_num⟩, p := 1141109, hp := Block88320.hp1141109, r := 853348, t := 298936, hrt := by decide, hc1 := Block88320.hc11141109, hpExp := Block88320.hpExp1141109, ht := by decide },
  { original := ⟨88551, by norm_num⟩, p := 1141229, hp := Block88320.hp1141229, r := 22866, t := 776301, hrt := by decide, hc1 := Block88320.hc11141229, hpExp := Block88320.hpExp1141229, ht := by decide },
  { original := ⟨88552, by norm_num⟩, p := 1141241, hp := Block88320.hp1141241, r := 751120, t := 982998, hrt := by decide, hc1 := Block88320.hc11141241, hpExp := Block88320.hpExp1141241, ht := by decide },
  { original := ⟨88553, by norm_num⟩, p := 1141243, hp := Block88320.hp1141243, r := 1071746, t := 153057, hrt := by decide, hc1 := Block88320.hc11141243, hpExp := Block88320.hpExp1141243, ht := by decide },
  { original := ⟨88554, by norm_num⟩, p := 1141271, hp := Block88320.hp1141271, r := 905184, t := 807469, hrt := by decide, hc1 := Block88320.hc11141271, hpExp := Block88320.hpExp1141271, ht := by decide },
  { original := ⟨88555, by norm_num⟩, p := 1141289, hp := Block88320.hp1141289, r := 690773, t := 58442, hrt := by decide, hc1 := Block88320.hc11141289, hpExp := Block88320.hpExp1141289, ht := by decide },
  { original := ⟨88556, by norm_num⟩, p := 1141303, hp := Block88320.hp1141303, r := 446941, t := 112067, hrt := by decide, hc1 := Block88320.hc11141303, hpExp := Block88320.hpExp1141303, ht := by decide },
  { original := ⟨88557, by norm_num⟩, p := 1141303, hp := Block88320.hp1141303, r := 593940, t := 299489, hrt := by decide, hc1 := Block88320.hc11141303, hpExp := Block88320.hpExp1141303, ht := by decide },
  { original := ⟨88558, by norm_num⟩, p := 1141303, hp := Block88320.hp1141303, r := 777714, t := 729747, hrt := by decide, hc1 := Block88320.hc11141303, hpExp := Block88320.hpExp1141303, ht := by decide },
  { original := ⟨88559, by norm_num⟩, p := 1141319, hp := Block88320.hp1141319, r := 106053, t := 343670, hrt := by decide, hc1 := Block88320.hc11141319, hpExp := Block88320.hpExp1141319, ht := by decide },
  { original := ⟨88560, by norm_num⟩, p := 1141321, hp := Block88320.hp1141321, r := 372950, t := 1088614, hrt := by decide, hc1 := Block88320.hc11141321, hpExp := Block88320.hpExp1141321, ht := by decide },
  { original := ⟨88561, by norm_num⟩, p := 1141381, hp := Block88320.hp1141381, r := 722390, t := 977974, hrt := by decide, hc1 := Block88320.hc11141381, hpExp := Block88320.hpExp1141381, ht := by decide },
  { original := ⟨88562, by norm_num⟩, p := 1141391, hp := Block88320.hp1141391, r := 106352, t := 512252, hrt := by decide, hc1 := Block88320.hc11141391, hpExp := Block88320.hpExp1141391, ht := by decide },
  { original := ⟨88563, by norm_num⟩, p := 1141417, hp := Block88320.hp1141417, r := 471116, t := 1100485, hrt := by decide, hc1 := Block88320.hc11141417, hpExp := Block88320.hpExp1141417, ht := by decide },
  { original := ⟨88564, by norm_num⟩, p := 1141423, hp := Block88320.hp1141423, r := 193012, t := 380046, hrt := by decide, hc1 := Block88320.hc11141423, hpExp := Block88320.hpExp1141423, ht := by decide },
  { original := ⟨88565, by norm_num⟩, p := 1141423, hp := Block88320.hp1141423, r := 544259, t := 1071757, hrt := by decide, hc1 := Block88320.hc11141423, hpExp := Block88320.hpExp1141423, ht := by decide },
  { original := ⟨88566, by norm_num⟩, p := 1141423, hp := Block88320.hp1141423, r := 661866, t := 831043, hrt := by decide, hc1 := Block88320.hc11141423, hpExp := Block88320.hpExp1141423, ht := by decide },
  { original := ⟨88567, by norm_num⟩, p := 1141447, hp := Block88320.hp1141447, r := 196574, t := 636536, hrt := by decide, hc1 := Block88320.hc11141447, hpExp := Block88320.hpExp1141447, ht := by decide },
  { original := ⟨88568, by norm_num⟩, p := 1141453, hp := Block88320.hp1141453, r := 870971, t := 92300, hrt := by decide, hc1 := Block88320.hc11141453, hpExp := Block88320.hpExp1141453, ht := by decide },
  { original := ⟨88569, by norm_num⟩, p := 1141477, hp := Block88320.hp1141477, r := 109867, t := 374964, hrt := by decide, hc1 := Block88320.hc11141477, hpExp := Block88320.hpExp1141477, ht := by decide },
  { original := ⟨88570, by norm_num⟩, p := 1141477, hp := Block88320.hp1141477, r := 1051369, t := 745395, hrt := by decide, hc1 := Block88320.hc11141477, hpExp := Block88320.hpExp1141477, ht := by decide },
  { original := ⟨88571, by norm_num⟩, p := 1141477, hp := Block88320.hp1141477, r := 1113821, t := 21118, hrt := by decide, hc1 := Block88320.hc11141477, hpExp := Block88320.hpExp1141477, ht := by decide },
  { original := ⟨88572, by norm_num⟩, p := 1141507, hp := Block88320.hp1141507, r := 169136, t := 261808, hrt := by decide, hc1 := Block88320.hc11141507, hpExp := Block88320.hpExp1141507, ht := by decide },
  { original := ⟨88573, by norm_num⟩, p := 1141531, hp := Block88320.hp1141531, r := 467388, t := 936075, hrt := by decide, hc1 := Block88320.hc11141531, hpExp := Block88320.hpExp1141531, ht := by decide },
  { original := ⟨88574, by norm_num⟩, p := 1141571, hp := Block88320.hp1141571, r := 897464, t := 827602, hrt := by decide, hc1 := Block88320.hc11141571, hpExp := Block88320.hpExp1141571, ht := by decide },
  { original := ⟨88575, by norm_num⟩, p := 1141571, hp := Block88320.hp1141571, r := 966288, t := 962775, hrt := by decide, hc1 := Block88320.hc11141571, hpExp := Block88320.hpExp1141571, ht := by decide },
  { original := ⟨88576, by norm_num⟩, p := 1141571, hp := Block88320.hp1141571, r := 1069334, t := 492765, hrt := by decide, hc1 := Block88320.hc11141571, hpExp := Block88320.hpExp1141571, ht := by decide },
  { original := ⟨88577, by norm_num⟩, p := 1141597, hp := Block88320.hp1141597, r := 133745, t := 471071, hrt := by decide, hc1 := Block88320.hc11141597, hpExp := Block88320.hpExp1141597, ht := by decide },
  { original := ⟨88578, by norm_num⟩, p := 1141597, hp := Block88320.hp1141597, r := 570897, t := 176413, hrt := by decide, hc1 := Block88320.hc11141597, hpExp := Block88320.hpExp1141597, ht := by decide },
  { original := ⟨88579, by norm_num⟩, p := 1141597, hp := Block88320.hp1141597, r := 1000973, t := 494113, hrt := by decide, hc1 := Block88320.hc11141597, hpExp := Block88320.hpExp1141597, ht := by decide },
  { original := ⟨88580, by norm_num⟩, p := 1141631, hp := Block88320.hp1141631, r := 204609, t := 1109585, hrt := by decide, hc1 := Block88320.hc11141631, hpExp := Block88320.hpExp1141631, ht := by decide },
  { original := ⟨88581, by norm_num⟩, p := 1141633, hp := Block88320.hp1141633, r := 311464, t := 319102, hrt := by decide, hc1 := Block88320.hc11141633, hpExp := Block88320.hpExp1141633, ht := by decide },
  { original := ⟨88582, by norm_num⟩, p := 1141633, hp := Block88320.hp1141633, r := 654327, t := 1087534, hrt := by decide, hc1 := Block88320.hc11141633, hpExp := Block88320.hpExp1141633, ht := by decide },
  { original := ⟨88583, by norm_num⟩, p := 1141633, hp := Block88320.hp1141633, r := 659075, t := 876630, hrt := by decide, hc1 := Block88320.hc11141633, hpExp := Block88320.hpExp1141633, ht := by decide },
  { original := ⟨88584, by norm_num⟩, p := 1141649, hp := Block88320.hp1141649, r := 997943, t := 240660, hrt := by decide, hc1 := Block88320.hc11141649, hpExp := Block88320.hpExp1141649, ht := by decide },
  { original := ⟨88585, by norm_num⟩, p := 1141661, hp := Block88320.hp1141661, r := 203875, t := 197015, hrt := by decide, hc1 := Block88320.hc11141661, hpExp := Block88320.hpExp1141661, ht := by decide },
  { original := ⟨88586, by norm_num⟩, p := 1141667, hp := Block88320.hp1141667, r := 507163, t := 981355, hrt := by decide, hc1 := Block88320.hc11141667, hpExp := Block88320.hpExp1141667, ht := by decide },
  { original := ⟨88587, by norm_num⟩, p := 1141667, hp := Block88320.hp1141667, r := 651067, t := 980743, hrt := by decide, hc1 := Block88320.hc11141667, hpExp := Block88320.hpExp1141667, ht := by decide },
  { original := ⟨88588, by norm_num⟩, p := 1141667, hp := Block88320.hp1141667, r := 973890, t := 321236, hrt := by decide, hc1 := Block88320.hc11141667, hpExp := Block88320.hpExp1141667, ht := by decide },
  { original := ⟨88589, by norm_num⟩, p := 1141717, hp := Block88320.hp1141717, r := 236148, t := 179076, hrt := by decide, hc1 := Block88320.hc11141717, hpExp := Block88320.hpExp1141717, ht := by decide },
  { original := ⟨88590, by norm_num⟩, p := 1141717, hp := Block88320.hp1141717, r := 278287, t := 121817, hrt := by decide, hc1 := Block88320.hc11141717, hpExp := Block88320.hpExp1141717, ht := by decide },
  { original := ⟨88591, by norm_num⟩, p := 1141717, hp := Block88320.hp1141717, r := 347648, t := 840824, hrt := by decide, hc1 := Block88320.hc11141717, hpExp := Block88320.hpExp1141717, ht := by decide },
  { original := ⟨88592, by norm_num⟩, p := 1141813, hp := Block88320.hp1141813, r := 9777, t := 51973, hrt := by decide, hc1 := Block88320.hc11141813, hpExp := Block88320.hpExp1141813, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime88320 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert88320 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert88320_original : CertSeq 88320 cert88320 := by intro i; fin_cases i <;> rfl

theorem cert88320_rawRoot (i : Fin 256) : rawEval (cert88320 i).p (cert88320 i).r = 0 := by
  exact cert_rawRoot (cert88320 i)

@[simp] theorem prime88320_absNorm (i : Fin 256) :
    (prime88320 i).asIdeal.absNorm = (cert88320 i).p := by
  simp [prime88320]

@[simp] theorem prime88320_inertiaDeg (i : Fin 256) :
    (prime88320 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime88320]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert88320_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert88320_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime88320_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime88320_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
