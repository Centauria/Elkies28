import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block69120
theorem hp872567 : Nat.Prime 872567 := by norm_num
theorem hc1872567 : (K28Cubic.c1 : ZMod 872567) ≠ 0 := by decide
theorem hpExp872567 : ¬ 872567 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 872567 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp872609 : Nat.Prime 872609 := by norm_num
theorem hc1872609 : (K28Cubic.c1 : ZMod 872609) ≠ 0 := by decide
theorem hpExp872609 : ¬ 872609 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 872609 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp872657 : Nat.Prime 872657 := by norm_num
theorem hc1872657 : (K28Cubic.c1 : ZMod 872657) ≠ 0 := by decide
theorem hpExp872657 : ¬ 872657 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 872657 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp872659 : Nat.Prime 872659 := by norm_num
theorem hc1872659 : (K28Cubic.c1 : ZMod 872659) ≠ 0 := by decide
theorem hpExp872659 : ¬ 872659 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 872659 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp872731 : Nat.Prime 872731 := by norm_num
theorem hc1872731 : (K28Cubic.c1 : ZMod 872731) ≠ 0 := by decide
theorem hpExp872731 : ¬ 872731 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 872731 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp872747 : Nat.Prime 872747 := by norm_num
theorem hc1872747 : (K28Cubic.c1 : ZMod 872747) ≠ 0 := by decide
theorem hpExp872747 : ¬ 872747 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 872747 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp872749 : Nat.Prime 872749 := by norm_num
theorem hc1872749 : (K28Cubic.c1 : ZMod 872749) ≠ 0 := by decide
theorem hpExp872749 : ¬ 872749 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 872749 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp872863 : Nat.Prime 872863 := by norm_num
theorem hc1872863 : (K28Cubic.c1 : ZMod 872863) ≠ 0 := by decide
theorem hpExp872863 : ¬ 872863 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 872863 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp872923 : Nat.Prime 872923 := by norm_num
theorem hc1872923 : (K28Cubic.c1 : ZMod 872923) ≠ 0 := by decide
theorem hpExp872923 : ¬ 872923 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 872923 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp872951 : Nat.Prime 872951 := by norm_num
theorem hc1872951 : (K28Cubic.c1 : ZMod 872951) ≠ 0 := by decide
theorem hpExp872951 : ¬ 872951 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 872951 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp872953 : Nat.Prime 872953 := by norm_num
theorem hc1872953 : (K28Cubic.c1 : ZMod 872953) ≠ 0 := by decide
theorem hpExp872953 : ¬ 872953 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 872953 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp873017 : Nat.Prime 873017 := by norm_num
theorem hc1873017 : (K28Cubic.c1 : ZMod 873017) ≠ 0 := by decide
theorem hpExp873017 : ¬ 873017 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 873017 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp873043 : Nat.Prime 873043 := by norm_num
theorem hc1873043 : (K28Cubic.c1 : ZMod 873043) ≠ 0 := by decide
theorem hpExp873043 : ¬ 873043 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 873043 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp873049 : Nat.Prime 873049 := by norm_num
theorem hc1873049 : (K28Cubic.c1 : ZMod 873049) ≠ 0 := by decide
theorem hpExp873049 : ¬ 873049 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 873049 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp873083 : Nat.Prime 873083 := by norm_num
theorem hc1873083 : (K28Cubic.c1 : ZMod 873083) ≠ 0 := by decide
theorem hpExp873083 : ¬ 873083 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 873083 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp873091 : Nat.Prime 873091 := by norm_num
theorem hc1873091 : (K28Cubic.c1 : ZMod 873091) ≠ 0 := by decide
theorem hpExp873091 : ¬ 873091 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 873091 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp873109 : Nat.Prime 873109 := by norm_num
theorem hc1873109 : (K28Cubic.c1 : ZMod 873109) ≠ 0 := by decide
theorem hpExp873109 : ¬ 873109 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 873109 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp873113 : Nat.Prime 873113 := by norm_num
theorem hc1873113 : (K28Cubic.c1 : ZMod 873113) ≠ 0 := by decide
theorem hpExp873113 : ¬ 873113 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 873113 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp873121 : Nat.Prime 873121 := by norm_num
theorem hc1873121 : (K28Cubic.c1 : ZMod 873121) ≠ 0 := by decide
theorem hpExp873121 : ¬ 873121 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 873121 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp873157 : Nat.Prime 873157 := by norm_num
theorem hc1873157 : (K28Cubic.c1 : ZMod 873157) ≠ 0 := by decide
theorem hpExp873157 : ¬ 873157 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 873157 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp873209 : Nat.Prime 873209 := by norm_num
theorem hc1873209 : (K28Cubic.c1 : ZMod 873209) ≠ 0 := by decide
theorem hpExp873209 : ¬ 873209 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 873209 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp873247 : Nat.Prime 873247 := by norm_num
theorem hc1873247 : (K28Cubic.c1 : ZMod 873247) ≠ 0 := by decide
theorem hpExp873247 : ¬ 873247 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 873247 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp873251 : Nat.Prime 873251 := by norm_num
theorem hc1873251 : (K28Cubic.c1 : ZMod 873251) ≠ 0 := by decide
theorem hpExp873251 : ¬ 873251 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 873251 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp873263 : Nat.Prime 873263 := by norm_num
theorem hc1873263 : (K28Cubic.c1 : ZMod 873263) ≠ 0 := by decide
theorem hpExp873263 : ¬ 873263 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 873263 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp873293 : Nat.Prime 873293 := by norm_num
theorem hc1873293 : (K28Cubic.c1 : ZMod 873293) ≠ 0 := by decide
theorem hpExp873293 : ¬ 873293 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 873293 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp873317 : Nat.Prime 873317 := by norm_num
theorem hc1873317 : (K28Cubic.c1 : ZMod 873317) ≠ 0 := by decide
theorem hpExp873317 : ¬ 873317 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 873317 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp873331 : Nat.Prime 873331 := by norm_num
theorem hc1873331 : (K28Cubic.c1 : ZMod 873331) ≠ 0 := by decide
theorem hpExp873331 : ¬ 873331 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 873331 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp873343 : Nat.Prime 873343 := by norm_num
theorem hc1873343 : (K28Cubic.c1 : ZMod 873343) ≠ 0 := by decide
theorem hpExp873343 : ¬ 873343 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 873343 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp873359 : Nat.Prime 873359 := by norm_num
theorem hc1873359 : (K28Cubic.c1 : ZMod 873359) ≠ 0 := by decide
theorem hpExp873359 : ¬ 873359 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 873359 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp873403 : Nat.Prime 873403 := by norm_num
theorem hc1873403 : (K28Cubic.c1 : ZMod 873403) ≠ 0 := by decide
theorem hpExp873403 : ¬ 873403 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 873403 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp873437 : Nat.Prime 873437 := by norm_num
theorem hc1873437 : (K28Cubic.c1 : ZMod 873437) ≠ 0 := by decide
theorem hpExp873437 : ¬ 873437 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 873437 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp873463 : Nat.Prime 873463 := by norm_num
theorem hc1873463 : (K28Cubic.c1 : ZMod 873463) ≠ 0 := by decide
theorem hpExp873463 : ¬ 873463 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 873463 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp873497 : Nat.Prime 873497 := by norm_num
theorem hc1873497 : (K28Cubic.c1 : ZMod 873497) ≠ 0 := by decide
theorem hpExp873497 : ¬ 873497 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 873497 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp873527 : Nat.Prime 873527 := by norm_num
theorem hc1873527 : (K28Cubic.c1 : ZMod 873527) ≠ 0 := by decide
theorem hpExp873527 : ¬ 873527 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 873527 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp873541 : Nat.Prime 873541 := by norm_num
theorem hc1873541 : (K28Cubic.c1 : ZMod 873541) ≠ 0 := by decide
theorem hpExp873541 : ¬ 873541 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 873541 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp873553 : Nat.Prime 873553 := by norm_num
theorem hc1873553 : (K28Cubic.c1 : ZMod 873553) ≠ 0 := by decide
theorem hpExp873553 : ¬ 873553 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 873553 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp873571 : Nat.Prime 873571 := by norm_num
theorem hc1873571 : (K28Cubic.c1 : ZMod 873571) ≠ 0 := by decide
theorem hpExp873571 : ¬ 873571 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 873571 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp873617 : Nat.Prime 873617 := by norm_num
theorem hc1873617 : (K28Cubic.c1 : ZMod 873617) ≠ 0 := by decide
theorem hpExp873617 : ¬ 873617 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 873617 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp873641 : Nat.Prime 873641 := by norm_num
theorem hc1873641 : (K28Cubic.c1 : ZMod 873641) ≠ 0 := by decide
theorem hpExp873641 : ¬ 873641 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 873641 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp873643 : Nat.Prime 873643 := by norm_num
theorem hc1873643 : (K28Cubic.c1 : ZMod 873643) ≠ 0 := by decide
theorem hpExp873643 : ¬ 873643 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 873643 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp873659 : Nat.Prime 873659 := by norm_num
theorem hc1873659 : (K28Cubic.c1 : ZMod 873659) ≠ 0 := by decide
theorem hpExp873659 : ¬ 873659 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 873659 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp873671 : Nat.Prime 873671 := by norm_num
theorem hc1873671 : (K28Cubic.c1 : ZMod 873671) ≠ 0 := by decide
theorem hpExp873671 : ¬ 873671 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 873671 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp873709 : Nat.Prime 873709 := by norm_num
theorem hc1873709 : (K28Cubic.c1 : ZMod 873709) ≠ 0 := by decide
theorem hpExp873709 : ¬ 873709 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 873709 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp873721 : Nat.Prime 873721 := by norm_num
theorem hc1873721 : (K28Cubic.c1 : ZMod 873721) ≠ 0 := by decide
theorem hpExp873721 : ¬ 873721 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 873721 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp873727 : Nat.Prime 873727 := by norm_num
theorem hc1873727 : (K28Cubic.c1 : ZMod 873727) ≠ 0 := by decide
theorem hpExp873727 : ¬ 873727 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 873727 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp873739 : Nat.Prime 873739 := by norm_num
theorem hc1873739 : (K28Cubic.c1 : ZMod 873739) ≠ 0 := by decide
theorem hpExp873739 : ¬ 873739 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 873739 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp873767 : Nat.Prime 873767 := by norm_num
theorem hc1873767 : (K28Cubic.c1 : ZMod 873767) ≠ 0 := by decide
theorem hpExp873767 : ¬ 873767 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 873767 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp873773 : Nat.Prime 873773 := by norm_num
theorem hc1873773 : (K28Cubic.c1 : ZMod 873773) ≠ 0 := by decide
theorem hpExp873773 : ¬ 873773 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 873773 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp873781 : Nat.Prime 873781 := by norm_num
theorem hc1873781 : (K28Cubic.c1 : ZMod 873781) ≠ 0 := by decide
theorem hpExp873781 : ¬ 873781 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 873781 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp873863 : Nat.Prime 873863 := by norm_num
theorem hc1873863 : (K28Cubic.c1 : ZMod 873863) ≠ 0 := by decide
theorem hpExp873863 : ¬ 873863 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 873863 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp873877 : Nat.Prime 873877 := by norm_num
theorem hc1873877 : (K28Cubic.c1 : ZMod 873877) ≠ 0 := by decide
theorem hpExp873877 : ¬ 873877 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 873877 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp873959 : Nat.Prime 873959 := by norm_num
theorem hc1873959 : (K28Cubic.c1 : ZMod 873959) ≠ 0 := by decide
theorem hpExp873959 : ¬ 873959 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 873959 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp873979 : Nat.Prime 873979 := by norm_num
theorem hc1873979 : (K28Cubic.c1 : ZMod 873979) ≠ 0 := by decide
theorem hpExp873979 : ¬ 873979 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 873979 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp873989 : Nat.Prime 873989 := by norm_num
theorem hc1873989 : (K28Cubic.c1 : ZMod 873989) ≠ 0 := by decide
theorem hpExp873989 : ¬ 873989 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 873989 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp874001 : Nat.Prime 874001 := by norm_num
theorem hc1874001 : (K28Cubic.c1 : ZMod 874001) ≠ 0 := by decide
theorem hpExp874001 : ¬ 874001 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 874001 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp874009 : Nat.Prime 874009 := by norm_num
theorem hc1874009 : (K28Cubic.c1 : ZMod 874009) ≠ 0 := by decide
theorem hpExp874009 : ¬ 874009 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 874009 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp874091 : Nat.Prime 874091 := by norm_num
theorem hc1874091 : (K28Cubic.c1 : ZMod 874091) ≠ 0 := by decide
theorem hpExp874091 : ¬ 874091 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 874091 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp874099 : Nat.Prime 874099 := by norm_num
theorem hc1874099 : (K28Cubic.c1 : ZMod 874099) ≠ 0 := by decide
theorem hpExp874099 : ¬ 874099 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 874099 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp874103 : Nat.Prime 874103 := by norm_num
theorem hc1874103 : (K28Cubic.c1 : ZMod 874103) ≠ 0 := by decide
theorem hpExp874103 : ¬ 874103 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 874103 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp874109 : Nat.Prime 874109 := by norm_num
theorem hc1874109 : (K28Cubic.c1 : ZMod 874109) ≠ 0 := by decide
theorem hpExp874109 : ¬ 874109 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 874109 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp874117 : Nat.Prime 874117 := by norm_num
theorem hc1874117 : (K28Cubic.c1 : ZMod 874117) ≠ 0 := by decide
theorem hpExp874117 : ¬ 874117 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 874117 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp874121 : Nat.Prime 874121 := by norm_num
theorem hc1874121 : (K28Cubic.c1 : ZMod 874121) ≠ 0 := by decide
theorem hpExp874121 : ¬ 874121 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 874121 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp874127 : Nat.Prime 874127 := by norm_num
theorem hc1874127 : (K28Cubic.c1 : ZMod 874127) ≠ 0 := by decide
theorem hpExp874127 : ¬ 874127 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 874127 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp874151 : Nat.Prime 874151 := by norm_num
theorem hc1874151 : (K28Cubic.c1 : ZMod 874151) ≠ 0 := by decide
theorem hpExp874151 : ¬ 874151 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 874151 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp874217 : Nat.Prime 874217 := by norm_num
theorem hc1874217 : (K28Cubic.c1 : ZMod 874217) ≠ 0 := by decide
theorem hpExp874217 : ¬ 874217 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 874217 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp874229 : Nat.Prime 874229 := by norm_num
theorem hc1874229 : (K28Cubic.c1 : ZMod 874229) ≠ 0 := by decide
theorem hpExp874229 : ¬ 874229 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 874229 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp874249 : Nat.Prime 874249 := by norm_num
theorem hc1874249 : (K28Cubic.c1 : ZMod 874249) ≠ 0 := by decide
theorem hpExp874249 : ¬ 874249 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 874249 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp874267 : Nat.Prime 874267 := by norm_num
theorem hc1874267 : (K28Cubic.c1 : ZMod 874267) ≠ 0 := by decide
theorem hpExp874267 : ¬ 874267 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 874267 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp874271 : Nat.Prime 874271 := by norm_num
theorem hc1874271 : (K28Cubic.c1 : ZMod 874271) ≠ 0 := by decide
theorem hpExp874271 : ¬ 874271 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 874271 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp874277 : Nat.Prime 874277 := by norm_num
theorem hc1874277 : (K28Cubic.c1 : ZMod 874277) ≠ 0 := by decide
theorem hpExp874277 : ¬ 874277 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 874277 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp874301 : Nat.Prime 874301 := by norm_num
theorem hc1874301 : (K28Cubic.c1 : ZMod 874301) ≠ 0 := by decide
theorem hpExp874301 : ¬ 874301 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 874301 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp874303 : Nat.Prime 874303 := by norm_num
theorem hc1874303 : (K28Cubic.c1 : ZMod 874303) ≠ 0 := by decide
theorem hpExp874303 : ¬ 874303 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 874303 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp874331 : Nat.Prime 874331 := by norm_num
theorem hc1874331 : (K28Cubic.c1 : ZMod 874331) ≠ 0 := by decide
theorem hpExp874331 : ¬ 874331 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 874331 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp874337 : Nat.Prime 874337 := by norm_num
theorem hc1874337 : (K28Cubic.c1 : ZMod 874337) ≠ 0 := by decide
theorem hpExp874337 : ¬ 874337 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 874337 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp874343 : Nat.Prime 874343 := by norm_num
theorem hc1874343 : (K28Cubic.c1 : ZMod 874343) ≠ 0 := by decide
theorem hpExp874343 : ¬ 874343 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 874343 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp874351 : Nat.Prime 874351 := by norm_num
theorem hc1874351 : (K28Cubic.c1 : ZMod 874351) ≠ 0 := by decide
theorem hpExp874351 : ¬ 874351 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 874351 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp874427 : Nat.Prime 874427 := by norm_num
theorem hc1874427 : (K28Cubic.c1 : ZMod 874427) ≠ 0 := by decide
theorem hpExp874427 : ¬ 874427 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 874427 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp874457 : Nat.Prime 874457 := by norm_num
theorem hc1874457 : (K28Cubic.c1 : ZMod 874457) ≠ 0 := by decide
theorem hpExp874457 : ¬ 874457 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 874457 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp874459 : Nat.Prime 874459 := by norm_num
theorem hc1874459 : (K28Cubic.c1 : ZMod 874459) ≠ 0 := by decide
theorem hpExp874459 : ¬ 874459 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 874459 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp874477 : Nat.Prime 874477 := by norm_num
theorem hc1874477 : (K28Cubic.c1 : ZMod 874477) ≠ 0 := by decide
theorem hpExp874477 : ¬ 874477 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 874477 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp874487 : Nat.Prime 874487 := by norm_num
theorem hc1874487 : (K28Cubic.c1 : ZMod 874487) ≠ 0 := by decide
theorem hpExp874487 : ¬ 874487 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 874487 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp874537 : Nat.Prime 874537 := by norm_num
theorem hc1874537 : (K28Cubic.c1 : ZMod 874537) ≠ 0 := by decide
theorem hpExp874537 : ¬ 874537 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 874537 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp874583 : Nat.Prime 874583 := by norm_num
theorem hc1874583 : (K28Cubic.c1 : ZMod 874583) ≠ 0 := by decide
theorem hpExp874583 : ¬ 874583 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 874583 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp874597 : Nat.Prime 874597 := by norm_num
theorem hc1874597 : (K28Cubic.c1 : ZMod 874597) ≠ 0 := by decide
theorem hpExp874597 : ¬ 874597 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 874597 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp874637 : Nat.Prime 874637 := by norm_num
theorem hc1874637 : (K28Cubic.c1 : ZMod 874637) ≠ 0 := by decide
theorem hpExp874637 : ¬ 874637 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 874637 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp874639 : Nat.Prime 874639 := by norm_num
theorem hc1874639 : (K28Cubic.c1 : ZMod 874639) ≠ 0 := by decide
theorem hpExp874639 : ¬ 874639 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 874639 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp874651 : Nat.Prime 874651 := by norm_num
theorem hc1874651 : (K28Cubic.c1 : ZMod 874651) ≠ 0 := by decide
theorem hpExp874651 : ¬ 874651 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 874651 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp874673 : Nat.Prime 874673 := by norm_num
theorem hc1874673 : (K28Cubic.c1 : ZMod 874673) ≠ 0 := by decide
theorem hpExp874673 : ¬ 874673 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 874673 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp874681 : Nat.Prime 874681 := by norm_num
theorem hc1874681 : (K28Cubic.c1 : ZMod 874681) ≠ 0 := by decide
theorem hpExp874681 : ¬ 874681 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 874681 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp874693 : Nat.Prime 874693 := by norm_num
theorem hc1874693 : (K28Cubic.c1 : ZMod 874693) ≠ 0 := by decide
theorem hpExp874693 : ¬ 874693 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 874693 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp874739 : Nat.Prime 874739 := by norm_num
theorem hc1874739 : (K28Cubic.c1 : ZMod 874739) ≠ 0 := by decide
theorem hpExp874739 : ¬ 874739 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 874739 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp874763 : Nat.Prime 874763 := by norm_num
theorem hc1874763 : (K28Cubic.c1 : ZMod 874763) ≠ 0 := by decide
theorem hpExp874763 : ¬ 874763 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 874763 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp874771 : Nat.Prime 874771 := by norm_num
theorem hc1874771 : (K28Cubic.c1 : ZMod 874771) ≠ 0 := by decide
theorem hpExp874771 : ¬ 874771 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 874771 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp874799 : Nat.Prime 874799 := by norm_num
theorem hc1874799 : (K28Cubic.c1 : ZMod 874799) ≠ 0 := by decide
theorem hpExp874799 : ¬ 874799 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 874799 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp874807 : Nat.Prime 874807 := by norm_num
theorem hc1874807 : (K28Cubic.c1 : ZMod 874807) ≠ 0 := by decide
theorem hpExp874807 : ¬ 874807 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 874807 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp874813 : Nat.Prime 874813 := by norm_num
theorem hc1874813 : (K28Cubic.c1 : ZMod 874813) ≠ 0 := by decide
theorem hpExp874813 : ¬ 874813 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 874813 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp874873 : Nat.Prime 874873 := by norm_num
theorem hc1874873 : (K28Cubic.c1 : ZMod 874873) ≠ 0 := by decide
theorem hpExp874873 : ¬ 874873 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 874873 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp874879 : Nat.Prime 874879 := by norm_num
theorem hc1874879 : (K28Cubic.c1 : ZMod 874879) ≠ 0 := by decide
theorem hpExp874879 : ¬ 874879 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 874879 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp874889 : Nat.Prime 874889 := by norm_num
theorem hc1874889 : (K28Cubic.c1 : ZMod 874889) ≠ 0 := by decide
theorem hpExp874889 : ¬ 874889 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 874889 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp874891 : Nat.Prime 874891 := by norm_num
theorem hc1874891 : (K28Cubic.c1 : ZMod 874891) ≠ 0 := by decide
theorem hpExp874891 : ¬ 874891 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 874891 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp874957 : Nat.Prime 874957 := by norm_num
theorem hc1874957 : (K28Cubic.c1 : ZMod 874957) ≠ 0 := by decide
theorem hpExp874957 : ¬ 874957 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 874957 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp874967 : Nat.Prime 874967 := by norm_num
theorem hc1874967 : (K28Cubic.c1 : ZMod 874967) ≠ 0 := by decide
theorem hpExp874967 : ¬ 874967 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 874967 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp875107 : Nat.Prime 875107 := by norm_num
theorem hc1875107 : (K28Cubic.c1 : ZMod 875107) ≠ 0 := by decide
theorem hpExp875107 : ¬ 875107 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 875107 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp875113 : Nat.Prime 875113 := by norm_num
theorem hc1875113 : (K28Cubic.c1 : ZMod 875113) ≠ 0 := by decide
theorem hpExp875113 : ¬ 875113 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 875113 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp875141 : Nat.Prime 875141 := by norm_num
theorem hc1875141 : (K28Cubic.c1 : ZMod 875141) ≠ 0 := by decide
theorem hpExp875141 : ¬ 875141 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 875141 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp875183 : Nat.Prime 875183 := by norm_num
theorem hc1875183 : (K28Cubic.c1 : ZMod 875183) ≠ 0 := by decide
theorem hpExp875183 : ¬ 875183 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 875183 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp875201 : Nat.Prime 875201 := by norm_num
theorem hc1875201 : (K28Cubic.c1 : ZMod 875201) ≠ 0 := by decide
theorem hpExp875201 : ¬ 875201 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 875201 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp875209 : Nat.Prime 875209 := by norm_num
theorem hc1875209 : (K28Cubic.c1 : ZMod 875209) ≠ 0 := by decide
theorem hpExp875209 : ¬ 875209 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 875209 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp875213 : Nat.Prime 875213 := by norm_num
theorem hc1875213 : (K28Cubic.c1 : ZMod 875213) ≠ 0 := by decide
theorem hpExp875213 : ¬ 875213 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 875213 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp875233 : Nat.Prime 875233 := by norm_num
theorem hc1875233 : (K28Cubic.c1 : ZMod 875233) ≠ 0 := by decide
theorem hpExp875233 : ¬ 875233 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 875233 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp875239 : Nat.Prime 875239 := by norm_num
theorem hc1875239 : (K28Cubic.c1 : ZMod 875239) ≠ 0 := by decide
theorem hpExp875239 : ¬ 875239 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 875239 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp875243 : Nat.Prime 875243 := by norm_num
theorem hc1875243 : (K28Cubic.c1 : ZMod 875243) ≠ 0 := by decide
theorem hpExp875243 : ¬ 875243 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 875243 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp875261 : Nat.Prime 875261 := by norm_num
theorem hc1875261 : (K28Cubic.c1 : ZMod 875261) ≠ 0 := by decide
theorem hpExp875261 : ¬ 875261 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 875261 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp875263 : Nat.Prime 875263 := by norm_num
theorem hc1875263 : (K28Cubic.c1 : ZMod 875263) ≠ 0 := by decide
theorem hpExp875263 : ¬ 875263 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 875263 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp875323 : Nat.Prime 875323 := by norm_num
theorem hc1875323 : (K28Cubic.c1 : ZMod 875323) ≠ 0 := by decide
theorem hpExp875323 : ¬ 875323 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 875323 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp875327 : Nat.Prime 875327 := by norm_num
theorem hc1875327 : (K28Cubic.c1 : ZMod 875327) ≠ 0 := by decide
theorem hpExp875327 : ¬ 875327 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 875327 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp875333 : Nat.Prime 875333 := by norm_num
theorem hc1875333 : (K28Cubic.c1 : ZMod 875333) ≠ 0 := by decide
theorem hpExp875333 : ¬ 875333 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 875333 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp875363 : Nat.Prime 875363 := by norm_num
theorem hc1875363 : (K28Cubic.c1 : ZMod 875363) ≠ 0 := by decide
theorem hpExp875363 : ¬ 875363 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 875363 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp875377 : Nat.Prime 875377 := by norm_num
theorem hc1875377 : (K28Cubic.c1 : ZMod 875377) ≠ 0 := by decide
theorem hpExp875377 : ¬ 875377 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 875377 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp875389 : Nat.Prime 875389 := by norm_num
theorem hc1875389 : (K28Cubic.c1 : ZMod 875389) ≠ 0 := by decide
theorem hpExp875389 : ¬ 875389 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 875389 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp875393 : Nat.Prime 875393 := by norm_num
theorem hc1875393 : (K28Cubic.c1 : ZMod 875393) ≠ 0 := by decide
theorem hpExp875393 : ¬ 875393 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 875393 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp875417 : Nat.Prime 875417 := by norm_num
theorem hc1875417 : (K28Cubic.c1 : ZMod 875417) ≠ 0 := by decide
theorem hpExp875417 : ¬ 875417 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 875417 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp875419 : Nat.Prime 875419 := by norm_num
theorem hc1875419 : (K28Cubic.c1 : ZMod 875419) ≠ 0 := by decide
theorem hpExp875419 : ¬ 875419 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 875419 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp875429 : Nat.Prime 875429 := by norm_num
theorem hc1875429 : (K28Cubic.c1 : ZMod 875429) ≠ 0 := by decide
theorem hpExp875429 : ¬ 875429 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 875429 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp875443 : Nat.Prime 875443 := by norm_num
theorem hc1875443 : (K28Cubic.c1 : ZMod 875443) ≠ 0 := by decide
theorem hpExp875443 : ¬ 875443 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 875443 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp875447 : Nat.Prime 875447 := by norm_num
theorem hc1875447 : (K28Cubic.c1 : ZMod 875447) ≠ 0 := by decide
theorem hpExp875447 : ¬ 875447 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 875447 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp875477 : Nat.Prime 875477 := by norm_num
theorem hc1875477 : (K28Cubic.c1 : ZMod 875477) ≠ 0 := by decide
theorem hpExp875477 : ¬ 875477 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 875477 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp875503 : Nat.Prime 875503 := by norm_num
theorem hc1875503 : (K28Cubic.c1 : ZMod 875503) ≠ 0 := by decide
theorem hpExp875503 : ¬ 875503 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 875503 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp875509 : Nat.Prime 875509 := by norm_num
theorem hc1875509 : (K28Cubic.c1 : ZMod 875509) ≠ 0 := by decide
theorem hpExp875509 : ¬ 875509 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 875509 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp875543 : Nat.Prime 875543 := by norm_num
theorem hc1875543 : (K28Cubic.c1 : ZMod 875543) ≠ 0 := by decide
theorem hpExp875543 : ¬ 875543 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 875543 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp875579 : Nat.Prime 875579 := by norm_num
theorem hc1875579 : (K28Cubic.c1 : ZMod 875579) ≠ 0 := by decide
theorem hpExp875579 : ¬ 875579 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 875579 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp875591 : Nat.Prime 875591 := by norm_num
theorem hc1875591 : (K28Cubic.c1 : ZMod 875591) ≠ 0 := by decide
theorem hpExp875591 : ¬ 875591 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 875591 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp875621 : Nat.Prime 875621 := by norm_num
theorem hc1875621 : (K28Cubic.c1 : ZMod 875621) ≠ 0 := by decide
theorem hpExp875621 : ¬ 875621 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 875621 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp875629 : Nat.Prime 875629 := by norm_num
theorem hc1875629 : (K28Cubic.c1 : ZMod 875629) ≠ 0 := by decide
theorem hpExp875629 : ¬ 875629 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 875629 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp875647 : Nat.Prime 875647 := by norm_num
theorem hc1875647 : (K28Cubic.c1 : ZMod 875647) ≠ 0 := by decide
theorem hpExp875647 : ¬ 875647 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 875647 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp875659 : Nat.Prime 875659 := by norm_num
theorem hc1875659 : (K28Cubic.c1 : ZMod 875659) ≠ 0 := by decide
theorem hpExp875659 : ¬ 875659 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 875659 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp875681 : Nat.Prime 875681 := by norm_num
theorem hc1875681 : (K28Cubic.c1 : ZMod 875681) ≠ 0 := by decide
theorem hpExp875681 : ¬ 875681 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 875681 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp875711 : Nat.Prime 875711 := by norm_num
theorem hc1875711 : (K28Cubic.c1 : ZMod 875711) ≠ 0 := by decide
theorem hpExp875711 : ¬ 875711 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 875711 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp875731 : Nat.Prime 875731 := by norm_num
theorem hc1875731 : (K28Cubic.c1 : ZMod 875731) ≠ 0 := by decide
theorem hpExp875731 : ¬ 875731 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 875731 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp875741 : Nat.Prime 875741 := by norm_num
theorem hc1875741 : (K28Cubic.c1 : ZMod 875741) ≠ 0 := by decide
theorem hpExp875741 : ¬ 875741 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 875741 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp875759 : Nat.Prime 875759 := by norm_num
theorem hc1875759 : (K28Cubic.c1 : ZMod 875759) ≠ 0 := by decide
theorem hpExp875759 : ¬ 875759 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 875759 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp875761 : Nat.Prime 875761 := by norm_num
theorem hc1875761 : (K28Cubic.c1 : ZMod 875761) ≠ 0 := by decide
theorem hpExp875761 : ¬ 875761 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 875761 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp875779 : Nat.Prime 875779 := by norm_num
theorem hc1875779 : (K28Cubic.c1 : ZMod 875779) ≠ 0 := by decide
theorem hpExp875779 : ¬ 875779 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 875779 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp875783 : Nat.Prime 875783 := by norm_num
theorem hc1875783 : (K28Cubic.c1 : ZMod 875783) ≠ 0 := by decide
theorem hpExp875783 : ¬ 875783 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 875783 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp875821 : Nat.Prime 875821 := by norm_num
theorem hc1875821 : (K28Cubic.c1 : ZMod 875821) ≠ 0 := by decide
theorem hpExp875821 : ¬ 875821 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 875821 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp875837 : Nat.Prime 875837 := by norm_num
theorem hc1875837 : (K28Cubic.c1 : ZMod 875837) ≠ 0 := by decide
theorem hpExp875837 : ¬ 875837 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 875837 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp875851 : Nat.Prime 875851 := by norm_num
theorem hc1875851 : (K28Cubic.c1 : ZMod 875851) ≠ 0 := by decide
theorem hpExp875851 : ¬ 875851 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 875851 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp875893 : Nat.Prime 875893 := by norm_num
theorem hc1875893 : (K28Cubic.c1 : ZMod 875893) ≠ 0 := by decide
theorem hpExp875893 : ¬ 875893 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 875893 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp875923 : Nat.Prime 875923 := by norm_num
theorem hc1875923 : (K28Cubic.c1 : ZMod 875923) ≠ 0 := by decide
theorem hpExp875923 : ¬ 875923 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 875923 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp875929 : Nat.Prime 875929 := by norm_num
theorem hc1875929 : (K28Cubic.c1 : ZMod 875929) ≠ 0 := by decide
theorem hpExp875929 : ¬ 875929 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 875929 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp875933 : Nat.Prime 875933 := by norm_num
theorem hc1875933 : (K28Cubic.c1 : ZMod 875933) ≠ 0 := by decide
theorem hpExp875933 : ¬ 875933 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 875933 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp875947 : Nat.Prime 875947 := by norm_num
theorem hc1875947 : (K28Cubic.c1 : ZMod 875947) ≠ 0 := by decide
theorem hpExp875947 : ¬ 875947 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 875947 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp875969 : Nat.Prime 875969 := by norm_num
theorem hc1875969 : (K28Cubic.c1 : ZMod 875969) ≠ 0 := by decide
theorem hpExp875969 : ¬ 875969 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 875969 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp875981 : Nat.Prime 875981 := by norm_num
theorem hc1875981 : (K28Cubic.c1 : ZMod 875981) ≠ 0 := by decide
theorem hpExp875981 : ¬ 875981 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 875981 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp876011 : Nat.Prime 876011 := by norm_num
theorem hc1876011 : (K28Cubic.c1 : ZMod 876011) ≠ 0 := by decide
theorem hpExp876011 : ¬ 876011 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 876011 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp876013 : Nat.Prime 876013 := by norm_num
theorem hc1876013 : (K28Cubic.c1 : ZMod 876013) ≠ 0 := by decide
theorem hpExp876013 : ¬ 876013 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 876013 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp876067 : Nat.Prime 876067 := by norm_num
theorem hc1876067 : (K28Cubic.c1 : ZMod 876067) ≠ 0 := by decide
theorem hpExp876067 : ¬ 876067 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 876067 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp876077 : Nat.Prime 876077 := by norm_num
theorem hc1876077 : (K28Cubic.c1 : ZMod 876077) ≠ 0 := by decide
theorem hpExp876077 : ¬ 876077 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 876077 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp876079 : Nat.Prime 876079 := by norm_num
theorem hc1876079 : (K28Cubic.c1 : ZMod 876079) ≠ 0 := by decide
theorem hpExp876079 : ¬ 876079 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 876079 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp876103 : Nat.Prime 876103 := by norm_num
theorem hc1876103 : (K28Cubic.c1 : ZMod 876103) ≠ 0 := by decide
theorem hpExp876103 : ¬ 876103 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 876103 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp876107 : Nat.Prime 876107 := by norm_num
theorem hc1876107 : (K28Cubic.c1 : ZMod 876107) ≠ 0 := by decide
theorem hpExp876107 : ¬ 876107 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 876107 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp876121 : Nat.Prime 876121 := by norm_num
theorem hc1876121 : (K28Cubic.c1 : ZMod 876121) ≠ 0 := by decide
theorem hpExp876121 : ¬ 876121 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 876121 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp876149 : Nat.Prime 876149 := by norm_num
theorem hc1876149 : (K28Cubic.c1 : ZMod 876149) ≠ 0 := by decide
theorem hpExp876149 : ¬ 876149 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 876149 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp876199 : Nat.Prime 876199 := by norm_num
theorem hc1876199 : (K28Cubic.c1 : ZMod 876199) ≠ 0 := by decide
theorem hpExp876199 : ¬ 876199 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 876199 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp876203 : Nat.Prime 876203 := by norm_num
theorem hc1876203 : (K28Cubic.c1 : ZMod 876203) ≠ 0 := by decide
theorem hpExp876203 : ¬ 876203 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 876203 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp876229 : Nat.Prime 876229 := by norm_num
theorem hc1876229 : (K28Cubic.c1 : ZMod 876229) ≠ 0 := by decide
theorem hpExp876229 : ¬ 876229 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 876229 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp876233 : Nat.Prime 876233 := by norm_num
theorem hc1876233 : (K28Cubic.c1 : ZMod 876233) ≠ 0 := by decide
theorem hpExp876233 : ¬ 876233 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 876233 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp876263 : Nat.Prime 876263 := by norm_num
theorem hc1876263 : (K28Cubic.c1 : ZMod 876263) ≠ 0 := by decide
theorem hpExp876263 : ¬ 876263 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 876263 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp876287 : Nat.Prime 876287 := by norm_num
theorem hc1876287 : (K28Cubic.c1 : ZMod 876287) ≠ 0 := by decide
theorem hpExp876287 : ¬ 876287 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 876287 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp876301 : Nat.Prime 876301 := by norm_num
theorem hc1876301 : (K28Cubic.c1 : ZMod 876301) ≠ 0 := by decide
theorem hpExp876301 : ¬ 876301 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 876301 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block69120

/-- Raw-root certificates 69120 through 69375; original columns are stored explicitly. -/
def cert69120 : Fin 256 → RootCert := ![
  { original := ⟨69137, by norm_num⟩, p := 872567, hp := Block69120.hp872567, r := 80692, t := 40855, hrt := by decide, hc1 := Block69120.hc1872567, hpExp := Block69120.hpExp872567, ht := by decide },
  { original := ⟨69138, by norm_num⟩, p := 872567, hp := Block69120.hp872567, r := 571720, t := 819884, hrt := by decide, hc1 := Block69120.hc1872567, hpExp := Block69120.hpExp872567, ht := by decide },
  { original := ⟨69139, by norm_num⟩, p := 872567, hp := Block69120.hp872567, r := 848898, t := 11828, hrt := by decide, hc1 := Block69120.hc1872567, hpExp := Block69120.hpExp872567, ht := by decide },
  { original := ⟨69140, by norm_num⟩, p := 872609, hp := Block69120.hp872609, r := 46273, t := 65022, hrt := by decide, hc1 := Block69120.hc1872609, hpExp := Block69120.hpExp872609, ht := by decide },
  { original := ⟨69141, by norm_num⟩, p := 872657, hp := Block69120.hp872657, r := 287059, t := 508054, hrt := by decide, hc1 := Block69120.hc1872657, hpExp := Block69120.hpExp872657, ht := by decide },
  { original := ⟨69142, by norm_num⟩, p := 872659, hp := Block69120.hp872659, r := 632773, t := 436295, hrt := by decide, hc1 := Block69120.hc1872659, hpExp := Block69120.hpExp872659, ht := by decide },
  { original := ⟨69143, by norm_num⟩, p := 872731, hp := Block69120.hp872731, r := 276103, t := 352212, hrt := by decide, hc1 := Block69120.hc1872731, hpExp := Block69120.hpExp872731, ht := by decide },
  { original := ⟨69144, by norm_num⟩, p := 872731, hp := Block69120.hp872731, r := 482704, t := 771939, hrt := by decide, hc1 := Block69120.hc1872731, hpExp := Block69120.hpExp872731, ht := by decide },
  { original := ⟨69145, by norm_num⟩, p := 872731, hp := Block69120.hp872731, r := 635344, t := 621311, hrt := by decide, hc1 := Block69120.hc1872731, hpExp := Block69120.hpExp872731, ht := by decide },
  { original := ⟨69146, by norm_num⟩, p := 872747, hp := Block69120.hp872747, r := 236265, t := 368568, hrt := by decide, hc1 := Block69120.hc1872747, hpExp := Block69120.hpExp872747, ht := by decide },
  { original := ⟨69147, by norm_num⟩, p := 872749, hp := Block69120.hp872749, r := 188700, t := 94360, hrt := by decide, hc1 := Block69120.hc1872749, hpExp := Block69120.hpExp872749, ht := by decide },
  { original := ⟨69148, by norm_num⟩, p := 872749, hp := Block69120.hp872749, r := 635346, t := 267189, hrt := by decide, hc1 := Block69120.hc1872749, hpExp := Block69120.hpExp872749, ht := by decide },
  { original := ⟨69149, by norm_num⟩, p := 872749, hp := Block69120.hp872749, r := 848716, t := 511200, hrt := by decide, hc1 := Block69120.hc1872749, hpExp := Block69120.hpExp872749, ht := by decide },
  { original := ⟨69150, by norm_num⟩, p := 872863, hp := Block69120.hp872863, r := 309972, t := 562907, hrt := by decide, hc1 := Block69120.hc1872863, hpExp := Block69120.hpExp872863, ht := by decide },
  { original := ⟨69151, by norm_num⟩, p := 872863, hp := Block69120.hp872863, r := 427347, t := 70875, hrt := by decide, hc1 := Block69120.hc1872863, hpExp := Block69120.hpExp872863, ht := by decide },
  { original := ⟨69152, by norm_num⟩, p := 872863, hp := Block69120.hp872863, r := 829922, t := 239081, hrt := by decide, hc1 := Block69120.hc1872863, hpExp := Block69120.hpExp872863, ht := by decide },
  { original := ⟨69153, by norm_num⟩, p := 872923, hp := Block69120.hp872923, r := 319656, t := 260772, hrt := by decide, hc1 := Block69120.hc1872923, hpExp := Block69120.hpExp872923, ht := by decide },
  { original := ⟨69154, by norm_num⟩, p := 872923, hp := Block69120.hp872923, r := 675055, t := 559885, hrt := by decide, hc1 := Block69120.hc1872923, hpExp := Block69120.hpExp872923, ht := by decide },
  { original := ⟨69155, by norm_num⟩, p := 872923, hp := Block69120.hp872923, r := 678559, t := 52266, hrt := by decide, hc1 := Block69120.hc1872923, hpExp := Block69120.hpExp872923, ht := by decide },
  { original := ⟨69156, by norm_num⟩, p := 872951, hp := Block69120.hp872951, r := 541135, t := 577326, hrt := by decide, hc1 := Block69120.hc1872951, hpExp := Block69120.hpExp872951, ht := by decide },
  { original := ⟨69157, by norm_num⟩, p := 872953, hp := Block69120.hp872953, r := 249033, t := 623900, hrt := by decide, hc1 := Block69120.hc1872953, hpExp := Block69120.hpExp872953, ht := by decide },
  { original := ⟨69158, by norm_num⟩, p := 873017, hp := Block69120.hp873017, r := 55273, t := 623686, hrt := by decide, hc1 := Block69120.hc1873017, hpExp := Block69120.hpExp873017, ht := by decide },
  { original := ⟨69159, by norm_num⟩, p := 873043, hp := Block69120.hp873043, r := 21096, t := 378695, hrt := by decide, hc1 := Block69120.hc1873043, hpExp := Block69120.hpExp873043, ht := by decide },
  { original := ⟨69160, by norm_num⟩, p := 873049, hp := Block69120.hp873049, r := 156105, t := 363790, hrt := by decide, hc1 := Block69120.hc1873049, hpExp := Block69120.hpExp873049, ht := by decide },
  { original := ⟨69161, by norm_num⟩, p := 873083, hp := Block69120.hp873083, r := 62860, t := 3466, hrt := by decide, hc1 := Block69120.hc1873083, hpExp := Block69120.hpExp873083, ht := by decide },
  { original := ⟨69162, by norm_num⟩, p := 873091, hp := Block69120.hp873091, r := 360778, t := 762439, hrt := by decide, hc1 := Block69120.hc1873091, hpExp := Block69120.hpExp873091, ht := by decide },
  { original := ⟨69163, by norm_num⟩, p := 873109, hp := Block69120.hp873109, r := 208441, t := 650323, hrt := by decide, hc1 := Block69120.hc1873109, hpExp := Block69120.hpExp873109, ht := by decide },
  { original := ⟨69164, by norm_num⟩, p := 873109, hp := Block69120.hp873109, r := 253665, t := 632843, hrt := by decide, hc1 := Block69120.hc1873109, hpExp := Block69120.hpExp873109, ht := by decide },
  { original := ⟨69165, by norm_num⟩, p := 873109, hp := Block69120.hp873109, r := 466377, t := 463052, hrt := by decide, hc1 := Block69120.hc1873109, hpExp := Block69120.hpExp873109, ht := by decide },
  { original := ⟨69166, by norm_num⟩, p := 873113, hp := Block69120.hp873113, r := 224736, t := 637099, hrt := by decide, hc1 := Block69120.hc1873113, hpExp := Block69120.hpExp873113, ht := by decide },
  { original := ⟨69167, by norm_num⟩, p := 873113, hp := Block69120.hp873113, r := 285540, t := 622817, hrt := by decide, hc1 := Block69120.hc1873113, hpExp := Block69120.hpExp873113, ht := by decide },
  { original := ⟨69168, by norm_num⟩, p := 873113, hp := Block69120.hp873113, r := 315643, t := 486310, hrt := by decide, hc1 := Block69120.hc1873113, hpExp := Block69120.hpExp873113, ht := by decide },
  { original := ⟨69169, by norm_num⟩, p := 873121, hp := Block69120.hp873121, r := 57639, t := 519454, hrt := by decide, hc1 := Block69120.hc1873121, hpExp := Block69120.hpExp873121, ht := by decide },
  { original := ⟨69170, by norm_num⟩, p := 873121, hp := Block69120.hp873121, r := 381592, t := 649962, hrt := by decide, hc1 := Block69120.hc1873121, hpExp := Block69120.hpExp873121, ht := by decide },
  { original := ⟨69171, by norm_num⟩, p := 873121, hp := Block69120.hp873121, r := 686533, t := 576826, hrt := by decide, hc1 := Block69120.hc1873121, hpExp := Block69120.hpExp873121, ht := by decide },
  { original := ⟨69172, by norm_num⟩, p := 873157, hp := Block69120.hp873157, r := 514965, t := 148267, hrt := by decide, hc1 := Block69120.hc1873157, hpExp := Block69120.hpExp873157, ht := by decide },
  { original := ⟨69173, by norm_num⟩, p := 873209, hp := Block69120.hp873209, r := 475283, t := 444557, hrt := by decide, hc1 := Block69120.hc1873209, hpExp := Block69120.hpExp873209, ht := by decide },
  { original := ⟨69174, by norm_num⟩, p := 873247, hp := Block69120.hp873247, r := 332845, t := 295352, hrt := by decide, hc1 := Block69120.hc1873247, hpExp := Block69120.hpExp873247, ht := by decide },
  { original := ⟨69175, by norm_num⟩, p := 873251, hp := Block69120.hp873251, r := 853987, t := 695887, hrt := by decide, hc1 := Block69120.hc1873251, hpExp := Block69120.hpExp873251, ht := by decide },
  { original := ⟨69176, by norm_num⟩, p := 873263, hp := Block69120.hp873263, r := 76636, t := 500994, hrt := by decide, hc1 := Block69120.hc1873263, hpExp := Block69120.hpExp873263, ht := by decide },
  { original := ⟨69177, by norm_num⟩, p := 873263, hp := Block69120.hp873263, r := 98419, t := 728457, hrt := by decide, hc1 := Block69120.hc1873263, hpExp := Block69120.hpExp873263, ht := by decide },
  { original := ⟨69178, by norm_num⟩, p := 873263, hp := Block69120.hp873263, r := 435677, t := 517075, hrt := by decide, hc1 := Block69120.hc1873263, hpExp := Block69120.hpExp873263, ht := by decide },
  { original := ⟨69179, by norm_num⟩, p := 873293, hp := Block69120.hp873293, r := 82931, t := 128893, hrt := by decide, hc1 := Block69120.hc1873293, hpExp := Block69120.hpExp873293, ht := by decide },
  { original := ⟨69180, by norm_num⟩, p := 873293, hp := Block69120.hp873293, r := 114190, t := 380851, hrt := by decide, hc1 := Block69120.hc1873293, hpExp := Block69120.hpExp873293, ht := by decide },
  { original := ⟨69181, by norm_num⟩, p := 873293, hp := Block69120.hp873293, r := 449163, t := 363549, hrt := by decide, hc1 := Block69120.hc1873293, hpExp := Block69120.hpExp873293, ht := by decide },
  { original := ⟨69182, by norm_num⟩, p := 873317, hp := Block69120.hp873317, r := 170514, t := 192050, hrt := by decide, hc1 := Block69120.hc1873317, hpExp := Block69120.hpExp873317, ht := by decide },
  { original := ⟨69183, by norm_num⟩, p := 873331, hp := Block69120.hp873331, r := 381602, t := 846130, hrt := by decide, hc1 := Block69120.hc1873331, hpExp := Block69120.hpExp873331, ht := by decide },
  { original := ⟨69184, by norm_num⟩, p := 873343, hp := Block69120.hp873343, r := 365842, t := 109533, hrt := by decide, hc1 := Block69120.hc1873343, hpExp := Block69120.hpExp873343, ht := by decide },
  { original := ⟨69185, by norm_num⟩, p := 873359, hp := Block69120.hp873359, r := 574804, t := 587311, hrt := by decide, hc1 := Block69120.hc1873359, hpExp := Block69120.hpExp873359, ht := by decide },
  { original := ⟨69186, by norm_num⟩, p := 873403, hp := Block69120.hp873403, r := 777944, t := 385156, hrt := by decide, hc1 := Block69120.hc1873403, hpExp := Block69120.hpExp873403, ht := by decide },
  { original := ⟨69187, by norm_num⟩, p := 873437, hp := Block69120.hp873437, r := 46394, t := 282631, hrt := by decide, hc1 := Block69120.hc1873437, hpExp := Block69120.hpExp873437, ht := by decide },
  { original := ⟨69188, by norm_num⟩, p := 873463, hp := Block69120.hp873463, r := 202378, t := 610393, hrt := by decide, hc1 := Block69120.hc1873463, hpExp := Block69120.hpExp873463, ht := by decide },
  { original := ⟨69189, by norm_num⟩, p := 873497, hp := Block69120.hp873497, r := 866623, t := 800356, hrt := by decide, hc1 := Block69120.hc1873497, hpExp := Block69120.hpExp873497, ht := by decide },
  { original := ⟨69190, by norm_num⟩, p := 873527, hp := Block69120.hp873527, r := 266459, t := 618044, hrt := by decide, hc1 := Block69120.hc1873527, hpExp := Block69120.hpExp873527, ht := by decide },
  { original := ⟨69191, by norm_num⟩, p := 873541, hp := Block69120.hp873541, r := 315297, t := 248473, hrt := by decide, hc1 := Block69120.hc1873541, hpExp := Block69120.hpExp873541, ht := by decide },
  { original := ⟨69192, by norm_num⟩, p := 873553, hp := Block69120.hp873553, r := 212174, t := 255604, hrt := by decide, hc1 := Block69120.hc1873553, hpExp := Block69120.hpExp873553, ht := by decide },
  { original := ⟨69193, by norm_num⟩, p := 873571, hp := Block69120.hp873571, r := 158012, t := 778965, hrt := by decide, hc1 := Block69120.hc1873571, hpExp := Block69120.hpExp873571, ht := by decide },
  { original := ⟨69194, by norm_num⟩, p := 873571, hp := Block69120.hp873571, r := 203230, t := 704397, hrt := by decide, hc1 := Block69120.hc1873571, hpExp := Block69120.hpExp873571, ht := by decide },
  { original := ⟨69195, by norm_num⟩, p := 873571, hp := Block69120.hp873571, r := 413180, t := 263780, hrt := by decide, hc1 := Block69120.hc1873571, hpExp := Block69120.hpExp873571, ht := by decide },
  { original := ⟨69196, by norm_num⟩, p := 873617, hp := Block69120.hp873617, r := 226906, t := 34258, hrt := by decide, hc1 := Block69120.hc1873617, hpExp := Block69120.hpExp873617, ht := by decide },
  { original := ⟨69197, by norm_num⟩, p := 873617, hp := Block69120.hp873617, r := 284598, t := 46868, hrt := by decide, hc1 := Block69120.hc1873617, hpExp := Block69120.hpExp873617, ht := by decide },
  { original := ⟨69198, by norm_num⟩, p := 873617, hp := Block69120.hp873617, r := 729479, t := 792491, hrt := by decide, hc1 := Block69120.hc1873617, hpExp := Block69120.hpExp873617, ht := by decide },
  { original := ⟨69199, by norm_num⟩, p := 873641, hp := Block69120.hp873641, r := 694849, t := 443671, hrt := by decide, hc1 := Block69120.hc1873641, hpExp := Block69120.hpExp873641, ht := by decide },
  { original := ⟨69200, by norm_num⟩, p := 873643, hp := Block69120.hp873643, r := 804852, t := 239031, hrt := by decide, hc1 := Block69120.hc1873643, hpExp := Block69120.hpExp873643, ht := by decide },
  { original := ⟨69201, by norm_num⟩, p := 873659, hp := Block69120.hp873659, r := 127942, t := 716103, hrt := by decide, hc1 := Block69120.hc1873659, hpExp := Block69120.hpExp873659, ht := by decide },
  { original := ⟨69202, by norm_num⟩, p := 873671, hp := Block69120.hp873671, r := 447335, t := 120597, hrt := by decide, hc1 := Block69120.hc1873671, hpExp := Block69120.hpExp873671, ht := by decide },
  { original := ⟨69203, by norm_num⟩, p := 873709, hp := Block69120.hp873709, r := 94896, t := 184365, hrt := by decide, hc1 := Block69120.hc1873709, hpExp := Block69120.hpExp873709, ht := by decide },
  { original := ⟨69204, by norm_num⟩, p := 873721, hp := Block69120.hp873721, r := 265593, t := 129778, hrt := by decide, hc1 := Block69120.hc1873721, hpExp := Block69120.hpExp873721, ht := by decide },
  { original := ⟨69205, by norm_num⟩, p := 873727, hp := Block69120.hp873727, r := 45079, t := 573688, hrt := by decide, hc1 := Block69120.hc1873727, hpExp := Block69120.hpExp873727, ht := by decide },
  { original := ⟨69206, by norm_num⟩, p := 873739, hp := Block69120.hp873739, r := 591335, t := 275140, hrt := by decide, hc1 := Block69120.hc1873739, hpExp := Block69120.hpExp873739, ht := by decide },
  { original := ⟨69207, by norm_num⟩, p := 873767, hp := Block69120.hp873767, r := 726791, t := 382652, hrt := by decide, hc1 := Block69120.hc1873767, hpExp := Block69120.hpExp873767, ht := by decide },
  { original := ⟨69208, by norm_num⟩, p := 873773, hp := Block69120.hp873773, r := 400950, t := 402441, hrt := by decide, hc1 := Block69120.hc1873773, hpExp := Block69120.hpExp873773, ht := by decide },
  { original := ⟨69209, by norm_num⟩, p := 873781, hp := Block69120.hp873781, r := 108411, t := 664042, hrt := by decide, hc1 := Block69120.hc1873781, hpExp := Block69120.hpExp873781, ht := by decide },
  { original := ⟨69210, by norm_num⟩, p := 873781, hp := Block69120.hp873781, r := 583815, t := 20499, hrt := by decide, hc1 := Block69120.hc1873781, hpExp := Block69120.hpExp873781, ht := by decide },
  { original := ⟨69211, by norm_num⟩, p := 873781, hp := Block69120.hp873781, r := 831204, t := 189240, hrt := by decide, hc1 := Block69120.hc1873781, hpExp := Block69120.hpExp873781, ht := by decide },
  { original := ⟨69212, by norm_num⟩, p := 873863, hp := Block69120.hp873863, r := 129123, t := 808699, hrt := by decide, hc1 := Block69120.hc1873863, hpExp := Block69120.hpExp873863, ht := by decide },
  { original := ⟨69213, by norm_num⟩, p := 873877, hp := Block69120.hp873877, r := 719515, t := 84489, hrt := by decide, hc1 := Block69120.hc1873877, hpExp := Block69120.hpExp873877, ht := by decide },
  { original := ⟨69214, by norm_num⟩, p := 873877, hp := Block69120.hp873877, r := 755655, t := 129352, hrt := by decide, hc1 := Block69120.hc1873877, hpExp := Block69120.hpExp873877, ht := by decide },
  { original := ⟨69215, by norm_num⟩, p := 873877, hp := Block69120.hp873877, r := 835731, t := 660036, hrt := by decide, hc1 := Block69120.hc1873877, hpExp := Block69120.hpExp873877, ht := by decide },
  { original := ⟨69216, by norm_num⟩, p := 873959, hp := Block69120.hp873959, r := 231496, t := 708960, hrt := by decide, hc1 := Block69120.hc1873959, hpExp := Block69120.hpExp873959, ht := by decide },
  { original := ⟨69217, by norm_num⟩, p := 873979, hp := Block69120.hp873979, r := 95621, t := 23613, hrt := by decide, hc1 := Block69120.hc1873979, hpExp := Block69120.hpExp873979, ht := by decide },
  { original := ⟨69218, by norm_num⟩, p := 873989, hp := Block69120.hp873989, r := 116714, t := 461229, hrt := by decide, hc1 := Block69120.hc1873989, hpExp := Block69120.hpExp873989, ht := by decide },
  { original := ⟨69219, by norm_num⟩, p := 873989, hp := Block69120.hp873989, r := 260835, t := 136031, hrt := by decide, hc1 := Block69120.hc1873989, hpExp := Block69120.hpExp873989, ht := by decide },
  { original := ⟨69220, by norm_num⟩, p := 873989, hp := Block69120.hp873989, r := 578824, t := 276729, hrt := by decide, hc1 := Block69120.hc1873989, hpExp := Block69120.hpExp873989, ht := by decide },
  { original := ⟨69221, by norm_num⟩, p := 874001, hp := Block69120.hp874001, r := 405411, t := 323790, hrt := by decide, hc1 := Block69120.hc1874001, hpExp := Block69120.hpExp874001, ht := by decide },
  { original := ⟨69222, by norm_num⟩, p := 874009, hp := Block69120.hp874009, r := 767294, t := 258102, hrt := by decide, hc1 := Block69120.hc1874009, hpExp := Block69120.hpExp874009, ht := by decide },
  { original := ⟨69223, by norm_num⟩, p := 874091, hp := Block69120.hp874091, r := 74424, t := 9031, hrt := by decide, hc1 := Block69120.hc1874091, hpExp := Block69120.hpExp874091, ht := by decide },
  { original := ⟨69224, by norm_num⟩, p := 874099, hp := Block69120.hp874099, r := 470013, t := 328686, hrt := by decide, hc1 := Block69120.hc1874099, hpExp := Block69120.hpExp874099, ht := by decide },
  { original := ⟨69225, by norm_num⟩, p := 874099, hp := Block69120.hp874099, r := 477635, t := 320583, hrt := by decide, hc1 := Block69120.hc1874099, hpExp := Block69120.hpExp874099, ht := by decide },
  { original := ⟨69226, by norm_num⟩, p := 874099, hp := Block69120.hp874099, r := 479895, t := 224830, hrt := by decide, hc1 := Block69120.hc1874099, hpExp := Block69120.hpExp874099, ht := by decide },
  { original := ⟨69227, by norm_num⟩, p := 874103, hp := Block69120.hp874103, r := 708513, t := 150270, hrt := by decide, hc1 := Block69120.hc1874103, hpExp := Block69120.hpExp874103, ht := by decide },
  { original := ⟨69228, by norm_num⟩, p := 874109, hp := Block69120.hp874109, r := 45768, t := 556101, hrt := by decide, hc1 := Block69120.hc1874109, hpExp := Block69120.hpExp874109, ht := by decide },
  { original := ⟨69229, by norm_num⟩, p := 874109, hp := Block69120.hp874109, r := 87435, t := 841775, hrt := by decide, hc1 := Block69120.hc1874109, hpExp := Block69120.hpExp874109, ht := by decide },
  { original := ⟨69230, by norm_num⟩, p := 874109, hp := Block69120.hp874109, r := 435597, t := 350342, hrt := by decide, hc1 := Block69120.hc1874109, hpExp := Block69120.hpExp874109, ht := by decide },
  { original := ⟨69231, by norm_num⟩, p := 874117, hp := Block69120.hp874117, r := 372158, t := 612918, hrt := by decide, hc1 := Block69120.hc1874117, hpExp := Block69120.hpExp874117, ht := by decide },
  { original := ⟨69232, by norm_num⟩, p := 874121, hp := Block69120.hp874121, r := 67822, t := 641446, hrt := by decide, hc1 := Block69120.hc1874121, hpExp := Block69120.hpExp874121, ht := by decide },
  { original := ⟨69233, by norm_num⟩, p := 874127, hp := Block69120.hp874127, r := 581128, t := 433810, hrt := by decide, hc1 := Block69120.hc1874127, hpExp := Block69120.hpExp874127, ht := by decide },
  { original := ⟨69234, by norm_num⟩, p := 874151, hp := Block69120.hp874151, r := 802352, t := 221796, hrt := by decide, hc1 := Block69120.hc1874151, hpExp := Block69120.hpExp874151, ht := by decide },
  { original := ⟨69235, by norm_num⟩, p := 874217, hp := Block69120.hp874217, r := 343152, t := 825524, hrt := by decide, hc1 := Block69120.hc1874217, hpExp := Block69120.hpExp874217, ht := by decide },
  { original := ⟨69236, by norm_num⟩, p := 874229, hp := Block69120.hp874229, r := 308631, t := 308974, hrt := by decide, hc1 := Block69120.hc1874229, hpExp := Block69120.hpExp874229, ht := by decide },
  { original := ⟨69237, by norm_num⟩, p := 874249, hp := Block69120.hp874249, r := 185299, t := 860383, hrt := by decide, hc1 := Block69120.hc1874249, hpExp := Block69120.hpExp874249, ht := by decide },
  { original := ⟨69238, by norm_num⟩, p := 874267, hp := Block69120.hp874267, r := 59624, t := 640711, hrt := by decide, hc1 := Block69120.hc1874267, hpExp := Block69120.hpExp874267, ht := by decide },
  { original := ⟨69239, by norm_num⟩, p := 874271, hp := Block69120.hp874271, r := 493201, t := 258599, hrt := by decide, hc1 := Block69120.hc1874271, hpExp := Block69120.hpExp874271, ht := by decide },
  { original := ⟨69240, by norm_num⟩, p := 874271, hp := Block69120.hp874271, r := 500360, t := 239569, hrt := by decide, hc1 := Block69120.hc1874271, hpExp := Block69120.hpExp874271, ht := by decide },
  { original := ⟨69241, by norm_num⟩, p := 874271, hp := Block69120.hp874271, r := 508537, t := 376103, hrt := by decide, hc1 := Block69120.hc1874271, hpExp := Block69120.hpExp874271, ht := by decide },
  { original := ⟨69242, by norm_num⟩, p := 874277, hp := Block69120.hp874277, r := 168101, t := 842472, hrt := by decide, hc1 := Block69120.hc1874277, hpExp := Block69120.hpExp874277, ht := by decide },
  { original := ⟨69243, by norm_num⟩, p := 874277, hp := Block69120.hp874277, r := 524067, t := 710298, hrt := by decide, hc1 := Block69120.hc1874277, hpExp := Block69120.hpExp874277, ht := by decide },
  { original := ⟨69244, by norm_num⟩, p := 874277, hp := Block69120.hp874277, r := 733014, t := 195784, hrt := by decide, hc1 := Block69120.hc1874277, hpExp := Block69120.hpExp874277, ht := by decide },
  { original := ⟨69245, by norm_num⟩, p := 874301, hp := Block69120.hp874301, r := 36354, t := 604268, hrt := by decide, hc1 := Block69120.hc1874301, hpExp := Block69120.hpExp874301, ht := by decide },
  { original := ⟨69246, by norm_num⟩, p := 874301, hp := Block69120.hp874301, r := 135613, t := 679548, hrt := by decide, hc1 := Block69120.hc1874301, hpExp := Block69120.hpExp874301, ht := by decide },
  { original := ⟨69247, by norm_num⟩, p := 874301, hp := Block69120.hp874301, r := 438229, t := 464786, hrt := by decide, hc1 := Block69120.hc1874301, hpExp := Block69120.hpExp874301, ht := by decide },
  { original := ⟨69248, by norm_num⟩, p := 874303, hp := Block69120.hp874303, r := 520665, t := 402186, hrt := by decide, hc1 := Block69120.hc1874303, hpExp := Block69120.hpExp874303, ht := by decide },
  { original := ⟨69249, by norm_num⟩, p := 874303, hp := Block69120.hp874303, r := 795378, t := 105970, hrt := by decide, hc1 := Block69120.hc1874303, hpExp := Block69120.hpExp874303, ht := by decide },
  { original := ⟨69250, by norm_num⟩, p := 874303, hp := Block69120.hp874303, r := 869242, t := 366147, hrt := by decide, hc1 := Block69120.hc1874303, hpExp := Block69120.hpExp874303, ht := by decide },
  { original := ⟨69251, by norm_num⟩, p := 874331, hp := Block69120.hp874331, r := 655243, t := 413609, hrt := by decide, hc1 := Block69120.hc1874331, hpExp := Block69120.hpExp874331, ht := by decide },
  { original := ⟨69252, by norm_num⟩, p := 874337, hp := Block69120.hp874337, r := 616329, t := 851960, hrt := by decide, hc1 := Block69120.hc1874337, hpExp := Block69120.hpExp874337, ht := by decide },
  { original := ⟨69253, by norm_num⟩, p := 874343, hp := Block69120.hp874343, r := 414751, t := 622811, hrt := by decide, hc1 := Block69120.hc1874343, hpExp := Block69120.hpExp874343, ht := by decide },
  { original := ⟨69254, by norm_num⟩, p := 874351, hp := Block69120.hp874351, r := 418233, t := 98733, hrt := by decide, hc1 := Block69120.hc1874351, hpExp := Block69120.hpExp874351, ht := by decide },
  { original := ⟨69255, by norm_num⟩, p := 874427, hp := Block69120.hp874427, r := 245477, t := 628560, hrt := by decide, hc1 := Block69120.hc1874427, hpExp := Block69120.hpExp874427, ht := by decide },
  { original := ⟨69256, by norm_num⟩, p := 874457, hp := Block69120.hp874457, r := 736668, t := 300314, hrt := by decide, hc1 := Block69120.hc1874457, hpExp := Block69120.hpExp874457, ht := by decide },
  { original := ⟨69257, by norm_num⟩, p := 874459, hp := Block69120.hp874459, r := 820881, t := 924, hrt := by decide, hc1 := Block69120.hc1874459, hpExp := Block69120.hpExp874459, ht := by decide },
  { original := ⟨69258, by norm_num⟩, p := 874477, hp := Block69120.hp874477, r := 685675, t := 623388, hrt := by decide, hc1 := Block69120.hc1874477, hpExp := Block69120.hpExp874477, ht := by decide },
  { original := ⟨69259, by norm_num⟩, p := 874487, hp := Block69120.hp874487, r := 166901, t := 234554, hrt := by decide, hc1 := Block69120.hc1874487, hpExp := Block69120.hpExp874487, ht := by decide },
  { original := ⟨69260, by norm_num⟩, p := 874537, hp := Block69120.hp874537, r := 133100, t := 204388, hrt := by decide, hc1 := Block69120.hc1874537, hpExp := Block69120.hpExp874537, ht := by decide },
  { original := ⟨69261, by norm_num⟩, p := 874583, hp := Block69120.hp874583, r := 534409, t := 282614, hrt := by decide, hc1 := Block69120.hc1874583, hpExp := Block69120.hpExp874583, ht := by decide },
  { original := ⟨69262, by norm_num⟩, p := 874597, hp := Block69120.hp874597, r := 5475, t := 653847, hrt := by decide, hc1 := Block69120.hc1874597, hpExp := Block69120.hpExp874597, ht := by decide },
  { original := ⟨69263, by norm_num⟩, p := 874597, hp := Block69120.hp874597, r := 254726, t := 766005, hrt := by decide, hc1 := Block69120.hc1874597, hpExp := Block69120.hpExp874597, ht := by decide },
  { original := ⟨69264, by norm_num⟩, p := 874597, hp := Block69120.hp874597, r := 796295, t := 329342, hrt := by decide, hc1 := Block69120.hc1874597, hpExp := Block69120.hpExp874597, ht := by decide },
  { original := ⟨69265, by norm_num⟩, p := 874637, hp := Block69120.hp874637, r := 252283, t := 657793, hrt := by decide, hc1 := Block69120.hc1874637, hpExp := Block69120.hpExp874637, ht := by decide },
  { original := ⟨69266, by norm_num⟩, p := 874639, hp := Block69120.hp874639, r := 408856, t := 295966, hrt := by decide, hc1 := Block69120.hc1874639, hpExp := Block69120.hpExp874639, ht := by decide },
  { original := ⟨69267, by norm_num⟩, p := 874651, hp := Block69120.hp874651, r := 68984, t := 555320, hrt := by decide, hc1 := Block69120.hc1874651, hpExp := Block69120.hpExp874651, ht := by decide },
  { original := ⟨69268, by norm_num⟩, p := 874673, hp := Block69120.hp874673, r := 106173, t := 845852, hrt := by decide, hc1 := Block69120.hc1874673, hpExp := Block69120.hpExp874673, ht := by decide },
  { original := ⟨69269, by norm_num⟩, p := 874681, hp := Block69120.hp874681, r := 831891, t := 665985, hrt := by decide, hc1 := Block69120.hc1874681, hpExp := Block69120.hpExp874681, ht := by decide },
  { original := ⟨69270, by norm_num⟩, p := 874693, hp := Block69120.hp874693, r := 6590, t := 790566, hrt := by decide, hc1 := Block69120.hc1874693, hpExp := Block69120.hpExp874693, ht := by decide },
  { original := ⟨69271, by norm_num⟩, p := 874739, hp := Block69120.hp874739, r := 475265, t := 100771, hrt := by decide, hc1 := Block69120.hc1874739, hpExp := Block69120.hpExp874739, ht := by decide },
  { original := ⟨69272, by norm_num⟩, p := 874739, hp := Block69120.hp874739, r := 494495, t := 783244, hrt := by decide, hc1 := Block69120.hc1874739, hpExp := Block69120.hpExp874739, ht := by decide },
  { original := ⟨69273, by norm_num⟩, p := 874739, hp := Block69120.hp874739, r := 788640, t := 865463, hrt := by decide, hc1 := Block69120.hc1874739, hpExp := Block69120.hpExp874739, ht := by decide },
  { original := ⟨69274, by norm_num⟩, p := 874763, hp := Block69120.hp874763, r := 280356, t := 851162, hrt := by decide, hc1 := Block69120.hc1874763, hpExp := Block69120.hpExp874763, ht := by decide },
  { original := ⟨69275, by norm_num⟩, p := 874771, hp := Block69120.hp874771, r := 258779, t := 604611, hrt := by decide, hc1 := Block69120.hc1874771, hpExp := Block69120.hpExp874771, ht := by decide },
  { original := ⟨69276, by norm_num⟩, p := 874771, hp := Block69120.hp874771, r := 783918, t := 353690, hrt := by decide, hc1 := Block69120.hc1874771, hpExp := Block69120.hpExp874771, ht := by decide },
  { original := ⟨69277, by norm_num⟩, p := 874771, hp := Block69120.hp874771, r := 826489, t := 791241, hrt := by decide, hc1 := Block69120.hc1874771, hpExp := Block69120.hpExp874771, ht := by decide },
  { original := ⟨69278, by norm_num⟩, p := 874799, hp := Block69120.hp874799, r := 70981, t := 485024, hrt := by decide, hc1 := Block69120.hc1874799, hpExp := Block69120.hpExp874799, ht := by decide },
  { original := ⟨69279, by norm_num⟩, p := 874799, hp := Block69120.hp874799, r := 318105, t := 764091, hrt := by decide, hc1 := Block69120.hc1874799, hpExp := Block69120.hpExp874799, ht := by decide },
  { original := ⟨69280, by norm_num⟩, p := 874799, hp := Block69120.hp874799, r := 742026, t := 500483, hrt := by decide, hc1 := Block69120.hc1874799, hpExp := Block69120.hpExp874799, ht := by decide },
  { original := ⟨69281, by norm_num⟩, p := 874807, hp := Block69120.hp874807, r := 294183, t := 414106, hrt := by decide, hc1 := Block69120.hc1874807, hpExp := Block69120.hpExp874807, ht := by decide },
  { original := ⟨69282, by norm_num⟩, p := 874813, hp := Block69120.hp874813, r := 674510, t := 442078, hrt := by decide, hc1 := Block69120.hc1874813, hpExp := Block69120.hpExp874813, ht := by decide },
  { original := ⟨69283, by norm_num⟩, p := 874873, hp := Block69120.hp874873, r := 583553, t := 779968, hrt := by decide, hc1 := Block69120.hc1874873, hpExp := Block69120.hpExp874873, ht := by decide },
  { original := ⟨69284, by norm_num⟩, p := 874879, hp := Block69120.hp874879, r := 649490, t := 26392, hrt := by decide, hc1 := Block69120.hc1874879, hpExp := Block69120.hpExp874879, ht := by decide },
  { original := ⟨69285, by norm_num⟩, p := 874889, hp := Block69120.hp874889, r := 439718, t := 26506, hrt := by decide, hc1 := Block69120.hc1874889, hpExp := Block69120.hpExp874889, ht := by decide },
  { original := ⟨69286, by norm_num⟩, p := 874891, hp := Block69120.hp874891, r := 101617, t := 551052, hrt := by decide, hc1 := Block69120.hc1874891, hpExp := Block69120.hpExp874891, ht := by decide },
  { original := ⟨69287, by norm_num⟩, p := 874891, hp := Block69120.hp874891, r := 751113, t := 272583, hrt := by decide, hc1 := Block69120.hc1874891, hpExp := Block69120.hpExp874891, ht := by decide },
  { original := ⟨69288, by norm_num⟩, p := 874891, hp := Block69120.hp874891, r := 869748, t := 51256, hrt := by decide, hc1 := Block69120.hc1874891, hpExp := Block69120.hpExp874891, ht := by decide },
  { original := ⟨69289, by norm_num⟩, p := 874957, hp := Block69120.hp874957, r := 126144, t := 772570, hrt := by decide, hc1 := Block69120.hc1874957, hpExp := Block69120.hpExp874957, ht := by decide },
  { original := ⟨69290, by norm_num⟩, p := 874957, hp := Block69120.hp874957, r := 331710, t := 668197, hrt := by decide, hc1 := Block69120.hc1874957, hpExp := Block69120.hpExp874957, ht := by decide },
  { original := ⟨69291, by norm_num⟩, p := 874957, hp := Block69120.hp874957, r := 588629, t := 309147, hrt := by decide, hc1 := Block69120.hc1874957, hpExp := Block69120.hpExp874957, ht := by decide },
  { original := ⟨69292, by norm_num⟩, p := 874967, hp := Block69120.hp874967, r := 811326, t := 461174, hrt := by decide, hc1 := Block69120.hc1874967, hpExp := Block69120.hpExp874967, ht := by decide },
  { original := ⟨69293, by norm_num⟩, p := 875107, hp := Block69120.hp875107, r := 93008, t := 81466, hrt := by decide, hc1 := Block69120.hc1875107, hpExp := Block69120.hpExp875107, ht := by decide },
  { original := ⟨69294, by norm_num⟩, p := 875107, hp := Block69120.hp875107, r := 414725, t := 691966, hrt := by decide, hc1 := Block69120.hc1875107, hpExp := Block69120.hpExp875107, ht := by decide },
  { original := ⟨69295, by norm_num⟩, p := 875107, hp := Block69120.hp875107, r := 507484, t := 101675, hrt := by decide, hc1 := Block69120.hc1875107, hpExp := Block69120.hpExp875107, ht := by decide },
  { original := ⟨69296, by norm_num⟩, p := 875113, hp := Block69120.hp875113, r := 446658, t := 482633, hrt := by decide, hc1 := Block69120.hc1875113, hpExp := Block69120.hpExp875113, ht := by decide },
  { original := ⟨69297, by norm_num⟩, p := 875141, hp := Block69120.hp875141, r := 345390, t := 712043, hrt := by decide, hc1 := Block69120.hc1875141, hpExp := Block69120.hpExp875141, ht := by decide },
  { original := ⟨69298, by norm_num⟩, p := 875183, hp := Block69120.hp875183, r := 679395, t := 638814, hrt := by decide, hc1 := Block69120.hc1875183, hpExp := Block69120.hpExp875183, ht := by decide },
  { original := ⟨69299, by norm_num⟩, p := 875201, hp := Block69120.hp875201, r := 615669, t := 856452, hrt := by decide, hc1 := Block69120.hc1875201, hpExp := Block69120.hpExp875201, ht := by decide },
  { original := ⟨69300, by norm_num⟩, p := 875209, hp := Block69120.hp875209, r := 439174, t := 800870, hrt := by decide, hc1 := Block69120.hc1875209, hpExp := Block69120.hpExp875209, ht := by decide },
  { original := ⟨69301, by norm_num⟩, p := 875213, hp := Block69120.hp875213, r := 532862, t := 75638, hrt := by decide, hc1 := Block69120.hc1875213, hpExp := Block69120.hpExp875213, ht := by decide },
  { original := ⟨69302, by norm_num⟩, p := 875233, hp := Block69120.hp875233, r := 379738, t := 281835, hrt := by decide, hc1 := Block69120.hc1875233, hpExp := Block69120.hpExp875233, ht := by decide },
  { original := ⟨69303, by norm_num⟩, p := 875233, hp := Block69120.hp875233, r := 496996, t := 176256, hrt := by decide, hc1 := Block69120.hc1875233, hpExp := Block69120.hpExp875233, ht := by decide },
  { original := ⟨69304, by norm_num⟩, p := 875233, hp := Block69120.hp875233, r := 731032, t := 417142, hrt := by decide, hc1 := Block69120.hc1875233, hpExp := Block69120.hpExp875233, ht := by decide },
  { original := ⟨69305, by norm_num⟩, p := 875239, hp := Block69120.hp875239, r := 472565, t := 438048, hrt := by decide, hc1 := Block69120.hc1875239, hpExp := Block69120.hpExp875239, ht := by decide },
  { original := ⟨69306, by norm_num⟩, p := 875243, hp := Block69120.hp875243, r := 296338, t := 787063, hrt := by decide, hc1 := Block69120.hc1875243, hpExp := Block69120.hpExp875243, ht := by decide },
  { original := ⟨69307, by norm_num⟩, p := 875261, hp := Block69120.hp875261, r := 17841, t := 323241, hrt := by decide, hc1 := Block69120.hc1875261, hpExp := Block69120.hpExp875261, ht := by decide },
  { original := ⟨69308, by norm_num⟩, p := 875261, hp := Block69120.hp875261, r := 19591, t := 322418, hrt := by decide, hc1 := Block69120.hc1875261, hpExp := Block69120.hpExp875261, ht := by decide },
  { original := ⟨69309, by norm_num⟩, p := 875261, hp := Block69120.hp875261, r := 436033, t := 229602, hrt := by decide, hc1 := Block69120.hc1875261, hpExp := Block69120.hpExp875261, ht := by decide },
  { original := ⟨69310, by norm_num⟩, p := 875263, hp := Block69120.hp875263, r := 229196, t := 764862, hrt := by decide, hc1 := Block69120.hc1875263, hpExp := Block69120.hpExp875263, ht := by decide },
  { original := ⟨69311, by norm_num⟩, p := 875323, hp := Block69120.hp875323, r := 649981, t := 495061, hrt := by decide, hc1 := Block69120.hc1875323, hpExp := Block69120.hpExp875323, ht := by decide },
  { original := ⟨69312, by norm_num⟩, p := 875327, hp := Block69120.hp875327, r := 76888, t := 738353, hrt := by decide, hc1 := Block69120.hc1875327, hpExp := Block69120.hpExp875327, ht := by decide },
  { original := ⟨69313, by norm_num⟩, p := 875333, hp := Block69120.hp875333, r := 868865, t := 675183, hrt := by decide, hc1 := Block69120.hc1875333, hpExp := Block69120.hpExp875333, ht := by decide },
  { original := ⟨69314, by norm_num⟩, p := 875363, hp := Block69120.hp875363, r := 8687, t := 597587, hrt := by decide, hc1 := Block69120.hc1875363, hpExp := Block69120.hpExp875363, ht := by decide },
  { original := ⟨69315, by norm_num⟩, p := 875363, hp := Block69120.hp875363, r := 148394, t := 510125, hrt := by decide, hc1 := Block69120.hc1875363, hpExp := Block69120.hpExp875363, ht := by decide },
  { original := ⟨69316, by norm_num⟩, p := 875363, hp := Block69120.hp875363, r := 280847, t := 643014, hrt := by decide, hc1 := Block69120.hc1875363, hpExp := Block69120.hpExp875363, ht := by decide },
  { original := ⟨69317, by norm_num⟩, p := 875377, hp := Block69120.hp875377, r := 422990, t := 599802, hrt := by decide, hc1 := Block69120.hc1875377, hpExp := Block69120.hpExp875377, ht := by decide },
  { original := ⟨69318, by norm_num⟩, p := 875389, hp := Block69120.hp875389, r := 445040, t := 46512, hrt := by decide, hc1 := Block69120.hc1875389, hpExp := Block69120.hpExp875389, ht := by decide },
  { original := ⟨69319, by norm_num⟩, p := 875393, hp := Block69120.hp875393, r := 401592, t := 450892, hrt := by decide, hc1 := Block69120.hc1875393, hpExp := Block69120.hpExp875393, ht := by decide },
  { original := ⟨69320, by norm_num⟩, p := 875417, hp := Block69120.hp875417, r := 850211, t := 721538, hrt := by decide, hc1 := Block69120.hc1875417, hpExp := Block69120.hpExp875417, ht := by decide },
  { original := ⟨69321, by norm_num⟩, p := 875419, hp := Block69120.hp875419, r := 432436, t := 61133, hrt := by decide, hc1 := Block69120.hc1875419, hpExp := Block69120.hpExp875419, ht := by decide },
  { original := ⟨69322, by norm_num⟩, p := 875429, hp := Block69120.hp875429, r := 185073, t := 157295, hrt := by decide, hc1 := Block69120.hc1875429, hpExp := Block69120.hpExp875429, ht := by decide },
  { original := ⟨69323, by norm_num⟩, p := 875443, hp := Block69120.hp875443, r := 265711, t := 659818, hrt := by decide, hc1 := Block69120.hc1875443, hpExp := Block69120.hpExp875443, ht := by decide },
  { original := ⟨69324, by norm_num⟩, p := 875443, hp := Block69120.hp875443, r := 616984, t := 156819, hrt := by decide, hc1 := Block69120.hc1875443, hpExp := Block69120.hpExp875443, ht := by decide },
  { original := ⟨69325, by norm_num⟩, p := 875443, hp := Block69120.hp875443, r := 643637, t := 58806, hrt := by decide, hc1 := Block69120.hc1875443, hpExp := Block69120.hpExp875443, ht := by decide },
  { original := ⟨69326, by norm_num⟩, p := 875447, hp := Block69120.hp875447, r := 77190, t := 255889, hrt := by decide, hc1 := Block69120.hc1875447, hpExp := Block69120.hpExp875447, ht := by decide },
  { original := ⟨69327, by norm_num⟩, p := 875477, hp := Block69120.hp875477, r := 335178, t := 431585, hrt := by decide, hc1 := Block69120.hc1875477, hpExp := Block69120.hpExp875477, ht := by decide },
  { original := ⟨69328, by norm_num⟩, p := 875503, hp := Block69120.hp875503, r := 588890, t := 98202, hrt := by decide, hc1 := Block69120.hc1875503, hpExp := Block69120.hpExp875503, ht := by decide },
  { original := ⟨69329, by norm_num⟩, p := 875503, hp := Block69120.hp875503, r := 604036, t := 509547, hrt := by decide, hc1 := Block69120.hc1875503, hpExp := Block69120.hpExp875503, ht := by decide },
  { original := ⟨69330, by norm_num⟩, p := 875503, hp := Block69120.hp875503, r := 730852, t := 267754, hrt := by decide, hc1 := Block69120.hc1875503, hpExp := Block69120.hpExp875503, ht := by decide },
  { original := ⟨69331, by norm_num⟩, p := 875509, hp := Block69120.hp875509, r := 246135, t := 190756, hrt := by decide, hc1 := Block69120.hc1875509, hpExp := Block69120.hpExp875509, ht := by decide },
  { original := ⟨69332, by norm_num⟩, p := 875543, hp := Block69120.hp875543, r := 293990, t := 834001, hrt := by decide, hc1 := Block69120.hc1875543, hpExp := Block69120.hpExp875543, ht := by decide },
  { original := ⟨69333, by norm_num⟩, p := 875543, hp := Block69120.hp875543, r := 420188, t := 557194, hrt := by decide, hc1 := Block69120.hc1875543, hpExp := Block69120.hpExp875543, ht := by decide },
  { original := ⟨69334, by norm_num⟩, p := 875543, hp := Block69120.hp875543, r := 464431, t := 359891, hrt := by decide, hc1 := Block69120.hc1875543, hpExp := Block69120.hpExp875543, ht := by decide },
  { original := ⟨69335, by norm_num⟩, p := 875579, hp := Block69120.hp875579, r := 256797, t := 382409, hrt := by decide, hc1 := Block69120.hc1875579, hpExp := Block69120.hpExp875579, ht := by decide },
  { original := ⟨69336, by norm_num⟩, p := 875591, hp := Block69120.hp875591, r := 405734, t := 628365, hrt := by decide, hc1 := Block69120.hc1875591, hpExp := Block69120.hpExp875591, ht := by decide },
  { original := ⟨69337, by norm_num⟩, p := 875621, hp := Block69120.hp875621, r := 96848, t := 558530, hrt := by decide, hc1 := Block69120.hc1875621, hpExp := Block69120.hpExp875621, ht := by decide },
  { original := ⟨69338, by norm_num⟩, p := 875621, hp := Block69120.hp875621, r := 552035, t := 431302, hrt := by decide, hc1 := Block69120.hc1875621, hpExp := Block69120.hpExp875621, ht := by decide },
  { original := ⟨69339, by norm_num⟩, p := 875621, hp := Block69120.hp875621, r := 798938, t := 761410, hrt := by decide, hc1 := Block69120.hc1875621, hpExp := Block69120.hpExp875621, ht := by decide },
  { original := ⟨69340, by norm_num⟩, p := 875629, hp := Block69120.hp875629, r := 86665, t := 738574, hrt := by decide, hc1 := Block69120.hc1875629, hpExp := Block69120.hpExp875629, ht := by decide },
  { original := ⟨69341, by norm_num⟩, p := 875629, hp := Block69120.hp875629, r := 298384, t := 366476, hrt := by decide, hc1 := Block69120.hc1875629, hpExp := Block69120.hpExp875629, ht := by decide },
  { original := ⟨69342, by norm_num⟩, p := 875629, hp := Block69120.hp875629, r := 845836, t := 646208, hrt := by decide, hc1 := Block69120.hc1875629, hpExp := Block69120.hpExp875629, ht := by decide },
  { original := ⟨69343, by norm_num⟩, p := 875647, hp := Block69120.hp875647, r := 644723, t := 27553, hrt := by decide, hc1 := Block69120.hc1875647, hpExp := Block69120.hpExp875647, ht := by decide },
  { original := ⟨69344, by norm_num⟩, p := 875659, hp := Block69120.hp875659, r := 103153, t := 161547, hrt := by decide, hc1 := Block69120.hc1875659, hpExp := Block69120.hpExp875659, ht := by decide },
  { original := ⟨69345, by norm_num⟩, p := 875681, hp := Block69120.hp875681, r := 31036, t := 307879, hrt := by decide, hc1 := Block69120.hc1875681, hpExp := Block69120.hpExp875681, ht := by decide },
  { original := ⟨69346, by norm_num⟩, p := 875681, hp := Block69120.hp875681, r := 90593, t := 583653, hrt := by decide, hc1 := Block69120.hc1875681, hpExp := Block69120.hpExp875681, ht := by decide },
  { original := ⟨69347, by norm_num⟩, p := 875681, hp := Block69120.hp875681, r := 584229, t := 859830, hrt := by decide, hc1 := Block69120.hc1875681, hpExp := Block69120.hpExp875681, ht := by decide },
  { original := ⟨69348, by norm_num⟩, p := 875711, hp := Block69120.hp875711, r := 404467, t := 701978, hrt := by decide, hc1 := Block69120.hc1875711, hpExp := Block69120.hpExp875711, ht := by decide },
  { original := ⟨69349, by norm_num⟩, p := 875731, hp := Block69120.hp875731, r := 220898, t := 440020, hrt := by decide, hc1 := Block69120.hc1875731, hpExp := Block69120.hpExp875731, ht := by decide },
  { original := ⟨69350, by norm_num⟩, p := 875741, hp := Block69120.hp875741, r := 579192, t := 873768, hrt := by decide, hc1 := Block69120.hc1875741, hpExp := Block69120.hpExp875741, ht := by decide },
  { original := ⟨69351, by norm_num⟩, p := 875759, hp := Block69120.hp875759, r := 656583, t := 416746, hrt := by decide, hc1 := Block69120.hc1875759, hpExp := Block69120.hpExp875759, ht := by decide },
  { original := ⟨69352, by norm_num⟩, p := 875761, hp := Block69120.hp875761, r := 650896, t := 234504, hrt := by decide, hc1 := Block69120.hc1875761, hpExp := Block69120.hpExp875761, ht := by decide },
  { original := ⟨69353, by norm_num⟩, p := 875779, hp := Block69120.hp875779, r := 692737, t := 80653, hrt := by decide, hc1 := Block69120.hc1875779, hpExp := Block69120.hpExp875779, ht := by decide },
  { original := ⟨69354, by norm_num⟩, p := 875783, hp := Block69120.hp875783, r := 295514, t := 840699, hrt := by decide, hc1 := Block69120.hc1875783, hpExp := Block69120.hpExp875783, ht := by decide },
  { original := ⟨69355, by norm_num⟩, p := 875821, hp := Block69120.hp875821, r := 169813, t := 798589, hrt := by decide, hc1 := Block69120.hc1875821, hpExp := Block69120.hpExp875821, ht := by decide },
  { original := ⟨69356, by norm_num⟩, p := 875837, hp := Block69120.hp875837, r := 174152, t := 70038, hrt := by decide, hc1 := Block69120.hc1875837, hpExp := Block69120.hpExp875837, ht := by decide },
  { original := ⟨69357, by norm_num⟩, p := 875851, hp := Block69120.hp875851, r := 47059, t := 531060, hrt := by decide, hc1 := Block69120.hc1875851, hpExp := Block69120.hpExp875851, ht := by decide },
  { original := ⟨69358, by norm_num⟩, p := 875851, hp := Block69120.hp875851, r := 509549, t := 472050, hrt := by decide, hc1 := Block69120.hc1875851, hpExp := Block69120.hpExp875851, ht := by decide },
  { original := ⟨69359, by norm_num⟩, p := 875851, hp := Block69120.hp875851, r := 840876, t := 748592, hrt := by decide, hc1 := Block69120.hc1875851, hpExp := Block69120.hpExp875851, ht := by decide },
  { original := ⟨69360, by norm_num⟩, p := 875893, hp := Block69120.hp875893, r := 400311, t := 24595, hrt := by decide, hc1 := Block69120.hc1875893, hpExp := Block69120.hpExp875893, ht := by decide },
  { original := ⟨69361, by norm_num⟩, p := 875923, hp := Block69120.hp875923, r := 646918, t := 113965, hrt := by decide, hc1 := Block69120.hc1875923, hpExp := Block69120.hpExp875923, ht := by decide },
  { original := ⟨69362, by norm_num⟩, p := 875929, hp := Block69120.hp875929, r := 118947, t := 581147, hrt := by decide, hc1 := Block69120.hc1875929, hpExp := Block69120.hpExp875929, ht := by decide },
  { original := ⟨69363, by norm_num⟩, p := 875929, hp := Block69120.hp875929, r := 638957, t := 215298, hrt := by decide, hc1 := Block69120.hc1875929, hpExp := Block69120.hpExp875929, ht := by decide },
  { original := ⟨69364, by norm_num⟩, p := 875929, hp := Block69120.hp875929, r := 725629, t := 79484, hrt := by decide, hc1 := Block69120.hc1875929, hpExp := Block69120.hpExp875929, ht := by decide },
  { original := ⟨69365, by norm_num⟩, p := 875933, hp := Block69120.hp875933, r := 199076, t := 49439, hrt := by decide, hc1 := Block69120.hc1875933, hpExp := Block69120.hpExp875933, ht := by decide },
  { original := ⟨69366, by norm_num⟩, p := 875947, hp := Block69120.hp875947, r := 324844, t := 761795, hrt := by decide, hc1 := Block69120.hc1875947, hpExp := Block69120.hpExp875947, ht := by decide },
  { original := ⟨69367, by norm_num⟩, p := 875969, hp := Block69120.hp875969, r := 752220, t := 181777, hrt := by decide, hc1 := Block69120.hc1875969, hpExp := Block69120.hpExp875969, ht := by decide },
  { original := ⟨69368, by norm_num⟩, p := 875981, hp := Block69120.hp875981, r := 260445, t := 843586, hrt := by decide, hc1 := Block69120.hc1875981, hpExp := Block69120.hpExp875981, ht := by decide },
  { original := ⟨69369, by norm_num⟩, p := 875981, hp := Block69120.hp875981, r := 457675, t := 589962, hrt := by decide, hc1 := Block69120.hc1875981, hpExp := Block69120.hpExp875981, ht := by decide },
  { original := ⟨69370, by norm_num⟩, p := 875981, hp := Block69120.hp875981, r := 719933, t := 318414, hrt := by decide, hc1 := Block69120.hc1875981, hpExp := Block69120.hpExp875981, ht := by decide },
  { original := ⟨69371, by norm_num⟩, p := 876011, hp := Block69120.hp876011, r := 505575, t := 320705, hrt := by decide, hc1 := Block69120.hc1876011, hpExp := Block69120.hpExp876011, ht := by decide },
  { original := ⟨69372, by norm_num⟩, p := 876013, hp := Block69120.hp876013, r := 99709, t := 161328, hrt := by decide, hc1 := Block69120.hc1876013, hpExp := Block69120.hpExp876013, ht := by decide },
  { original := ⟨69373, by norm_num⟩, p := 876067, hp := Block69120.hp876067, r := 305395, t := 479587, hrt := by decide, hc1 := Block69120.hc1876067, hpExp := Block69120.hpExp876067, ht := by decide },
  { original := ⟨69374, by norm_num⟩, p := 876077, hp := Block69120.hp876077, r := 198310, t := 150580, hrt := by decide, hc1 := Block69120.hc1876077, hpExp := Block69120.hpExp876077, ht := by decide },
  { original := ⟨69375, by norm_num⟩, p := 876077, hp := Block69120.hp876077, r := 323341, t := 589452, hrt := by decide, hc1 := Block69120.hc1876077, hpExp := Block69120.hpExp876077, ht := by decide },
  { original := ⟨69376, by norm_num⟩, p := 876077, hp := Block69120.hp876077, r := 526363, t := 136045, hrt := by decide, hc1 := Block69120.hc1876077, hpExp := Block69120.hpExp876077, ht := by decide },
  { original := ⟨69377, by norm_num⟩, p := 876079, hp := Block69120.hp876079, r := 334431, t := 66035, hrt := by decide, hc1 := Block69120.hc1876079, hpExp := Block69120.hpExp876079, ht := by decide },
  { original := ⟨69378, by norm_num⟩, p := 876103, hp := Block69120.hp876103, r := 824002, t := 394759, hrt := by decide, hc1 := Block69120.hc1876103, hpExp := Block69120.hpExp876103, ht := by decide },
  { original := ⟨69379, by norm_num⟩, p := 876107, hp := Block69120.hp876107, r := 344172, t := 420794, hrt := by decide, hc1 := Block69120.hc1876107, hpExp := Block69120.hpExp876107, ht := by decide },
  { original := ⟨69380, by norm_num⟩, p := 876121, hp := Block69120.hp876121, r := 575380, t := 86244, hrt := by decide, hc1 := Block69120.hc1876121, hpExp := Block69120.hpExp876121, ht := by decide },
  { original := ⟨69381, by norm_num⟩, p := 876149, hp := Block69120.hp876149, r := 468397, t := 332440, hrt := by decide, hc1 := Block69120.hc1876149, hpExp := Block69120.hpExp876149, ht := by decide },
  { original := ⟨69382, by norm_num⟩, p := 876199, hp := Block69120.hp876199, r := 543191, t := 84447, hrt := by decide, hc1 := Block69120.hc1876199, hpExp := Block69120.hpExp876199, ht := by decide },
  { original := ⟨69383, by norm_num⟩, p := 876203, hp := Block69120.hp876203, r := 464113, t := 268364, hrt := by decide, hc1 := Block69120.hc1876203, hpExp := Block69120.hpExp876203, ht := by decide },
  { original := ⟨69384, by norm_num⟩, p := 876229, hp := Block69120.hp876229, r := 128503, t := 191144, hrt := by decide, hc1 := Block69120.hc1876229, hpExp := Block69120.hpExp876229, ht := by decide },
  { original := ⟨69385, by norm_num⟩, p := 876233, hp := Block69120.hp876233, r := 545668, t := 797223, hrt := by decide, hc1 := Block69120.hc1876233, hpExp := Block69120.hpExp876233, ht := by decide },
  { original := ⟨69386, by norm_num⟩, p := 876263, hp := Block69120.hp876263, r := 208173, t := 804364, hrt := by decide, hc1 := Block69120.hc1876263, hpExp := Block69120.hpExp876263, ht := by decide },
  { original := ⟨69387, by norm_num⟩, p := 876263, hp := Block69120.hp876263, r := 631719, t := 704294, hrt := by decide, hc1 := Block69120.hc1876263, hpExp := Block69120.hpExp876263, ht := by decide },
  { original := ⟨69388, by norm_num⟩, p := 876263, hp := Block69120.hp876263, r := 794565, t := 243868, hrt := by decide, hc1 := Block69120.hc1876263, hpExp := Block69120.hpExp876263, ht := by decide },
  { original := ⟨69389, by norm_num⟩, p := 876287, hp := Block69120.hp876287, r := 475733, t := 237069, hrt := by decide, hc1 := Block69120.hc1876287, hpExp := Block69120.hpExp876287, ht := by decide },
  { original := ⟨69390, by norm_num⟩, p := 876287, hp := Block69120.hp876287, r := 518721, t := 842233, hrt := by decide, hc1 := Block69120.hc1876287, hpExp := Block69120.hpExp876287, ht := by decide },
  { original := ⟨69391, by norm_num⟩, p := 876287, hp := Block69120.hp876287, r := 561309, t := 673272, hrt := by decide, hc1 := Block69120.hc1876287, hpExp := Block69120.hpExp876287, ht := by decide },
  { original := ⟨69392, by norm_num⟩, p := 876301, hp := Block69120.hp876301, r := 274087, t := 541901, hrt := by decide, hc1 := Block69120.hc1876301, hpExp := Block69120.hpExp876301, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime69120 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert69120 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert69120_original : CertSeq 69120 cert69120 := by intro i; fin_cases i <;> rfl

theorem cert69120_rawRoot (i : Fin 256) : rawEval (cert69120 i).p (cert69120 i).r = 0 := by
  exact cert_rawRoot (cert69120 i)

@[simp] theorem prime69120_absNorm (i : Fin 256) :
    (prime69120 i).asIdeal.absNorm = (cert69120 i).p := by
  simp [prime69120]

@[simp] theorem prime69120_inertiaDeg (i : Fin 256) :
    (prime69120 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime69120]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert69120_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert69120_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime69120_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime69120_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
