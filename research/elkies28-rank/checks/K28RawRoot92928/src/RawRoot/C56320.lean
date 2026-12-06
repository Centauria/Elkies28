import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block56320
theorem hp699493 : Nat.Prime 699493 := by norm_num
theorem hc1699493 : (K28Cubic.c1 : ZMod 699493) ≠ 0 := by decide
theorem hpExp699493 : ¬ 699493 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 699493 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp699521 : Nat.Prime 699521 := by norm_num
theorem hc1699521 : (K28Cubic.c1 : ZMod 699521) ≠ 0 := by decide
theorem hpExp699521 : ¬ 699521 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 699521 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp699527 : Nat.Prime 699527 := by norm_num
theorem hc1699527 : (K28Cubic.c1 : ZMod 699527) ≠ 0 := by decide
theorem hpExp699527 : ¬ 699527 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 699527 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp699541 : Nat.Prime 699541 := by norm_num
theorem hc1699541 : (K28Cubic.c1 : ZMod 699541) ≠ 0 := by decide
theorem hpExp699541 : ¬ 699541 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 699541 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp699557 : Nat.Prime 699557 := by norm_num
theorem hc1699557 : (K28Cubic.c1 : ZMod 699557) ≠ 0 := by decide
theorem hpExp699557 : ¬ 699557 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 699557 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp699571 : Nat.Prime 699571 := by norm_num
theorem hc1699571 : (K28Cubic.c1 : ZMod 699571) ≠ 0 := by decide
theorem hpExp699571 : ¬ 699571 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 699571 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp699617 : Nat.Prime 699617 := by norm_num
theorem hc1699617 : (K28Cubic.c1 : ZMod 699617) ≠ 0 := by decide
theorem hpExp699617 : ¬ 699617 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 699617 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp699709 : Nat.Prime 699709 := by norm_num
theorem hc1699709 : (K28Cubic.c1 : ZMod 699709) ≠ 0 := by decide
theorem hpExp699709 : ¬ 699709 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 699709 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp699719 : Nat.Prime 699719 := by norm_num
theorem hc1699719 : (K28Cubic.c1 : ZMod 699719) ≠ 0 := by decide
theorem hpExp699719 : ¬ 699719 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 699719 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp699733 : Nat.Prime 699733 := by norm_num
theorem hc1699733 : (K28Cubic.c1 : ZMod 699733) ≠ 0 := by decide
theorem hpExp699733 : ¬ 699733 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 699733 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp699757 : Nat.Prime 699757 := by norm_num
theorem hc1699757 : (K28Cubic.c1 : ZMod 699757) ≠ 0 := by decide
theorem hpExp699757 : ¬ 699757 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 699757 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp699767 : Nat.Prime 699767 := by norm_num
theorem hc1699767 : (K28Cubic.c1 : ZMod 699767) ≠ 0 := by decide
theorem hpExp699767 : ¬ 699767 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 699767 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp699791 : Nat.Prime 699791 := by norm_num
theorem hc1699791 : (K28Cubic.c1 : ZMod 699791) ≠ 0 := by decide
theorem hpExp699791 : ¬ 699791 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 699791 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp699793 : Nat.Prime 699793 := by norm_num
theorem hc1699793 : (K28Cubic.c1 : ZMod 699793) ≠ 0 := by decide
theorem hpExp699793 : ¬ 699793 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 699793 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp699817 : Nat.Prime 699817 := by norm_num
theorem hc1699817 : (K28Cubic.c1 : ZMod 699817) ≠ 0 := by decide
theorem hpExp699817 : ¬ 699817 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 699817 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp699823 : Nat.Prime 699823 := by norm_num
theorem hc1699823 : (K28Cubic.c1 : ZMod 699823) ≠ 0 := by decide
theorem hpExp699823 : ¬ 699823 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 699823 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp699931 : Nat.Prime 699931 := by norm_num
theorem hc1699931 : (K28Cubic.c1 : ZMod 699931) ≠ 0 := by decide
theorem hpExp699931 : ¬ 699931 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 699931 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp699947 : Nat.Prime 699947 := by norm_num
theorem hc1699947 : (K28Cubic.c1 : ZMod 699947) ≠ 0 := by decide
theorem hpExp699947 : ¬ 699947 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 699947 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp699961 : Nat.Prime 699961 := by norm_num
theorem hc1699961 : (K28Cubic.c1 : ZMod 699961) ≠ 0 := by decide
theorem hpExp699961 : ¬ 699961 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 699961 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp699967 : Nat.Prime 699967 := by norm_num
theorem hc1699967 : (K28Cubic.c1 : ZMod 699967) ≠ 0 := by decide
theorem hpExp699967 : ¬ 699967 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 699967 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp700001 : Nat.Prime 700001 := by norm_num
theorem hc1700001 : (K28Cubic.c1 : ZMod 700001) ≠ 0 := by decide
theorem hpExp700001 : ¬ 700001 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 700001 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp700057 : Nat.Prime 700057 := by norm_num
theorem hc1700057 : (K28Cubic.c1 : ZMod 700057) ≠ 0 := by decide
theorem hpExp700057 : ¬ 700057 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 700057 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp700079 : Nat.Prime 700079 := by norm_num
theorem hc1700079 : (K28Cubic.c1 : ZMod 700079) ≠ 0 := by decide
theorem hpExp700079 : ¬ 700079 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 700079 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp700081 : Nat.Prime 700081 := by norm_num
theorem hc1700081 : (K28Cubic.c1 : ZMod 700081) ≠ 0 := by decide
theorem hpExp700081 : ¬ 700081 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 700081 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp700087 : Nat.Prime 700087 := by norm_num
theorem hc1700087 : (K28Cubic.c1 : ZMod 700087) ≠ 0 := by decide
theorem hpExp700087 : ¬ 700087 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 700087 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp700103 : Nat.Prime 700103 := by norm_num
theorem hc1700103 : (K28Cubic.c1 : ZMod 700103) ≠ 0 := by decide
theorem hpExp700103 : ¬ 700103 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 700103 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp700109 : Nat.Prime 700109 := by norm_num
theorem hc1700109 : (K28Cubic.c1 : ZMod 700109) ≠ 0 := by decide
theorem hpExp700109 : ¬ 700109 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 700109 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp700127 : Nat.Prime 700127 := by norm_num
theorem hc1700127 : (K28Cubic.c1 : ZMod 700127) ≠ 0 := by decide
theorem hpExp700127 : ¬ 700127 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 700127 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp700129 : Nat.Prime 700129 := by norm_num
theorem hc1700129 : (K28Cubic.c1 : ZMod 700129) ≠ 0 := by decide
theorem hpExp700129 : ¬ 700129 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 700129 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp700171 : Nat.Prime 700171 := by norm_num
theorem hc1700171 : (K28Cubic.c1 : ZMod 700171) ≠ 0 := by decide
theorem hpExp700171 : ¬ 700171 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 700171 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp700201 : Nat.Prime 700201 := by norm_num
theorem hc1700201 : (K28Cubic.c1 : ZMod 700201) ≠ 0 := by decide
theorem hpExp700201 : ¬ 700201 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 700201 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp700223 : Nat.Prime 700223 := by norm_num
theorem hc1700223 : (K28Cubic.c1 : ZMod 700223) ≠ 0 := by decide
theorem hpExp700223 : ¬ 700223 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 700223 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp700237 : Nat.Prime 700237 := by norm_num
theorem hc1700237 : (K28Cubic.c1 : ZMod 700237) ≠ 0 := by decide
theorem hpExp700237 : ¬ 700237 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 700237 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp700241 : Nat.Prime 700241 := by norm_num
theorem hc1700241 : (K28Cubic.c1 : ZMod 700241) ≠ 0 := by decide
theorem hpExp700241 : ¬ 700241 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 700241 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp700277 : Nat.Prime 700277 := by norm_num
theorem hc1700277 : (K28Cubic.c1 : ZMod 700277) ≠ 0 := by decide
theorem hpExp700277 : ¬ 700277 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 700277 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp700307 : Nat.Prime 700307 := by norm_num
theorem hc1700307 : (K28Cubic.c1 : ZMod 700307) ≠ 0 := by decide
theorem hpExp700307 : ¬ 700307 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 700307 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp700319 : Nat.Prime 700319 := by norm_num
theorem hc1700319 : (K28Cubic.c1 : ZMod 700319) ≠ 0 := by decide
theorem hpExp700319 : ¬ 700319 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 700319 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp700331 : Nat.Prime 700331 := by norm_num
theorem hc1700331 : (K28Cubic.c1 : ZMod 700331) ≠ 0 := by decide
theorem hpExp700331 : ¬ 700331 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 700331 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp700363 : Nat.Prime 700363 := by norm_num
theorem hc1700363 : (K28Cubic.c1 : ZMod 700363) ≠ 0 := by decide
theorem hpExp700363 : ¬ 700363 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 700363 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp700367 : Nat.Prime 700367 := by norm_num
theorem hc1700367 : (K28Cubic.c1 : ZMod 700367) ≠ 0 := by decide
theorem hpExp700367 : ¬ 700367 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 700367 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp700387 : Nat.Prime 700387 := by norm_num
theorem hc1700387 : (K28Cubic.c1 : ZMod 700387) ≠ 0 := by decide
theorem hpExp700387 : ¬ 700387 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 700387 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp700429 : Nat.Prime 700429 := by norm_num
theorem hc1700429 : (K28Cubic.c1 : ZMod 700429) ≠ 0 := by decide
theorem hpExp700429 : ¬ 700429 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 700429 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp700433 : Nat.Prime 700433 := by norm_num
theorem hc1700433 : (K28Cubic.c1 : ZMod 700433) ≠ 0 := by decide
theorem hpExp700433 : ¬ 700433 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 700433 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp700471 : Nat.Prime 700471 := by norm_num
theorem hc1700471 : (K28Cubic.c1 : ZMod 700471) ≠ 0 := by decide
theorem hpExp700471 : ¬ 700471 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 700471 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp700537 : Nat.Prime 700537 := by norm_num
theorem hc1700537 : (K28Cubic.c1 : ZMod 700537) ≠ 0 := by decide
theorem hpExp700537 : ¬ 700537 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 700537 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp700571 : Nat.Prime 700571 := by norm_num
theorem hc1700571 : (K28Cubic.c1 : ZMod 700571) ≠ 0 := by decide
theorem hpExp700571 : ¬ 700571 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 700571 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp700591 : Nat.Prime 700591 := by norm_num
theorem hc1700591 : (K28Cubic.c1 : ZMod 700591) ≠ 0 := by decide
theorem hpExp700591 : ¬ 700591 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 700591 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp700597 : Nat.Prime 700597 := by norm_num
theorem hc1700597 : (K28Cubic.c1 : ZMod 700597) ≠ 0 := by decide
theorem hpExp700597 : ¬ 700597 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 700597 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp700639 : Nat.Prime 700639 := by norm_num
theorem hc1700639 : (K28Cubic.c1 : ZMod 700639) ≠ 0 := by decide
theorem hpExp700639 : ¬ 700639 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 700639 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp700717 : Nat.Prime 700717 := by norm_num
theorem hc1700717 : (K28Cubic.c1 : ZMod 700717) ≠ 0 := by decide
theorem hpExp700717 : ¬ 700717 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 700717 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp700751 : Nat.Prime 700751 := by norm_num
theorem hc1700751 : (K28Cubic.c1 : ZMod 700751) ≠ 0 := by decide
theorem hpExp700751 : ¬ 700751 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 700751 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp700759 : Nat.Prime 700759 := by norm_num
theorem hc1700759 : (K28Cubic.c1 : ZMod 700759) ≠ 0 := by decide
theorem hpExp700759 : ¬ 700759 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 700759 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp700781 : Nat.Prime 700781 := by norm_num
theorem hc1700781 : (K28Cubic.c1 : ZMod 700781) ≠ 0 := by decide
theorem hpExp700781 : ¬ 700781 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 700781 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp700789 : Nat.Prime 700789 := by norm_num
theorem hc1700789 : (K28Cubic.c1 : ZMod 700789) ≠ 0 := by decide
theorem hpExp700789 : ¬ 700789 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 700789 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp700801 : Nat.Prime 700801 := by norm_num
theorem hc1700801 : (K28Cubic.c1 : ZMod 700801) ≠ 0 := by decide
theorem hpExp700801 : ¬ 700801 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 700801 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp700811 : Nat.Prime 700811 := by norm_num
theorem hc1700811 : (K28Cubic.c1 : ZMod 700811) ≠ 0 := by decide
theorem hpExp700811 : ¬ 700811 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 700811 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp700849 : Nat.Prime 700849 := by norm_num
theorem hc1700849 : (K28Cubic.c1 : ZMod 700849) ≠ 0 := by decide
theorem hpExp700849 : ¬ 700849 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 700849 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp700877 : Nat.Prime 700877 := by norm_num
theorem hc1700877 : (K28Cubic.c1 : ZMod 700877) ≠ 0 := by decide
theorem hpExp700877 : ¬ 700877 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 700877 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp700897 : Nat.Prime 700897 := by norm_num
theorem hc1700897 : (K28Cubic.c1 : ZMod 700897) ≠ 0 := by decide
theorem hpExp700897 : ¬ 700897 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 700897 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp700919 : Nat.Prime 700919 := by norm_num
theorem hc1700919 : (K28Cubic.c1 : ZMod 700919) ≠ 0 := by decide
theorem hpExp700919 : ¬ 700919 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 700919 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp700937 : Nat.Prime 700937 := by norm_num
theorem hc1700937 : (K28Cubic.c1 : ZMod 700937) ≠ 0 := by decide
theorem hpExp700937 : ¬ 700937 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 700937 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp700949 : Nat.Prime 700949 := by norm_num
theorem hc1700949 : (K28Cubic.c1 : ZMod 700949) ≠ 0 := by decide
theorem hpExp700949 : ¬ 700949 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 700949 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp700963 : Nat.Prime 700963 := by norm_num
theorem hc1700963 : (K28Cubic.c1 : ZMod 700963) ≠ 0 := by decide
theorem hpExp700963 : ¬ 700963 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 700963 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp701011 : Nat.Prime 701011 := by norm_num
theorem hc1701011 : (K28Cubic.c1 : ZMod 701011) ≠ 0 := by decide
theorem hpExp701011 : ¬ 701011 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 701011 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp701033 : Nat.Prime 701033 := by norm_num
theorem hc1701033 : (K28Cubic.c1 : ZMod 701033) ≠ 0 := by decide
theorem hpExp701033 : ¬ 701033 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 701033 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp701047 : Nat.Prime 701047 := by norm_num
theorem hc1701047 : (K28Cubic.c1 : ZMod 701047) ≠ 0 := by decide
theorem hpExp701047 : ¬ 701047 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 701047 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp701089 : Nat.Prime 701089 := by norm_num
theorem hc1701089 : (K28Cubic.c1 : ZMod 701089) ≠ 0 := by decide
theorem hpExp701089 : ¬ 701089 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 701089 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp701117 : Nat.Prime 701117 := by norm_num
theorem hc1701117 : (K28Cubic.c1 : ZMod 701117) ≠ 0 := by decide
theorem hpExp701117 : ¬ 701117 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 701117 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp701159 : Nat.Prime 701159 := by norm_num
theorem hc1701159 : (K28Cubic.c1 : ZMod 701159) ≠ 0 := by decide
theorem hpExp701159 : ¬ 701159 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 701159 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp701177 : Nat.Prime 701177 := by norm_num
theorem hc1701177 : (K28Cubic.c1 : ZMod 701177) ≠ 0 := by decide
theorem hpExp701177 : ¬ 701177 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 701177 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp701209 : Nat.Prime 701209 := by norm_num
theorem hc1701209 : (K28Cubic.c1 : ZMod 701209) ≠ 0 := by decide
theorem hpExp701209 : ¬ 701209 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 701209 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp701219 : Nat.Prime 701219 := by norm_num
theorem hc1701219 : (K28Cubic.c1 : ZMod 701219) ≠ 0 := by decide
theorem hpExp701219 : ¬ 701219 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 701219 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp701227 : Nat.Prime 701227 := by norm_num
theorem hc1701227 : (K28Cubic.c1 : ZMod 701227) ≠ 0 := by decide
theorem hpExp701227 : ¬ 701227 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 701227 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp701257 : Nat.Prime 701257 := by norm_num
theorem hc1701257 : (K28Cubic.c1 : ZMod 701257) ≠ 0 := by decide
theorem hpExp701257 : ¬ 701257 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 701257 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp701279 : Nat.Prime 701279 := by norm_num
theorem hc1701279 : (K28Cubic.c1 : ZMod 701279) ≠ 0 := by decide
theorem hpExp701279 : ¬ 701279 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 701279 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp701291 : Nat.Prime 701291 := by norm_num
theorem hc1701291 : (K28Cubic.c1 : ZMod 701291) ≠ 0 := by decide
theorem hpExp701291 : ¬ 701291 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 701291 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp701299 : Nat.Prime 701299 := by norm_num
theorem hc1701299 : (K28Cubic.c1 : ZMod 701299) ≠ 0 := by decide
theorem hpExp701299 : ¬ 701299 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 701299 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp701329 : Nat.Prime 701329 := by norm_num
theorem hc1701329 : (K28Cubic.c1 : ZMod 701329) ≠ 0 := by decide
theorem hpExp701329 : ¬ 701329 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 701329 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp701341 : Nat.Prime 701341 := by norm_num
theorem hc1701341 : (K28Cubic.c1 : ZMod 701341) ≠ 0 := by decide
theorem hpExp701341 : ¬ 701341 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 701341 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp701359 : Nat.Prime 701359 := by norm_num
theorem hc1701359 : (K28Cubic.c1 : ZMod 701359) ≠ 0 := by decide
theorem hpExp701359 : ¬ 701359 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 701359 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp701377 : Nat.Prime 701377 := by norm_num
theorem hc1701377 : (K28Cubic.c1 : ZMod 701377) ≠ 0 := by decide
theorem hpExp701377 : ¬ 701377 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 701377 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp701383 : Nat.Prime 701383 := by norm_num
theorem hc1701383 : (K28Cubic.c1 : ZMod 701383) ≠ 0 := by decide
theorem hpExp701383 : ¬ 701383 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 701383 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp701399 : Nat.Prime 701399 := by norm_num
theorem hc1701399 : (K28Cubic.c1 : ZMod 701399) ≠ 0 := by decide
theorem hpExp701399 : ¬ 701399 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 701399 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp701401 : Nat.Prime 701401 := by norm_num
theorem hc1701401 : (K28Cubic.c1 : ZMod 701401) ≠ 0 := by decide
theorem hpExp701401 : ¬ 701401 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 701401 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp701413 : Nat.Prime 701413 := by norm_num
theorem hc1701413 : (K28Cubic.c1 : ZMod 701413) ≠ 0 := by decide
theorem hpExp701413 : ¬ 701413 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 701413 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp701419 : Nat.Prime 701419 := by norm_num
theorem hc1701419 : (K28Cubic.c1 : ZMod 701419) ≠ 0 := by decide
theorem hpExp701419 : ¬ 701419 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 701419 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp701443 : Nat.Prime 701443 := by norm_num
theorem hc1701443 : (K28Cubic.c1 : ZMod 701443) ≠ 0 := by decide
theorem hpExp701443 : ¬ 701443 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 701443 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp701447 : Nat.Prime 701447 := by norm_num
theorem hc1701447 : (K28Cubic.c1 : ZMod 701447) ≠ 0 := by decide
theorem hpExp701447 : ¬ 701447 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 701447 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp701453 : Nat.Prime 701453 := by norm_num
theorem hc1701453 : (K28Cubic.c1 : ZMod 701453) ≠ 0 := by decide
theorem hpExp701453 : ¬ 701453 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 701453 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp701479 : Nat.Prime 701479 := by norm_num
theorem hc1701479 : (K28Cubic.c1 : ZMod 701479) ≠ 0 := by decide
theorem hpExp701479 : ¬ 701479 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 701479 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp701497 : Nat.Prime 701497 := by norm_num
theorem hc1701497 : (K28Cubic.c1 : ZMod 701497) ≠ 0 := by decide
theorem hpExp701497 : ¬ 701497 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 701497 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp701507 : Nat.Prime 701507 := by norm_num
theorem hc1701507 : (K28Cubic.c1 : ZMod 701507) ≠ 0 := by decide
theorem hpExp701507 : ¬ 701507 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 701507 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp701509 : Nat.Prime 701509 := by norm_num
theorem hc1701509 : (K28Cubic.c1 : ZMod 701509) ≠ 0 := by decide
theorem hpExp701509 : ¬ 701509 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 701509 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp701527 : Nat.Prime 701527 := by norm_num
theorem hc1701527 : (K28Cubic.c1 : ZMod 701527) ≠ 0 := by decide
theorem hpExp701527 : ¬ 701527 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 701527 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp701531 : Nat.Prime 701531 := by norm_num
theorem hc1701531 : (K28Cubic.c1 : ZMod 701531) ≠ 0 := by decide
theorem hpExp701531 : ¬ 701531 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 701531 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp701593 : Nat.Prime 701593 := by norm_num
theorem hc1701593 : (K28Cubic.c1 : ZMod 701593) ≠ 0 := by decide
theorem hpExp701593 : ¬ 701593 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 701593 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp701621 : Nat.Prime 701621 := by norm_num
theorem hc1701621 : (K28Cubic.c1 : ZMod 701621) ≠ 0 := by decide
theorem hpExp701621 : ¬ 701621 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 701621 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp701627 : Nat.Prime 701627 := by norm_num
theorem hc1701627 : (K28Cubic.c1 : ZMod 701627) ≠ 0 := by decide
theorem hpExp701627 : ¬ 701627 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 701627 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp701629 : Nat.Prime 701629 := by norm_num
theorem hc1701629 : (K28Cubic.c1 : ZMod 701629) ≠ 0 := by decide
theorem hpExp701629 : ¬ 701629 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 701629 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp701653 : Nat.Prime 701653 := by norm_num
theorem hc1701653 : (K28Cubic.c1 : ZMod 701653) ≠ 0 := by decide
theorem hpExp701653 : ¬ 701653 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 701653 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp701671 : Nat.Prime 701671 := by norm_num
theorem hc1701671 : (K28Cubic.c1 : ZMod 701671) ≠ 0 := by decide
theorem hpExp701671 : ¬ 701671 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 701671 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp701681 : Nat.Prime 701681 := by norm_num
theorem hc1701681 : (K28Cubic.c1 : ZMod 701681) ≠ 0 := by decide
theorem hpExp701681 : ¬ 701681 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 701681 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp701699 : Nat.Prime 701699 := by norm_num
theorem hc1701699 : (K28Cubic.c1 : ZMod 701699) ≠ 0 := by decide
theorem hpExp701699 : ¬ 701699 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 701699 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp701719 : Nat.Prime 701719 := by norm_num
theorem hc1701719 : (K28Cubic.c1 : ZMod 701719) ≠ 0 := by decide
theorem hpExp701719 : ¬ 701719 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 701719 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp701731 : Nat.Prime 701731 := by norm_num
theorem hc1701731 : (K28Cubic.c1 : ZMod 701731) ≠ 0 := by decide
theorem hpExp701731 : ¬ 701731 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 701731 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp701741 : Nat.Prime 701741 := by norm_num
theorem hc1701741 : (K28Cubic.c1 : ZMod 701741) ≠ 0 := by decide
theorem hpExp701741 : ¬ 701741 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 701741 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp701783 : Nat.Prime 701783 := by norm_num
theorem hc1701783 : (K28Cubic.c1 : ZMod 701783) ≠ 0 := by decide
theorem hpExp701783 : ¬ 701783 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 701783 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp701791 : Nat.Prime 701791 := by norm_num
theorem hc1701791 : (K28Cubic.c1 : ZMod 701791) ≠ 0 := by decide
theorem hpExp701791 : ¬ 701791 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 701791 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp701837 : Nat.Prime 701837 := by norm_num
theorem hc1701837 : (K28Cubic.c1 : ZMod 701837) ≠ 0 := by decide
theorem hpExp701837 : ¬ 701837 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 701837 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp701863 : Nat.Prime 701863 := by norm_num
theorem hc1701863 : (K28Cubic.c1 : ZMod 701863) ≠ 0 := by decide
theorem hpExp701863 : ¬ 701863 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 701863 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp701881 : Nat.Prime 701881 := by norm_num
theorem hc1701881 : (K28Cubic.c1 : ZMod 701881) ≠ 0 := by decide
theorem hpExp701881 : ¬ 701881 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 701881 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp701951 : Nat.Prime 701951 := by norm_num
theorem hc1701951 : (K28Cubic.c1 : ZMod 701951) ≠ 0 := by decide
theorem hpExp701951 : ¬ 701951 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 701951 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp701957 : Nat.Prime 701957 := by norm_num
theorem hc1701957 : (K28Cubic.c1 : ZMod 701957) ≠ 0 := by decide
theorem hpExp701957 : ¬ 701957 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 701957 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp701963 : Nat.Prime 701963 := by norm_num
theorem hc1701963 : (K28Cubic.c1 : ZMod 701963) ≠ 0 := by decide
theorem hpExp701963 : ¬ 701963 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 701963 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp701969 : Nat.Prime 701969 := by norm_num
theorem hc1701969 : (K28Cubic.c1 : ZMod 701969) ≠ 0 := by decide
theorem hpExp701969 : ¬ 701969 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 701969 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp702017 : Nat.Prime 702017 := by norm_num
theorem hc1702017 : (K28Cubic.c1 : ZMod 702017) ≠ 0 := by decide
theorem hpExp702017 : ¬ 702017 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 702017 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp702067 : Nat.Prime 702067 := by norm_num
theorem hc1702067 : (K28Cubic.c1 : ZMod 702067) ≠ 0 := by decide
theorem hpExp702067 : ¬ 702067 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 702067 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp702077 : Nat.Prime 702077 := by norm_num
theorem hc1702077 : (K28Cubic.c1 : ZMod 702077) ≠ 0 := by decide
theorem hpExp702077 : ¬ 702077 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 702077 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp702127 : Nat.Prime 702127 := by norm_num
theorem hc1702127 : (K28Cubic.c1 : ZMod 702127) ≠ 0 := by decide
theorem hpExp702127 : ¬ 702127 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 702127 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp702131 : Nat.Prime 702131 := by norm_num
theorem hc1702131 : (K28Cubic.c1 : ZMod 702131) ≠ 0 := by decide
theorem hpExp702131 : ¬ 702131 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 702131 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp702137 : Nat.Prime 702137 := by norm_num
theorem hc1702137 : (K28Cubic.c1 : ZMod 702137) ≠ 0 := by decide
theorem hpExp702137 : ¬ 702137 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 702137 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp702139 : Nat.Prime 702139 := by norm_num
theorem hc1702139 : (K28Cubic.c1 : ZMod 702139) ≠ 0 := by decide
theorem hpExp702139 : ¬ 702139 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 702139 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp702179 : Nat.Prime 702179 := by norm_num
theorem hc1702179 : (K28Cubic.c1 : ZMod 702179) ≠ 0 := by decide
theorem hpExp702179 : ¬ 702179 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 702179 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp702193 : Nat.Prime 702193 := by norm_num
theorem hc1702193 : (K28Cubic.c1 : ZMod 702193) ≠ 0 := by decide
theorem hpExp702193 : ¬ 702193 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 702193 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp702199 : Nat.Prime 702199 := by norm_num
theorem hc1702199 : (K28Cubic.c1 : ZMod 702199) ≠ 0 := by decide
theorem hpExp702199 : ¬ 702199 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 702199 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp702211 : Nat.Prime 702211 := by norm_num
theorem hc1702211 : (K28Cubic.c1 : ZMod 702211) ≠ 0 := by decide
theorem hpExp702211 : ¬ 702211 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 702211 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp702269 : Nat.Prime 702269 := by norm_num
theorem hc1702269 : (K28Cubic.c1 : ZMod 702269) ≠ 0 := by decide
theorem hpExp702269 : ¬ 702269 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 702269 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp702283 : Nat.Prime 702283 := by norm_num
theorem hc1702283 : (K28Cubic.c1 : ZMod 702283) ≠ 0 := by decide
theorem hpExp702283 : ¬ 702283 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 702283 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp702323 : Nat.Prime 702323 := by norm_num
theorem hc1702323 : (K28Cubic.c1 : ZMod 702323) ≠ 0 := by decide
theorem hpExp702323 : ¬ 702323 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 702323 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp702337 : Nat.Prime 702337 := by norm_num
theorem hc1702337 : (K28Cubic.c1 : ZMod 702337) ≠ 0 := by decide
theorem hpExp702337 : ¬ 702337 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 702337 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp702341 : Nat.Prime 702341 := by norm_num
theorem hc1702341 : (K28Cubic.c1 : ZMod 702341) ≠ 0 := by decide
theorem hpExp702341 : ¬ 702341 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 702341 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp702347 : Nat.Prime 702347 := by norm_num
theorem hc1702347 : (K28Cubic.c1 : ZMod 702347) ≠ 0 := by decide
theorem hpExp702347 : ¬ 702347 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 702347 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp702349 : Nat.Prime 702349 := by norm_num
theorem hc1702349 : (K28Cubic.c1 : ZMod 702349) ≠ 0 := by decide
theorem hpExp702349 : ¬ 702349 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 702349 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp702353 : Nat.Prime 702353 := by norm_num
theorem hc1702353 : (K28Cubic.c1 : ZMod 702353) ≠ 0 := by decide
theorem hpExp702353 : ¬ 702353 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 702353 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp702379 : Nat.Prime 702379 := by norm_num
theorem hc1702379 : (K28Cubic.c1 : ZMod 702379) ≠ 0 := by decide
theorem hpExp702379 : ¬ 702379 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 702379 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp702391 : Nat.Prime 702391 := by norm_num
theorem hc1702391 : (K28Cubic.c1 : ZMod 702391) ≠ 0 := by decide
theorem hpExp702391 : ¬ 702391 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 702391 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp702407 : Nat.Prime 702407 := by norm_num
theorem hc1702407 : (K28Cubic.c1 : ZMod 702407) ≠ 0 := by decide
theorem hpExp702407 : ¬ 702407 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 702407 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp702413 : Nat.Prime 702413 := by norm_num
theorem hc1702413 : (K28Cubic.c1 : ZMod 702413) ≠ 0 := by decide
theorem hpExp702413 : ¬ 702413 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 702413 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp702431 : Nat.Prime 702431 := by norm_num
theorem hc1702431 : (K28Cubic.c1 : ZMod 702431) ≠ 0 := by decide
theorem hpExp702431 : ¬ 702431 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 702431 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp702433 : Nat.Prime 702433 := by norm_num
theorem hc1702433 : (K28Cubic.c1 : ZMod 702433) ≠ 0 := by decide
theorem hpExp702433 : ¬ 702433 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 702433 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp702439 : Nat.Prime 702439 := by norm_num
theorem hc1702439 : (K28Cubic.c1 : ZMod 702439) ≠ 0 := by decide
theorem hpExp702439 : ¬ 702439 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 702439 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp702451 : Nat.Prime 702451 := by norm_num
theorem hc1702451 : (K28Cubic.c1 : ZMod 702451) ≠ 0 := by decide
theorem hpExp702451 : ¬ 702451 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 702451 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp702469 : Nat.Prime 702469 := by norm_num
theorem hc1702469 : (K28Cubic.c1 : ZMod 702469) ≠ 0 := by decide
theorem hpExp702469 : ¬ 702469 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 702469 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp702497 : Nat.Prime 702497 := by norm_num
theorem hc1702497 : (K28Cubic.c1 : ZMod 702497) ≠ 0 := by decide
theorem hpExp702497 : ¬ 702497 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 702497 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp702503 : Nat.Prime 702503 := by norm_num
theorem hc1702503 : (K28Cubic.c1 : ZMod 702503) ≠ 0 := by decide
theorem hpExp702503 : ¬ 702503 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 702503 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp702523 : Nat.Prime 702523 := by norm_num
theorem hc1702523 : (K28Cubic.c1 : ZMod 702523) ≠ 0 := by decide
theorem hpExp702523 : ¬ 702523 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 702523 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp702529 : Nat.Prime 702529 := by norm_num
theorem hc1702529 : (K28Cubic.c1 : ZMod 702529) ≠ 0 := by decide
theorem hpExp702529 : ¬ 702529 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 702529 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp702551 : Nat.Prime 702551 := by norm_num
theorem hc1702551 : (K28Cubic.c1 : ZMod 702551) ≠ 0 := by decide
theorem hpExp702551 : ¬ 702551 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 702551 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp702557 : Nat.Prime 702557 := by norm_num
theorem hc1702557 : (K28Cubic.c1 : ZMod 702557) ≠ 0 := by decide
theorem hpExp702557 : ¬ 702557 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 702557 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp702587 : Nat.Prime 702587 := by norm_num
theorem hc1702587 : (K28Cubic.c1 : ZMod 702587) ≠ 0 := by decide
theorem hpExp702587 : ¬ 702587 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 702587 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp702589 : Nat.Prime 702589 := by norm_num
theorem hc1702589 : (K28Cubic.c1 : ZMod 702589) ≠ 0 := by decide
theorem hpExp702589 : ¬ 702589 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 702589 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp702599 : Nat.Prime 702599 := by norm_num
theorem hc1702599 : (K28Cubic.c1 : ZMod 702599) ≠ 0 := by decide
theorem hpExp702599 : ¬ 702599 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 702599 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp702607 : Nat.Prime 702607 := by norm_num
theorem hc1702607 : (K28Cubic.c1 : ZMod 702607) ≠ 0 := by decide
theorem hpExp702607 : ¬ 702607 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 702607 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp702701 : Nat.Prime 702701 := by norm_num
theorem hc1702701 : (K28Cubic.c1 : ZMod 702701) ≠ 0 := by decide
theorem hpExp702701 : ¬ 702701 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 702701 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp702707 : Nat.Prime 702707 := by norm_num
theorem hc1702707 : (K28Cubic.c1 : ZMod 702707) ≠ 0 := by decide
theorem hpExp702707 : ¬ 702707 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 702707 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp702721 : Nat.Prime 702721 := by norm_num
theorem hc1702721 : (K28Cubic.c1 : ZMod 702721) ≠ 0 := by decide
theorem hpExp702721 : ¬ 702721 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 702721 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp702731 : Nat.Prime 702731 := by norm_num
theorem hc1702731 : (K28Cubic.c1 : ZMod 702731) ≠ 0 := by decide
theorem hpExp702731 : ¬ 702731 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 702731 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp702733 : Nat.Prime 702733 := by norm_num
theorem hc1702733 : (K28Cubic.c1 : ZMod 702733) ≠ 0 := by decide
theorem hpExp702733 : ¬ 702733 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 702733 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp702743 : Nat.Prime 702743 := by norm_num
theorem hc1702743 : (K28Cubic.c1 : ZMod 702743) ≠ 0 := by decide
theorem hpExp702743 : ¬ 702743 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 702743 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp702787 : Nat.Prime 702787 := by norm_num
theorem hc1702787 : (K28Cubic.c1 : ZMod 702787) ≠ 0 := by decide
theorem hpExp702787 : ¬ 702787 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 702787 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp702809 : Nat.Prime 702809 := by norm_num
theorem hc1702809 : (K28Cubic.c1 : ZMod 702809) ≠ 0 := by decide
theorem hpExp702809 : ¬ 702809 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 702809 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp702853 : Nat.Prime 702853 := by norm_num
theorem hc1702853 : (K28Cubic.c1 : ZMod 702853) ≠ 0 := by decide
theorem hpExp702853 : ¬ 702853 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 702853 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp702887 : Nat.Prime 702887 := by norm_num
theorem hc1702887 : (K28Cubic.c1 : ZMod 702887) ≠ 0 := by decide
theorem hpExp702887 : ¬ 702887 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 702887 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp702913 : Nat.Prime 702913 := by norm_num
theorem hc1702913 : (K28Cubic.c1 : ZMod 702913) ≠ 0 := by decide
theorem hpExp702913 : ¬ 702913 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 702913 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp702937 : Nat.Prime 702937 := by norm_num
theorem hc1702937 : (K28Cubic.c1 : ZMod 702937) ≠ 0 := by decide
theorem hpExp702937 : ¬ 702937 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 702937 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp702983 : Nat.Prime 702983 := by norm_num
theorem hc1702983 : (K28Cubic.c1 : ZMod 702983) ≠ 0 := by decide
theorem hpExp702983 : ¬ 702983 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 702983 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp702991 : Nat.Prime 702991 := by norm_num
theorem hc1702991 : (K28Cubic.c1 : ZMod 702991) ≠ 0 := by decide
theorem hpExp702991 : ¬ 702991 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 702991 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp703013 : Nat.Prime 703013 := by norm_num
theorem hc1703013 : (K28Cubic.c1 : ZMod 703013) ≠ 0 := by decide
theorem hpExp703013 : ¬ 703013 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 703013 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp703033 : Nat.Prime 703033 := by norm_num
theorem hc1703033 : (K28Cubic.c1 : ZMod 703033) ≠ 0 := by decide
theorem hpExp703033 : ¬ 703033 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 703033 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp703039 : Nat.Prime 703039 := by norm_num
theorem hc1703039 : (K28Cubic.c1 : ZMod 703039) ≠ 0 := by decide
theorem hpExp703039 : ¬ 703039 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 703039 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp703081 : Nat.Prime 703081 := by norm_num
theorem hc1703081 : (K28Cubic.c1 : ZMod 703081) ≠ 0 := by decide
theorem hpExp703081 : ¬ 703081 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 703081 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp703121 : Nat.Prime 703121 := by norm_num
theorem hc1703121 : (K28Cubic.c1 : ZMod 703121) ≠ 0 := by decide
theorem hpExp703121 : ¬ 703121 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 703121 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block56320

/-- Raw-root certificates 56320 through 56575; original columns are stored explicitly. -/
def cert56320 : Fin 256 → RootCert := ![
  { original := ⟨56337, by norm_num⟩, p := 699493, hp := Block56320.hp699493, r := 400697, t := 567962, hrt := by decide, hc1 := Block56320.hc1699493, hpExp := Block56320.hpExp699493, ht := by decide },
  { original := ⟨56338, by norm_num⟩, p := 699521, hp := Block56320.hp699521, r := 259184, t := 362655, hrt := by decide, hc1 := Block56320.hc1699521, hpExp := Block56320.hpExp699521, ht := by decide },
  { original := ⟨56339, by norm_num⟩, p := 699527, hp := Block56320.hp699527, r := 148771, t := 109583, hrt := by decide, hc1 := Block56320.hc1699527, hpExp := Block56320.hpExp699527, ht := by decide },
  { original := ⟨56340, by norm_num⟩, p := 699541, hp := Block56320.hp699541, r := 213265, t := 275859, hrt := by decide, hc1 := Block56320.hc1699541, hpExp := Block56320.hpExp699541, ht := by decide },
  { original := ⟨56341, by norm_num⟩, p := 699541, hp := Block56320.hp699541, r := 251335, t := 268515, hrt := by decide, hc1 := Block56320.hc1699541, hpExp := Block56320.hpExp699541, ht := by decide },
  { original := ⟨56342, by norm_num⟩, p := 699541, hp := Block56320.hp699541, r := 530290, t := 155167, hrt := by decide, hc1 := Block56320.hc1699541, hpExp := Block56320.hpExp699541, ht := by decide },
  { original := ⟨56343, by norm_num⟩, p := 699557, hp := Block56320.hp699557, r := 244218, t := 411722, hrt := by decide, hc1 := Block56320.hc1699557, hpExp := Block56320.hpExp699557, ht := by decide },
  { original := ⟨56344, by norm_num⟩, p := 699571, hp := Block56320.hp699571, r := 564359, t := 546055, hrt := by decide, hc1 := Block56320.hc1699571, hpExp := Block56320.hpExp699571, ht := by decide },
  { original := ⟨56345, by norm_num⟩, p := 699617, hp := Block56320.hp699617, r := 50693, t := 492704, hrt := by decide, hc1 := Block56320.hc1699617, hpExp := Block56320.hpExp699617, ht := by decide },
  { original := ⟨56346, by norm_num⟩, p := 699617, hp := Block56320.hp699617, r := 110176, t := 111609, hrt := by decide, hc1 := Block56320.hc1699617, hpExp := Block56320.hpExp699617, ht := by decide },
  { original := ⟨56347, by norm_num⟩, p := 699617, hp := Block56320.hp699617, r := 300983, t := 95304, hrt := by decide, hc1 := Block56320.hc1699617, hpExp := Block56320.hpExp699617, ht := by decide },
  { original := ⟨56348, by norm_num⟩, p := 699709, hp := Block56320.hp699709, r := 252097, t := 278101, hrt := by decide, hc1 := Block56320.hc1699709, hpExp := Block56320.hpExp699709, ht := by decide },
  { original := ⟨56349, by norm_num⟩, p := 699719, hp := Block56320.hp699719, r := 327018, t := 299988, hrt := by decide, hc1 := Block56320.hc1699719, hpExp := Block56320.hpExp699719, ht := by decide },
  { original := ⟨56350, by norm_num⟩, p := 699733, hp := Block56320.hp699733, r := 101013, t := 156597, hrt := by decide, hc1 := Block56320.hc1699733, hpExp := Block56320.hpExp699733, ht := by decide },
  { original := ⟨56351, by norm_num⟩, p := 699733, hp := Block56320.hp699733, r := 343197, t := 142155, hrt := by decide, hc1 := Block56320.hc1699733, hpExp := Block56320.hpExp699733, ht := by decide },
  { original := ⟨56352, by norm_num⟩, p := 699733, hp := Block56320.hp699733, r := 643980, t := 400981, hrt := by decide, hc1 := Block56320.hc1699733, hpExp := Block56320.hpExp699733, ht := by decide },
  { original := ⟨56353, by norm_num⟩, p := 699757, hp := Block56320.hp699757, r := 136651, t := 399787, hrt := by decide, hc1 := Block56320.hc1699757, hpExp := Block56320.hpExp699757, ht := by decide },
  { original := ⟨56354, by norm_num⟩, p := 699767, hp := Block56320.hp699767, r := 261309, t := 234071, hrt := by decide, hc1 := Block56320.hc1699767, hpExp := Block56320.hpExp699767, ht := by decide },
  { original := ⟨56355, by norm_num⟩, p := 699791, hp := Block56320.hp699791, r := 641039, t := 526720, hrt := by decide, hc1 := Block56320.hc1699791, hpExp := Block56320.hpExp699791, ht := by decide },
  { original := ⟨56356, by norm_num⟩, p := 699793, hp := Block56320.hp699793, r := 173078, t := 440614, hrt := by decide, hc1 := Block56320.hc1699793, hpExp := Block56320.hpExp699793, ht := by decide },
  { original := ⟨56357, by norm_num⟩, p := 699817, hp := Block56320.hp699817, r := 364825, t := 385996, hrt := by decide, hc1 := Block56320.hc1699817, hpExp := Block56320.hpExp699817, ht := by decide },
  { original := ⟨56358, by norm_num⟩, p := 699823, hp := Block56320.hp699823, r := 572329, t := 94000, hrt := by decide, hc1 := Block56320.hc1699823, hpExp := Block56320.hpExp699823, ht := by decide },
  { original := ⟨56359, by norm_num⟩, p := 699931, hp := Block56320.hp699931, r := 280864, t := 511253, hrt := by decide, hc1 := Block56320.hc1699931, hpExp := Block56320.hpExp699931, ht := by decide },
  { original := ⟨56360, by norm_num⟩, p := 699931, hp := Block56320.hp699931, r := 390239, t := 260436, hrt := by decide, hc1 := Block56320.hc1699931, hpExp := Block56320.hpExp699931, ht := by decide },
  { original := ⟨56361, by norm_num⟩, p := 699931, hp := Block56320.hp699931, r := 488609, t := 628173, hrt := by decide, hc1 := Block56320.hc1699931, hpExp := Block56320.hpExp699931, ht := by decide },
  { original := ⟨56362, by norm_num⟩, p := 699947, hp := Block56320.hp699947, r := 433743, t := 122317, hrt := by decide, hc1 := Block56320.hc1699947, hpExp := Block56320.hpExp699947, ht := by decide },
  { original := ⟨56363, by norm_num⟩, p := 699961, hp := Block56320.hp699961, r := 12981, t := 179324, hrt := by decide, hc1 := Block56320.hc1699961, hpExp := Block56320.hpExp699961, ht := by decide },
  { original := ⟨56364, by norm_num⟩, p := 699961, hp := Block56320.hp699961, r := 76950, t := 454612, hrt := by decide, hc1 := Block56320.hc1699961, hpExp := Block56320.hpExp699961, ht := by decide },
  { original := ⟨56365, by norm_num⟩, p := 699961, hp := Block56320.hp699961, r := 512827, t := 66025, hrt := by decide, hc1 := Block56320.hc1699961, hpExp := Block56320.hpExp699961, ht := by decide },
  { original := ⟨56366, by norm_num⟩, p := 699967, hp := Block56320.hp699967, r := 61838, t := 77545, hrt := by decide, hc1 := Block56320.hc1699967, hpExp := Block56320.hpExp699967, ht := by decide },
  { original := ⟨56367, by norm_num⟩, p := 699967, hp := Block56320.hp699967, r := 113653, t := 8994, hrt := by decide, hc1 := Block56320.hc1699967, hpExp := Block56320.hpExp699967, ht := by decide },
  { original := ⟨56368, by norm_num⟩, p := 699967, hp := Block56320.hp699967, r := 466458, t := 613428, hrt := by decide, hc1 := Block56320.hc1699967, hpExp := Block56320.hpExp699967, ht := by decide },
  { original := ⟨56369, by norm_num⟩, p := 700001, hp := Block56320.hp700001, r := 442171, t := 484511, hrt := by decide, hc1 := Block56320.hc1700001, hpExp := Block56320.hpExp700001, ht := by decide },
  { original := ⟨56370, by norm_num⟩, p := 700057, hp := Block56320.hp700057, r := 28234, t := 279751, hrt := by decide, hc1 := Block56320.hc1700057, hpExp := Block56320.hpExp700057, ht := by decide },
  { original := ⟨56371, by norm_num⟩, p := 700079, hp := Block56320.hp700079, r := 567632, t := 201077, hrt := by decide, hc1 := Block56320.hc1700079, hpExp := Block56320.hpExp700079, ht := by decide },
  { original := ⟨56372, by norm_num⟩, p := 700081, hp := Block56320.hp700081, r := 611540, t := 600827, hrt := by decide, hc1 := Block56320.hc1700081, hpExp := Block56320.hpExp700081, ht := by decide },
  { original := ⟨56373, by norm_num⟩, p := 700087, hp := Block56320.hp700087, r := 173230, t := 553456, hrt := by decide, hc1 := Block56320.hc1700087, hpExp := Block56320.hpExp700087, ht := by decide },
  { original := ⟨56374, by norm_num⟩, p := 700087, hp := Block56320.hp700087, r := 346220, t := 595290, hrt := by decide, hc1 := Block56320.hc1700087, hpExp := Block56320.hpExp700087, ht := by decide },
  { original := ⟨56375, by norm_num⟩, p := 700087, hp := Block56320.hp700087, r := 441181, t := 251428, hrt := by decide, hc1 := Block56320.hc1700087, hpExp := Block56320.hpExp700087, ht := by decide },
  { original := ⟨56376, by norm_num⟩, p := 700103, hp := Block56320.hp700103, r := 674346, t := 188791, hrt := by decide, hc1 := Block56320.hc1700103, hpExp := Block56320.hpExp700103, ht := by decide },
  { original := ⟨56377, by norm_num⟩, p := 700109, hp := Block56320.hp700109, r := 206840, t := 612041, hrt := by decide, hc1 := Block56320.hc1700109, hpExp := Block56320.hpExp700109, ht := by decide },
  { original := ⟨56378, by norm_num⟩, p := 700127, hp := Block56320.hp700127, r := 601596, t := 426961, hrt := by decide, hc1 := Block56320.hc1700127, hpExp := Block56320.hpExp700127, ht := by decide },
  { original := ⟨56379, by norm_num⟩, p := 700129, hp := Block56320.hp700129, r := 254525, t := 372434, hrt := by decide, hc1 := Block56320.hc1700129, hpExp := Block56320.hpExp700129, ht := by decide },
  { original := ⟨56380, by norm_num⟩, p := 700171, hp := Block56320.hp700171, r := 332972, t := 28952, hrt := by decide, hc1 := Block56320.hc1700171, hpExp := Block56320.hpExp700171, ht := by decide },
  { original := ⟨56381, by norm_num⟩, p := 700201, hp := Block56320.hp700201, r := 387278, t := 141703, hrt := by decide, hc1 := Block56320.hc1700201, hpExp := Block56320.hpExp700201, ht := by decide },
  { original := ⟨56382, by norm_num⟩, p := 700223, hp := Block56320.hp700223, r := 59671, t := 438251, hrt := by decide, hc1 := Block56320.hc1700223, hpExp := Block56320.hpExp700223, ht := by decide },
  { original := ⟨56383, by norm_num⟩, p := 700223, hp := Block56320.hp700223, r := 330022, t := 93953, hrt := by decide, hc1 := Block56320.hc1700223, hpExp := Block56320.hpExp700223, ht := by decide },
  { original := ⟨56384, by norm_num⟩, p := 700223, hp := Block56320.hp700223, r := 496221, t := 168019, hrt := by decide, hc1 := Block56320.hc1700223, hpExp := Block56320.hpExp700223, ht := by decide },
  { original := ⟨56385, by norm_num⟩, p := 700237, hp := Block56320.hp700237, r := 248441, t := 466754, hrt := by decide, hc1 := Block56320.hc1700237, hpExp := Block56320.hpExp700237, ht := by decide },
  { original := ⟨56386, by norm_num⟩, p := 700237, hp := Block56320.hp700237, r := 396521, t := 316606, hrt := by decide, hc1 := Block56320.hc1700237, hpExp := Block56320.hpExp700237, ht := by decide },
  { original := ⟨56387, by norm_num⟩, p := 700237, hp := Block56320.hp700237, r := 583660, t := 617114, hrt := by decide, hc1 := Block56320.hc1700237, hpExp := Block56320.hpExp700237, ht := by decide },
  { original := ⟨56388, by norm_num⟩, p := 700241, hp := Block56320.hp700241, r := 495073, t := 95821, hrt := by decide, hc1 := Block56320.hc1700241, hpExp := Block56320.hpExp700241, ht := by decide },
  { original := ⟨56389, by norm_num⟩, p := 700241, hp := Block56320.hp700241, r := 611504, t := 676130, hrt := by decide, hc1 := Block56320.hc1700241, hpExp := Block56320.hpExp700241, ht := by decide },
  { original := ⟨56390, by norm_num⟩, p := 700241, hp := Block56320.hp700241, r := 619266, t := 628531, hrt := by decide, hc1 := Block56320.hc1700241, hpExp := Block56320.hpExp700241, ht := by decide },
  { original := ⟨56391, by norm_num⟩, p := 700277, hp := Block56320.hp700277, r := 345013, t := 82894, hrt := by decide, hc1 := Block56320.hc1700277, hpExp := Block56320.hpExp700277, ht := by decide },
  { original := ⟨56392, by norm_num⟩, p := 700277, hp := Block56320.hp700277, r := 381917, t := 172070, hrt := by decide, hc1 := Block56320.hc1700277, hpExp := Block56320.hpExp700277, ht := by decide },
  { original := ⟨56393, by norm_num⟩, p := 700277, hp := Block56320.hp700277, r := 404656, t := 445313, hrt := by decide, hc1 := Block56320.hc1700277, hpExp := Block56320.hpExp700277, ht := by decide },
  { original := ⟨56394, by norm_num⟩, p := 700307, hp := Block56320.hp700307, r := 329118, t := 145726, hrt := by decide, hc1 := Block56320.hc1700307, hpExp := Block56320.hpExp700307, ht := by decide },
  { original := ⟨56395, by norm_num⟩, p := 700319, hp := Block56320.hp700319, r := 214851, t := 242417, hrt := by decide, hc1 := Block56320.hc1700319, hpExp := Block56320.hpExp700319, ht := by decide },
  { original := ⟨56396, by norm_num⟩, p := 700331, hp := Block56320.hp700331, r := 35955, t := 561224, hrt := by decide, hc1 := Block56320.hc1700331, hpExp := Block56320.hpExp700331, ht := by decide },
  { original := ⟨56397, by norm_num⟩, p := 700363, hp := Block56320.hp700363, r := 66630, t := 77950, hrt := by decide, hc1 := Block56320.hc1700363, hpExp := Block56320.hpExp700363, ht := by decide },
  { original := ⟨56398, by norm_num⟩, p := 700367, hp := Block56320.hp700367, r := 594326, t := 539250, hrt := by decide, hc1 := Block56320.hc1700367, hpExp := Block56320.hpExp700367, ht := by decide },
  { original := ⟨56399, by norm_num⟩, p := 700387, hp := Block56320.hp700387, r := 54362, t := 624388, hrt := by decide, hc1 := Block56320.hc1700387, hpExp := Block56320.hpExp700387, ht := by decide },
  { original := ⟨56400, by norm_num⟩, p := 700387, hp := Block56320.hp700387, r := 391411, t := 443813, hrt := by decide, hc1 := Block56320.hc1700387, hpExp := Block56320.hpExp700387, ht := by decide },
  { original := ⟨56401, by norm_num⟩, p := 700387, hp := Block56320.hp700387, r := 537645, t := 332573, hrt := by decide, hc1 := Block56320.hc1700387, hpExp := Block56320.hpExp700387, ht := by decide },
  { original := ⟨56402, by norm_num⟩, p := 700429, hp := Block56320.hp700429, r := 368341, t := 105048, hrt := by decide, hc1 := Block56320.hc1700429, hpExp := Block56320.hpExp700429, ht := by decide },
  { original := ⟨56403, by norm_num⟩, p := 700433, hp := Block56320.hp700433, r := 84557, t := 579051, hrt := by decide, hc1 := Block56320.hc1700433, hpExp := Block56320.hpExp700433, ht := by decide },
  { original := ⟨56404, by norm_num⟩, p := 700433, hp := Block56320.hp700433, r := 343307, t := 281675, hrt := by decide, hc1 := Block56320.hc1700433, hpExp := Block56320.hpExp700433, ht := by decide },
  { original := ⟨56405, by norm_num⟩, p := 700433, hp := Block56320.hp700433, r := 591746, t := 540140, hrt := by decide, hc1 := Block56320.hc1700433, hpExp := Block56320.hpExp700433, ht := by decide },
  { original := ⟨56406, by norm_num⟩, p := 700471, hp := Block56320.hp700471, r := 609911, t := 593511, hrt := by decide, hc1 := Block56320.hc1700471, hpExp := Block56320.hpExp700471, ht := by decide },
  { original := ⟨56407, by norm_num⟩, p := 700537, hp := Block56320.hp700537, r := 220329, t := 353384, hrt := by decide, hc1 := Block56320.hc1700537, hpExp := Block56320.hpExp700537, ht := by decide },
  { original := ⟨56408, by norm_num⟩, p := 700571, hp := Block56320.hp700571, r := 18467, t := 608512, hrt := by decide, hc1 := Block56320.hc1700571, hpExp := Block56320.hpExp700571, ht := by decide },
  { original := ⟨56409, by norm_num⟩, p := 700571, hp := Block56320.hp700571, r := 617142, t := 319183, hrt := by decide, hc1 := Block56320.hc1700571, hpExp := Block56320.hpExp700571, ht := by decide },
  { original := ⟨56410, by norm_num⟩, p := 700571, hp := Block56320.hp700571, r := 645998, t := 473447, hrt := by decide, hc1 := Block56320.hc1700571, hpExp := Block56320.hpExp700571, ht := by decide },
  { original := ⟨56411, by norm_num⟩, p := 700591, hp := Block56320.hp700591, r := 125848, t := 87281, hrt := by decide, hc1 := Block56320.hc1700591, hpExp := Block56320.hpExp700591, ht := by decide },
  { original := ⟨56412, by norm_num⟩, p := 700597, hp := Block56320.hp700597, r := 374607, t := 236785, hrt := by decide, hc1 := Block56320.hc1700597, hpExp := Block56320.hpExp700597, ht := by decide },
  { original := ⟨56413, by norm_num⟩, p := 700639, hp := Block56320.hp700639, r := 25505, t := 303727, hrt := by decide, hc1 := Block56320.hc1700639, hpExp := Block56320.hpExp700639, ht := by decide },
  { original := ⟨56414, by norm_num⟩, p := 700639, hp := Block56320.hp700639, r := 440814, t := 376125, hrt := by decide, hc1 := Block56320.hc1700639, hpExp := Block56320.hpExp700639, ht := by decide },
  { original := ⟨56415, by norm_num⟩, p := 700639, hp := Block56320.hp700639, r := 517913, t := 20787, hrt := by decide, hc1 := Block56320.hc1700639, hpExp := Block56320.hpExp700639, ht := by decide },
  { original := ⟨56416, by norm_num⟩, p := 700717, hp := Block56320.hp700717, r := 112216, t := 582277, hrt := by decide, hc1 := Block56320.hc1700717, hpExp := Block56320.hpExp700717, ht := by decide },
  { original := ⟨56417, by norm_num⟩, p := 700751, hp := Block56320.hp700751, r := 423594, t := 255450, hrt := by decide, hc1 := Block56320.hc1700751, hpExp := Block56320.hpExp700751, ht := by decide },
  { original := ⟨56418, by norm_num⟩, p := 700759, hp := Block56320.hp700759, r := 13995, t := 219765, hrt := by decide, hc1 := Block56320.hc1700759, hpExp := Block56320.hpExp700759, ht := by decide },
  { original := ⟨56419, by norm_num⟩, p := 700759, hp := Block56320.hp700759, r := 110546, t := 695182, hrt := by decide, hc1 := Block56320.hc1700759, hpExp := Block56320.hpExp700759, ht := by decide },
  { original := ⟨56420, by norm_num⟩, p := 700759, hp := Block56320.hp700759, r := 278882, t := 486571, hrt := by decide, hc1 := Block56320.hc1700759, hpExp := Block56320.hpExp700759, ht := by decide },
  { original := ⟨56421, by norm_num⟩, p := 700781, hp := Block56320.hp700781, r := 90216, t := 422645, hrt := by decide, hc1 := Block56320.hc1700781, hpExp := Block56320.hpExp700781, ht := by decide },
  { original := ⟨56422, by norm_num⟩, p := 700789, hp := Block56320.hp700789, r := 337220, t := 82734, hrt := by decide, hc1 := Block56320.hc1700789, hpExp := Block56320.hpExp700789, ht := by decide },
  { original := ⟨56423, by norm_num⟩, p := 700789, hp := Block56320.hp700789, r := 461612, t := 221707, hrt := by decide, hc1 := Block56320.hc1700789, hpExp := Block56320.hpExp700789, ht := by decide },
  { original := ⟨56424, by norm_num⟩, p := 700789, hp := Block56320.hp700789, r := 555265, t := 396348, hrt := by decide, hc1 := Block56320.hc1700789, hpExp := Block56320.hpExp700789, ht := by decide },
  { original := ⟨56425, by norm_num⟩, p := 700801, hp := Block56320.hp700801, r := 272766, t := 131107, hrt := by decide, hc1 := Block56320.hc1700801, hpExp := Block56320.hpExp700801, ht := by decide },
  { original := ⟨56426, by norm_num⟩, p := 700811, hp := Block56320.hp700811, r := 176638, t := 37252, hrt := by decide, hc1 := Block56320.hc1700811, hpExp := Block56320.hpExp700811, ht := by decide },
  { original := ⟨56427, by norm_num⟩, p := 700849, hp := Block56320.hp700849, r := 630049, t := 361125, hrt := by decide, hc1 := Block56320.hc1700849, hpExp := Block56320.hpExp700849, ht := by decide },
  { original := ⟨56428, by norm_num⟩, p := 700877, hp := Block56320.hp700877, r := 625498, t := 680220, hrt := by decide, hc1 := Block56320.hc1700877, hpExp := Block56320.hpExp700877, ht := by decide },
  { original := ⟨56429, by norm_num⟩, p := 700897, hp := Block56320.hp700897, r := 476546, t := 619896, hrt := by decide, hc1 := Block56320.hc1700897, hpExp := Block56320.hpExp700897, ht := by decide },
  { original := ⟨56430, by norm_num⟩, p := 700919, hp := Block56320.hp700919, r := 666283, t := 494657, hrt := by decide, hc1 := Block56320.hc1700919, hpExp := Block56320.hpExp700919, ht := by decide },
  { original := ⟨56431, by norm_num⟩, p := 700937, hp := Block56320.hp700937, r := 57207, t := 582655, hrt := by decide, hc1 := Block56320.hc1700937, hpExp := Block56320.hpExp700937, ht := by decide },
  { original := ⟨56432, by norm_num⟩, p := 700949, hp := Block56320.hp700949, r := 66965, t := 94741, hrt := by decide, hc1 := Block56320.hc1700949, hpExp := Block56320.hpExp700949, ht := by decide },
  { original := ⟨56433, by norm_num⟩, p := 700963, hp := Block56320.hp700963, r := 22682, t := 228163, hrt := by decide, hc1 := Block56320.hc1700963, hpExp := Block56320.hpExp700963, ht := by decide },
  { original := ⟨56434, by norm_num⟩, p := 701011, hp := Block56320.hp701011, r := 548790, t := 621189, hrt := by decide, hc1 := Block56320.hc1701011, hpExp := Block56320.hpExp701011, ht := by decide },
  { original := ⟨56435, by norm_num⟩, p := 701033, hp := Block56320.hp701033, r := 544331, t := 33693, hrt := by decide, hc1 := Block56320.hc1701033, hpExp := Block56320.hpExp701033, ht := by decide },
  { original := ⟨56436, by norm_num⟩, p := 701047, hp := Block56320.hp701047, r := 60206, t := 166098, hrt := by decide, hc1 := Block56320.hc1701047, hpExp := Block56320.hpExp701047, ht := by decide },
  { original := ⟨56437, by norm_num⟩, p := 701089, hp := Block56320.hp701089, r := 11343, t := 213812, hrt := by decide, hc1 := Block56320.hc1701089, hpExp := Block56320.hpExp701089, ht := by decide },
  { original := ⟨56438, by norm_num⟩, p := 701117, hp := Block56320.hp701117, r := 329891, t := 453354, hrt := by decide, hc1 := Block56320.hc1701117, hpExp := Block56320.hpExp701117, ht := by decide },
  { original := ⟨56439, by norm_num⟩, p := 701117, hp := Block56320.hp701117, r := 527913, t := 108218, hrt := by decide, hc1 := Block56320.hc1701117, hpExp := Block56320.hpExp701117, ht := by decide },
  { original := ⟨56440, by norm_num⟩, p := 701117, hp := Block56320.hp701117, r := 596238, t := 139545, hrt := by decide, hc1 := Block56320.hc1701117, hpExp := Block56320.hpExp701117, ht := by decide },
  { original := ⟨56441, by norm_num⟩, p := 701159, hp := Block56320.hp701159, r := 361721, t := 464945, hrt := by decide, hc1 := Block56320.hc1701159, hpExp := Block56320.hpExp701159, ht := by decide },
  { original := ⟨56442, by norm_num⟩, p := 701177, hp := Block56320.hp701177, r := 585185, t := 187114, hrt := by decide, hc1 := Block56320.hc1701177, hpExp := Block56320.hpExp701177, ht := by decide },
  { original := ⟨56443, by norm_num⟩, p := 701209, hp := Block56320.hp701209, r := 333504, t := 226849, hrt := by decide, hc1 := Block56320.hc1701209, hpExp := Block56320.hpExp701209, ht := by decide },
  { original := ⟨56444, by norm_num⟩, p := 701209, hp := Block56320.hp701209, r := 537896, t := 572048, hrt := by decide, hc1 := Block56320.hc1701209, hpExp := Block56320.hpExp701209, ht := by decide },
  { original := ⟨56445, by norm_num⟩, p := 701209, hp := Block56320.hp701209, r := 688514, t := 603521, hrt := by decide, hc1 := Block56320.hc1701209, hpExp := Block56320.hpExp701209, ht := by decide },
  { original := ⟨56446, by norm_num⟩, p := 701219, hp := Block56320.hp701219, r := 547075, t := 442012, hrt := by decide, hc1 := Block56320.hc1701219, hpExp := Block56320.hpExp701219, ht := by decide },
  { original := ⟨56447, by norm_num⟩, p := 701227, hp := Block56320.hp701227, r := 421140, t := 645430, hrt := by decide, hc1 := Block56320.hc1701227, hpExp := Block56320.hpExp701227, ht := by decide },
  { original := ⟨56448, by norm_num⟩, p := 701257, hp := Block56320.hp701257, r := 335889, t := 199578, hrt := by decide, hc1 := Block56320.hc1701257, hpExp := Block56320.hpExp701257, ht := by decide },
  { original := ⟨56449, by norm_num⟩, p := 701279, hp := Block56320.hp701279, r := 89892, t := 375306, hrt := by decide, hc1 := Block56320.hc1701279, hpExp := Block56320.hpExp701279, ht := by decide },
  { original := ⟨56450, by norm_num⟩, p := 701291, hp := Block56320.hp701291, r := 175101, t := 198482, hrt := by decide, hc1 := Block56320.hc1701291, hpExp := Block56320.hpExp701291, ht := by decide },
  { original := ⟨56451, by norm_num⟩, p := 701299, hp := Block56320.hp701299, r := 135775, t := 26694, hrt := by decide, hc1 := Block56320.hc1701299, hpExp := Block56320.hpExp701299, ht := by decide },
  { original := ⟨56452, by norm_num⟩, p := 701329, hp := Block56320.hp701329, r := 92709, t := 563399, hrt := by decide, hc1 := Block56320.hc1701329, hpExp := Block56320.hpExp701329, ht := by decide },
  { original := ⟨56453, by norm_num⟩, p := 701329, hp := Block56320.hp701329, r := 95101, t := 95444, hrt := by decide, hc1 := Block56320.hc1701329, hpExp := Block56320.hpExp701329, ht := by decide },
  { original := ⟨56454, by norm_num⟩, p := 701329, hp := Block56320.hp701329, r := 430290, t := 42486, hrt := by decide, hc1 := Block56320.hc1701329, hpExp := Block56320.hpExp701329, ht := by decide },
  { original := ⟨56455, by norm_num⟩, p := 701341, hp := Block56320.hp701341, r := 535057, t := 339726, hrt := by decide, hc1 := Block56320.hc1701341, hpExp := Block56320.hpExp701341, ht := by decide },
  { original := ⟨56456, by norm_num⟩, p := 701359, hp := Block56320.hp701359, r := 155958, t := 371896, hrt := by decide, hc1 := Block56320.hc1701359, hpExp := Block56320.hpExp701359, ht := by decide },
  { original := ⟨56457, by norm_num⟩, p := 701377, hp := Block56320.hp701377, r := 367214, t := 594085, hrt := by decide, hc1 := Block56320.hc1701377, hpExp := Block56320.hpExp701377, ht := by decide },
  { original := ⟨56458, by norm_num⟩, p := 701377, hp := Block56320.hp701377, r := 514412, t := 321108, hrt := by decide, hc1 := Block56320.hc1701377, hpExp := Block56320.hpExp701377, ht := by decide },
  { original := ⟨56459, by norm_num⟩, p := 701377, hp := Block56320.hp701377, r := 599729, t := 487561, hrt := by decide, hc1 := Block56320.hc1701377, hpExp := Block56320.hpExp701377, ht := by decide },
  { original := ⟨56460, by norm_num⟩, p := 701383, hp := Block56320.hp701383, r := 33620, t := 533893, hrt := by decide, hc1 := Block56320.hc1701383, hpExp := Block56320.hpExp701383, ht := by decide },
  { original := ⟨56461, by norm_num⟩, p := 701383, hp := Block56320.hp701383, r := 500513, t := 621715, hrt := by decide, hc1 := Block56320.hc1701383, hpExp := Block56320.hpExp701383, ht := by decide },
  { original := ⟨56462, by norm_num⟩, p := 701383, hp := Block56320.hp701383, r := 558541, t := 247158, hrt := by decide, hc1 := Block56320.hc1701383, hpExp := Block56320.hpExp701383, ht := by decide },
  { original := ⟨56463, by norm_num⟩, p := 701399, hp := Block56320.hp701399, r := 166921, t := 197723, hrt := by decide, hc1 := Block56320.hc1701399, hpExp := Block56320.hpExp701399, ht := by decide },
  { original := ⟨56464, by norm_num⟩, p := 701399, hp := Block56320.hp701399, r := 396147, t := 300718, hrt := by decide, hc1 := Block56320.hc1701399, hpExp := Block56320.hpExp701399, ht := by decide },
  { original := ⟨56465, by norm_num⟩, p := 701399, hp := Block56320.hp701399, r := 516009, t := 202958, hrt := by decide, hc1 := Block56320.hc1701399, hpExp := Block56320.hpExp701399, ht := by decide },
  { original := ⟨56466, by norm_num⟩, p := 701401, hp := Block56320.hp701401, r := 190888, t := 178593, hrt := by decide, hc1 := Block56320.hc1701401, hpExp := Block56320.hpExp701401, ht := by decide },
  { original := ⟨56467, by norm_num⟩, p := 701413, hp := Block56320.hp701413, r := 221850, t := 143268, hrt := by decide, hc1 := Block56320.hc1701413, hpExp := Block56320.hpExp701413, ht := by decide },
  { original := ⟨56468, by norm_num⟩, p := 701419, hp := Block56320.hp701419, r := 214589, t := 535133, hrt := by decide, hc1 := Block56320.hc1701419, hpExp := Block56320.hpExp701419, ht := by decide },
  { original := ⟨56469, by norm_num⟩, p := 701443, hp := Block56320.hp701443, r := 660035, t := 183320, hrt := by decide, hc1 := Block56320.hc1701443, hpExp := Block56320.hpExp701443, ht := by decide },
  { original := ⟨56470, by norm_num⟩, p := 701447, hp := Block56320.hp701447, r := 144883, t := 303063, hrt := by decide, hc1 := Block56320.hc1701447, hpExp := Block56320.hpExp701447, ht := by decide },
  { original := ⟨56471, by norm_num⟩, p := 701453, hp := Block56320.hp701453, r := 564639, t := 178409, hrt := by decide, hc1 := Block56320.hc1701453, hpExp := Block56320.hpExp701453, ht := by decide },
  { original := ⟨56472, by norm_num⟩, p := 701479, hp := Block56320.hp701479, r := 538268, t := 439575, hrt := by decide, hc1 := Block56320.hc1701479, hpExp := Block56320.hpExp701479, ht := by decide },
  { original := ⟨56473, by norm_num⟩, p := 701497, hp := Block56320.hp701497, r := 390717, t := 698440, hrt := by decide, hc1 := Block56320.hc1701497, hpExp := Block56320.hpExp701497, ht := by decide },
  { original := ⟨56474, by norm_num⟩, p := 701507, hp := Block56320.hp701507, r := 35382, t := 198081, hrt := by decide, hc1 := Block56320.hc1701507, hpExp := Block56320.hpExp701507, ht := by decide },
  { original := ⟨56475, by norm_num⟩, p := 701507, hp := Block56320.hp701507, r := 479743, t := 647248, hrt := by decide, hc1 := Block56320.hc1701507, hpExp := Block56320.hpExp701507, ht := by decide },
  { original := ⟨56476, by norm_num⟩, p := 701507, hp := Block56320.hp701507, r := 572772, t := 557685, hrt := by decide, hc1 := Block56320.hc1701507, hpExp := Block56320.hpExp701507, ht := by decide },
  { original := ⟨56477, by norm_num⟩, p := 701509, hp := Block56320.hp701509, r := 150780, t := 465863, hrt := by decide, hc1 := Block56320.hc1701509, hpExp := Block56320.hpExp701509, ht := by decide },
  { original := ⟨56478, by norm_num⟩, p := 701527, hp := Block56320.hp701527, r := 117883, t := 395483, hrt := by decide, hc1 := Block56320.hc1701527, hpExp := Block56320.hpExp701527, ht := by decide },
  { original := ⟨56479, by norm_num⟩, p := 701531, hp := Block56320.hp701531, r := 325962, t := 598283, hrt := by decide, hc1 := Block56320.hc1701531, hpExp := Block56320.hpExp701531, ht := by decide },
  { original := ⟨56480, by norm_num⟩, p := 701593, hp := Block56320.hp701593, r := 615268, t := 301580, hrt := by decide, hc1 := Block56320.hc1701593, hpExp := Block56320.hpExp701593, ht := by decide },
  { original := ⟨56481, by norm_num⟩, p := 701621, hp := Block56320.hp701621, r := 83547, t := 359013, hrt := by decide, hc1 := Block56320.hc1701621, hpExp := Block56320.hpExp701621, ht := by decide },
  { original := ⟨56482, by norm_num⟩, p := 701627, hp := Block56320.hp701627, r := 522521, t := 273780, hrt := by decide, hc1 := Block56320.hc1701627, hpExp := Block56320.hpExp701627, ht := by decide },
  { original := ⟨56483, by norm_num⟩, p := 701627, hp := Block56320.hp701627, r := 552964, t := 480391, hrt := by decide, hc1 := Block56320.hc1701627, hpExp := Block56320.hpExp701627, ht := by decide },
  { original := ⟨56484, by norm_num⟩, p := 701627, hp := Block56320.hp701627, r := 574390, t := 649083, hrt := by decide, hc1 := Block56320.hc1701627, hpExp := Block56320.hpExp701627, ht := by decide },
  { original := ⟨56485, by norm_num⟩, p := 701629, hp := Block56320.hp701629, r := 647411, t := 669840, hrt := by decide, hc1 := Block56320.hc1701629, hpExp := Block56320.hpExp701629, ht := by decide },
  { original := ⟨56486, by norm_num⟩, p := 701653, hp := Block56320.hp701653, r := 366680, t := 325500, hrt := by decide, hc1 := Block56320.hc1701653, hpExp := Block56320.hpExp701653, ht := by decide },
  { original := ⟨56487, by norm_num⟩, p := 701653, hp := Block56320.hp701653, r := 442414, t := 220803, hrt := by decide, hc1 := Block56320.hc1701653, hpExp := Block56320.hpExp701653, ht := by decide },
  { original := ⟨56488, by norm_num⟩, p := 701653, hp := Block56320.hp701653, r := 599287, t := 155350, hrt := by decide, hc1 := Block56320.hc1701653, hpExp := Block56320.hpExp701653, ht := by decide },
  { original := ⟨56489, by norm_num⟩, p := 701671, hp := Block56320.hp701671, r := 562393, t := 684477, hrt := by decide, hc1 := Block56320.hc1701671, hpExp := Block56320.hpExp701671, ht := by decide },
  { original := ⟨56490, by norm_num⟩, p := 701681, hp := Block56320.hp701681, r := 321322, t := 90613, hrt := by decide, hc1 := Block56320.hc1701681, hpExp := Block56320.hpExp701681, ht := by decide },
  { original := ⟨56491, by norm_num⟩, p := 701699, hp := Block56320.hp701699, r := 422980, t := 54153, hrt := by decide, hc1 := Block56320.hc1701699, hpExp := Block56320.hpExp701699, ht := by decide },
  { original := ⟨56492, by norm_num⟩, p := 701719, hp := Block56320.hp701719, r := 54199, t := 599732, hrt := by decide, hc1 := Block56320.hc1701719, hpExp := Block56320.hpExp701719, ht := by decide },
  { original := ⟨56493, by norm_num⟩, p := 701719, hp := Block56320.hp701719, r := 171969, t := 240324, hrt := by decide, hc1 := Block56320.hc1701719, hpExp := Block56320.hpExp701719, ht := by decide },
  { original := ⟨56494, by norm_num⟩, p := 701719, hp := Block56320.hp701719, r := 493950, t := 563382, hrt := by decide, hc1 := Block56320.hc1701719, hpExp := Block56320.hpExp701719, ht := by decide },
  { original := ⟨56495, by norm_num⟩, p := 701731, hp := Block56320.hp701731, r := 502927, t := 252982, hrt := by decide, hc1 := Block56320.hc1701731, hpExp := Block56320.hpExp701731, ht := by decide },
  { original := ⟨56496, by norm_num⟩, p := 701741, hp := Block56320.hp701741, r := 694445, t := 312918, hrt := by decide, hc1 := Block56320.hc1701741, hpExp := Block56320.hpExp701741, ht := by decide },
  { original := ⟨56497, by norm_num⟩, p := 701783, hp := Block56320.hp701783, r := 664054, t := 430994, hrt := by decide, hc1 := Block56320.hc1701783, hpExp := Block56320.hpExp701783, ht := by decide },
  { original := ⟨56498, by norm_num⟩, p := 701791, hp := Block56320.hp701791, r := 112490, t := 554797, hrt := by decide, hc1 := Block56320.hc1701791, hpExp := Block56320.hpExp701791, ht := by decide },
  { original := ⟨56499, by norm_num⟩, p := 701791, hp := Block56320.hp701791, r := 181678, t := 163721, hrt := by decide, hc1 := Block56320.hc1701791, hpExp := Block56320.hpExp701791, ht := by decide },
  { original := ⟨56500, by norm_num⟩, p := 701791, hp := Block56320.hp701791, r := 370170, t := 685064, hrt := by decide, hc1 := Block56320.hc1701791, hpExp := Block56320.hpExp701791, ht := by decide },
  { original := ⟨56501, by norm_num⟩, p := 701837, hp := Block56320.hp701837, r := 192770, t := 256908, hrt := by decide, hc1 := Block56320.hc1701837, hpExp := Block56320.hpExp701837, ht := by decide },
  { original := ⟨56502, by norm_num⟩, p := 701863, hp := Block56320.hp701863, r := 434733, t := 436753, hrt := by decide, hc1 := Block56320.hc1701863, hpExp := Block56320.hpExp701863, ht := by decide },
  { original := ⟨56503, by norm_num⟩, p := 701881, hp := Block56320.hp701881, r := 382874, t := 477918, hrt := by decide, hc1 := Block56320.hc1701881, hpExp := Block56320.hpExp701881, ht := by decide },
  { original := ⟨56504, by norm_num⟩, p := 701951, hp := Block56320.hp701951, r := 360607, t := 237563, hrt := by decide, hc1 := Block56320.hc1701951, hpExp := Block56320.hpExp701951, ht := by decide },
  { original := ⟨56505, by norm_num⟩, p := 701957, hp := Block56320.hp701957, r := 425035, t := 400901, hrt := by decide, hc1 := Block56320.hc1701957, hpExp := Block56320.hpExp701957, ht := by decide },
  { original := ⟨56506, by norm_num⟩, p := 701957, hp := Block56320.hp701957, r := 514337, t := 329609, hrt := by decide, hc1 := Block56320.hc1701957, hpExp := Block56320.hpExp701957, ht := by decide },
  { original := ⟨56507, by norm_num⟩, p := 701957, hp := Block56320.hp701957, r := 590004, t := 673404, hrt := by decide, hc1 := Block56320.hc1701957, hpExp := Block56320.hpExp701957, ht := by decide },
  { original := ⟨56508, by norm_num⟩, p := 701963, hp := Block56320.hp701963, r := 692753, t := 23058, hrt := by decide, hc1 := Block56320.hc1701963, hpExp := Block56320.hpExp701963, ht := by decide },
  { original := ⟨56509, by norm_num⟩, p := 701969, hp := Block56320.hp701969, r := 689982, t := 509051, hrt := by decide, hc1 := Block56320.hc1701969, hpExp := Block56320.hpExp701969, ht := by decide },
  { original := ⟨56510, by norm_num⟩, p := 702017, hp := Block56320.hp702017, r := 10021, t := 330980, hrt := by decide, hc1 := Block56320.hc1702017, hpExp := Block56320.hpExp702017, ht := by decide },
  { original := ⟨56511, by norm_num⟩, p := 702067, hp := Block56320.hp702067, r := 537962, t := 3153, hrt := by decide, hc1 := Block56320.hc1702067, hpExp := Block56320.hpExp702067, ht := by decide },
  { original := ⟨56512, by norm_num⟩, p := 702077, hp := Block56320.hp702077, r := 287150, t := 223397, hrt := by decide, hc1 := Block56320.hc1702077, hpExp := Block56320.hpExp702077, ht := by decide },
  { original := ⟨56513, by norm_num⟩, p := 702127, hp := Block56320.hp702127, r := 543303, t := 319918, hrt := by decide, hc1 := Block56320.hc1702127, hpExp := Block56320.hpExp702127, ht := by decide },
  { original := ⟨56514, by norm_num⟩, p := 702131, hp := Block56320.hp702131, r := 166025, t := 280158, hrt := by decide, hc1 := Block56320.hc1702131, hpExp := Block56320.hpExp702131, ht := by decide },
  { original := ⟨56515, by norm_num⟩, p := 702137, hp := Block56320.hp702137, r := 139748, t := 111622, hrt := by decide, hc1 := Block56320.hc1702137, hpExp := Block56320.hpExp702137, ht := by decide },
  { original := ⟨56516, by norm_num⟩, p := 702139, hp := Block56320.hp702139, r := 363660, t := 321928, hrt := by decide, hc1 := Block56320.hc1702139, hpExp := Block56320.hpExp702139, ht := by decide },
  { original := ⟨56517, by norm_num⟩, p := 702139, hp := Block56320.hp702139, r := 493326, t := 218992, hrt := by decide, hc1 := Block56320.hc1702139, hpExp := Block56320.hpExp702139, ht := by decide },
  { original := ⟨56518, by norm_num⟩, p := 702139, hp := Block56320.hp702139, r := 652825, t := 161219, hrt := by decide, hc1 := Block56320.hc1702139, hpExp := Block56320.hpExp702139, ht := by decide },
  { original := ⟨56519, by norm_num⟩, p := 702179, hp := Block56320.hp702179, r := 403817, t := 514553, hrt := by decide, hc1 := Block56320.hc1702179, hpExp := Block56320.hpExp702179, ht := by decide },
  { original := ⟨56520, by norm_num⟩, p := 702179, hp := Block56320.hp702179, r := 419611, t := 663856, hrt := by decide, hc1 := Block56320.hc1702179, hpExp := Block56320.hpExp702179, ht := by decide },
  { original := ⟨56521, by norm_num⟩, p := 702179, hp := Block56320.hp702179, r := 480319, t := 225949, hrt := by decide, hc1 := Block56320.hc1702179, hpExp := Block56320.hpExp702179, ht := by decide },
  { original := ⟨56522, by norm_num⟩, p := 702193, hp := Block56320.hp702193, r := 22559, t := 351945, hrt := by decide, hc1 := Block56320.hc1702193, hpExp := Block56320.hpExp702193, ht := by decide },
  { original := ⟨56523, by norm_num⟩, p := 702193, hp := Block56320.hp702193, r := 320836, t := 461854, hrt := by decide, hc1 := Block56320.hc1702193, hpExp := Block56320.hpExp702193, ht := by decide },
  { original := ⟨56524, by norm_num⟩, p := 702193, hp := Block56320.hp702193, r := 539457, t := 590587, hrt := by decide, hc1 := Block56320.hc1702193, hpExp := Block56320.hpExp702193, ht := by decide },
  { original := ⟨56525, by norm_num⟩, p := 702199, hp := Block56320.hp702199, r := 356548, t := 479630, hrt := by decide, hc1 := Block56320.hc1702199, hpExp := Block56320.hpExp702199, ht := by decide },
  { original := ⟨56526, by norm_num⟩, p := 702199, hp := Block56320.hp702199, r := 448797, t := 415548, hrt := by decide, hc1 := Block56320.hc1702199, hpExp := Block56320.hpExp702199, ht := by decide },
  { original := ⟨56527, by norm_num⟩, p := 702199, hp := Block56320.hp702199, r := 457828, t := 509220, hrt := by decide, hc1 := Block56320.hc1702199, hpExp := Block56320.hpExp702199, ht := by decide },
  { original := ⟨56528, by norm_num⟩, p := 702211, hp := Block56320.hp702211, r := 691209, t := 85048, hrt := by decide, hc1 := Block56320.hc1702211, hpExp := Block56320.hpExp702211, ht := by decide },
  { original := ⟨56529, by norm_num⟩, p := 702269, hp := Block56320.hp702269, r := 220962, t := 414313, hrt := by decide, hc1 := Block56320.hc1702269, hpExp := Block56320.hpExp702269, ht := by decide },
  { original := ⟨56530, by norm_num⟩, p := 702283, hp := Block56320.hp702283, r := 91119, t := 687541, hrt := by decide, hc1 := Block56320.hc1702283, hpExp := Block56320.hpExp702283, ht := by decide },
  { original := ⟨56531, by norm_num⟩, p := 702283, hp := Block56320.hp702283, r := 238124, t := 644903, hrt := by decide, hc1 := Block56320.hc1702283, hpExp := Block56320.hpExp702283, ht := by decide },
  { original := ⟨56532, by norm_num⟩, p := 702283, hp := Block56320.hp702283, r := 561085, t := 72122, hrt := by decide, hc1 := Block56320.hc1702283, hpExp := Block56320.hpExp702283, ht := by decide },
  { original := ⟨56533, by norm_num⟩, p := 702323, hp := Block56320.hp702323, r := 161602, t := 456752, hrt := by decide, hc1 := Block56320.hc1702323, hpExp := Block56320.hpExp702323, ht := by decide },
  { original := ⟨56534, by norm_num⟩, p := 702337, hp := Block56320.hp702337, r := 200652, t := 248022, hrt := by decide, hc1 := Block56320.hc1702337, hpExp := Block56320.hpExp702337, ht := by decide },
  { original := ⟨56535, by norm_num⟩, p := 702341, hp := Block56320.hp702341, r := 259852, t := 689535, hrt := by decide, hc1 := Block56320.hc1702341, hpExp := Block56320.hpExp702341, ht := by decide },
  { original := ⟨56536, by norm_num⟩, p := 702341, hp := Block56320.hp702341, r := 448904, t := 507140, hrt := by decide, hc1 := Block56320.hc1702341, hpExp := Block56320.hpExp702341, ht := by decide },
  { original := ⟨56537, by norm_num⟩, p := 702341, hp := Block56320.hp702341, r := 567265, t := 208007, hrt := by decide, hc1 := Block56320.hc1702341, hpExp := Block56320.hpExp702341, ht := by decide },
  { original := ⟨56538, by norm_num⟩, p := 702347, hp := Block56320.hp702347, r := 239770, t := 422861, hrt := by decide, hc1 := Block56320.hc1702347, hpExp := Block56320.hpExp702347, ht := by decide },
  { original := ⟨56539, by norm_num⟩, p := 702349, hp := Block56320.hp702349, r := 698923, t := 612244, hrt := by decide, hc1 := Block56320.hc1702349, hpExp := Block56320.hpExp702349, ht := by decide },
  { original := ⟨56540, by norm_num⟩, p := 702353, hp := Block56320.hp702353, r := 579730, t := 206838, hrt := by decide, hc1 := Block56320.hc1702353, hpExp := Block56320.hpExp702353, ht := by decide },
  { original := ⟨56541, by norm_num⟩, p := 702379, hp := Block56320.hp702379, r := 7437, t := 528635, hrt := by decide, hc1 := Block56320.hc1702379, hpExp := Block56320.hpExp702379, ht := by decide },
  { original := ⟨56542, by norm_num⟩, p := 702379, hp := Block56320.hp702379, r := 371186, t := 196652, hrt := by decide, hc1 := Block56320.hc1702379, hpExp := Block56320.hpExp702379, ht := by decide },
  { original := ⟨56543, by norm_num⟩, p := 702379, hp := Block56320.hp702379, r := 695084, t := 679471, hrt := by decide, hc1 := Block56320.hc1702379, hpExp := Block56320.hpExp702379, ht := by decide },
  { original := ⟨56544, by norm_num⟩, p := 702391, hp := Block56320.hp702391, r := 389282, t := 136697, hrt := by decide, hc1 := Block56320.hc1702391, hpExp := Block56320.hpExp702391, ht := by decide },
  { original := ⟨56545, by norm_num⟩, p := 702407, hp := Block56320.hp702407, r := 413051, t := 487662, hrt := by decide, hc1 := Block56320.hc1702407, hpExp := Block56320.hpExp702407, ht := by decide },
  { original := ⟨56546, by norm_num⟩, p := 702413, hp := Block56320.hp702413, r := 187065, t := 28832, hrt := by decide, hc1 := Block56320.hc1702413, hpExp := Block56320.hpExp702413, ht := by decide },
  { original := ⟨56547, by norm_num⟩, p := 702431, hp := Block56320.hp702431, r := 155587, t := 257883, hrt := by decide, hc1 := Block56320.hc1702431, hpExp := Block56320.hpExp702431, ht := by decide },
  { original := ⟨56548, by norm_num⟩, p := 702433, hp := Block56320.hp702433, r := 78844, t := 50596, hrt := by decide, hc1 := Block56320.hc1702433, hpExp := Block56320.hpExp702433, ht := by decide },
  { original := ⟨56549, by norm_num⟩, p := 702439, hp := Block56320.hp702439, r := 685590, t := 498607, hrt := by decide, hc1 := Block56320.hc1702439, hpExp := Block56320.hpExp702439, ht := by decide },
  { original := ⟨56550, by norm_num⟩, p := 702451, hp := Block56320.hp702451, r := 116717, t := 182498, hrt := by decide, hc1 := Block56320.hc1702451, hpExp := Block56320.hpExp702451, ht := by decide },
  { original := ⟨56551, by norm_num⟩, p := 702469, hp := Block56320.hp702469, r := 280194, t := 167445, hrt := by decide, hc1 := Block56320.hc1702469, hpExp := Block56320.hpExp702469, ht := by decide },
  { original := ⟨56552, by norm_num⟩, p := 702497, hp := Block56320.hp702497, r := 62149, t := 108012, hrt := by decide, hc1 := Block56320.hc1702497, hpExp := Block56320.hpExp702497, ht := by decide },
  { original := ⟨56553, by norm_num⟩, p := 702503, hp := Block56320.hp702503, r := 365163, t := 106025, hrt := by decide, hc1 := Block56320.hc1702503, hpExp := Block56320.hpExp702503, ht := by decide },
  { original := ⟨56554, by norm_num⟩, p := 702523, hp := Block56320.hp702523, r := 507547, t := 580887, hrt := by decide, hc1 := Block56320.hc1702523, hpExp := Block56320.hpExp702523, ht := by decide },
  { original := ⟨56555, by norm_num⟩, p := 702529, hp := Block56320.hp702529, r := 299899, t := 149670, hrt := by decide, hc1 := Block56320.hc1702529, hpExp := Block56320.hpExp702529, ht := by decide },
  { original := ⟨56556, by norm_num⟩, p := 702551, hp := Block56320.hp702551, r := 86555, t := 53119, hrt := by decide, hc1 := Block56320.hc1702551, hpExp := Block56320.hpExp702551, ht := by decide },
  { original := ⟨56557, by norm_num⟩, p := 702557, hp := Block56320.hp702557, r := 92838, t := 343909, hrt := by decide, hc1 := Block56320.hc1702557, hpExp := Block56320.hpExp702557, ht := by decide },
  { original := ⟨56558, by norm_num⟩, p := 702557, hp := Block56320.hp702557, r := 129808, t := 601797, hrt := by decide, hc1 := Block56320.hc1702557, hpExp := Block56320.hpExp702557, ht := by decide },
  { original := ⟨56559, by norm_num⟩, p := 702557, hp := Block56320.hp702557, r := 295763, t := 459408, hrt := by decide, hc1 := Block56320.hc1702557, hpExp := Block56320.hpExp702557, ht := by decide },
  { original := ⟨56560, by norm_num⟩, p := 702587, hp := Block56320.hp702587, r := 74773, t := 204193, hrt := by decide, hc1 := Block56320.hc1702587, hpExp := Block56320.hpExp702587, ht := by decide },
  { original := ⟨56561, by norm_num⟩, p := 702589, hp := Block56320.hp702589, r := 300285, t := 491641, hrt := by decide, hc1 := Block56320.hc1702589, hpExp := Block56320.hpExp702589, ht := by decide },
  { original := ⟨56562, by norm_num⟩, p := 702599, hp := Block56320.hp702599, r := 120086, t := 100304, hrt := by decide, hc1 := Block56320.hc1702599, hpExp := Block56320.hpExp702599, ht := by decide },
  { original := ⟨56563, by norm_num⟩, p := 702607, hp := Block56320.hp702607, r := 188865, t := 576060, hrt := by decide, hc1 := Block56320.hc1702607, hpExp := Block56320.hpExp702607, ht := by decide },
  { original := ⟨56564, by norm_num⟩, p := 702607, hp := Block56320.hp702607, r := 275254, t := 457522, hrt := by decide, hc1 := Block56320.hc1702607, hpExp := Block56320.hpExp702607, ht := by decide },
  { original := ⟨56565, by norm_num⟩, p := 702607, hp := Block56320.hp702607, r := 385979, t := 371632, hrt := by decide, hc1 := Block56320.hc1702607, hpExp := Block56320.hpExp702607, ht := by decide },
  { original := ⟨56566, by norm_num⟩, p := 702701, hp := Block56320.hp702701, r := 655312, t := 644208, hrt := by decide, hc1 := Block56320.hc1702701, hpExp := Block56320.hpExp702701, ht := by decide },
  { original := ⟨56567, by norm_num⟩, p := 702707, hp := Block56320.hp702707, r := 201857, t := 319526, hrt := by decide, hc1 := Block56320.hc1702707, hpExp := Block56320.hpExp702707, ht := by decide },
  { original := ⟨56568, by norm_num⟩, p := 702721, hp := Block56320.hp702721, r := 13249, t := 416852, hrt := by decide, hc1 := Block56320.hc1702721, hpExp := Block56320.hpExp702721, ht := by decide },
  { original := ⟨56569, by norm_num⟩, p := 702731, hp := Block56320.hp702731, r := 75168, t := 623220, hrt := by decide, hc1 := Block56320.hc1702731, hpExp := Block56320.hpExp702731, ht := by decide },
  { original := ⟨56570, by norm_num⟩, p := 702731, hp := Block56320.hp702731, r := 447588, t := 270775, hrt := by decide, hc1 := Block56320.hc1702731, hpExp := Block56320.hpExp702731, ht := by decide },
  { original := ⟨56571, by norm_num⟩, p := 702731, hp := Block56320.hp702731, r := 489664, t := 511467, hrt := by decide, hc1 := Block56320.hc1702731, hpExp := Block56320.hpExp702731, ht := by decide },
  { original := ⟨56572, by norm_num⟩, p := 702733, hp := Block56320.hp702733, r := 467601, t := 304650, hrt := by decide, hc1 := Block56320.hc1702733, hpExp := Block56320.hpExp702733, ht := by decide },
  { original := ⟨56573, by norm_num⟩, p := 702743, hp := Block56320.hp702743, r := 447902, t := 448259, hrt := by decide, hc1 := Block56320.hc1702743, hpExp := Block56320.hpExp702743, ht := by decide },
  { original := ⟨56574, by norm_num⟩, p := 702743, hp := Block56320.hp702743, r := 546799, t := 156619, hrt := by decide, hc1 := Block56320.hc1702743, hpExp := Block56320.hpExp702743, ht := by decide },
  { original := ⟨56575, by norm_num⟩, p := 702743, hp := Block56320.hp702743, r := 699045, t := 97865, hrt := by decide, hc1 := Block56320.hc1702743, hpExp := Block56320.hpExp702743, ht := by decide },
  { original := ⟨56576, by norm_num⟩, p := 702787, hp := Block56320.hp702787, r := 345619, t := 116645, hrt := by decide, hc1 := Block56320.hc1702787, hpExp := Block56320.hpExp702787, ht := by decide },
  { original := ⟨56577, by norm_num⟩, p := 702809, hp := Block56320.hp702809, r := 322765, t := 612856, hrt := by decide, hc1 := Block56320.hc1702809, hpExp := Block56320.hpExp702809, ht := by decide },
  { original := ⟨56578, by norm_num⟩, p := 702853, hp := Block56320.hp702853, r := 97374, t := 308778, hrt := by decide, hc1 := Block56320.hc1702853, hpExp := Block56320.hpExp702853, ht := by decide },
  { original := ⟨56579, by norm_num⟩, p := 702887, hp := Block56320.hp702887, r := 158622, t := 280339, hrt := by decide, hc1 := Block56320.hc1702887, hpExp := Block56320.hpExp702887, ht := by decide },
  { original := ⟨56580, by norm_num⟩, p := 702887, hp := Block56320.hp702887, r := 184159, t := 348185, hrt := by decide, hc1 := Block56320.hc1702887, hpExp := Block56320.hpExp702887, ht := by decide },
  { original := ⟨56581, by norm_num⟩, p := 702887, hp := Block56320.hp702887, r := 442555, t := 74363, hrt := by decide, hc1 := Block56320.hc1702887, hpExp := Block56320.hpExp702887, ht := by decide },
  { original := ⟨56582, by norm_num⟩, p := 702913, hp := Block56320.hp702913, r := 248159, t := 388059, hrt := by decide, hc1 := Block56320.hc1702913, hpExp := Block56320.hpExp702913, ht := by decide },
  { original := ⟨56583, by norm_num⟩, p := 702913, hp := Block56320.hp702913, r := 339091, t := 357420, hrt := by decide, hc1 := Block56320.hc1702913, hpExp := Block56320.hpExp702913, ht := by decide },
  { original := ⟨56584, by norm_num⟩, p := 702913, hp := Block56320.hp702913, r := 537629, t := 660347, hrt := by decide, hc1 := Block56320.hc1702913, hpExp := Block56320.hpExp702913, ht := by decide },
  { original := ⟨56585, by norm_num⟩, p := 702937, hp := Block56320.hp702937, r := 171636, t := 579740, hrt := by decide, hc1 := Block56320.hc1702937, hpExp := Block56320.hpExp702937, ht := by decide },
  { original := ⟨56586, by norm_num⟩, p := 702983, hp := Block56320.hp702983, r := 464656, t := 191052, hrt := by decide, hc1 := Block56320.hc1702983, hpExp := Block56320.hpExp702983, ht := by decide },
  { original := ⟨56587, by norm_num⟩, p := 702991, hp := Block56320.hp702991, r := 123816, t := 513388, hrt := by decide, hc1 := Block56320.hc1702991, hpExp := Block56320.hpExp702991, ht := by decide },
  { original := ⟨56588, by norm_num⟩, p := 703013, hp := Block56320.hp703013, r := 220257, t := 157598, hrt := by decide, hc1 := Block56320.hc1703013, hpExp := Block56320.hpExp703013, ht := by decide },
  { original := ⟨56589, by norm_num⟩, p := 703033, hp := Block56320.hp703033, r := 67447, t := 255637, hrt := by decide, hc1 := Block56320.hc1703033, hpExp := Block56320.hpExp703033, ht := by decide },
  { original := ⟨56590, by norm_num⟩, p := 703039, hp := Block56320.hp703039, r := 237713, t := 653798, hrt := by decide, hc1 := Block56320.hc1703039, hpExp := Block56320.hpExp703039, ht := by decide },
  { original := ⟨56591, by norm_num⟩, p := 703081, hp := Block56320.hp703081, r := 64820, t := 14430, hrt := by decide, hc1 := Block56320.hc1703081, hpExp := Block56320.hpExp703081, ht := by decide },
  { original := ⟨56592, by norm_num⟩, p := 703121, hp := Block56320.hp703121, r := 111745, t := 375, hrt := by decide, hc1 := Block56320.hc1703121, hpExp := Block56320.hpExp703121, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime56320 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert56320 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert56320_original : CertSeq 56320 cert56320 := by intro i; fin_cases i <;> rfl

theorem cert56320_rawRoot (i : Fin 256) : rawEval (cert56320 i).p (cert56320 i).r = 0 := by
  exact cert_rawRoot (cert56320 i)

@[simp] theorem prime56320_absNorm (i : Fin 256) :
    (prime56320 i).asIdeal.absNorm = (cert56320 i).p := by
  simp [prime56320]

@[simp] theorem prime56320_inertiaDeg (i : Fin 256) :
    (prime56320 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime56320]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert56320_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert56320_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime56320_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime56320_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
