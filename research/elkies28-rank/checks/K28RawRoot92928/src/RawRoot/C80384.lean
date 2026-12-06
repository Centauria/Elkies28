import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block80384
theorem hp1026859 : Nat.Prime 1026859 := by norm_num
theorem hc11026859 : (K28Cubic.c1 : ZMod 1026859) ≠ 0 := by decide
theorem hpExp1026859 : ¬ 1026859 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1026859 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1026899 : Nat.Prime 1026899 := by norm_num
theorem hc11026899 : (K28Cubic.c1 : ZMod 1026899) ≠ 0 := by decide
theorem hpExp1026899 : ¬ 1026899 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1026899 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1026913 : Nat.Prime 1026913 := by norm_num
theorem hc11026913 : (K28Cubic.c1 : ZMod 1026913) ≠ 0 := by decide
theorem hpExp1026913 : ¬ 1026913 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1026913 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1026917 : Nat.Prime 1026917 := by norm_num
theorem hc11026917 : (K28Cubic.c1 : ZMod 1026917) ≠ 0 := by decide
theorem hpExp1026917 : ¬ 1026917 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1026917 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1026941 : Nat.Prime 1026941 := by norm_num
theorem hc11026941 : (K28Cubic.c1 : ZMod 1026941) ≠ 0 := by decide
theorem hpExp1026941 : ¬ 1026941 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1026941 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1026947 : Nat.Prime 1026947 := by norm_num
theorem hc11026947 : (K28Cubic.c1 : ZMod 1026947) ≠ 0 := by decide
theorem hpExp1026947 : ¬ 1026947 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1026947 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1026989 : Nat.Prime 1026989 := by norm_num
theorem hc11026989 : (K28Cubic.c1 : ZMod 1026989) ≠ 0 := by decide
theorem hpExp1026989 : ¬ 1026989 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1026989 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1027001 : Nat.Prime 1027001 := by norm_num
theorem hc11027001 : (K28Cubic.c1 : ZMod 1027001) ≠ 0 := by decide
theorem hpExp1027001 : ¬ 1027001 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1027001 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1027003 : Nat.Prime 1027003 := by norm_num
theorem hc11027003 : (K28Cubic.c1 : ZMod 1027003) ≠ 0 := by decide
theorem hpExp1027003 : ¬ 1027003 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1027003 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1027027 : Nat.Prime 1027027 := by norm_num
theorem hc11027027 : (K28Cubic.c1 : ZMod 1027027) ≠ 0 := by decide
theorem hpExp1027027 : ¬ 1027027 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1027027 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1027031 : Nat.Prime 1027031 := by norm_num
theorem hc11027031 : (K28Cubic.c1 : ZMod 1027031) ≠ 0 := by decide
theorem hpExp1027031 : ¬ 1027031 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1027031 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1027051 : Nat.Prime 1027051 := by norm_num
theorem hc11027051 : (K28Cubic.c1 : ZMod 1027051) ≠ 0 := by decide
theorem hpExp1027051 : ¬ 1027051 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1027051 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1027067 : Nat.Prime 1027067 := by norm_num
theorem hc11027067 : (K28Cubic.c1 : ZMod 1027067) ≠ 0 := by decide
theorem hpExp1027067 : ¬ 1027067 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1027067 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1027127 : Nat.Prime 1027127 := by norm_num
theorem hc11027127 : (K28Cubic.c1 : ZMod 1027127) ≠ 0 := by decide
theorem hpExp1027127 : ¬ 1027127 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1027127 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1027129 : Nat.Prime 1027129 := by norm_num
theorem hc11027129 : (K28Cubic.c1 : ZMod 1027129) ≠ 0 := by decide
theorem hpExp1027129 : ¬ 1027129 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1027129 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1027153 : Nat.Prime 1027153 := by norm_num
theorem hc11027153 : (K28Cubic.c1 : ZMod 1027153) ≠ 0 := by decide
theorem hpExp1027153 : ¬ 1027153 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1027153 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1027163 : Nat.Prime 1027163 := by norm_num
theorem hc11027163 : (K28Cubic.c1 : ZMod 1027163) ≠ 0 := by decide
theorem hpExp1027163 : ¬ 1027163 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1027163 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1027189 : Nat.Prime 1027189 := by norm_num
theorem hc11027189 : (K28Cubic.c1 : ZMod 1027189) ≠ 0 := by decide
theorem hpExp1027189 : ¬ 1027189 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1027189 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1027199 : Nat.Prime 1027199 := by norm_num
theorem hc11027199 : (K28Cubic.c1 : ZMod 1027199) ≠ 0 := by decide
theorem hpExp1027199 : ¬ 1027199 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1027199 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1027223 : Nat.Prime 1027223 := by norm_num
theorem hc11027223 : (K28Cubic.c1 : ZMod 1027223) ≠ 0 := by decide
theorem hpExp1027223 : ¬ 1027223 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1027223 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1027241 : Nat.Prime 1027241 := by norm_num
theorem hc11027241 : (K28Cubic.c1 : ZMod 1027241) ≠ 0 := by decide
theorem hpExp1027241 : ¬ 1027241 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1027241 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1027261 : Nat.Prime 1027261 := by norm_num
theorem hc11027261 : (K28Cubic.c1 : ZMod 1027261) ≠ 0 := by decide
theorem hpExp1027261 : ¬ 1027261 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1027261 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1027277 : Nat.Prime 1027277 := by norm_num
theorem hc11027277 : (K28Cubic.c1 : ZMod 1027277) ≠ 0 := by decide
theorem hpExp1027277 : ¬ 1027277 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1027277 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1027289 : Nat.Prime 1027289 := by norm_num
theorem hc11027289 : (K28Cubic.c1 : ZMod 1027289) ≠ 0 := by decide
theorem hpExp1027289 : ¬ 1027289 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1027289 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1027319 : Nat.Prime 1027319 := by norm_num
theorem hc11027319 : (K28Cubic.c1 : ZMod 1027319) ≠ 0 := by decide
theorem hpExp1027319 : ¬ 1027319 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1027319 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1027357 : Nat.Prime 1027357 := by norm_num
theorem hc11027357 : (K28Cubic.c1 : ZMod 1027357) ≠ 0 := by decide
theorem hpExp1027357 : ¬ 1027357 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1027357 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1027391 : Nat.Prime 1027391 := by norm_num
theorem hc11027391 : (K28Cubic.c1 : ZMod 1027391) ≠ 0 := by decide
theorem hpExp1027391 : ¬ 1027391 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1027391 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1027417 : Nat.Prime 1027417 := by norm_num
theorem hc11027417 : (K28Cubic.c1 : ZMod 1027417) ≠ 0 := by decide
theorem hpExp1027417 : ¬ 1027417 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1027417 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1027459 : Nat.Prime 1027459 := by norm_num
theorem hc11027459 : (K28Cubic.c1 : ZMod 1027459) ≠ 0 := by decide
theorem hpExp1027459 : ¬ 1027459 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1027459 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1027483 : Nat.Prime 1027483 := by norm_num
theorem hc11027483 : (K28Cubic.c1 : ZMod 1027483) ≠ 0 := by decide
theorem hpExp1027483 : ¬ 1027483 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1027483 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1027487 : Nat.Prime 1027487 := by norm_num
theorem hc11027487 : (K28Cubic.c1 : ZMod 1027487) ≠ 0 := by decide
theorem hpExp1027487 : ¬ 1027487 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1027487 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1027489 : Nat.Prime 1027489 := by norm_num
theorem hc11027489 : (K28Cubic.c1 : ZMod 1027489) ≠ 0 := by decide
theorem hpExp1027489 : ¬ 1027489 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1027489 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1027519 : Nat.Prime 1027519 := by norm_num
theorem hc11027519 : (K28Cubic.c1 : ZMod 1027519) ≠ 0 := by decide
theorem hpExp1027519 : ¬ 1027519 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1027519 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1027547 : Nat.Prime 1027547 := by norm_num
theorem hc11027547 : (K28Cubic.c1 : ZMod 1027547) ≠ 0 := by decide
theorem hpExp1027547 : ¬ 1027547 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1027547 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1027567 : Nat.Prime 1027567 := by norm_num
theorem hc11027567 : (K28Cubic.c1 : ZMod 1027567) ≠ 0 := by decide
theorem hpExp1027567 : ¬ 1027567 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1027567 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1027591 : Nat.Prime 1027591 := by norm_num
theorem hc11027591 : (K28Cubic.c1 : ZMod 1027591) ≠ 0 := by decide
theorem hpExp1027591 : ¬ 1027591 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1027591 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1027597 : Nat.Prime 1027597 := by norm_num
theorem hc11027597 : (K28Cubic.c1 : ZMod 1027597) ≠ 0 := by decide
theorem hpExp1027597 : ¬ 1027597 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1027597 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1027613 : Nat.Prime 1027613 := by norm_num
theorem hc11027613 : (K28Cubic.c1 : ZMod 1027613) ≠ 0 := by decide
theorem hpExp1027613 : ¬ 1027613 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1027613 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1027643 : Nat.Prime 1027643 := by norm_num
theorem hc11027643 : (K28Cubic.c1 : ZMod 1027643) ≠ 0 := by decide
theorem hpExp1027643 : ¬ 1027643 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1027643 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1027679 : Nat.Prime 1027679 := by norm_num
theorem hc11027679 : (K28Cubic.c1 : ZMod 1027679) ≠ 0 := by decide
theorem hpExp1027679 : ¬ 1027679 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1027679 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1027687 : Nat.Prime 1027687 := by norm_num
theorem hc11027687 : (K28Cubic.c1 : ZMod 1027687) ≠ 0 := by decide
theorem hpExp1027687 : ¬ 1027687 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1027687 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1027693 : Nat.Prime 1027693 := by norm_num
theorem hc11027693 : (K28Cubic.c1 : ZMod 1027693) ≠ 0 := by decide
theorem hpExp1027693 : ¬ 1027693 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1027693 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1027703 : Nat.Prime 1027703 := by norm_num
theorem hc11027703 : (K28Cubic.c1 : ZMod 1027703) ≠ 0 := by decide
theorem hpExp1027703 : ¬ 1027703 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1027703 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1027739 : Nat.Prime 1027739 := by norm_num
theorem hc11027739 : (K28Cubic.c1 : ZMod 1027739) ≠ 0 := by decide
theorem hpExp1027739 : ¬ 1027739 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1027739 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1027753 : Nat.Prime 1027753 := by norm_num
theorem hc11027753 : (K28Cubic.c1 : ZMod 1027753) ≠ 0 := by decide
theorem hpExp1027753 : ¬ 1027753 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1027753 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1027757 : Nat.Prime 1027757 := by norm_num
theorem hc11027757 : (K28Cubic.c1 : ZMod 1027757) ≠ 0 := by decide
theorem hpExp1027757 : ¬ 1027757 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1027757 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1027759 : Nat.Prime 1027759 := by norm_num
theorem hc11027759 : (K28Cubic.c1 : ZMod 1027759) ≠ 0 := by decide
theorem hpExp1027759 : ¬ 1027759 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1027759 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1027777 : Nat.Prime 1027777 := by norm_num
theorem hc11027777 : (K28Cubic.c1 : ZMod 1027777) ≠ 0 := by decide
theorem hpExp1027777 : ¬ 1027777 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1027777 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1027799 : Nat.Prime 1027799 := by norm_num
theorem hc11027799 : (K28Cubic.c1 : ZMod 1027799) ≠ 0 := by decide
theorem hpExp1027799 : ¬ 1027799 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1027799 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1027841 : Nat.Prime 1027841 := by norm_num
theorem hc11027841 : (K28Cubic.c1 : ZMod 1027841) ≠ 0 := by decide
theorem hpExp1027841 : ¬ 1027841 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1027841 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1027853 : Nat.Prime 1027853 := by norm_num
theorem hc11027853 : (K28Cubic.c1 : ZMod 1027853) ≠ 0 := by decide
theorem hpExp1027853 : ¬ 1027853 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1027853 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1027891 : Nat.Prime 1027891 := by norm_num
theorem hc11027891 : (K28Cubic.c1 : ZMod 1027891) ≠ 0 := by decide
theorem hpExp1027891 : ¬ 1027891 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1027891 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1027969 : Nat.Prime 1027969 := by norm_num
theorem hc11027969 : (K28Cubic.c1 : ZMod 1027969) ≠ 0 := by decide
theorem hpExp1027969 : ¬ 1027969 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1027969 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1028003 : Nat.Prime 1028003 := by norm_num
theorem hc11028003 : (K28Cubic.c1 : ZMod 1028003) ≠ 0 := by decide
theorem hpExp1028003 : ¬ 1028003 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1028003 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1028023 : Nat.Prime 1028023 := by norm_num
theorem hc11028023 : (K28Cubic.c1 : ZMod 1028023) ≠ 0 := by decide
theorem hpExp1028023 : ¬ 1028023 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1028023 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1028029 : Nat.Prime 1028029 := by norm_num
theorem hc11028029 : (K28Cubic.c1 : ZMod 1028029) ≠ 0 := by decide
theorem hpExp1028029 : ¬ 1028029 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1028029 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1028047 : Nat.Prime 1028047 := by norm_num
theorem hc11028047 : (K28Cubic.c1 : ZMod 1028047) ≠ 0 := by decide
theorem hpExp1028047 : ¬ 1028047 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1028047 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1028063 : Nat.Prime 1028063 := by norm_num
theorem hc11028063 : (K28Cubic.c1 : ZMod 1028063) ≠ 0 := by decide
theorem hpExp1028063 : ¬ 1028063 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1028063 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1028081 : Nat.Prime 1028081 := by norm_num
theorem hc11028081 : (K28Cubic.c1 : ZMod 1028081) ≠ 0 := by decide
theorem hpExp1028081 : ¬ 1028081 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1028081 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1028089 : Nat.Prime 1028089 := by norm_num
theorem hc11028089 : (K28Cubic.c1 : ZMod 1028089) ≠ 0 := by decide
theorem hpExp1028089 : ¬ 1028089 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1028089 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1028101 : Nat.Prime 1028101 := by norm_num
theorem hc11028101 : (K28Cubic.c1 : ZMod 1028101) ≠ 0 := by decide
theorem hpExp1028101 : ¬ 1028101 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1028101 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1028107 : Nat.Prime 1028107 := by norm_num
theorem hc11028107 : (K28Cubic.c1 : ZMod 1028107) ≠ 0 := by decide
theorem hpExp1028107 : ¬ 1028107 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1028107 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1028117 : Nat.Prime 1028117 := by norm_num
theorem hc11028117 : (K28Cubic.c1 : ZMod 1028117) ≠ 0 := by decide
theorem hpExp1028117 : ¬ 1028117 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1028117 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1028141 : Nat.Prime 1028141 := by norm_num
theorem hc11028141 : (K28Cubic.c1 : ZMod 1028141) ≠ 0 := by decide
theorem hpExp1028141 : ¬ 1028141 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1028141 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1028149 : Nat.Prime 1028149 := by norm_num
theorem hc11028149 : (K28Cubic.c1 : ZMod 1028149) ≠ 0 := by decide
theorem hpExp1028149 : ¬ 1028149 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1028149 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1028191 : Nat.Prime 1028191 := by norm_num
theorem hc11028191 : (K28Cubic.c1 : ZMod 1028191) ≠ 0 := by decide
theorem hpExp1028191 : ¬ 1028191 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1028191 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1028201 : Nat.Prime 1028201 := by norm_num
theorem hc11028201 : (K28Cubic.c1 : ZMod 1028201) ≠ 0 := by decide
theorem hpExp1028201 : ¬ 1028201 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1028201 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1028207 : Nat.Prime 1028207 := by norm_num
theorem hc11028207 : (K28Cubic.c1 : ZMod 1028207) ≠ 0 := by decide
theorem hpExp1028207 : ¬ 1028207 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1028207 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1028213 : Nat.Prime 1028213 := by norm_num
theorem hc11028213 : (K28Cubic.c1 : ZMod 1028213) ≠ 0 := by decide
theorem hpExp1028213 : ¬ 1028213 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1028213 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1028221 : Nat.Prime 1028221 := by norm_num
theorem hc11028221 : (K28Cubic.c1 : ZMod 1028221) ≠ 0 := by decide
theorem hpExp1028221 : ¬ 1028221 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1028221 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1028231 : Nat.Prime 1028231 := by norm_num
theorem hc11028231 : (K28Cubic.c1 : ZMod 1028231) ≠ 0 := by decide
theorem hpExp1028231 : ¬ 1028231 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1028231 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1028243 : Nat.Prime 1028243 := by norm_num
theorem hc11028243 : (K28Cubic.c1 : ZMod 1028243) ≠ 0 := by decide
theorem hpExp1028243 : ¬ 1028243 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1028243 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1028263 : Nat.Prime 1028263 := by norm_num
theorem hc11028263 : (K28Cubic.c1 : ZMod 1028263) ≠ 0 := by decide
theorem hpExp1028263 : ¬ 1028263 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1028263 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1028273 : Nat.Prime 1028273 := by norm_num
theorem hc11028273 : (K28Cubic.c1 : ZMod 1028273) ≠ 0 := by decide
theorem hpExp1028273 : ¬ 1028273 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1028273 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1028309 : Nat.Prime 1028309 := by norm_num
theorem hc11028309 : (K28Cubic.c1 : ZMod 1028309) ≠ 0 := by decide
theorem hpExp1028309 : ¬ 1028309 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1028309 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1028317 : Nat.Prime 1028317 := by norm_num
theorem hc11028317 : (K28Cubic.c1 : ZMod 1028317) ≠ 0 := by decide
theorem hpExp1028317 : ¬ 1028317 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1028317 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1028327 : Nat.Prime 1028327 := by norm_num
theorem hc11028327 : (K28Cubic.c1 : ZMod 1028327) ≠ 0 := by decide
theorem hpExp1028327 : ¬ 1028327 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1028327 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1028329 : Nat.Prime 1028329 := by norm_num
theorem hc11028329 : (K28Cubic.c1 : ZMod 1028329) ≠ 0 := by decide
theorem hpExp1028329 : ¬ 1028329 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1028329 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1028333 : Nat.Prime 1028333 := by norm_num
theorem hc11028333 : (K28Cubic.c1 : ZMod 1028333) ≠ 0 := by decide
theorem hpExp1028333 : ¬ 1028333 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1028333 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1028389 : Nat.Prime 1028389 := by norm_num
theorem hc11028389 : (K28Cubic.c1 : ZMod 1028389) ≠ 0 := by decide
theorem hpExp1028389 : ¬ 1028389 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1028389 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1028393 : Nat.Prime 1028393 := by norm_num
theorem hc11028393 : (K28Cubic.c1 : ZMod 1028393) ≠ 0 := by decide
theorem hpExp1028393 : ¬ 1028393 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1028393 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1028471 : Nat.Prime 1028471 := by norm_num
theorem hc11028471 : (K28Cubic.c1 : ZMod 1028471) ≠ 0 := by decide
theorem hpExp1028471 : ¬ 1028471 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1028471 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1028473 : Nat.Prime 1028473 := by norm_num
theorem hc11028473 : (K28Cubic.c1 : ZMod 1028473) ≠ 0 := by decide
theorem hpExp1028473 : ¬ 1028473 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1028473 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1028557 : Nat.Prime 1028557 := by norm_num
theorem hc11028557 : (K28Cubic.c1 : ZMod 1028557) ≠ 0 := by decide
theorem hpExp1028557 : ¬ 1028557 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1028557 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1028561 : Nat.Prime 1028561 := by norm_num
theorem hc11028561 : (K28Cubic.c1 : ZMod 1028561) ≠ 0 := by decide
theorem hpExp1028561 : ¬ 1028561 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1028561 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1028569 : Nat.Prime 1028569 := by norm_num
theorem hc11028569 : (K28Cubic.c1 : ZMod 1028569) ≠ 0 := by decide
theorem hpExp1028569 : ¬ 1028569 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1028569 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1028581 : Nat.Prime 1028581 := by norm_num
theorem hc11028581 : (K28Cubic.c1 : ZMod 1028581) ≠ 0 := by decide
theorem hpExp1028581 : ¬ 1028581 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1028581 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1028597 : Nat.Prime 1028597 := by norm_num
theorem hc11028597 : (K28Cubic.c1 : ZMod 1028597) ≠ 0 := by decide
theorem hpExp1028597 : ¬ 1028597 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1028597 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1028617 : Nat.Prime 1028617 := by norm_num
theorem hc11028617 : (K28Cubic.c1 : ZMod 1028617) ≠ 0 := by decide
theorem hpExp1028617 : ¬ 1028617 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1028617 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1028663 : Nat.Prime 1028663 := by norm_num
theorem hc11028663 : (K28Cubic.c1 : ZMod 1028663) ≠ 0 := by decide
theorem hpExp1028663 : ¬ 1028663 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1028663 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1028669 : Nat.Prime 1028669 := by norm_num
theorem hc11028669 : (K28Cubic.c1 : ZMod 1028669) ≠ 0 := by decide
theorem hpExp1028669 : ¬ 1028669 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1028669 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1028737 : Nat.Prime 1028737 := by norm_num
theorem hc11028737 : (K28Cubic.c1 : ZMod 1028737) ≠ 0 := by decide
theorem hpExp1028737 : ¬ 1028737 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1028737 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1028747 : Nat.Prime 1028747 := by norm_num
theorem hc11028747 : (K28Cubic.c1 : ZMod 1028747) ≠ 0 := by decide
theorem hpExp1028747 : ¬ 1028747 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1028747 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1028749 : Nat.Prime 1028749 := by norm_num
theorem hc11028749 : (K28Cubic.c1 : ZMod 1028749) ≠ 0 := by decide
theorem hpExp1028749 : ¬ 1028749 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1028749 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1028761 : Nat.Prime 1028761 := by norm_num
theorem hc11028761 : (K28Cubic.c1 : ZMod 1028761) ≠ 0 := by decide
theorem hpExp1028761 : ¬ 1028761 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1028761 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1028773 : Nat.Prime 1028773 := by norm_num
theorem hc11028773 : (K28Cubic.c1 : ZMod 1028773) ≠ 0 := by decide
theorem hpExp1028773 : ¬ 1028773 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1028773 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1028777 : Nat.Prime 1028777 := by norm_num
theorem hc11028777 : (K28Cubic.c1 : ZMod 1028777) ≠ 0 := by decide
theorem hpExp1028777 : ¬ 1028777 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1028777 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1028803 : Nat.Prime 1028803 := by norm_num
theorem hc11028803 : (K28Cubic.c1 : ZMod 1028803) ≠ 0 := by decide
theorem hpExp1028803 : ¬ 1028803 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1028803 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1028809 : Nat.Prime 1028809 := by norm_num
theorem hc11028809 : (K28Cubic.c1 : ZMod 1028809) ≠ 0 := by decide
theorem hpExp1028809 : ¬ 1028809 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1028809 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1028837 : Nat.Prime 1028837 := by norm_num
theorem hc11028837 : (K28Cubic.c1 : ZMod 1028837) ≠ 0 := by decide
theorem hpExp1028837 : ¬ 1028837 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1028837 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1028843 : Nat.Prime 1028843 := by norm_num
theorem hc11028843 : (K28Cubic.c1 : ZMod 1028843) ≠ 0 := by decide
theorem hpExp1028843 : ¬ 1028843 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1028843 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1028893 : Nat.Prime 1028893 := by norm_num
theorem hc11028893 : (K28Cubic.c1 : ZMod 1028893) ≠ 0 := by decide
theorem hpExp1028893 : ¬ 1028893 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1028893 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1028903 : Nat.Prime 1028903 := by norm_num
theorem hc11028903 : (K28Cubic.c1 : ZMod 1028903) ≠ 0 := by decide
theorem hpExp1028903 : ¬ 1028903 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1028903 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1028941 : Nat.Prime 1028941 := by norm_num
theorem hc11028941 : (K28Cubic.c1 : ZMod 1028941) ≠ 0 := by decide
theorem hpExp1028941 : ¬ 1028941 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1028941 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1028953 : Nat.Prime 1028953 := by norm_num
theorem hc11028953 : (K28Cubic.c1 : ZMod 1028953) ≠ 0 := by decide
theorem hpExp1028953 : ¬ 1028953 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1028953 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1028957 : Nat.Prime 1028957 := by norm_num
theorem hc11028957 : (K28Cubic.c1 : ZMod 1028957) ≠ 0 := by decide
theorem hpExp1028957 : ¬ 1028957 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1028957 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1028969 : Nat.Prime 1028969 := by norm_num
theorem hc11028969 : (K28Cubic.c1 : ZMod 1028969) ≠ 0 := by decide
theorem hpExp1028969 : ¬ 1028969 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1028969 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1029001 : Nat.Prime 1029001 := by norm_num
theorem hc11029001 : (K28Cubic.c1 : ZMod 1029001) ≠ 0 := by decide
theorem hpExp1029001 : ¬ 1029001 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1029001 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1029023 : Nat.Prime 1029023 := by norm_num
theorem hc11029023 : (K28Cubic.c1 : ZMod 1029023) ≠ 0 := by decide
theorem hpExp1029023 : ¬ 1029023 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1029023 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1029037 : Nat.Prime 1029037 := by norm_num
theorem hc11029037 : (K28Cubic.c1 : ZMod 1029037) ≠ 0 := by decide
theorem hpExp1029037 : ¬ 1029037 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1029037 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1029103 : Nat.Prime 1029103 := by norm_num
theorem hc11029103 : (K28Cubic.c1 : ZMod 1029103) ≠ 0 := by decide
theorem hpExp1029103 : ¬ 1029103 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1029103 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1029113 : Nat.Prime 1029113 := by norm_num
theorem hc11029113 : (K28Cubic.c1 : ZMod 1029113) ≠ 0 := by decide
theorem hpExp1029113 : ¬ 1029113 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1029113 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1029139 : Nat.Prime 1029139 := by norm_num
theorem hc11029139 : (K28Cubic.c1 : ZMod 1029139) ≠ 0 := by decide
theorem hpExp1029139 : ¬ 1029139 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1029139 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1029157 : Nat.Prime 1029157 := by norm_num
theorem hc11029157 : (K28Cubic.c1 : ZMod 1029157) ≠ 0 := by decide
theorem hpExp1029157 : ¬ 1029157 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1029157 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1029179 : Nat.Prime 1029179 := by norm_num
theorem hc11029179 : (K28Cubic.c1 : ZMod 1029179) ≠ 0 := by decide
theorem hpExp1029179 : ¬ 1029179 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1029179 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1029199 : Nat.Prime 1029199 := by norm_num
theorem hc11029199 : (K28Cubic.c1 : ZMod 1029199) ≠ 0 := by decide
theorem hpExp1029199 : ¬ 1029199 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1029199 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1029209 : Nat.Prime 1029209 := by norm_num
theorem hc11029209 : (K28Cubic.c1 : ZMod 1029209) ≠ 0 := by decide
theorem hpExp1029209 : ¬ 1029209 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1029209 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1029247 : Nat.Prime 1029247 := by norm_num
theorem hc11029247 : (K28Cubic.c1 : ZMod 1029247) ≠ 0 := by decide
theorem hpExp1029247 : ¬ 1029247 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1029247 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1029251 : Nat.Prime 1029251 := by norm_num
theorem hc11029251 : (K28Cubic.c1 : ZMod 1029251) ≠ 0 := by decide
theorem hpExp1029251 : ¬ 1029251 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1029251 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1029263 : Nat.Prime 1029263 := by norm_num
theorem hc11029263 : (K28Cubic.c1 : ZMod 1029263) ≠ 0 := by decide
theorem hpExp1029263 : ¬ 1029263 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1029263 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1029277 : Nat.Prime 1029277 := by norm_num
theorem hc11029277 : (K28Cubic.c1 : ZMod 1029277) ≠ 0 := by decide
theorem hpExp1029277 : ¬ 1029277 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1029277 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1029307 : Nat.Prime 1029307 := by norm_num
theorem hc11029307 : (K28Cubic.c1 : ZMod 1029307) ≠ 0 := by decide
theorem hpExp1029307 : ¬ 1029307 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1029307 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1029331 : Nat.Prime 1029331 := by norm_num
theorem hc11029331 : (K28Cubic.c1 : ZMod 1029331) ≠ 0 := by decide
theorem hpExp1029331 : ¬ 1029331 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1029331 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1029341 : Nat.Prime 1029341 := by norm_num
theorem hc11029341 : (K28Cubic.c1 : ZMod 1029341) ≠ 0 := by decide
theorem hpExp1029341 : ¬ 1029341 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1029341 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1029349 : Nat.Prime 1029349 := by norm_num
theorem hc11029349 : (K28Cubic.c1 : ZMod 1029349) ≠ 0 := by decide
theorem hpExp1029349 : ¬ 1029349 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1029349 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1029383 : Nat.Prime 1029383 := by norm_num
theorem hc11029383 : (K28Cubic.c1 : ZMod 1029383) ≠ 0 := by decide
theorem hpExp1029383 : ¬ 1029383 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1029383 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1029403 : Nat.Prime 1029403 := by norm_num
theorem hc11029403 : (K28Cubic.c1 : ZMod 1029403) ≠ 0 := by decide
theorem hpExp1029403 : ¬ 1029403 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1029403 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1029407 : Nat.Prime 1029407 := by norm_num
theorem hc11029407 : (K28Cubic.c1 : ZMod 1029407) ≠ 0 := by decide
theorem hpExp1029407 : ¬ 1029407 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1029407 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1029409 : Nat.Prime 1029409 := by norm_num
theorem hc11029409 : (K28Cubic.c1 : ZMod 1029409) ≠ 0 := by decide
theorem hpExp1029409 : ¬ 1029409 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1029409 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1029433 : Nat.Prime 1029433 := by norm_num
theorem hc11029433 : (K28Cubic.c1 : ZMod 1029433) ≠ 0 := by decide
theorem hpExp1029433 : ¬ 1029433 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1029433 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1029473 : Nat.Prime 1029473 := by norm_num
theorem hc11029473 : (K28Cubic.c1 : ZMod 1029473) ≠ 0 := by decide
theorem hpExp1029473 : ¬ 1029473 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1029473 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1029481 : Nat.Prime 1029481 := by norm_num
theorem hc11029481 : (K28Cubic.c1 : ZMod 1029481) ≠ 0 := by decide
theorem hpExp1029481 : ¬ 1029481 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1029481 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1029487 : Nat.Prime 1029487 := by norm_num
theorem hc11029487 : (K28Cubic.c1 : ZMod 1029487) ≠ 0 := by decide
theorem hpExp1029487 : ¬ 1029487 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1029487 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1029521 : Nat.Prime 1029521 := by norm_num
theorem hc11029521 : (K28Cubic.c1 : ZMod 1029521) ≠ 0 := by decide
theorem hpExp1029521 : ¬ 1029521 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1029521 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1029533 : Nat.Prime 1029533 := by norm_num
theorem hc11029533 : (K28Cubic.c1 : ZMod 1029533) ≠ 0 := by decide
theorem hpExp1029533 : ¬ 1029533 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1029533 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1029563 : Nat.Prime 1029563 := by norm_num
theorem hc11029563 : (K28Cubic.c1 : ZMod 1029563) ≠ 0 := by decide
theorem hpExp1029563 : ¬ 1029563 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1029563 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1029569 : Nat.Prime 1029569 := by norm_num
theorem hc11029569 : (K28Cubic.c1 : ZMod 1029569) ≠ 0 := by decide
theorem hpExp1029569 : ¬ 1029569 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1029569 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1029577 : Nat.Prime 1029577 := by norm_num
theorem hc11029577 : (K28Cubic.c1 : ZMod 1029577) ≠ 0 := by decide
theorem hpExp1029577 : ¬ 1029577 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1029577 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1029583 : Nat.Prime 1029583 := by norm_num
theorem hc11029583 : (K28Cubic.c1 : ZMod 1029583) ≠ 0 := by decide
theorem hpExp1029583 : ¬ 1029583 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1029583 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1029601 : Nat.Prime 1029601 := by norm_num
theorem hc11029601 : (K28Cubic.c1 : ZMod 1029601) ≠ 0 := by decide
theorem hpExp1029601 : ¬ 1029601 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1029601 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1029617 : Nat.Prime 1029617 := by norm_num
theorem hc11029617 : (K28Cubic.c1 : ZMod 1029617) ≠ 0 := by decide
theorem hpExp1029617 : ¬ 1029617 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1029617 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1029643 : Nat.Prime 1029643 := by norm_num
theorem hc11029643 : (K28Cubic.c1 : ZMod 1029643) ≠ 0 := by decide
theorem hpExp1029643 : ¬ 1029643 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1029643 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1029647 : Nat.Prime 1029647 := by norm_num
theorem hc11029647 : (K28Cubic.c1 : ZMod 1029647) ≠ 0 := by decide
theorem hpExp1029647 : ¬ 1029647 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1029647 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1029653 : Nat.Prime 1029653 := by norm_num
theorem hc11029653 : (K28Cubic.c1 : ZMod 1029653) ≠ 0 := by decide
theorem hpExp1029653 : ¬ 1029653 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1029653 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1029689 : Nat.Prime 1029689 := by norm_num
theorem hc11029689 : (K28Cubic.c1 : ZMod 1029689) ≠ 0 := by decide
theorem hpExp1029689 : ¬ 1029689 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1029689 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1029697 : Nat.Prime 1029697 := by norm_num
theorem hc11029697 : (K28Cubic.c1 : ZMod 1029697) ≠ 0 := by decide
theorem hpExp1029697 : ¬ 1029697 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1029697 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1029731 : Nat.Prime 1029731 := by norm_num
theorem hc11029731 : (K28Cubic.c1 : ZMod 1029731) ≠ 0 := by decide
theorem hpExp1029731 : ¬ 1029731 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1029731 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1029757 : Nat.Prime 1029757 := by norm_num
theorem hc11029757 : (K28Cubic.c1 : ZMod 1029757) ≠ 0 := by decide
theorem hpExp1029757 : ¬ 1029757 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1029757 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1029767 : Nat.Prime 1029767 := by norm_num
theorem hc11029767 : (K28Cubic.c1 : ZMod 1029767) ≠ 0 := by decide
theorem hpExp1029767 : ¬ 1029767 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1029767 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1029823 : Nat.Prime 1029823 := by norm_num
theorem hc11029823 : (K28Cubic.c1 : ZMod 1029823) ≠ 0 := by decide
theorem hpExp1029823 : ¬ 1029823 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1029823 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1029841 : Nat.Prime 1029841 := by norm_num
theorem hc11029841 : (K28Cubic.c1 : ZMod 1029841) ≠ 0 := by decide
theorem hpExp1029841 : ¬ 1029841 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1029841 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1029881 : Nat.Prime 1029881 := by norm_num
theorem hc11029881 : (K28Cubic.c1 : ZMod 1029881) ≠ 0 := by decide
theorem hpExp1029881 : ¬ 1029881 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1029881 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1029883 : Nat.Prime 1029883 := by norm_num
theorem hc11029883 : (K28Cubic.c1 : ZMod 1029883) ≠ 0 := by decide
theorem hpExp1029883 : ¬ 1029883 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1029883 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1029907 : Nat.Prime 1029907 := by norm_num
theorem hc11029907 : (K28Cubic.c1 : ZMod 1029907) ≠ 0 := by decide
theorem hpExp1029907 : ¬ 1029907 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1029907 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1029929 : Nat.Prime 1029929 := by norm_num
theorem hc11029929 : (K28Cubic.c1 : ZMod 1029929) ≠ 0 := by decide
theorem hpExp1029929 : ¬ 1029929 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1029929 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1029943 : Nat.Prime 1029943 := by norm_num
theorem hc11029943 : (K28Cubic.c1 : ZMod 1029943) ≠ 0 := by decide
theorem hpExp1029943 : ¬ 1029943 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1029943 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1029953 : Nat.Prime 1029953 := by norm_num
theorem hc11029953 : (K28Cubic.c1 : ZMod 1029953) ≠ 0 := by decide
theorem hpExp1029953 : ¬ 1029953 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1029953 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1029967 : Nat.Prime 1029967 := by norm_num
theorem hc11029967 : (K28Cubic.c1 : ZMod 1029967) ≠ 0 := by decide
theorem hpExp1029967 : ¬ 1029967 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1029967 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1030019 : Nat.Prime 1030019 := by norm_num
theorem hc11030019 : (K28Cubic.c1 : ZMod 1030019) ≠ 0 := by decide
theorem hpExp1030019 : ¬ 1030019 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1030019 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1030049 : Nat.Prime 1030049 := by norm_num
theorem hc11030049 : (K28Cubic.c1 : ZMod 1030049) ≠ 0 := by decide
theorem hpExp1030049 : ¬ 1030049 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1030049 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1030061 : Nat.Prime 1030061 := by norm_num
theorem hc11030061 : (K28Cubic.c1 : ZMod 1030061) ≠ 0 := by decide
theorem hpExp1030061 : ¬ 1030061 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1030061 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1030067 : Nat.Prime 1030067 := by norm_num
theorem hc11030067 : (K28Cubic.c1 : ZMod 1030067) ≠ 0 := by decide
theorem hpExp1030067 : ¬ 1030067 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1030067 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1030091 : Nat.Prime 1030091 := by norm_num
theorem hc11030091 : (K28Cubic.c1 : ZMod 1030091) ≠ 0 := by decide
theorem hpExp1030091 : ¬ 1030091 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1030091 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1030111 : Nat.Prime 1030111 := by norm_num
theorem hc11030111 : (K28Cubic.c1 : ZMod 1030111) ≠ 0 := by decide
theorem hpExp1030111 : ¬ 1030111 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1030111 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1030121 : Nat.Prime 1030121 := by norm_num
theorem hc11030121 : (K28Cubic.c1 : ZMod 1030121) ≠ 0 := by decide
theorem hpExp1030121 : ¬ 1030121 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1030121 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1030153 : Nat.Prime 1030153 := by norm_num
theorem hc11030153 : (K28Cubic.c1 : ZMod 1030153) ≠ 0 := by decide
theorem hpExp1030153 : ¬ 1030153 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1030153 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1030181 : Nat.Prime 1030181 := by norm_num
theorem hc11030181 : (K28Cubic.c1 : ZMod 1030181) ≠ 0 := by decide
theorem hpExp1030181 : ¬ 1030181 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1030181 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1030201 : Nat.Prime 1030201 := by norm_num
theorem hc11030201 : (K28Cubic.c1 : ZMod 1030201) ≠ 0 := by decide
theorem hpExp1030201 : ¬ 1030201 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1030201 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1030213 : Nat.Prime 1030213 := by norm_num
theorem hc11030213 : (K28Cubic.c1 : ZMod 1030213) ≠ 0 := by decide
theorem hpExp1030213 : ¬ 1030213 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1030213 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1030219 : Nat.Prime 1030219 := by norm_num
theorem hc11030219 : (K28Cubic.c1 : ZMod 1030219) ≠ 0 := by decide
theorem hpExp1030219 : ¬ 1030219 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1030219 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1030241 : Nat.Prime 1030241 := by norm_num
theorem hc11030241 : (K28Cubic.c1 : ZMod 1030241) ≠ 0 := by decide
theorem hpExp1030241 : ¬ 1030241 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1030241 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1030307 : Nat.Prime 1030307 := by norm_num
theorem hc11030307 : (K28Cubic.c1 : ZMod 1030307) ≠ 0 := by decide
theorem hpExp1030307 : ¬ 1030307 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1030307 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block80384

/-- Raw-root certificates 80384 through 80639; original columns are stored explicitly. -/
def cert80384 : Fin 256 → RootCert := ![
  { original := ⟨80401, by norm_num⟩, p := 1026859, hp := Block80384.hp1026859, r := 236986, t := 841004, hrt := by decide, hc1 := Block80384.hc11026859, hpExp := Block80384.hpExp1026859, ht := by decide },
  { original := ⟨80402, by norm_num⟩, p := 1026899, hp := Block80384.hp1026899, r := 312732, t := 11308, hrt := by decide, hc1 := Block80384.hc11026899, hpExp := Block80384.hpExp1026899, ht := by decide },
  { original := ⟨80403, by norm_num⟩, p := 1026899, hp := Block80384.hp1026899, r := 600696, t := 589121, hrt := by decide, hc1 := Block80384.hc11026899, hpExp := Block80384.hpExp1026899, ht := by decide },
  { original := ⟨80404, by norm_num⟩, p := 1026899, hp := Block80384.hp1026899, r := 971399, t := 426470, hrt := by decide, hc1 := Block80384.hc11026899, hpExp := Block80384.hpExp1026899, ht := by decide },
  { original := ⟨80405, by norm_num⟩, p := 1026913, hp := Block80384.hp1026913, r := 413035, t := 338463, hrt := by decide, hc1 := Block80384.hc11026913, hpExp := Block80384.hpExp1026913, ht := by decide },
  { original := ⟨80406, by norm_num⟩, p := 1026917, hp := Block80384.hp1026917, r := 621943, t := 791184, hrt := by decide, hc1 := Block80384.hc11026917, hpExp := Block80384.hpExp1026917, ht := by decide },
  { original := ⟨80407, by norm_num⟩, p := 1026941, hp := Block80384.hp1026941, r := 707408, t := 782571, hrt := by decide, hc1 := Block80384.hc11026941, hpExp := Block80384.hpExp1026941, ht := by decide },
  { original := ⟨80408, by norm_num⟩, p := 1026947, hp := Block80384.hp1026947, r := 879392, t := 877666, hrt := by decide, hc1 := Block80384.hc11026947, hpExp := Block80384.hpExp1026947, ht := by decide },
  { original := ⟨80409, by norm_num⟩, p := 1026989, hp := Block80384.hp1026989, r := 978576, t := 382150, hrt := by decide, hc1 := Block80384.hc11026989, hpExp := Block80384.hpExp1026989, ht := by decide },
  { original := ⟨80410, by norm_num⟩, p := 1027001, hp := Block80384.hp1027001, r := 331563, t := 912319, hrt := by decide, hc1 := Block80384.hc11027001, hpExp := Block80384.hpExp1027001, ht := by decide },
  { original := ⟨80411, by norm_num⟩, p := 1027003, hp := Block80384.hp1027003, r := 367818, t := 659204, hrt := by decide, hc1 := Block80384.hc11027003, hpExp := Block80384.hpExp1027003, ht := by decide },
  { original := ⟨80412, by norm_num⟩, p := 1027003, hp := Block80384.hp1027003, r := 763727, t := 327825, hrt := by decide, hc1 := Block80384.hc11027003, hpExp := Block80384.hpExp1027003, ht := by decide },
  { original := ⟨80413, by norm_num⟩, p := 1027003, hp := Block80384.hp1027003, r := 831969, t := 39974, hrt := by decide, hc1 := Block80384.hc11027003, hpExp := Block80384.hpExp1027003, ht := by decide },
  { original := ⟨80414, by norm_num⟩, p := 1027027, hp := Block80384.hp1027027, r := 260015, t := 94573, hrt := by decide, hc1 := Block80384.hc11027027, hpExp := Block80384.hpExp1027027, ht := by decide },
  { original := ⟨80415, by norm_num⟩, p := 1027031, hp := Block80384.hp1027031, r := 682049, t := 814623, hrt := by decide, hc1 := Block80384.hc11027031, hpExp := Block80384.hpExp1027031, ht := by decide },
  { original := ⟨80416, by norm_num⟩, p := 1027051, hp := Block80384.hp1027051, r := 39447, t := 884792, hrt := by decide, hc1 := Block80384.hc11027051, hpExp := Block80384.hpExp1027051, ht := by decide },
  { original := ⟨80417, by norm_num⟩, p := 1027051, hp := Block80384.hp1027051, r := 499882, t := 296792, hrt := by decide, hc1 := Block80384.hc11027051, hpExp := Block80384.hpExp1027051, ht := by decide },
  { original := ⟨80418, by norm_num⟩, p := 1027051, hp := Block80384.hp1027051, r := 952636, t := 872518, hrt := by decide, hc1 := Block80384.hc11027051, hpExp := Block80384.hpExp1027051, ht := by decide },
  { original := ⟨80419, by norm_num⟩, p := 1027067, hp := Block80384.hp1027067, r := 391904, t := 364477, hrt := by decide, hc1 := Block80384.hc11027067, hpExp := Block80384.hpExp1027067, ht := by decide },
  { original := ⟨80420, by norm_num⟩, p := 1027127, hp := Block80384.hp1027127, r := 269761, t := 304371, hrt := by decide, hc1 := Block80384.hc11027127, hpExp := Block80384.hpExp1027127, ht := by decide },
  { original := ⟨80421, by norm_num⟩, p := 1027129, hp := Block80384.hp1027129, r := 702368, t := 874115, hrt := by decide, hc1 := Block80384.hc11027129, hpExp := Block80384.hpExp1027129, ht := by decide },
  { original := ⟨80422, by norm_num⟩, p := 1027153, hp := Block80384.hp1027153, r := 80706, t := 217520, hrt := by decide, hc1 := Block80384.hc11027153, hpExp := Block80384.hpExp1027153, ht := by decide },
  { original := ⟨80423, by norm_num⟩, p := 1027163, hp := Block80384.hp1027163, r := 283963, t := 317181, hrt := by decide, hc1 := Block80384.hc11027163, hpExp := Block80384.hpExp1027163, ht := by decide },
  { original := ⟨80424, by norm_num⟩, p := 1027163, hp := Block80384.hp1027163, r := 390801, t := 450864, hrt := by decide, hc1 := Block80384.hc11027163, hpExp := Block80384.hpExp1027163, ht := by decide },
  { original := ⟨80425, by norm_num⟩, p := 1027163, hp := Block80384.hp1027163, r := 945962, t := 259118, hrt := by decide, hc1 := Block80384.hc11027163, hpExp := Block80384.hpExp1027163, ht := by decide },
  { original := ⟨80426, by norm_num⟩, p := 1027189, hp := Block80384.hp1027189, r := 414600, t := 570432, hrt := by decide, hc1 := Block80384.hc11027189, hpExp := Block80384.hpExp1027189, ht := by decide },
  { original := ⟨80427, by norm_num⟩, p := 1027189, hp := Block80384.hp1027189, r := 602724, t := 188507, hrt := by decide, hc1 := Block80384.hc11027189, hpExp := Block80384.hpExp1027189, ht := by decide },
  { original := ⟨80428, by norm_num⟩, p := 1027189, hp := Block80384.hp1027189, r := 858586, t := 268250, hrt := by decide, hc1 := Block80384.hc11027189, hpExp := Block80384.hpExp1027189, ht := by decide },
  { original := ⟨80429, by norm_num⟩, p := 1027199, hp := Block80384.hp1027199, r := 70053, t := 640391, hrt := by decide, hc1 := Block80384.hc11027199, hpExp := Block80384.hpExp1027199, ht := by decide },
  { original := ⟨80430, by norm_num⟩, p := 1027199, hp := Block80384.hp1027199, r := 77768, t := 261387, hrt := by decide, hc1 := Block80384.hc11027199, hpExp := Block80384.hpExp1027199, ht := by decide },
  { original := ⟨80431, by norm_num⟩, p := 1027199, hp := Block80384.hp1027199, r := 732456, t := 125421, hrt := by decide, hc1 := Block80384.hc11027199, hpExp := Block80384.hpExp1027199, ht := by decide },
  { original := ⟨80432, by norm_num⟩, p := 1027223, hp := Block80384.hp1027223, r := 514556, t := 407761, hrt := by decide, hc1 := Block80384.hc11027223, hpExp := Block80384.hpExp1027223, ht := by decide },
  { original := ⟨80433, by norm_num⟩, p := 1027241, hp := Block80384.hp1027241, r := 760119, t := 380091, hrt := by decide, hc1 := Block80384.hc11027241, hpExp := Block80384.hpExp1027241, ht := by decide },
  { original := ⟨80434, by norm_num⟩, p := 1027261, hp := Block80384.hp1027261, r := 631595, t := 768278, hrt := by decide, hc1 := Block80384.hc11027261, hpExp := Block80384.hpExp1027261, ht := by decide },
  { original := ⟨80435, by norm_num⟩, p := 1027277, hp := Block80384.hp1027277, r := 744878, t := 927618, hrt := by decide, hc1 := Block80384.hc11027277, hpExp := Block80384.hpExp1027277, ht := by decide },
  { original := ⟨80436, by norm_num⟩, p := 1027289, hp := Block80384.hp1027289, r := 343362, t := 38166, hrt := by decide, hc1 := Block80384.hc11027289, hpExp := Block80384.hpExp1027289, ht := by decide },
  { original := ⟨80437, by norm_num⟩, p := 1027289, hp := Block80384.hp1027289, r := 467610, t := 759181, hrt := by decide, hc1 := Block80384.hc11027289, hpExp := Block80384.hpExp1027289, ht := by decide },
  { original := ⟨80438, by norm_num⟩, p := 1027289, hp := Block80384.hp1027289, r := 826538, t := 229942, hrt := by decide, hc1 := Block80384.hc11027289, hpExp := Block80384.hpExp1027289, ht := by decide },
  { original := ⟨80439, by norm_num⟩, p := 1027319, hp := Block80384.hp1027319, r := 482629, t := 222492, hrt := by decide, hc1 := Block80384.hc11027319, hpExp := Block80384.hpExp1027319, ht := by decide },
  { original := ⟨80440, by norm_num⟩, p := 1027319, hp := Block80384.hp1027319, r := 687386, t := 448291, hrt := by decide, hc1 := Block80384.hc11027319, hpExp := Block80384.hpExp1027319, ht := by decide },
  { original := ⟨80441, by norm_num⟩, p := 1027319, hp := Block80384.hp1027319, r := 707974, t := 356536, hrt := by decide, hc1 := Block80384.hc11027319, hpExp := Block80384.hpExp1027319, ht := by decide },
  { original := ⟨80442, by norm_num⟩, p := 1027357, hp := Block80384.hp1027357, r := 443906, t := 52532, hrt := by decide, hc1 := Block80384.hc11027357, hpExp := Block80384.hpExp1027357, ht := by decide },
  { original := ⟨80443, by norm_num⟩, p := 1027357, hp := Block80384.hp1027357, r := 517621, t := 254900, hrt := by decide, hc1 := Block80384.hc11027357, hpExp := Block80384.hpExp1027357, ht := by decide },
  { original := ⟨80444, by norm_num⟩, p := 1027357, hp := Block80384.hp1027357, r := 591738, t := 719925, hrt := by decide, hc1 := Block80384.hc11027357, hpExp := Block80384.hpExp1027357, ht := by decide },
  { original := ⟨80445, by norm_num⟩, p := 1027391, hp := Block80384.hp1027391, r := 761492, t := 390864, hrt := by decide, hc1 := Block80384.hc11027391, hpExp := Block80384.hpExp1027391, ht := by decide },
  { original := ⟨80446, by norm_num⟩, p := 1027417, hp := Block80384.hp1027417, r := 613093, t := 780831, hrt := by decide, hc1 := Block80384.hc11027417, hpExp := Block80384.hpExp1027417, ht := by decide },
  { original := ⟨80447, by norm_num⟩, p := 1027459, hp := Block80384.hp1027459, r := 202398, t := 1015702, hrt := by decide, hc1 := Block80384.hc11027459, hpExp := Block80384.hpExp1027459, ht := by decide },
  { original := ⟨80448, by norm_num⟩, p := 1027483, hp := Block80384.hp1027483, r := 43180, t := 563198, hrt := by decide, hc1 := Block80384.hc11027483, hpExp := Block80384.hpExp1027483, ht := by decide },
  { original := ⟨80449, by norm_num⟩, p := 1027483, hp := Block80384.hp1027483, r := 147590, t := 960977, hrt := by decide, hc1 := Block80384.hc11027483, hpExp := Block80384.hpExp1027483, ht := by decide },
  { original := ⟨80450, by norm_num⟩, p := 1027483, hp := Block80384.hp1027483, r := 269925, t := 530791, hrt := by decide, hc1 := Block80384.hc11027483, hpExp := Block80384.hpExp1027483, ht := by decide },
  { original := ⟨80451, by norm_num⟩, p := 1027487, hp := Block80384.hp1027487, r := 323410, t := 364020, hrt := by decide, hc1 := Block80384.hc11027487, hpExp := Block80384.hpExp1027487, ht := by decide },
  { original := ⟨80452, by norm_num⟩, p := 1027489, hp := Block80384.hp1027489, r := 509109, t := 166081, hrt := by decide, hc1 := Block80384.hc11027489, hpExp := Block80384.hpExp1027489, ht := by decide },
  { original := ⟨80453, by norm_num⟩, p := 1027489, hp := Block80384.hp1027489, r := 664617, t := 430419, hrt := by decide, hc1 := Block80384.hc11027489, hpExp := Block80384.hpExp1027489, ht := by decide },
  { original := ⟨80454, by norm_num⟩, p := 1027489, hp := Block80384.hp1027489, r := 908529, t := 430989, hrt := by decide, hc1 := Block80384.hc11027489, hpExp := Block80384.hpExp1027489, ht := by decide },
  { original := ⟨80455, by norm_num⟩, p := 1027519, hp := Block80384.hp1027519, r := 318784, t := 317096, hrt := by decide, hc1 := Block80384.hc11027519, hpExp := Block80384.hpExp1027519, ht := by decide },
  { original := ⟨80456, by norm_num⟩, p := 1027519, hp := Block80384.hp1027519, r := 564868, t := 913046, hrt := by decide, hc1 := Block80384.hc11027519, hpExp := Block80384.hpExp1027519, ht := by decide },
  { original := ⟨80457, by norm_num⟩, p := 1027519, hp := Block80384.hp1027519, r := 686230, t := 824896, hrt := by decide, hc1 := Block80384.hc11027519, hpExp := Block80384.hpExp1027519, ht := by decide },
  { original := ⟨80458, by norm_num⟩, p := 1027547, hp := Block80384.hp1027547, r := 962353, t := 250664, hrt := by decide, hc1 := Block80384.hc11027547, hpExp := Block80384.hpExp1027547, ht := by decide },
  { original := ⟨80459, by norm_num⟩, p := 1027567, hp := Block80384.hp1027567, r := 88197, t := 363684, hrt := by decide, hc1 := Block80384.hc11027567, hpExp := Block80384.hpExp1027567, ht := by decide },
  { original := ⟨80460, by norm_num⟩, p := 1027591, hp := Block80384.hp1027591, r := 627085, t := 303358, hrt := by decide, hc1 := Block80384.hc11027591, hpExp := Block80384.hpExp1027591, ht := by decide },
  { original := ⟨80461, by norm_num⟩, p := 1027597, hp := Block80384.hp1027597, r := 652387, t := 722798, hrt := by decide, hc1 := Block80384.hc11027597, hpExp := Block80384.hpExp1027597, ht := by decide },
  { original := ⟨80462, by norm_num⟩, p := 1027613, hp := Block80384.hp1027613, r := 19071, t := 683336, hrt := by decide, hc1 := Block80384.hc11027613, hpExp := Block80384.hpExp1027613, ht := by decide },
  { original := ⟨80463, by norm_num⟩, p := 1027613, hp := Block80384.hp1027613, r := 142828, t := 537966, hrt := by decide, hc1 := Block80384.hc11027613, hpExp := Block80384.hpExp1027613, ht := by decide },
  { original := ⟨80464, by norm_num⟩, p := 1027613, hp := Block80384.hp1027613, r := 143106, t := 833924, hrt := by decide, hc1 := Block80384.hc11027613, hpExp := Block80384.hpExp1027613, ht := by decide },
  { original := ⟨80465, by norm_num⟩, p := 1027643, hp := Block80384.hp1027643, r := 618080, t := 782824, hrt := by decide, hc1 := Block80384.hc11027643, hpExp := Block80384.hpExp1027643, ht := by decide },
  { original := ⟨80466, by norm_num⟩, p := 1027679, hp := Block80384.hp1027679, r := 479453, t := 99262, hrt := by decide, hc1 := Block80384.hc11027679, hpExp := Block80384.hpExp1027679, ht := by decide },
  { original := ⟨80467, by norm_num⟩, p := 1027687, hp := Block80384.hp1027687, r := 41905, t := 543484, hrt := by decide, hc1 := Block80384.hc11027687, hpExp := Block80384.hpExp1027687, ht := by decide },
  { original := ⟨80468, by norm_num⟩, p := 1027693, hp := Block80384.hp1027693, r := 790632, t := 373188, hrt := by decide, hc1 := Block80384.hc11027693, hpExp := Block80384.hpExp1027693, ht := by decide },
  { original := ⟨80469, by norm_num⟩, p := 1027703, hp := Block80384.hp1027703, r := 570594, t := 915172, hrt := by decide, hc1 := Block80384.hc11027703, hpExp := Block80384.hpExp1027703, ht := by decide },
  { original := ⟨80470, by norm_num⟩, p := 1027739, hp := Block80384.hp1027739, r := 486343, t := 23913, hrt := by decide, hc1 := Block80384.hc11027739, hpExp := Block80384.hpExp1027739, ht := by decide },
  { original := ⟨80471, by norm_num⟩, p := 1027753, hp := Block80384.hp1027753, r := 744061, t := 82451, hrt := by decide, hc1 := Block80384.hc11027753, hpExp := Block80384.hpExp1027753, ht := by decide },
  { original := ⟨80472, by norm_num⟩, p := 1027757, hp := Block80384.hp1027757, r := 212045, t := 731050, hrt := by decide, hc1 := Block80384.hc11027757, hpExp := Block80384.hpExp1027757, ht := by decide },
  { original := ⟨80473, by norm_num⟩, p := 1027757, hp := Block80384.hp1027757, r := 624538, t := 670320, hrt := by decide, hc1 := Block80384.hc11027757, hpExp := Block80384.hpExp1027757, ht := by decide },
  { original := ⟨80474, by norm_num⟩, p := 1027757, hp := Block80384.hp1027757, r := 1005285, t := 654144, hrt := by decide, hc1 := Block80384.hc11027757, hpExp := Block80384.hpExp1027757, ht := by decide },
  { original := ⟨80475, by norm_num⟩, p := 1027759, hp := Block80384.hp1027759, r := 955601, t := 713403, hrt := by decide, hc1 := Block80384.hc11027759, hpExp := Block80384.hpExp1027759, ht := by decide },
  { original := ⟨80476, by norm_num⟩, p := 1027777, hp := Block80384.hp1027777, r := 981626, t := 682109, hrt := by decide, hc1 := Block80384.hc11027777, hpExp := Block80384.hpExp1027777, ht := by decide },
  { original := ⟨80477, by norm_num⟩, p := 1027799, hp := Block80384.hp1027799, r := 271581, t := 8692, hrt := by decide, hc1 := Block80384.hc11027799, hpExp := Block80384.hpExp1027799, ht := by decide },
  { original := ⟨80478, by norm_num⟩, p := 1027799, hp := Block80384.hp1027799, r := 555166, t := 343357, hrt := by decide, hc1 := Block80384.hc11027799, hpExp := Block80384.hpExp1027799, ht := by decide },
  { original := ⟨80479, by norm_num⟩, p := 1027799, hp := Block80384.hp1027799, r := 653633, t := 675750, hrt := by decide, hc1 := Block80384.hc11027799, hpExp := Block80384.hpExp1027799, ht := by decide },
  { original := ⟨80480, by norm_num⟩, p := 1027841, hp := Block80384.hp1027841, r := 214703, t := 354412, hrt := by decide, hc1 := Block80384.hc11027841, hpExp := Block80384.hpExp1027841, ht := by decide },
  { original := ⟨80481, by norm_num⟩, p := 1027841, hp := Block80384.hp1027841, r := 283984, t := 279285, hrt := by decide, hc1 := Block80384.hc11027841, hpExp := Block80384.hpExp1027841, ht := by decide },
  { original := ⟨80482, by norm_num⟩, p := 1027841, hp := Block80384.hp1027841, r := 463470, t := 394144, hrt := by decide, hc1 := Block80384.hc11027841, hpExp := Block80384.hpExp1027841, ht := by decide },
  { original := ⟨80483, by norm_num⟩, p := 1027853, hp := Block80384.hp1027853, r := 937277, t := 419760, hrt := by decide, hc1 := Block80384.hc11027853, hpExp := Block80384.hpExp1027853, ht := by decide },
  { original := ⟨80484, by norm_num⟩, p := 1027891, hp := Block80384.hp1027891, r := 328488, t := 80819, hrt := by decide, hc1 := Block80384.hc11027891, hpExp := Block80384.hpExp1027891, ht := by decide },
  { original := ⟨80485, by norm_num⟩, p := 1027969, hp := Block80384.hp1027969, r := 940867, t := 981124, hrt := by decide, hc1 := Block80384.hc11027969, hpExp := Block80384.hpExp1027969, ht := by decide },
  { original := ⟨80486, by norm_num⟩, p := 1028003, hp := Block80384.hp1028003, r := 683710, t := 920940, hrt := by decide, hc1 := Block80384.hc11028003, hpExp := Block80384.hpExp1028003, ht := by decide },
  { original := ⟨80487, by norm_num⟩, p := 1028023, hp := Block80384.hp1028023, r := 750715, t := 299786, hrt := by decide, hc1 := Block80384.hc11028023, hpExp := Block80384.hpExp1028023, ht := by decide },
  { original := ⟨80488, by norm_num⟩, p := 1028029, hp := Block80384.hp1028029, r := 568593, t := 590142, hrt := by decide, hc1 := Block80384.hc11028029, hpExp := Block80384.hpExp1028029, ht := by decide },
  { original := ⟨80489, by norm_num⟩, p := 1028047, hp := Block80384.hp1028047, r := 922129, t := 93460, hrt := by decide, hc1 := Block80384.hc11028047, hpExp := Block80384.hpExp1028047, ht := by decide },
  { original := ⟨80490, by norm_num⟩, p := 1028063, hp := Block80384.hp1028063, r := 277932, t := 792852, hrt := by decide, hc1 := Block80384.hc11028063, hpExp := Block80384.hpExp1028063, ht := by decide },
  { original := ⟨80491, by norm_num⟩, p := 1028063, hp := Block80384.hp1028063, r := 463957, t := 119812, hrt := by decide, hc1 := Block80384.hc11028063, hpExp := Block80384.hpExp1028063, ht := by decide },
  { original := ⟨80492, by norm_num⟩, p := 1028063, hp := Block80384.hp1028063, r := 863432, t := 115399, hrt := by decide, hc1 := Block80384.hc11028063, hpExp := Block80384.hpExp1028063, ht := by decide },
  { original := ⟨80493, by norm_num⟩, p := 1028081, hp := Block80384.hp1028081, r := 230963, t := 472843, hrt := by decide, hc1 := Block80384.hc11028081, hpExp := Block80384.hpExp1028081, ht := by decide },
  { original := ⟨80494, by norm_num⟩, p := 1028081, hp := Block80384.hp1028081, r := 699335, t := 46161, hrt := by decide, hc1 := Block80384.hc11028081, hpExp := Block80384.hpExp1028081, ht := by decide },
  { original := ⟨80495, by norm_num⟩, p := 1028081, hp := Block80384.hp1028081, r := 756486, t := 509077, hrt := by decide, hc1 := Block80384.hc11028081, hpExp := Block80384.hpExp1028081, ht := by decide },
  { original := ⟨80496, by norm_num⟩, p := 1028089, hp := Block80384.hp1028089, r := 434397, t := 675667, hrt := by decide, hc1 := Block80384.hc11028089, hpExp := Block80384.hpExp1028089, ht := by decide },
  { original := ⟨80497, by norm_num⟩, p := 1028089, hp := Block80384.hp1028089, r := 856508, t := 980132, hrt := by decide, hc1 := Block80384.hc11028089, hpExp := Block80384.hpExp1028089, ht := by decide },
  { original := ⟨80498, by norm_num⟩, p := 1028089, hp := Block80384.hp1028089, r := 995132, t := 400379, hrt := by decide, hc1 := Block80384.hc11028089, hpExp := Block80384.hpExp1028089, ht := by decide },
  { original := ⟨80499, by norm_num⟩, p := 1028101, hp := Block80384.hp1028101, r := 999310, t := 192119, hrt := by decide, hc1 := Block80384.hc11028101, hpExp := Block80384.hpExp1028101, ht := by decide },
  { original := ⟨80500, by norm_num⟩, p := 1028107, hp := Block80384.hp1028107, r := 912815, t := 387879, hrt := by decide, hc1 := Block80384.hc11028107, hpExp := Block80384.hpExp1028107, ht := by decide },
  { original := ⟨80501, by norm_num⟩, p := 1028117, hp := Block80384.hp1028117, r := 654580, t := 1002783, hrt := by decide, hc1 := Block80384.hc11028117, hpExp := Block80384.hpExp1028117, ht := by decide },
  { original := ⟨80502, by norm_num⟩, p := 1028117, hp := Block80384.hp1028117, r := 834317, t := 268028, hrt := by decide, hc1 := Block80384.hc11028117, hpExp := Block80384.hpExp1028117, ht := by decide },
  { original := ⟨80503, by norm_num⟩, p := 1028117, hp := Block80384.hp1028117, r := 835252, t := 785423, hrt := by decide, hc1 := Block80384.hc11028117, hpExp := Block80384.hpExp1028117, ht := by decide },
  { original := ⟨80504, by norm_num⟩, p := 1028141, hp := Block80384.hp1028141, r := 164281, t := 564663, hrt := by decide, hc1 := Block80384.hc11028141, hpExp := Block80384.hpExp1028141, ht := by decide },
  { original := ⟨80505, by norm_num⟩, p := 1028149, hp := Block80384.hp1028149, r := 817470, t := 608153, hrt := by decide, hc1 := Block80384.hc11028149, hpExp := Block80384.hpExp1028149, ht := by decide },
  { original := ⟨80506, by norm_num⟩, p := 1028191, hp := Block80384.hp1028191, r := 758359, t := 271870, hrt := by decide, hc1 := Block80384.hc11028191, hpExp := Block80384.hpExp1028191, ht := by decide },
  { original := ⟨80507, by norm_num⟩, p := 1028201, hp := Block80384.hp1028201, r := 231106, t := 922200, hrt := by decide, hc1 := Block80384.hc11028201, hpExp := Block80384.hpExp1028201, ht := by decide },
  { original := ⟨80508, by norm_num⟩, p := 1028207, hp := Block80384.hp1028207, r := 60331, t := 388732, hrt := by decide, hc1 := Block80384.hc11028207, hpExp := Block80384.hpExp1028207, ht := by decide },
  { original := ⟨80509, by norm_num⟩, p := 1028213, hp := Block80384.hp1028213, r := 326242, t := 95003, hrt := by decide, hc1 := Block80384.hc11028213, hpExp := Block80384.hpExp1028213, ht := by decide },
  { original := ⟨80510, by norm_num⟩, p := 1028221, hp := Block80384.hp1028221, r := 206094, t := 194891, hrt := by decide, hc1 := Block80384.hc11028221, hpExp := Block80384.hpExp1028221, ht := by decide },
  { original := ⟨80511, by norm_num⟩, p := 1028231, hp := Block80384.hp1028231, r := 160078, t := 1001237, hrt := by decide, hc1 := Block80384.hc11028231, hpExp := Block80384.hpExp1028231, ht := by decide },
  { original := ⟨80512, by norm_num⟩, p := 1028231, hp := Block80384.hp1028231, r := 681772, t := 530738, hrt := by decide, hc1 := Block80384.hc11028231, hpExp := Block80384.hpExp1028231, ht := by decide },
  { original := ⟨80513, by norm_num⟩, p := 1028231, hp := Block80384.hp1028231, r := 977157, t := 524487, hrt := by decide, hc1 := Block80384.hc11028231, hpExp := Block80384.hpExp1028231, ht := by decide },
  { original := ⟨80514, by norm_num⟩, p := 1028243, hp := Block80384.hp1028243, r := 522586, t := 376496, hrt := by decide, hc1 := Block80384.hc11028243, hpExp := Block80384.hpExp1028243, ht := by decide },
  { original := ⟨80515, by norm_num⟩, p := 1028263, hp := Block80384.hp1028263, r := 445941, t := 222189, hrt := by decide, hc1 := Block80384.hc11028263, hpExp := Block80384.hpExp1028263, ht := by decide },
  { original := ⟨80516, by norm_num⟩, p := 1028273, hp := Block80384.hp1028273, r := 137527, t := 133884, hrt := by decide, hc1 := Block80384.hc11028273, hpExp := Block80384.hpExp1028273, ht := by decide },
  { original := ⟨80517, by norm_num⟩, p := 1028309, hp := Block80384.hp1028309, r := 191203, t := 994811, hrt := by decide, hc1 := Block80384.hc11028309, hpExp := Block80384.hpExp1028309, ht := by decide },
  { original := ⟨80518, by norm_num⟩, p := 1028309, hp := Block80384.hp1028309, r := 224638, t := 126196, hrt := by decide, hc1 := Block80384.hc11028309, hpExp := Block80384.hpExp1028309, ht := by decide },
  { original := ⟨80519, by norm_num⟩, p := 1028309, hp := Block80384.hp1028309, r := 337935, t := 935611, hrt := by decide, hc1 := Block80384.hc11028309, hpExp := Block80384.hpExp1028309, ht := by decide },
  { original := ⟨80520, by norm_num⟩, p := 1028317, hp := Block80384.hp1028317, r := 610572, t := 653870, hrt := by decide, hc1 := Block80384.hc11028317, hpExp := Block80384.hpExp1028317, ht := by decide },
  { original := ⟨80521, by norm_num⟩, p := 1028327, hp := Block80384.hp1028327, r := 841418, t := 635347, hrt := by decide, hc1 := Block80384.hc11028327, hpExp := Block80384.hpExp1028327, ht := by decide },
  { original := ⟨80522, by norm_num⟩, p := 1028329, hp := Block80384.hp1028329, r := 669798, t := 298415, hrt := by decide, hc1 := Block80384.hc11028329, hpExp := Block80384.hpExp1028329, ht := by decide },
  { original := ⟨80523, by norm_num⟩, p := 1028333, hp := Block80384.hp1028333, r := 192943, t := 54470, hrt := by decide, hc1 := Block80384.hc11028333, hpExp := Block80384.hpExp1028333, ht := by decide },
  { original := ⟨80524, by norm_num⟩, p := 1028389, hp := Block80384.hp1028389, r := 141147, t := 855427, hrt := by decide, hc1 := Block80384.hc11028389, hpExp := Block80384.hpExp1028389, ht := by decide },
  { original := ⟨80525, by norm_num⟩, p := 1028393, hp := Block80384.hp1028393, r := 480736, t := 511878, hrt := by decide, hc1 := Block80384.hc11028393, hpExp := Block80384.hpExp1028393, ht := by decide },
  { original := ⟨80526, by norm_num⟩, p := 1028471, hp := Block80384.hp1028471, r := 779583, t := 289004, hrt := by decide, hc1 := Block80384.hc11028471, hpExp := Block80384.hpExp1028471, ht := by decide },
  { original := ⟨80527, by norm_num⟩, p := 1028473, hp := Block80384.hp1028473, r := 722906, t := 972306, hrt := by decide, hc1 := Block80384.hc11028473, hpExp := Block80384.hpExp1028473, ht := by decide },
  { original := ⟨80528, by norm_num⟩, p := 1028557, hp := Block80384.hp1028557, r := 197255, t := 76608, hrt := by decide, hc1 := Block80384.hc11028557, hpExp := Block80384.hpExp1028557, ht := by decide },
  { original := ⟨80529, by norm_num⟩, p := 1028557, hp := Block80384.hp1028557, r := 645965, t := 1004058, hrt := by decide, hc1 := Block80384.hc11028557, hpExp := Block80384.hpExp1028557, ht := by decide },
  { original := ⟨80530, by norm_num⟩, p := 1028557, hp := Block80384.hp1028557, r := 1004571, t := 976448, hrt := by decide, hc1 := Block80384.hc11028557, hpExp := Block80384.hpExp1028557, ht := by decide },
  { original := ⟨80531, by norm_num⟩, p := 1028561, hp := Block80384.hp1028561, r := 202183, t := 300994, hrt := by decide, hc1 := Block80384.hc11028561, hpExp := Block80384.hpExp1028561, ht := by decide },
  { original := ⟨80532, by norm_num⟩, p := 1028561, hp := Block80384.hp1028561, r := 401343, t := 898909, hrt := by decide, hc1 := Block80384.hc11028561, hpExp := Block80384.hpExp1028561, ht := by decide },
  { original := ⟨80533, by norm_num⟩, p := 1028561, hp := Block80384.hp1028561, r := 757490, t := 857219, hrt := by decide, hc1 := Block80384.hc11028561, hpExp := Block80384.hpExp1028561, ht := by decide },
  { original := ⟨80534, by norm_num⟩, p := 1028569, hp := Block80384.hp1028569, r := 201221, t := 394103, hrt := by decide, hc1 := Block80384.hc11028569, hpExp := Block80384.hpExp1028569, ht := by decide },
  { original := ⟨80535, by norm_num⟩, p := 1028581, hp := Block80384.hp1028581, r := 148229, t := 983154, hrt := by decide, hc1 := Block80384.hc11028581, hpExp := Block80384.hpExp1028581, ht := by decide },
  { original := ⟨80536, by norm_num⟩, p := 1028597, hp := Block80384.hp1028597, r := 222491, t := 361469, hrt := by decide, hc1 := Block80384.hc11028597, hpExp := Block80384.hpExp1028597, ht := by decide },
  { original := ⟨80537, by norm_num⟩, p := 1028597, hp := Block80384.hp1028597, r := 355031, t := 111249, hrt := by decide, hc1 := Block80384.hc11028597, hpExp := Block80384.hpExp1028597, ht := by decide },
  { original := ⟨80538, by norm_num⟩, p := 1028597, hp := Block80384.hp1028597, r := 464078, t := 555879, hrt := by decide, hc1 := Block80384.hc11028597, hpExp := Block80384.hpExp1028597, ht := by decide },
  { original := ⟨80539, by norm_num⟩, p := 1028617, hp := Block80384.hp1028617, r := 575503, t := 988764, hrt := by decide, hc1 := Block80384.hc11028617, hpExp := Block80384.hpExp1028617, ht := by decide },
  { original := ⟨80540, by norm_num⟩, p := 1028663, hp := Block80384.hp1028663, r := 726272, t := 766407, hrt := by decide, hc1 := Block80384.hc11028663, hpExp := Block80384.hpExp1028663, ht := by decide },
  { original := ⟨80541, by norm_num⟩, p := 1028669, hp := Block80384.hp1028669, r := 745749, t := 1013026, hrt := by decide, hc1 := Block80384.hc11028669, hpExp := Block80384.hpExp1028669, ht := by decide },
  { original := ⟨80542, by norm_num⟩, p := 1028737, hp := Block80384.hp1028737, r := 158242, t := 725687, hrt := by decide, hc1 := Block80384.hc11028737, hpExp := Block80384.hpExp1028737, ht := by decide },
  { original := ⟨80543, by norm_num⟩, p := 1028747, hp := Block80384.hp1028747, r := 297975, t := 757596, hrt := by decide, hc1 := Block80384.hc11028747, hpExp := Block80384.hpExp1028747, ht := by decide },
  { original := ⟨80544, by norm_num⟩, p := 1028749, hp := Block80384.hp1028749, r := 86117, t := 496490, hrt := by decide, hc1 := Block80384.hc11028749, hpExp := Block80384.hpExp1028749, ht := by decide },
  { original := ⟨80545, by norm_num⟩, p := 1028749, hp := Block80384.hp1028749, r := 222645, t := 824076, hrt := by decide, hc1 := Block80384.hc11028749, hpExp := Block80384.hpExp1028749, ht := by decide },
  { original := ⟨80546, by norm_num⟩, p := 1028749, hp := Block80384.hp1028749, r := 441282, t := 736932, hrt := by decide, hc1 := Block80384.hc11028749, hpExp := Block80384.hpExp1028749, ht := by decide },
  { original := ⟨80547, by norm_num⟩, p := 1028761, hp := Block80384.hp1028761, r := 1018146, t := 197113, hrt := by decide, hc1 := Block80384.hc11028761, hpExp := Block80384.hpExp1028761, ht := by decide },
  { original := ⟨80548, by norm_num⟩, p := 1028773, hp := Block80384.hp1028773, r := 110780, t := 310972, hrt := by decide, hc1 := Block80384.hc11028773, hpExp := Block80384.hpExp1028773, ht := by decide },
  { original := ⟨80549, by norm_num⟩, p := 1028777, hp := Block80384.hp1028777, r := 600090, t := 127241, hrt := by decide, hc1 := Block80384.hc11028777, hpExp := Block80384.hpExp1028777, ht := by decide },
  { original := ⟨80550, by norm_num⟩, p := 1028777, hp := Block80384.hp1028777, r := 753453, t := 146729, hrt := by decide, hc1 := Block80384.hc11028777, hpExp := Block80384.hpExp1028777, ht := by decide },
  { original := ⟨80551, by norm_num⟩, p := 1028777, hp := Block80384.hp1028777, r := 765177, t := 754807, hrt := by decide, hc1 := Block80384.hc11028777, hpExp := Block80384.hpExp1028777, ht := by decide },
  { original := ⟨80552, by norm_num⟩, p := 1028803, hp := Block80384.hp1028803, r := 572355, t := 422654, hrt := by decide, hc1 := Block80384.hc11028803, hpExp := Block80384.hpExp1028803, ht := by decide },
  { original := ⟨80553, by norm_num⟩, p := 1028809, hp := Block80384.hp1028809, r := 594139, t := 291895, hrt := by decide, hc1 := Block80384.hc11028809, hpExp := Block80384.hpExp1028809, ht := by decide },
  { original := ⟨80554, by norm_num⟩, p := 1028837, hp := Block80384.hp1028837, r := 96866, t := 262096, hrt := by decide, hc1 := Block80384.hc11028837, hpExp := Block80384.hpExp1028837, ht := by decide },
  { original := ⟨80555, by norm_num⟩, p := 1028843, hp := Block80384.hp1028843, r := 518207, t := 1008113, hrt := by decide, hc1 := Block80384.hc11028843, hpExp := Block80384.hpExp1028843, ht := by decide },
  { original := ⟨80556, by norm_num⟩, p := 1028843, hp := Block80384.hp1028843, r := 928088, t := 322052, hrt := by decide, hc1 := Block80384.hc11028843, hpExp := Block80384.hpExp1028843, ht := by decide },
  { original := ⟨80557, by norm_num⟩, p := 1028843, hp := Block80384.hp1028843, r := 1005375, t := 727521, hrt := by decide, hc1 := Block80384.hc11028843, hpExp := Block80384.hpExp1028843, ht := by decide },
  { original := ⟨80558, by norm_num⟩, p := 1028893, hp := Block80384.hp1028893, r := 247329, t := 736510, hrt := by decide, hc1 := Block80384.hc11028893, hpExp := Block80384.hpExp1028893, ht := by decide },
  { original := ⟨80559, by norm_num⟩, p := 1028893, hp := Block80384.hp1028893, r := 519414, t := 736268, hrt := by decide, hc1 := Block80384.hc11028893, hpExp := Block80384.hpExp1028893, ht := by decide },
  { original := ⟨80560, by norm_num⟩, p := 1028893, hp := Block80384.hp1028893, r := 535830, t := 585008, hrt := by decide, hc1 := Block80384.hc11028893, hpExp := Block80384.hpExp1028893, ht := by decide },
  { original := ⟨80561, by norm_num⟩, p := 1028903, hp := Block80384.hp1028903, r := 236972, t := 398871, hrt := by decide, hc1 := Block80384.hc11028903, hpExp := Block80384.hpExp1028903, ht := by decide },
  { original := ⟨80562, by norm_num⟩, p := 1028903, hp := Block80384.hp1028903, r := 672954, t := 715088, hrt := by decide, hc1 := Block80384.hc11028903, hpExp := Block80384.hpExp1028903, ht := by decide },
  { original := ⟨80563, by norm_num⟩, p := 1028903, hp := Block80384.hp1028903, r := 838120, t := 943847, hrt := by decide, hc1 := Block80384.hc11028903, hpExp := Block80384.hpExp1028903, ht := by decide },
  { original := ⟨80564, by norm_num⟩, p := 1028941, hp := Block80384.hp1028941, r := 349349, t := 912177, hrt := by decide, hc1 := Block80384.hc11028941, hpExp := Block80384.hpExp1028941, ht := by decide },
  { original := ⟨80565, by norm_num⟩, p := 1028953, hp := Block80384.hp1028953, r := 661436, t := 950644, hrt := by decide, hc1 := Block80384.hc11028953, hpExp := Block80384.hpExp1028953, ht := by decide },
  { original := ⟨80566, by norm_num⟩, p := 1028957, hp := Block80384.hp1028957, r := 750499, t := 463532, hrt := by decide, hc1 := Block80384.hc11028957, hpExp := Block80384.hpExp1028957, ht := by decide },
  { original := ⟨80567, by norm_num⟩, p := 1028969, hp := Block80384.hp1028969, r := 224413, t := 1012339, hrt := by decide, hc1 := Block80384.hc11028969, hpExp := Block80384.hpExp1028969, ht := by decide },
  { original := ⟨80568, by norm_num⟩, p := 1029001, hp := Block80384.hp1029001, r := 260021, t := 732387, hrt := by decide, hc1 := Block80384.hc11029001, hpExp := Block80384.hpExp1029001, ht := by decide },
  { original := ⟨80569, by norm_num⟩, p := 1029023, hp := Block80384.hp1029023, r := 154094, t := 602933, hrt := by decide, hc1 := Block80384.hc11029023, hpExp := Block80384.hpExp1029023, ht := by decide },
  { original := ⟨80570, by norm_num⟩, p := 1029037, hp := Block80384.hp1029037, r := 882690, t := 696731, hrt := by decide, hc1 := Block80384.hc11029037, hpExp := Block80384.hpExp1029037, ht := by decide },
  { original := ⟨80571, by norm_num⟩, p := 1029103, hp := Block80384.hp1029103, r := 160817, t := 779974, hrt := by decide, hc1 := Block80384.hc11029103, hpExp := Block80384.hpExp1029103, ht := by decide },
  { original := ⟨80572, by norm_num⟩, p := 1029103, hp := Block80384.hp1029103, r := 231703, t := 495025, hrt := by decide, hc1 := Block80384.hc11029103, hpExp := Block80384.hpExp1029103, ht := by decide },
  { original := ⟨80573, by norm_num⟩, p := 1029103, hp := Block80384.hp1029103, r := 642427, t := 783207, hrt := by decide, hc1 := Block80384.hc11029103, hpExp := Block80384.hpExp1029103, ht := by decide },
  { original := ⟨80574, by norm_num⟩, p := 1029113, hp := Block80384.hp1029113, r := 905474, t := 100436, hrt := by decide, hc1 := Block80384.hc11029113, hpExp := Block80384.hpExp1029113, ht := by decide },
  { original := ⟨80575, by norm_num⟩, p := 1029139, hp := Block80384.hp1029139, r := 390318, t := 470035, hrt := by decide, hc1 := Block80384.hc11029139, hpExp := Block80384.hpExp1029139, ht := by decide },
  { original := ⟨80576, by norm_num⟩, p := 1029157, hp := Block80384.hp1029157, r := 847718, t := 519799, hrt := by decide, hc1 := Block80384.hc11029157, hpExp := Block80384.hpExp1029157, ht := by decide },
  { original := ⟨80577, by norm_num⟩, p := 1029179, hp := Block80384.hp1029179, r := 347868, t := 957613, hrt := by decide, hc1 := Block80384.hc11029179, hpExp := Block80384.hpExp1029179, ht := by decide },
  { original := ⟨80578, by norm_num⟩, p := 1029199, hp := Block80384.hp1029199, r := 928329, t := 449023, hrt := by decide, hc1 := Block80384.hc11029199, hpExp := Block80384.hpExp1029199, ht := by decide },
  { original := ⟨80579, by norm_num⟩, p := 1029209, hp := Block80384.hp1029209, r := 809999, t := 708838, hrt := by decide, hc1 := Block80384.hc11029209, hpExp := Block80384.hpExp1029209, ht := by decide },
  { original := ⟨80580, by norm_num⟩, p := 1029247, hp := Block80384.hp1029247, r := 910406, t := 591014, hrt := by decide, hc1 := Block80384.hc11029247, hpExp := Block80384.hpExp1029247, ht := by decide },
  { original := ⟨80581, by norm_num⟩, p := 1029251, hp := Block80384.hp1029251, r := 910209, t := 250727, hrt := by decide, hc1 := Block80384.hc11029251, hpExp := Block80384.hpExp1029251, ht := by decide },
  { original := ⟨80582, by norm_num⟩, p := 1029263, hp := Block80384.hp1029263, r := 336873, t := 65062, hrt := by decide, hc1 := Block80384.hc11029263, hpExp := Block80384.hpExp1029263, ht := by decide },
  { original := ⟨80583, by norm_num⟩, p := 1029263, hp := Block80384.hp1029263, r := 481714, t := 507505, hrt := by decide, hc1 := Block80384.hc11029263, hpExp := Block80384.hpExp1029263, ht := by decide },
  { original := ⟨80584, by norm_num⟩, p := 1029263, hp := Block80384.hp1029263, r := 684099, t := 456696, hrt := by decide, hc1 := Block80384.hc11029263, hpExp := Block80384.hpExp1029263, ht := by decide },
  { original := ⟨80585, by norm_num⟩, p := 1029277, hp := Block80384.hp1029277, r := 176190, t := 852925, hrt := by decide, hc1 := Block80384.hc11029277, hpExp := Block80384.hpExp1029277, ht := by decide },
  { original := ⟨80586, by norm_num⟩, p := 1029307, hp := Block80384.hp1029307, r := 19406, t := 832374, hrt := by decide, hc1 := Block80384.hc11029307, hpExp := Block80384.hpExp1029307, ht := by decide },
  { original := ⟨80587, by norm_num⟩, p := 1029331, hp := Block80384.hp1029331, r := 265579, t := 324357, hrt := by decide, hc1 := Block80384.hc11029331, hpExp := Block80384.hpExp1029331, ht := by decide },
  { original := ⟨80588, by norm_num⟩, p := 1029331, hp := Block80384.hp1029331, r := 857927, t := 820713, hrt := by decide, hc1 := Block80384.hc11029331, hpExp := Block80384.hpExp1029331, ht := by decide },
  { original := ⟨80589, by norm_num⟩, p := 1029331, hp := Block80384.hp1029331, r := 905742, t := 913592, hrt := by decide, hc1 := Block80384.hc11029331, hpExp := Block80384.hpExp1029331, ht := by decide },
  { original := ⟨80590, by norm_num⟩, p := 1029341, hp := Block80384.hp1029341, r := 790207, t := 284788, hrt := by decide, hc1 := Block80384.hc11029341, hpExp := Block80384.hpExp1029341, ht := by decide },
  { original := ⟨80591, by norm_num⟩, p := 1029349, hp := Block80384.hp1029349, r := 945096, t := 170080, hrt := by decide, hc1 := Block80384.hc11029349, hpExp := Block80384.hpExp1029349, ht := by decide },
  { original := ⟨80592, by norm_num⟩, p := 1029383, hp := Block80384.hp1029383, r := 555021, t := 647287, hrt := by decide, hc1 := Block80384.hc11029383, hpExp := Block80384.hpExp1029383, ht := by decide },
  { original := ⟨80593, by norm_num⟩, p := 1029403, hp := Block80384.hp1029403, r := 364586, t := 743973, hrt := by decide, hc1 := Block80384.hc11029403, hpExp := Block80384.hpExp1029403, ht := by decide },
  { original := ⟨80594, by norm_num⟩, p := 1029403, hp := Block80384.hp1029403, r := 740814, t := 944785, hrt := by decide, hc1 := Block80384.hc11029403, hpExp := Block80384.hpExp1029403, ht := by decide },
  { original := ⟨80595, by norm_num⟩, p := 1029403, hp := Block80384.hp1029403, r := 989661, t := 370048, hrt := by decide, hc1 := Block80384.hc11029403, hpExp := Block80384.hpExp1029403, ht := by decide },
  { original := ⟨80596, by norm_num⟩, p := 1029407, hp := Block80384.hp1029407, r := 106886, t := 789509, hrt := by decide, hc1 := Block80384.hc11029407, hpExp := Block80384.hpExp1029407, ht := by decide },
  { original := ⟨80597, by norm_num⟩, p := 1029407, hp := Block80384.hp1029407, r := 729473, t := 772072, hrt := by decide, hc1 := Block80384.hc11029407, hpExp := Block80384.hpExp1029407, ht := by decide },
  { original := ⟨80598, by norm_num⟩, p := 1029407, hp := Block80384.hp1029407, r := 953931, t := 497233, hrt := by decide, hc1 := Block80384.hc11029407, hpExp := Block80384.hpExp1029407, ht := by decide },
  { original := ⟨80599, by norm_num⟩, p := 1029409, hp := Block80384.hp1029409, r := 171441, t := 538717, hrt := by decide, hc1 := Block80384.hc11029409, hpExp := Block80384.hpExp1029409, ht := by decide },
  { original := ⟨80600, by norm_num⟩, p := 1029433, hp := Block80384.hp1029433, r := 513286, t := 606625, hrt := by decide, hc1 := Block80384.hc11029433, hpExp := Block80384.hpExp1029433, ht := by decide },
  { original := ⟨80601, by norm_num⟩, p := 1029473, hp := Block80384.hp1029473, r := 293451, t := 873244, hrt := by decide, hc1 := Block80384.hc11029473, hpExp := Block80384.hpExp1029473, ht := by decide },
  { original := ⟨80602, by norm_num⟩, p := 1029481, hp := Block80384.hp1029481, r := 237211, t := 1023888, hrt := by decide, hc1 := Block80384.hc11029481, hpExp := Block80384.hpExp1029481, ht := by decide },
  { original := ⟨80603, by norm_num⟩, p := 1029481, hp := Block80384.hp1029481, r := 550613, t := 794939, hrt := by decide, hc1 := Block80384.hc11029481, hpExp := Block80384.hpExp1029481, ht := by decide },
  { original := ⟨80604, by norm_num⟩, p := 1029481, hp := Block80384.hp1029481, r := 827553, t := 240135, hrt := by decide, hc1 := Block80384.hc11029481, hpExp := Block80384.hpExp1029481, ht := by decide },
  { original := ⟨80605, by norm_num⟩, p := 1029487, hp := Block80384.hp1029487, r := 457134, t := 984171, hrt := by decide, hc1 := Block80384.hc11029487, hpExp := Block80384.hpExp1029487, ht := by decide },
  { original := ⟨80606, by norm_num⟩, p := 1029487, hp := Block80384.hp1029487, r := 561766, t := 549316, hrt := by decide, hc1 := Block80384.hc11029487, hpExp := Block80384.hpExp1029487, ht := by decide },
  { original := ⟨80607, by norm_num⟩, p := 1029487, hp := Block80384.hp1029487, r := 860246, t := 525487, hrt := by decide, hc1 := Block80384.hc11029487, hpExp := Block80384.hpExp1029487, ht := by decide },
  { original := ⟨80608, by norm_num⟩, p := 1029521, hp := Block80384.hp1029521, r := 92266, t := 70774, hrt := by decide, hc1 := Block80384.hc11029521, hpExp := Block80384.hpExp1029521, ht := by decide },
  { original := ⟨80609, by norm_num⟩, p := 1029533, hp := Block80384.hp1029533, r := 210856, t := 658005, hrt := by decide, hc1 := Block80384.hc11029533, hpExp := Block80384.hpExp1029533, ht := by decide },
  { original := ⟨80610, by norm_num⟩, p := 1029533, hp := Block80384.hp1029533, r := 413751, t := 767842, hrt := by decide, hc1 := Block80384.hc11029533, hpExp := Block80384.hpExp1029533, ht := by decide },
  { original := ⟨80611, by norm_num⟩, p := 1029533, hp := Block80384.hp1029533, r := 779667, t := 633219, hrt := by decide, hc1 := Block80384.hc11029533, hpExp := Block80384.hpExp1029533, ht := by decide },
  { original := ⟨80612, by norm_num⟩, p := 1029563, hp := Block80384.hp1029563, r := 514359, t := 504079, hrt := by decide, hc1 := Block80384.hc11029563, hpExp := Block80384.hpExp1029563, ht := by decide },
  { original := ⟨80613, by norm_num⟩, p := 1029569, hp := Block80384.hp1029569, r := 555445, t := 550280, hrt := by decide, hc1 := Block80384.hc11029569, hpExp := Block80384.hpExp1029569, ht := by decide },
  { original := ⟨80614, by norm_num⟩, p := 1029577, hp := Block80384.hp1029577, r := 72168, t := 856556, hrt := by decide, hc1 := Block80384.hc11029577, hpExp := Block80384.hpExp1029577, ht := by decide },
  { original := ⟨80615, by norm_num⟩, p := 1029583, hp := Block80384.hp1029583, r := 24534, t := 242194, hrt := by decide, hc1 := Block80384.hc11029583, hpExp := Block80384.hpExp1029583, ht := by decide },
  { original := ⟨80616, by norm_num⟩, p := 1029601, hp := Block80384.hp1029601, r := 931652, t := 570911, hrt := by decide, hc1 := Block80384.hc11029601, hpExp := Block80384.hpExp1029601, ht := by decide },
  { original := ⟨80617, by norm_num⟩, p := 1029617, hp := Block80384.hp1029617, r := 200829, t := 875121, hrt := by decide, hc1 := Block80384.hc11029617, hpExp := Block80384.hpExp1029617, ht := by decide },
  { original := ⟨80618, by norm_num⟩, p := 1029643, hp := Block80384.hp1029643, r := 377363, t := 739783, hrt := by decide, hc1 := Block80384.hc11029643, hpExp := Block80384.hpExp1029643, ht := by decide },
  { original := ⟨80619, by norm_num⟩, p := 1029647, hp := Block80384.hp1029647, r := 357835, t := 465863, hrt := by decide, hc1 := Block80384.hc11029647, hpExp := Block80384.hpExp1029647, ht := by decide },
  { original := ⟨80620, by norm_num⟩, p := 1029653, hp := Block80384.hp1029653, r := 407186, t := 525070, hrt := by decide, hc1 := Block80384.hc11029653, hpExp := Block80384.hpExp1029653, ht := by decide },
  { original := ⟨80621, by norm_num⟩, p := 1029689, hp := Block80384.hp1029689, r := 809147, t := 827051, hrt := by decide, hc1 := Block80384.hc11029689, hpExp := Block80384.hpExp1029689, ht := by decide },
  { original := ⟨80622, by norm_num⟩, p := 1029697, hp := Block80384.hp1029697, r := 131553, t := 624310, hrt := by decide, hc1 := Block80384.hc11029697, hpExp := Block80384.hpExp1029697, ht := by decide },
  { original := ⟨80623, by norm_num⟩, p := 1029697, hp := Block80384.hp1029697, r := 667106, t := 592420, hrt := by decide, hc1 := Block80384.hc11029697, hpExp := Block80384.hpExp1029697, ht := by decide },
  { original := ⟨80624, by norm_num⟩, p := 1029697, hp := Block80384.hp1029697, r := 822166, t := 842664, hrt := by decide, hc1 := Block80384.hc11029697, hpExp := Block80384.hpExp1029697, ht := by decide },
  { original := ⟨80625, by norm_num⟩, p := 1029731, hp := Block80384.hp1029731, r := 458398, t := 957760, hrt := by decide, hc1 := Block80384.hc11029731, hpExp := Block80384.hpExp1029731, ht := by decide },
  { original := ⟨80626, by norm_num⟩, p := 1029757, hp := Block80384.hp1029757, r := 499172, t := 924244, hrt := by decide, hc1 := Block80384.hc11029757, hpExp := Block80384.hpExp1029757, ht := by decide },
  { original := ⟨80627, by norm_num⟩, p := 1029767, hp := Block80384.hp1029767, r := 476822, t := 540586, hrt := by decide, hc1 := Block80384.hc11029767, hpExp := Block80384.hpExp1029767, ht := by decide },
  { original := ⟨80628, by norm_num⟩, p := 1029823, hp := Block80384.hp1029823, r := 767078, t := 123266, hrt := by decide, hc1 := Block80384.hc11029823, hpExp := Block80384.hpExp1029823, ht := by decide },
  { original := ⟨80629, by norm_num⟩, p := 1029841, hp := Block80384.hp1029841, r := 10921, t := 890196, hrt := by decide, hc1 := Block80384.hc11029841, hpExp := Block80384.hpExp1029841, ht := by decide },
  { original := ⟨80630, by norm_num⟩, p := 1029841, hp := Block80384.hp1029841, r := 460775, t := 1012369, hrt := by decide, hc1 := Block80384.hc11029841, hpExp := Block80384.hpExp1029841, ht := by decide },
  { original := ⟨80631, by norm_num⟩, p := 1029841, hp := Block80384.hp1029841, r := 508340, t := 157117, hrt := by decide, hc1 := Block80384.hc11029841, hpExp := Block80384.hpExp1029841, ht := by decide },
  { original := ⟨80632, by norm_num⟩, p := 1029881, hp := Block80384.hp1029881, r := 995455, t := 916653, hrt := by decide, hc1 := Block80384.hc11029881, hpExp := Block80384.hpExp1029881, ht := by decide },
  { original := ⟨80633, by norm_num⟩, p := 1029883, hp := Block80384.hp1029883, r := 196971, t := 217870, hrt := by decide, hc1 := Block80384.hc11029883, hpExp := Block80384.hpExp1029883, ht := by decide },
  { original := ⟨80634, by norm_num⟩, p := 1029907, hp := Block80384.hp1029907, r := 791345, t := 401239, hrt := by decide, hc1 := Block80384.hc11029907, hpExp := Block80384.hpExp1029907, ht := by decide },
  { original := ⟨80635, by norm_num⟩, p := 1029929, hp := Block80384.hp1029929, r := 524798, t := 995483, hrt := by decide, hc1 := Block80384.hc11029929, hpExp := Block80384.hpExp1029929, ht := by decide },
  { original := ⟨80636, by norm_num⟩, p := 1029943, hp := Block80384.hp1029943, r := 243601, t := 516061, hrt := by decide, hc1 := Block80384.hc11029943, hpExp := Block80384.hpExp1029943, ht := by decide },
  { original := ⟨80637, by norm_num⟩, p := 1029953, hp := Block80384.hp1029953, r := 146481, t := 838017, hrt := by decide, hc1 := Block80384.hc11029953, hpExp := Block80384.hpExp1029953, ht := by decide },
  { original := ⟨80638, by norm_num⟩, p := 1029967, hp := Block80384.hp1029967, r := 107255, t := 82516, hrt := by decide, hc1 := Block80384.hc11029967, hpExp := Block80384.hpExp1029967, ht := by decide },
  { original := ⟨80639, by norm_num⟩, p := 1029967, hp := Block80384.hp1029967, r := 601717, t := 806330, hrt := by decide, hc1 := Block80384.hc11029967, hpExp := Block80384.hpExp1029967, ht := by decide },
  { original := ⟨80640, by norm_num⟩, p := 1029967, hp := Block80384.hp1029967, r := 688267, t := 141121, hrt := by decide, hc1 := Block80384.hc11029967, hpExp := Block80384.hpExp1029967, ht := by decide },
  { original := ⟨80641, by norm_num⟩, p := 1030019, hp := Block80384.hp1030019, r := 24239, t := 220100, hrt := by decide, hc1 := Block80384.hc11030019, hpExp := Block80384.hpExp1030019, ht := by decide },
  { original := ⟨80642, by norm_num⟩, p := 1030019, hp := Block80384.hp1030019, r := 282105, t := 12715, hrt := by decide, hc1 := Block80384.hc11030019, hpExp := Block80384.hpExp1030019, ht := by decide },
  { original := ⟨80643, by norm_num⟩, p := 1030019, hp := Block80384.hp1030019, r := 491668, t := 797204, hrt := by decide, hc1 := Block80384.hc11030019, hpExp := Block80384.hpExp1030019, ht := by decide },
  { original := ⟨80644, by norm_num⟩, p := 1030049, hp := Block80384.hp1030049, r := 760636, t := 1015023, hrt := by decide, hc1 := Block80384.hc11030049, hpExp := Block80384.hpExp1030049, ht := by decide },
  { original := ⟨80645, by norm_num⟩, p := 1030061, hp := Block80384.hp1030061, r := 274433, t := 626474, hrt := by decide, hc1 := Block80384.hc11030061, hpExp := Block80384.hpExp1030061, ht := by decide },
  { original := ⟨80646, by norm_num⟩, p := 1030067, hp := Block80384.hp1030067, r := 657234, t := 515033, hrt := by decide, hc1 := Block80384.hc11030067, hpExp := Block80384.hpExp1030067, ht := by decide },
  { original := ⟨80647, by norm_num⟩, p := 1030091, hp := Block80384.hp1030091, r := 431142, t := 436481, hrt := by decide, hc1 := Block80384.hc11030091, hpExp := Block80384.hpExp1030091, ht := by decide },
  { original := ⟨80648, by norm_num⟩, p := 1030111, hp := Block80384.hp1030111, r := 943055, t := 442546, hrt := by decide, hc1 := Block80384.hc11030111, hpExp := Block80384.hpExp1030111, ht := by decide },
  { original := ⟨80649, by norm_num⟩, p := 1030121, hp := Block80384.hp1030121, r := 664195, t := 141896, hrt := by decide, hc1 := Block80384.hc11030121, hpExp := Block80384.hpExp1030121, ht := by decide },
  { original := ⟨80650, by norm_num⟩, p := 1030153, hp := Block80384.hp1030153, r := 82107, t := 709005, hrt := by decide, hc1 := Block80384.hc11030153, hpExp := Block80384.hpExp1030153, ht := by decide },
  { original := ⟨80651, by norm_num⟩, p := 1030181, hp := Block80384.hp1030181, r := 858910, t := 855028, hrt := by decide, hc1 := Block80384.hc11030181, hpExp := Block80384.hpExp1030181, ht := by decide },
  { original := ⟨80652, by norm_num⟩, p := 1030201, hp := Block80384.hp1030201, r := 550047, t := 118738, hrt := by decide, hc1 := Block80384.hc11030201, hpExp := Block80384.hpExp1030201, ht := by decide },
  { original := ⟨80653, by norm_num⟩, p := 1030213, hp := Block80384.hp1030213, r := 851423, t := 963580, hrt := by decide, hc1 := Block80384.hc11030213, hpExp := Block80384.hpExp1030213, ht := by decide },
  { original := ⟨80654, by norm_num⟩, p := 1030219, hp := Block80384.hp1030219, r := 61392, t := 471584, hrt := by decide, hc1 := Block80384.hc11030219, hpExp := Block80384.hpExp1030219, ht := by decide },
  { original := ⟨80655, by norm_num⟩, p := 1030241, hp := Block80384.hp1030241, r := 800815, t := 372826, hrt := by decide, hc1 := Block80384.hc11030241, hpExp := Block80384.hpExp1030241, ht := by decide },
  { original := ⟨80656, by norm_num⟩, p := 1030307, hp := Block80384.hp1030307, r := 175829, t := 853410, hrt := by decide, hc1 := Block80384.hc11030307, hpExp := Block80384.hpExp1030307, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime80384 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert80384 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert80384_original : CertSeq 80384 cert80384 := by intro i; fin_cases i <;> rfl

theorem cert80384_rawRoot (i : Fin 256) : rawEval (cert80384 i).p (cert80384 i).r = 0 := by
  exact cert_rawRoot (cert80384 i)

@[simp] theorem prime80384_absNorm (i : Fin 256) :
    (prime80384 i).asIdeal.absNorm = (cert80384 i).p := by
  simp [prime80384]

@[simp] theorem prime80384_inertiaDeg (i : Fin 256) :
    (prime80384 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime80384]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert80384_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert80384_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime80384_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime80384_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
