import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block71424
theorem hp904027 : Nat.Prime 904027 := by norm_num
theorem hc1904027 : (K28Cubic.c1 : ZMod 904027) ≠ 0 := by decide
theorem hpExp904027 : ¬ 904027 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 904027 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp904049 : Nat.Prime 904049 := by norm_num
theorem hc1904049 : (K28Cubic.c1 : ZMod 904049) ≠ 0 := by decide
theorem hpExp904049 : ¬ 904049 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 904049 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp904069 : Nat.Prime 904069 := by norm_num
theorem hc1904069 : (K28Cubic.c1 : ZMod 904069) ≠ 0 := by decide
theorem hpExp904069 : ¬ 904069 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 904069 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp904073 : Nat.Prime 904073 := by norm_num
theorem hc1904073 : (K28Cubic.c1 : ZMod 904073) ≠ 0 := by decide
theorem hpExp904073 : ¬ 904073 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 904073 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp904087 : Nat.Prime 904087 := by norm_num
theorem hc1904087 : (K28Cubic.c1 : ZMod 904087) ≠ 0 := by decide
theorem hpExp904087 : ¬ 904087 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 904087 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp904093 : Nat.Prime 904093 := by norm_num
theorem hc1904093 : (K28Cubic.c1 : ZMod 904093) ≠ 0 := by decide
theorem hpExp904093 : ¬ 904093 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 904093 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp904097 : Nat.Prime 904097 := by norm_num
theorem hc1904097 : (K28Cubic.c1 : ZMod 904097) ≠ 0 := by decide
theorem hpExp904097 : ¬ 904097 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 904097 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp904117 : Nat.Prime 904117 := by norm_num
theorem hc1904117 : (K28Cubic.c1 : ZMod 904117) ≠ 0 := by decide
theorem hpExp904117 : ¬ 904117 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 904117 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp904121 : Nat.Prime 904121 := by norm_num
theorem hc1904121 : (K28Cubic.c1 : ZMod 904121) ≠ 0 := by decide
theorem hpExp904121 : ¬ 904121 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 904121 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp904157 : Nat.Prime 904157 := by norm_num
theorem hc1904157 : (K28Cubic.c1 : ZMod 904157) ≠ 0 := by decide
theorem hpExp904157 : ¬ 904157 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 904157 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp904181 : Nat.Prime 904181 := by norm_num
theorem hc1904181 : (K28Cubic.c1 : ZMod 904181) ≠ 0 := by decide
theorem hpExp904181 : ¬ 904181 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 904181 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp904193 : Nat.Prime 904193 := by norm_num
theorem hc1904193 : (K28Cubic.c1 : ZMod 904193) ≠ 0 := by decide
theorem hpExp904193 : ¬ 904193 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 904193 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp904207 : Nat.Prime 904207 := by norm_num
theorem hc1904207 : (K28Cubic.c1 : ZMod 904207) ≠ 0 := by decide
theorem hpExp904207 : ¬ 904207 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 904207 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp904217 : Nat.Prime 904217 := by norm_num
theorem hc1904217 : (K28Cubic.c1 : ZMod 904217) ≠ 0 := by decide
theorem hpExp904217 : ¬ 904217 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 904217 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp904261 : Nat.Prime 904261 := by norm_num
theorem hc1904261 : (K28Cubic.c1 : ZMod 904261) ≠ 0 := by decide
theorem hpExp904261 : ¬ 904261 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 904261 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp904357 : Nat.Prime 904357 := by norm_num
theorem hc1904357 : (K28Cubic.c1 : ZMod 904357) ≠ 0 := by decide
theorem hpExp904357 : ¬ 904357 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 904357 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp904361 : Nat.Prime 904361 := by norm_num
theorem hc1904361 : (K28Cubic.c1 : ZMod 904361) ≠ 0 := by decide
theorem hpExp904361 : ¬ 904361 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 904361 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp904369 : Nat.Prime 904369 := by norm_num
theorem hc1904369 : (K28Cubic.c1 : ZMod 904369) ≠ 0 := by decide
theorem hpExp904369 : ¬ 904369 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 904369 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp904399 : Nat.Prime 904399 := by norm_num
theorem hc1904399 : (K28Cubic.c1 : ZMod 904399) ≠ 0 := by decide
theorem hpExp904399 : ¬ 904399 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 904399 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp904459 : Nat.Prime 904459 := by norm_num
theorem hc1904459 : (K28Cubic.c1 : ZMod 904459) ≠ 0 := by decide
theorem hpExp904459 : ¬ 904459 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 904459 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp904483 : Nat.Prime 904483 := by norm_num
theorem hc1904483 : (K28Cubic.c1 : ZMod 904483) ≠ 0 := by decide
theorem hpExp904483 : ¬ 904483 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 904483 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp904489 : Nat.Prime 904489 := by norm_num
theorem hc1904489 : (K28Cubic.c1 : ZMod 904489) ≠ 0 := by decide
theorem hpExp904489 : ¬ 904489 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 904489 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp904511 : Nat.Prime 904511 := by norm_num
theorem hc1904511 : (K28Cubic.c1 : ZMod 904511) ≠ 0 := by decide
theorem hpExp904511 : ¬ 904511 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 904511 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp904517 : Nat.Prime 904517 := by norm_num
theorem hc1904517 : (K28Cubic.c1 : ZMod 904517) ≠ 0 := by decide
theorem hpExp904517 : ¬ 904517 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 904517 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp904523 : Nat.Prime 904523 := by norm_num
theorem hc1904523 : (K28Cubic.c1 : ZMod 904523) ≠ 0 := by decide
theorem hpExp904523 : ¬ 904523 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 904523 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp904531 : Nat.Prime 904531 := by norm_num
theorem hc1904531 : (K28Cubic.c1 : ZMod 904531) ≠ 0 := by decide
theorem hpExp904531 : ¬ 904531 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 904531 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp904573 : Nat.Prime 904573 := by norm_num
theorem hc1904573 : (K28Cubic.c1 : ZMod 904573) ≠ 0 := by decide
theorem hpExp904573 : ¬ 904573 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 904573 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp904577 : Nat.Prime 904577 := by norm_num
theorem hc1904577 : (K28Cubic.c1 : ZMod 904577) ≠ 0 := by decide
theorem hpExp904577 : ¬ 904577 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 904577 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp904601 : Nat.Prime 904601 := by norm_num
theorem hc1904601 : (K28Cubic.c1 : ZMod 904601) ≠ 0 := by decide
theorem hpExp904601 : ¬ 904601 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 904601 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp904619 : Nat.Prime 904619 := by norm_num
theorem hc1904619 : (K28Cubic.c1 : ZMod 904619) ≠ 0 := by decide
theorem hpExp904619 : ¬ 904619 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 904619 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp904627 : Nat.Prime 904627 := by norm_num
theorem hc1904627 : (K28Cubic.c1 : ZMod 904627) ≠ 0 := by decide
theorem hpExp904627 : ¬ 904627 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 904627 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp904637 : Nat.Prime 904637 := by norm_num
theorem hc1904637 : (K28Cubic.c1 : ZMod 904637) ≠ 0 := by decide
theorem hpExp904637 : ¬ 904637 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 904637 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp904661 : Nat.Prime 904661 := by norm_num
theorem hc1904661 : (K28Cubic.c1 : ZMod 904661) ≠ 0 := by decide
theorem hpExp904661 : ¬ 904661 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 904661 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp904663 : Nat.Prime 904663 := by norm_num
theorem hc1904663 : (K28Cubic.c1 : ZMod 904663) ≠ 0 := by decide
theorem hpExp904663 : ¬ 904663 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 904663 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp904667 : Nat.Prime 904667 := by norm_num
theorem hc1904667 : (K28Cubic.c1 : ZMod 904667) ≠ 0 := by decide
theorem hpExp904667 : ¬ 904667 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 904667 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp904679 : Nat.Prime 904679 := by norm_num
theorem hc1904679 : (K28Cubic.c1 : ZMod 904679) ≠ 0 := by decide
theorem hpExp904679 : ¬ 904679 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 904679 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp904693 : Nat.Prime 904693 := by norm_num
theorem hc1904693 : (K28Cubic.c1 : ZMod 904693) ≠ 0 := by decide
theorem hpExp904693 : ¬ 904693 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 904693 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp904697 : Nat.Prime 904697 := by norm_num
theorem hc1904697 : (K28Cubic.c1 : ZMod 904697) ≠ 0 := by decide
theorem hpExp904697 : ¬ 904697 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 904697 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp904721 : Nat.Prime 904721 := by norm_num
theorem hc1904721 : (K28Cubic.c1 : ZMod 904721) ≠ 0 := by decide
theorem hpExp904721 : ¬ 904721 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 904721 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp904781 : Nat.Prime 904781 := by norm_num
theorem hc1904781 : (K28Cubic.c1 : ZMod 904781) ≠ 0 := by decide
theorem hpExp904781 : ¬ 904781 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 904781 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp904789 : Nat.Prime 904789 := by norm_num
theorem hc1904789 : (K28Cubic.c1 : ZMod 904789) ≠ 0 := by decide
theorem hpExp904789 : ¬ 904789 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 904789 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp904793 : Nat.Prime 904793 := by norm_num
theorem hc1904793 : (K28Cubic.c1 : ZMod 904793) ≠ 0 := by decide
theorem hpExp904793 : ¬ 904793 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 904793 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp904801 : Nat.Prime 904801 := by norm_num
theorem hc1904801 : (K28Cubic.c1 : ZMod 904801) ≠ 0 := by decide
theorem hpExp904801 : ¬ 904801 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 904801 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp904823 : Nat.Prime 904823 := by norm_num
theorem hc1904823 : (K28Cubic.c1 : ZMod 904823) ≠ 0 := by decide
theorem hpExp904823 : ¬ 904823 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 904823 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp904867 : Nat.Prime 904867 := by norm_num
theorem hc1904867 : (K28Cubic.c1 : ZMod 904867) ≠ 0 := by decide
theorem hpExp904867 : ¬ 904867 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 904867 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp904879 : Nat.Prime 904879 := by norm_num
theorem hc1904879 : (K28Cubic.c1 : ZMod 904879) ≠ 0 := by decide
theorem hpExp904879 : ¬ 904879 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 904879 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp904901 : Nat.Prime 904901 := by norm_num
theorem hc1904901 : (K28Cubic.c1 : ZMod 904901) ≠ 0 := by decide
theorem hpExp904901 : ¬ 904901 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 904901 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp904903 : Nat.Prime 904903 := by norm_num
theorem hc1904903 : (K28Cubic.c1 : ZMod 904903) ≠ 0 := by decide
theorem hpExp904903 : ¬ 904903 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 904903 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp904919 : Nat.Prime 904919 := by norm_num
theorem hc1904919 : (K28Cubic.c1 : ZMod 904919) ≠ 0 := by decide
theorem hpExp904919 : ¬ 904919 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 904919 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp904931 : Nat.Prime 904931 := by norm_num
theorem hc1904931 : (K28Cubic.c1 : ZMod 904931) ≠ 0 := by decide
theorem hpExp904931 : ¬ 904931 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 904931 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp904999 : Nat.Prime 904999 := by norm_num
theorem hc1904999 : (K28Cubic.c1 : ZMod 904999) ≠ 0 := by decide
theorem hpExp904999 : ¬ 904999 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 904999 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp905053 : Nat.Prime 905053 := by norm_num
theorem hc1905053 : (K28Cubic.c1 : ZMod 905053) ≠ 0 := by decide
theorem hpExp905053 : ¬ 905053 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 905053 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp905059 : Nat.Prime 905059 := by norm_num
theorem hc1905059 : (K28Cubic.c1 : ZMod 905059) ≠ 0 := by decide
theorem hpExp905059 : ¬ 905059 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 905059 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp905071 : Nat.Prime 905071 := by norm_num
theorem hc1905071 : (K28Cubic.c1 : ZMod 905071) ≠ 0 := by decide
theorem hpExp905071 : ¬ 905071 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 905071 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp905087 : Nat.Prime 905087 := by norm_num
theorem hc1905087 : (K28Cubic.c1 : ZMod 905087) ≠ 0 := by decide
theorem hpExp905087 : ¬ 905087 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 905087 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp905111 : Nat.Prime 905111 := by norm_num
theorem hc1905111 : (K28Cubic.c1 : ZMod 905111) ≠ 0 := by decide
theorem hpExp905111 : ¬ 905111 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 905111 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp905123 : Nat.Prime 905123 := by norm_num
theorem hc1905123 : (K28Cubic.c1 : ZMod 905123) ≠ 0 := by decide
theorem hpExp905123 : ¬ 905123 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 905123 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp905143 : Nat.Prime 905143 := by norm_num
theorem hc1905143 : (K28Cubic.c1 : ZMod 905143) ≠ 0 := by decide
theorem hpExp905143 : ¬ 905143 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 905143 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp905161 : Nat.Prime 905161 := by norm_num
theorem hc1905161 : (K28Cubic.c1 : ZMod 905161) ≠ 0 := by decide
theorem hpExp905161 : ¬ 905161 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 905161 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp905171 : Nat.Prime 905171 := by norm_num
theorem hc1905171 : (K28Cubic.c1 : ZMod 905171) ≠ 0 := by decide
theorem hpExp905171 : ¬ 905171 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 905171 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp905197 : Nat.Prime 905197 := by norm_num
theorem hc1905197 : (K28Cubic.c1 : ZMod 905197) ≠ 0 := by decide
theorem hpExp905197 : ¬ 905197 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 905197 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp905207 : Nat.Prime 905207 := by norm_num
theorem hc1905207 : (K28Cubic.c1 : ZMod 905207) ≠ 0 := by decide
theorem hpExp905207 : ¬ 905207 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 905207 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp905209 : Nat.Prime 905209 := by norm_num
theorem hc1905209 : (K28Cubic.c1 : ZMod 905209) ≠ 0 := by decide
theorem hpExp905209 : ¬ 905209 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 905209 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp905213 : Nat.Prime 905213 := by norm_num
theorem hc1905213 : (K28Cubic.c1 : ZMod 905213) ≠ 0 := by decide
theorem hpExp905213 : ¬ 905213 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 905213 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp905227 : Nat.Prime 905227 := by norm_num
theorem hc1905227 : (K28Cubic.c1 : ZMod 905227) ≠ 0 := by decide
theorem hpExp905227 : ¬ 905227 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 905227 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp905269 : Nat.Prime 905269 := by norm_num
theorem hc1905269 : (K28Cubic.c1 : ZMod 905269) ≠ 0 := by decide
theorem hpExp905269 : ¬ 905269 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 905269 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp905299 : Nat.Prime 905299 := by norm_num
theorem hc1905299 : (K28Cubic.c1 : ZMod 905299) ≠ 0 := by decide
theorem hpExp905299 : ¬ 905299 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 905299 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp905329 : Nat.Prime 905329 := by norm_num
theorem hc1905329 : (K28Cubic.c1 : ZMod 905329) ≠ 0 := by decide
theorem hpExp905329 : ¬ 905329 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 905329 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp905339 : Nat.Prime 905339 := by norm_num
theorem hc1905339 : (K28Cubic.c1 : ZMod 905339) ≠ 0 := by decide
theorem hpExp905339 : ¬ 905339 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 905339 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp905347 : Nat.Prime 905347 := by norm_num
theorem hc1905347 : (K28Cubic.c1 : ZMod 905347) ≠ 0 := by decide
theorem hpExp905347 : ¬ 905347 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 905347 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp905381 : Nat.Prime 905381 := by norm_num
theorem hc1905381 : (K28Cubic.c1 : ZMod 905381) ≠ 0 := by decide
theorem hpExp905381 : ¬ 905381 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 905381 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp905413 : Nat.Prime 905413 := by norm_num
theorem hc1905413 : (K28Cubic.c1 : ZMod 905413) ≠ 0 := by decide
theorem hpExp905413 : ¬ 905413 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 905413 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp905449 : Nat.Prime 905449 := by norm_num
theorem hc1905449 : (K28Cubic.c1 : ZMod 905449) ≠ 0 := by decide
theorem hpExp905449 : ¬ 905449 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 905449 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp905461 : Nat.Prime 905461 := by norm_num
theorem hc1905461 : (K28Cubic.c1 : ZMod 905461) ≠ 0 := by decide
theorem hpExp905461 : ¬ 905461 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 905461 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp905477 : Nat.Prime 905477 := by norm_num
theorem hc1905477 : (K28Cubic.c1 : ZMod 905477) ≠ 0 := by decide
theorem hpExp905477 : ¬ 905477 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 905477 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp905491 : Nat.Prime 905491 := by norm_num
theorem hc1905491 : (K28Cubic.c1 : ZMod 905491) ≠ 0 := by decide
theorem hpExp905491 : ¬ 905491 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 905491 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp905497 : Nat.Prime 905497 := by norm_num
theorem hc1905497 : (K28Cubic.c1 : ZMod 905497) ≠ 0 := by decide
theorem hpExp905497 : ¬ 905497 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 905497 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp905551 : Nat.Prime 905551 := by norm_num
theorem hc1905551 : (K28Cubic.c1 : ZMod 905551) ≠ 0 := by decide
theorem hpExp905551 : ¬ 905551 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 905551 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp905581 : Nat.Prime 905581 := by norm_num
theorem hc1905581 : (K28Cubic.c1 : ZMod 905581) ≠ 0 := by decide
theorem hpExp905581 : ¬ 905581 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 905581 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp905587 : Nat.Prime 905587 := by norm_num
theorem hc1905587 : (K28Cubic.c1 : ZMod 905587) ≠ 0 := by decide
theorem hpExp905587 : ¬ 905587 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 905587 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp905599 : Nat.Prime 905599 := by norm_num
theorem hc1905599 : (K28Cubic.c1 : ZMod 905599) ≠ 0 := by decide
theorem hpExp905599 : ¬ 905599 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 905599 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp905617 : Nat.Prime 905617 := by norm_num
theorem hc1905617 : (K28Cubic.c1 : ZMod 905617) ≠ 0 := by decide
theorem hpExp905617 : ¬ 905617 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 905617 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp905629 : Nat.Prime 905629 := by norm_num
theorem hc1905629 : (K28Cubic.c1 : ZMod 905629) ≠ 0 := by decide
theorem hpExp905629 : ¬ 905629 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 905629 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp905647 : Nat.Prime 905647 := by norm_num
theorem hc1905647 : (K28Cubic.c1 : ZMod 905647) ≠ 0 := by decide
theorem hpExp905647 : ¬ 905647 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 905647 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp905651 : Nat.Prime 905651 := by norm_num
theorem hc1905651 : (K28Cubic.c1 : ZMod 905651) ≠ 0 := by decide
theorem hpExp905651 : ¬ 905651 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 905651 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp905659 : Nat.Prime 905659 := by norm_num
theorem hc1905659 : (K28Cubic.c1 : ZMod 905659) ≠ 0 := by decide
theorem hpExp905659 : ¬ 905659 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 905659 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp905677 : Nat.Prime 905677 := by norm_num
theorem hc1905677 : (K28Cubic.c1 : ZMod 905677) ≠ 0 := by decide
theorem hpExp905677 : ¬ 905677 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 905677 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp905683 : Nat.Prime 905683 := by norm_num
theorem hc1905683 : (K28Cubic.c1 : ZMod 905683) ≠ 0 := by decide
theorem hpExp905683 : ¬ 905683 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 905683 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp905687 : Nat.Prime 905687 := by norm_num
theorem hc1905687 : (K28Cubic.c1 : ZMod 905687) ≠ 0 := by decide
theorem hpExp905687 : ¬ 905687 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 905687 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp905693 : Nat.Prime 905693 := by norm_num
theorem hc1905693 : (K28Cubic.c1 : ZMod 905693) ≠ 0 := by decide
theorem hpExp905693 : ¬ 905693 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 905693 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp905713 : Nat.Prime 905713 := by norm_num
theorem hc1905713 : (K28Cubic.c1 : ZMod 905713) ≠ 0 := by decide
theorem hpExp905713 : ¬ 905713 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 905713 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp905759 : Nat.Prime 905759 := by norm_num
theorem hc1905759 : (K28Cubic.c1 : ZMod 905759) ≠ 0 := by decide
theorem hpExp905759 : ¬ 905759 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 905759 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp905761 : Nat.Prime 905761 := by norm_num
theorem hc1905761 : (K28Cubic.c1 : ZMod 905761) ≠ 0 := by decide
theorem hpExp905761 : ¬ 905761 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 905761 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp905767 : Nat.Prime 905767 := by norm_num
theorem hc1905767 : (K28Cubic.c1 : ZMod 905767) ≠ 0 := by decide
theorem hpExp905767 : ¬ 905767 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 905767 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp905803 : Nat.Prime 905803 := by norm_num
theorem hc1905803 : (K28Cubic.c1 : ZMod 905803) ≠ 0 := by decide
theorem hpExp905803 : ¬ 905803 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 905803 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp905819 : Nat.Prime 905819 := by norm_num
theorem hc1905819 : (K28Cubic.c1 : ZMod 905819) ≠ 0 := by decide
theorem hpExp905819 : ¬ 905819 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 905819 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp905833 : Nat.Prime 905833 := by norm_num
theorem hc1905833 : (K28Cubic.c1 : ZMod 905833) ≠ 0 := by decide
theorem hpExp905833 : ¬ 905833 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 905833 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp905843 : Nat.Prime 905843 := by norm_num
theorem hc1905843 : (K28Cubic.c1 : ZMod 905843) ≠ 0 := by decide
theorem hpExp905843 : ¬ 905843 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 905843 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp905897 : Nat.Prime 905897 := by norm_num
theorem hc1905897 : (K28Cubic.c1 : ZMod 905897) ≠ 0 := by decide
theorem hpExp905897 : ¬ 905897 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 905897 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp905909 : Nat.Prime 905909 := by norm_num
theorem hc1905909 : (K28Cubic.c1 : ZMod 905909) ≠ 0 := by decide
theorem hpExp905909 : ¬ 905909 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 905909 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp905917 : Nat.Prime 905917 := by norm_num
theorem hc1905917 : (K28Cubic.c1 : ZMod 905917) ≠ 0 := by decide
theorem hpExp905917 : ¬ 905917 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 905917 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp905923 : Nat.Prime 905923 := by norm_num
theorem hc1905923 : (K28Cubic.c1 : ZMod 905923) ≠ 0 := by decide
theorem hpExp905923 : ¬ 905923 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 905923 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp905951 : Nat.Prime 905951 := by norm_num
theorem hc1905951 : (K28Cubic.c1 : ZMod 905951) ≠ 0 := by decide
theorem hpExp905951 : ¬ 905951 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 905951 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp905959 : Nat.Prime 905959 := by norm_num
theorem hc1905959 : (K28Cubic.c1 : ZMod 905959) ≠ 0 := by decide
theorem hpExp905959 : ¬ 905959 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 905959 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp905963 : Nat.Prime 905963 := by norm_num
theorem hc1905963 : (K28Cubic.c1 : ZMod 905963) ≠ 0 := by decide
theorem hpExp905963 : ¬ 905963 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 905963 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp906011 : Nat.Prime 906011 := by norm_num
theorem hc1906011 : (K28Cubic.c1 : ZMod 906011) ≠ 0 := by decide
theorem hpExp906011 : ¬ 906011 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 906011 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp906013 : Nat.Prime 906013 := by norm_num
theorem hc1906013 : (K28Cubic.c1 : ZMod 906013) ≠ 0 := by decide
theorem hpExp906013 : ¬ 906013 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 906013 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp906023 : Nat.Prime 906023 := by norm_num
theorem hc1906023 : (K28Cubic.c1 : ZMod 906023) ≠ 0 := by decide
theorem hpExp906023 : ¬ 906023 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 906023 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp906029 : Nat.Prime 906029 := by norm_num
theorem hc1906029 : (K28Cubic.c1 : ZMod 906029) ≠ 0 := by decide
theorem hpExp906029 : ¬ 906029 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 906029 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp906043 : Nat.Prime 906043 := by norm_num
theorem hc1906043 : (K28Cubic.c1 : ZMod 906043) ≠ 0 := by decide
theorem hpExp906043 : ¬ 906043 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 906043 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp906089 : Nat.Prime 906089 := by norm_num
theorem hc1906089 : (K28Cubic.c1 : ZMod 906089) ≠ 0 := by decide
theorem hpExp906089 : ¬ 906089 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 906089 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp906107 : Nat.Prime 906107 := by norm_num
theorem hc1906107 : (K28Cubic.c1 : ZMod 906107) ≠ 0 := by decide
theorem hpExp906107 : ¬ 906107 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 906107 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp906119 : Nat.Prime 906119 := by norm_num
theorem hc1906119 : (K28Cubic.c1 : ZMod 906119) ≠ 0 := by decide
theorem hpExp906119 : ¬ 906119 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 906119 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp906133 : Nat.Prime 906133 := by norm_num
theorem hc1906133 : (K28Cubic.c1 : ZMod 906133) ≠ 0 := by decide
theorem hpExp906133 : ¬ 906133 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 906133 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp906179 : Nat.Prime 906179 := by norm_num
theorem hc1906179 : (K28Cubic.c1 : ZMod 906179) ≠ 0 := by decide
theorem hpExp906179 : ¬ 906179 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 906179 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp906187 : Nat.Prime 906187 := by norm_num
theorem hc1906187 : (K28Cubic.c1 : ZMod 906187) ≠ 0 := by decide
theorem hpExp906187 : ¬ 906187 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 906187 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp906197 : Nat.Prime 906197 := by norm_num
theorem hc1906197 : (K28Cubic.c1 : ZMod 906197) ≠ 0 := by decide
theorem hpExp906197 : ¬ 906197 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 906197 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp906229 : Nat.Prime 906229 := by norm_num
theorem hc1906229 : (K28Cubic.c1 : ZMod 906229) ≠ 0 := by decide
theorem hpExp906229 : ¬ 906229 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 906229 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp906233 : Nat.Prime 906233 := by norm_num
theorem hc1906233 : (K28Cubic.c1 : ZMod 906233) ≠ 0 := by decide
theorem hpExp906233 : ¬ 906233 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 906233 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp906259 : Nat.Prime 906259 := by norm_num
theorem hc1906259 : (K28Cubic.c1 : ZMod 906259) ≠ 0 := by decide
theorem hpExp906259 : ¬ 906259 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 906259 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp906293 : Nat.Prime 906293 := by norm_num
theorem hc1906293 : (K28Cubic.c1 : ZMod 906293) ≠ 0 := by decide
theorem hpExp906293 : ¬ 906293 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 906293 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp906317 : Nat.Prime 906317 := by norm_num
theorem hc1906317 : (K28Cubic.c1 : ZMod 906317) ≠ 0 := by decide
theorem hpExp906317 : ¬ 906317 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 906317 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp906329 : Nat.Prime 906329 := by norm_num
theorem hc1906329 : (K28Cubic.c1 : ZMod 906329) ≠ 0 := by decide
theorem hpExp906329 : ¬ 906329 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 906329 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp906331 : Nat.Prime 906331 := by norm_num
theorem hc1906331 : (K28Cubic.c1 : ZMod 906331) ≠ 0 := by decide
theorem hpExp906331 : ¬ 906331 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 906331 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp906343 : Nat.Prime 906343 := by norm_num
theorem hc1906343 : (K28Cubic.c1 : ZMod 906343) ≠ 0 := by decide
theorem hpExp906343 : ¬ 906343 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 906343 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp906377 : Nat.Prime 906377 := by norm_num
theorem hc1906377 : (K28Cubic.c1 : ZMod 906377) ≠ 0 := by decide
theorem hpExp906377 : ¬ 906377 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 906377 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp906391 : Nat.Prime 906391 := by norm_num
theorem hc1906391 : (K28Cubic.c1 : ZMod 906391) ≠ 0 := by decide
theorem hpExp906391 : ¬ 906391 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 906391 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp906403 : Nat.Prime 906403 := by norm_num
theorem hc1906403 : (K28Cubic.c1 : ZMod 906403) ≠ 0 := by decide
theorem hpExp906403 : ¬ 906403 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 906403 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp906421 : Nat.Prime 906421 := by norm_num
theorem hc1906421 : (K28Cubic.c1 : ZMod 906421) ≠ 0 := by decide
theorem hpExp906421 : ¬ 906421 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 906421 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp906427 : Nat.Prime 906427 := by norm_num
theorem hc1906427 : (K28Cubic.c1 : ZMod 906427) ≠ 0 := by decide
theorem hpExp906427 : ¬ 906427 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 906427 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp906461 : Nat.Prime 906461 := by norm_num
theorem hc1906461 : (K28Cubic.c1 : ZMod 906461) ≠ 0 := by decide
theorem hpExp906461 : ¬ 906461 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 906461 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp906473 : Nat.Prime 906473 := by norm_num
theorem hc1906473 : (K28Cubic.c1 : ZMod 906473) ≠ 0 := by decide
theorem hpExp906473 : ¬ 906473 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 906473 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp906481 : Nat.Prime 906481 := by norm_num
theorem hc1906481 : (K28Cubic.c1 : ZMod 906481) ≠ 0 := by decide
theorem hpExp906481 : ¬ 906481 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 906481 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp906487 : Nat.Prime 906487 := by norm_num
theorem hc1906487 : (K28Cubic.c1 : ZMod 906487) ≠ 0 := by decide
theorem hpExp906487 : ¬ 906487 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 906487 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp906497 : Nat.Prime 906497 := by norm_num
theorem hc1906497 : (K28Cubic.c1 : ZMod 906497) ≠ 0 := by decide
theorem hpExp906497 : ¬ 906497 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 906497 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp906523 : Nat.Prime 906523 := by norm_num
theorem hc1906523 : (K28Cubic.c1 : ZMod 906523) ≠ 0 := by decide
theorem hpExp906523 : ¬ 906523 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 906523 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp906541 : Nat.Prime 906541 := by norm_num
theorem hc1906541 : (K28Cubic.c1 : ZMod 906541) ≠ 0 := by decide
theorem hpExp906541 : ¬ 906541 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 906541 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp906557 : Nat.Prime 906557 := by norm_num
theorem hc1906557 : (K28Cubic.c1 : ZMod 906557) ≠ 0 := by decide
theorem hpExp906557 : ¬ 906557 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 906557 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp906601 : Nat.Prime 906601 := by norm_num
theorem hc1906601 : (K28Cubic.c1 : ZMod 906601) ≠ 0 := by decide
theorem hpExp906601 : ¬ 906601 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 906601 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp906613 : Nat.Prime 906613 := by norm_num
theorem hc1906613 : (K28Cubic.c1 : ZMod 906613) ≠ 0 := by decide
theorem hpExp906613 : ¬ 906613 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 906613 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp906641 : Nat.Prime 906641 := by norm_num
theorem hc1906641 : (K28Cubic.c1 : ZMod 906641) ≠ 0 := by decide
theorem hpExp906641 : ¬ 906641 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 906641 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp906649 : Nat.Prime 906649 := by norm_num
theorem hc1906649 : (K28Cubic.c1 : ZMod 906649) ≠ 0 := by decide
theorem hpExp906649 : ¬ 906649 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 906649 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp906673 : Nat.Prime 906673 := by norm_num
theorem hc1906673 : (K28Cubic.c1 : ZMod 906673) ≠ 0 := by decide
theorem hpExp906673 : ¬ 906673 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 906673 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp906679 : Nat.Prime 906679 := by norm_num
theorem hc1906679 : (K28Cubic.c1 : ZMod 906679) ≠ 0 := by decide
theorem hpExp906679 : ¬ 906679 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 906679 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp906701 : Nat.Prime 906701 := by norm_num
theorem hc1906701 : (K28Cubic.c1 : ZMod 906701) ≠ 0 := by decide
theorem hpExp906701 : ¬ 906701 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 906701 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp906707 : Nat.Prime 906707 := by norm_num
theorem hc1906707 : (K28Cubic.c1 : ZMod 906707) ≠ 0 := by decide
theorem hpExp906707 : ¬ 906707 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 906707 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp906713 : Nat.Prime 906713 := by norm_num
theorem hc1906713 : (K28Cubic.c1 : ZMod 906713) ≠ 0 := by decide
theorem hpExp906713 : ¬ 906713 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 906713 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp906749 : Nat.Prime 906749 := by norm_num
theorem hc1906749 : (K28Cubic.c1 : ZMod 906749) ≠ 0 := by decide
theorem hpExp906749 : ¬ 906749 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 906749 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp906757 : Nat.Prime 906757 := by norm_num
theorem hc1906757 : (K28Cubic.c1 : ZMod 906757) ≠ 0 := by decide
theorem hpExp906757 : ¬ 906757 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 906757 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp906779 : Nat.Prime 906779 := by norm_num
theorem hc1906779 : (K28Cubic.c1 : ZMod 906779) ≠ 0 := by decide
theorem hpExp906779 : ¬ 906779 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 906779 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp906793 : Nat.Prime 906793 := by norm_num
theorem hc1906793 : (K28Cubic.c1 : ZMod 906793) ≠ 0 := by decide
theorem hpExp906793 : ¬ 906793 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 906793 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp906817 : Nat.Prime 906817 := by norm_num
theorem hc1906817 : (K28Cubic.c1 : ZMod 906817) ≠ 0 := by decide
theorem hpExp906817 : ¬ 906817 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 906817 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp906869 : Nat.Prime 906869 := by norm_num
theorem hc1906869 : (K28Cubic.c1 : ZMod 906869) ≠ 0 := by decide
theorem hpExp906869 : ¬ 906869 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 906869 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp906881 : Nat.Prime 906881 := by norm_num
theorem hc1906881 : (K28Cubic.c1 : ZMod 906881) ≠ 0 := by decide
theorem hpExp906881 : ¬ 906881 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 906881 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp906901 : Nat.Prime 906901 := by norm_num
theorem hc1906901 : (K28Cubic.c1 : ZMod 906901) ≠ 0 := by decide
theorem hpExp906901 : ¬ 906901 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 906901 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp906911 : Nat.Prime 906911 := by norm_num
theorem hc1906911 : (K28Cubic.c1 : ZMod 906911) ≠ 0 := by decide
theorem hpExp906911 : ¬ 906911 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 906911 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp906929 : Nat.Prime 906929 := by norm_num
theorem hc1906929 : (K28Cubic.c1 : ZMod 906929) ≠ 0 := by decide
theorem hpExp906929 : ¬ 906929 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 906929 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp906949 : Nat.Prime 906949 := by norm_num
theorem hc1906949 : (K28Cubic.c1 : ZMod 906949) ≠ 0 := by decide
theorem hpExp906949 : ¬ 906949 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 906949 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp906973 : Nat.Prime 906973 := by norm_num
theorem hc1906973 : (K28Cubic.c1 : ZMod 906973) ≠ 0 := by decide
theorem hpExp906973 : ¬ 906973 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 906973 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp907021 : Nat.Prime 907021 := by norm_num
theorem hc1907021 : (K28Cubic.c1 : ZMod 907021) ≠ 0 := by decide
theorem hpExp907021 : ¬ 907021 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 907021 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp907073 : Nat.Prime 907073 := by norm_num
theorem hc1907073 : (K28Cubic.c1 : ZMod 907073) ≠ 0 := by decide
theorem hpExp907073 : ¬ 907073 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 907073 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp907099 : Nat.Prime 907099 := by norm_num
theorem hc1907099 : (K28Cubic.c1 : ZMod 907099) ≠ 0 := by decide
theorem hpExp907099 : ¬ 907099 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 907099 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp907111 : Nat.Prime 907111 := by norm_num
theorem hc1907111 : (K28Cubic.c1 : ZMod 907111) ≠ 0 := by decide
theorem hpExp907111 : ¬ 907111 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 907111 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp907139 : Nat.Prime 907139 := by norm_num
theorem hc1907139 : (K28Cubic.c1 : ZMod 907139) ≠ 0 := by decide
theorem hpExp907139 : ¬ 907139 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 907139 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp907163 : Nat.Prime 907163 := by norm_num
theorem hc1907163 : (K28Cubic.c1 : ZMod 907163) ≠ 0 := by decide
theorem hpExp907163 : ¬ 907163 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 907163 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp907183 : Nat.Prime 907183 := by norm_num
theorem hc1907183 : (K28Cubic.c1 : ZMod 907183) ≠ 0 := by decide
theorem hpExp907183 : ¬ 907183 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 907183 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp907199 : Nat.Prime 907199 := by norm_num
theorem hc1907199 : (K28Cubic.c1 : ZMod 907199) ≠ 0 := by decide
theorem hpExp907199 : ¬ 907199 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 907199 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp907211 : Nat.Prime 907211 := by norm_num
theorem hc1907211 : (K28Cubic.c1 : ZMod 907211) ≠ 0 := by decide
theorem hpExp907211 : ¬ 907211 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 907211 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp907213 : Nat.Prime 907213 := by norm_num
theorem hc1907213 : (K28Cubic.c1 : ZMod 907213) ≠ 0 := by decide
theorem hpExp907213 : ¬ 907213 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 907213 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp907217 : Nat.Prime 907217 := by norm_num
theorem hc1907217 : (K28Cubic.c1 : ZMod 907217) ≠ 0 := by decide
theorem hpExp907217 : ¬ 907217 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 907217 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block71424

/-- Raw-root certificates 71424 through 71679; original columns are stored explicitly. -/
def cert71424 : Fin 256 → RootCert := ![
  { original := ⟨71441, by norm_num⟩, p := 904027, hp := Block71424.hp904027, r := 573065, t := 212044, hrt := by decide, hc1 := Block71424.hc1904027, hpExp := Block71424.hpExp904027, ht := by decide },
  { original := ⟨71442, by norm_num⟩, p := 904049, hp := Block71424.hp904049, r := 903417, t := 561103, hrt := by decide, hc1 := Block71424.hc1904049, hpExp := Block71424.hpExp904049, ht := by decide },
  { original := ⟨71443, by norm_num⟩, p := 904069, hp := Block71424.hp904069, r := 582048, t := 102414, hrt := by decide, hc1 := Block71424.hc1904069, hpExp := Block71424.hpExp904069, ht := by decide },
  { original := ⟨71444, by norm_num⟩, p := 904073, hp := Block71424.hp904073, r := 750017, t := 564002, hrt := by decide, hc1 := Block71424.hc1904073, hpExp := Block71424.hpExp904073, ht := by decide },
  { original := ⟨71445, by norm_num⟩, p := 904087, hp := Block71424.hp904087, r := 500276, t := 386729, hrt := by decide, hc1 := Block71424.hc1904087, hpExp := Block71424.hpExp904087, ht := by decide },
  { original := ⟨71446, by norm_num⟩, p := 904093, hp := Block71424.hp904093, r := 393834, t := 51552, hrt := by decide, hc1 := Block71424.hc1904093, hpExp := Block71424.hpExp904093, ht := by decide },
  { original := ⟨71447, by norm_num⟩, p := 904097, hp := Block71424.hp904097, r := 480450, t := 539101, hrt := by decide, hc1 := Block71424.hc1904097, hpExp := Block71424.hpExp904097, ht := by decide },
  { original := ⟨71448, by norm_num⟩, p := 904097, hp := Block71424.hp904097, r := 574255, t := 74952, hrt := by decide, hc1 := Block71424.hc1904097, hpExp := Block71424.hpExp904097, ht := by decide },
  { original := ⟨71449, by norm_num⟩, p := 904097, hp := Block71424.hp904097, r := 651065, t := 290044, hrt := by decide, hc1 := Block71424.hc1904097, hpExp := Block71424.hpExp904097, ht := by decide },
  { original := ⟨71450, by norm_num⟩, p := 904117, hp := Block71424.hp904117, r := 177903, t := 186986, hrt := by decide, hc1 := Block71424.hc1904117, hpExp := Block71424.hpExp904117, ht := by decide },
  { original := ⟨71451, by norm_num⟩, p := 904117, hp := Block71424.hp904117, r := 303239, t := 21945, hrt := by decide, hc1 := Block71424.hc1904117, hpExp := Block71424.hpExp904117, ht := by decide },
  { original := ⟨71452, by norm_num⟩, p := 904117, hp := Block71424.hp904117, r := 559911, t := 695186, hrt := by decide, hc1 := Block71424.hc1904117, hpExp := Block71424.hpExp904117, ht := by decide },
  { original := ⟨71453, by norm_num⟩, p := 904121, hp := Block71424.hp904121, r := 146100, t := 70264, hrt := by decide, hc1 := Block71424.hc1904121, hpExp := Block71424.hpExp904121, ht := by decide },
  { original := ⟨71454, by norm_num⟩, p := 904121, hp := Block71424.hp904121, r := 313553, t := 114560, hrt := by decide, hc1 := Block71424.hc1904121, hpExp := Block71424.hpExp904121, ht := by decide },
  { original := ⟨71455, by norm_num⟩, p := 904121, hp := Block71424.hp904121, r := 790981, t := 719297, hrt := by decide, hc1 := Block71424.hc1904121, hpExp := Block71424.hpExp904121, ht := by decide },
  { original := ⟨71456, by norm_num⟩, p := 904157, hp := Block71424.hp904157, r := 515304, t := 309686, hrt := by decide, hc1 := Block71424.hc1904157, hpExp := Block71424.hpExp904157, ht := by decide },
  { original := ⟨71457, by norm_num⟩, p := 904181, hp := Block71424.hp904181, r := 51691, t := 104435, hrt := by decide, hc1 := Block71424.hc1904181, hpExp := Block71424.hpExp904181, ht := by decide },
  { original := ⟨71458, by norm_num⟩, p := 904193, hp := Block71424.hp904193, r := 101119, t := 496764, hrt := by decide, hc1 := Block71424.hc1904193, hpExp := Block71424.hpExp904193, ht := by decide },
  { original := ⟨71459, by norm_num⟩, p := 904207, hp := Block71424.hp904207, r := 261036, t := 109637, hrt := by decide, hc1 := Block71424.hc1904207, hpExp := Block71424.hpExp904207, ht := by decide },
  { original := ⟨71460, by norm_num⟩, p := 904207, hp := Block71424.hp904207, r := 662517, t := 149070, hrt := by decide, hc1 := Block71424.hc1904207, hpExp := Block71424.hpExp904207, ht := by decide },
  { original := ⟨71461, by norm_num⟩, p := 904207, hp := Block71424.hp904207, r := 840756, t := 645500, hrt := by decide, hc1 := Block71424.hc1904207, hpExp := Block71424.hpExp904207, ht := by decide },
  { original := ⟨71462, by norm_num⟩, p := 904217, hp := Block71424.hp904217, r := 686122, t := 872143, hrt := by decide, hc1 := Block71424.hc1904217, hpExp := Block71424.hpExp904217, ht := by decide },
  { original := ⟨71463, by norm_num⟩, p := 904261, hp := Block71424.hp904261, r := 103877, t := 620983, hrt := by decide, hc1 := Block71424.hc1904261, hpExp := Block71424.hpExp904261, ht := by decide },
  { original := ⟨71464, by norm_num⟩, p := 904357, hp := Block71424.hp904357, r := 684005, t := 500851, hrt := by decide, hc1 := Block71424.hc1904357, hpExp := Block71424.hpExp904357, ht := by decide },
  { original := ⟨71465, by norm_num⟩, p := 904361, hp := Block71424.hp904361, r := 215936, t := 587304, hrt := by decide, hc1 := Block71424.hc1904361, hpExp := Block71424.hpExp904361, ht := by decide },
  { original := ⟨71466, by norm_num⟩, p := 904361, hp := Block71424.hp904361, r := 281469, t := 30915, hrt := by decide, hc1 := Block71424.hc1904361, hpExp := Block71424.hpExp904361, ht := by decide },
  { original := ⟨71467, by norm_num⟩, p := 904361, hp := Block71424.hp904361, r := 506568, t := 286142, hrt := by decide, hc1 := Block71424.hc1904361, hpExp := Block71424.hpExp904361, ht := by decide },
  { original := ⟨71468, by norm_num⟩, p := 904369, hp := Block71424.hp904369, r := 283537, t := 897199, hrt := by decide, hc1 := Block71424.hc1904369, hpExp := Block71424.hpExp904369, ht := by decide },
  { original := ⟨71469, by norm_num⟩, p := 904399, hp := Block71424.hp904399, r := 592940, t := 568321, hrt := by decide, hc1 := Block71424.hc1904399, hpExp := Block71424.hpExp904399, ht := by decide },
  { original := ⟨71470, by norm_num⟩, p := 904459, hp := Block71424.hp904459, r := 800479, t := 316014, hrt := by decide, hc1 := Block71424.hc1904459, hpExp := Block71424.hpExp904459, ht := by decide },
  { original := ⟨71471, by norm_num⟩, p := 904483, hp := Block71424.hp904483, r := 786983, t := 309712, hrt := by decide, hc1 := Block71424.hc1904483, hpExp := Block71424.hpExp904483, ht := by decide },
  { original := ⟨71472, by norm_num⟩, p := 904489, hp := Block71424.hp904489, r := 639814, t := 111475, hrt := by decide, hc1 := Block71424.hc1904489, hpExp := Block71424.hpExp904489, ht := by decide },
  { original := ⟨71473, by norm_num⟩, p := 904511, hp := Block71424.hp904511, r := 653185, t := 611643, hrt := by decide, hc1 := Block71424.hc1904511, hpExp := Block71424.hpExp904511, ht := by decide },
  { original := ⟨71474, by norm_num⟩, p := 904517, hp := Block71424.hp904517, r := 809161, t := 96383, hrt := by decide, hc1 := Block71424.hc1904517, hpExp := Block71424.hpExp904517, ht := by decide },
  { original := ⟨71475, by norm_num⟩, p := 904523, hp := Block71424.hp904523, r := 448802, t := 48029, hrt := by decide, hc1 := Block71424.hc1904523, hpExp := Block71424.hpExp904523, ht := by decide },
  { original := ⟨71476, by norm_num⟩, p := 904531, hp := Block71424.hp904531, r := 178392, t := 656556, hrt := by decide, hc1 := Block71424.hc1904531, hpExp := Block71424.hpExp904531, ht := by decide },
  { original := ⟨71477, by norm_num⟩, p := 904573, hp := Block71424.hp904573, r := 286546, t := 125636, hrt := by decide, hc1 := Block71424.hc1904573, hpExp := Block71424.hpExp904573, ht := by decide },
  { original := ⟨71478, by norm_num⟩, p := 904577, hp := Block71424.hp904577, r := 161613, t := 352953, hrt := by decide, hc1 := Block71424.hc1904577, hpExp := Block71424.hpExp904577, ht := by decide },
  { original := ⟨71479, by norm_num⟩, p := 904601, hp := Block71424.hp904601, r := 588107, t := 108423, hrt := by decide, hc1 := Block71424.hc1904601, hpExp := Block71424.hpExp904601, ht := by decide },
  { original := ⟨71480, by norm_num⟩, p := 904619, hp := Block71424.hp904619, r := 253978, t := 521162, hrt := by decide, hc1 := Block71424.hc1904619, hpExp := Block71424.hpExp904619, ht := by decide },
  { original := ⟨71481, by norm_num⟩, p := 904627, hp := Block71424.hp904627, r := 99435, t := 580413, hrt := by decide, hc1 := Block71424.hc1904627, hpExp := Block71424.hpExp904627, ht := by decide },
  { original := ⟨71482, by norm_num⟩, p := 904627, hp := Block71424.hp904627, r := 402432, t := 259910, hrt := by decide, hc1 := Block71424.hc1904627, hpExp := Block71424.hpExp904627, ht := by decide },
  { original := ⟨71483, by norm_num⟩, p := 904627, hp := Block71424.hp904627, r := 525456, t := 64304, hrt := by decide, hc1 := Block71424.hc1904627, hpExp := Block71424.hpExp904627, ht := by decide },
  { original := ⟨71484, by norm_num⟩, p := 904637, hp := Block71424.hp904637, r := 119661, t := 45535, hrt := by decide, hc1 := Block71424.hc1904637, hpExp := Block71424.hpExp904637, ht := by decide },
  { original := ⟨71485, by norm_num⟩, p := 904661, hp := Block71424.hp904661, r := 813676, t := 502413, hrt := by decide, hc1 := Block71424.hc1904661, hpExp := Block71424.hpExp904661, ht := by decide },
  { original := ⟨71486, by norm_num⟩, p := 904663, hp := Block71424.hp904663, r := 569073, t := 820990, hrt := by decide, hc1 := Block71424.hc1904663, hpExp := Block71424.hpExp904663, ht := by decide },
  { original := ⟨71487, by norm_num⟩, p := 904667, hp := Block71424.hp904667, r := 248197, t := 632081, hrt := by decide, hc1 := Block71424.hc1904667, hpExp := Block71424.hpExp904667, ht := by decide },
  { original := ⟨71488, by norm_num⟩, p := 904667, hp := Block71424.hp904667, r := 467912, t := 837429, hrt := by decide, hc1 := Block71424.hc1904667, hpExp := Block71424.hpExp904667, ht := by decide },
  { original := ⟨71489, by norm_num⟩, p := 904667, hp := Block71424.hp904667, r := 676331, t := 339824, hrt := by decide, hc1 := Block71424.hc1904667, hpExp := Block71424.hpExp904667, ht := by decide },
  { original := ⟨71490, by norm_num⟩, p := 904679, hp := Block71424.hp904679, r := 530843, t := 272515, hrt := by decide, hc1 := Block71424.hc1904679, hpExp := Block71424.hpExp904679, ht := by decide },
  { original := ⟨71491, by norm_num⟩, p := 904693, hp := Block71424.hp904693, r := 535227, t := 464365, hrt := by decide, hc1 := Block71424.hc1904693, hpExp := Block71424.hpExp904693, ht := by decide },
  { original := ⟨71492, by norm_num⟩, p := 904697, hp := Block71424.hp904697, r := 318443, t := 197073, hrt := by decide, hc1 := Block71424.hc1904697, hpExp := Block71424.hpExp904697, ht := by decide },
  { original := ⟨71493, by norm_num⟩, p := 904721, hp := Block71424.hp904721, r := 258750, t := 759752, hrt := by decide, hc1 := Block71424.hc1904721, hpExp := Block71424.hpExp904721, ht := by decide },
  { original := ⟨71494, by norm_num⟩, p := 904781, hp := Block71424.hp904781, r := 216583, t := 565735, hrt := by decide, hc1 := Block71424.hc1904781, hpExp := Block71424.hpExp904781, ht := by decide },
  { original := ⟨71495, by norm_num⟩, p := 904781, hp := Block71424.hp904781, r := 232039, t := 403990, hrt := by decide, hc1 := Block71424.hc1904781, hpExp := Block71424.hpExp904781, ht := by decide },
  { original := ⟨71496, by norm_num⟩, p := 904781, hp := Block71424.hp904781, r := 235684, t := 839837, hrt := by decide, hc1 := Block71424.hc1904781, hpExp := Block71424.hpExp904781, ht := by decide },
  { original := ⟨71497, by norm_num⟩, p := 904789, hp := Block71424.hp904789, r := 355000, t := 306789, hrt := by decide, hc1 := Block71424.hc1904789, hpExp := Block71424.hpExp904789, ht := by decide },
  { original := ⟨71498, by norm_num⟩, p := 904793, hp := Block71424.hp904793, r := 1552, t := 476639, hrt := by decide, hc1 := Block71424.hc1904793, hpExp := Block71424.hpExp904793, ht := by decide },
  { original := ⟨71499, by norm_num⟩, p := 904793, hp := Block71424.hp904793, r := 157343, t := 160373, hrt := by decide, hc1 := Block71424.hc1904793, hpExp := Block71424.hpExp904793, ht := by decide },
  { original := ⟨71500, by norm_num⟩, p := 904793, hp := Block71424.hp904793, r := 748088, t := 267781, hrt := by decide, hc1 := Block71424.hc1904793, hpExp := Block71424.hpExp904793, ht := by decide },
  { original := ⟨71501, by norm_num⟩, p := 904801, hp := Block71424.hp904801, r := 740707, t := 458625, hrt := by decide, hc1 := Block71424.hc1904801, hpExp := Block71424.hpExp904801, ht := by decide },
  { original := ⟨71502, by norm_num⟩, p := 904823, hp := Block71424.hp904823, r := 282841, t := 870359, hrt := by decide, hc1 := Block71424.hc1904823, hpExp := Block71424.hpExp904823, ht := by decide },
  { original := ⟨71503, by norm_num⟩, p := 904823, hp := Block71424.hp904823, r := 373778, t := 474189, hrt := by decide, hc1 := Block71424.hc1904823, hpExp := Block71424.hpExp904823, ht := by decide },
  { original := ⟨71504, by norm_num⟩, p := 904823, hp := Block71424.hp904823, r := 441233, t := 465098, hrt := by decide, hc1 := Block71424.hc1904823, hpExp := Block71424.hpExp904823, ht := by decide },
  { original := ⟨71505, by norm_num⟩, p := 904867, hp := Block71424.hp904867, r := 527648, t := 340118, hrt := by decide, hc1 := Block71424.hc1904867, hpExp := Block71424.hpExp904867, ht := by decide },
  { original := ⟨71506, by norm_num⟩, p := 904879, hp := Block71424.hp904879, r := 602681, t := 288922, hrt := by decide, hc1 := Block71424.hc1904879, hpExp := Block71424.hpExp904879, ht := by decide },
  { original := ⟨71507, by norm_num⟩, p := 904901, hp := Block71424.hp904901, r := 848619, t := 436359, hrt := by decide, hc1 := Block71424.hc1904901, hpExp := Block71424.hpExp904901, ht := by decide },
  { original := ⟨71508, by norm_num⟩, p := 904903, hp := Block71424.hp904903, r := 268479, t := 71636, hrt := by decide, hc1 := Block71424.hc1904903, hpExp := Block71424.hpExp904903, ht := by decide },
  { original := ⟨71509, by norm_num⟩, p := 904919, hp := Block71424.hp904919, r := 243609, t := 891301, hrt := by decide, hc1 := Block71424.hc1904919, hpExp := Block71424.hpExp904919, ht := by decide },
  { original := ⟨71510, by norm_num⟩, p := 904919, hp := Block71424.hp904919, r := 314389, t := 609005, hrt := by decide, hc1 := Block71424.hc1904919, hpExp := Block71424.hpExp904919, ht := by decide },
  { original := ⟨71511, by norm_num⟩, p := 904919, hp := Block71424.hp904919, r := 428058, t := 309532, hrt := by decide, hc1 := Block71424.hc1904919, hpExp := Block71424.hpExp904919, ht := by decide },
  { original := ⟨71512, by norm_num⟩, p := 904931, hp := Block71424.hp904931, r := 565437, t := 694124, hrt := by decide, hc1 := Block71424.hc1904931, hpExp := Block71424.hpExp904931, ht := by decide },
  { original := ⟨71513, by norm_num⟩, p := 904999, hp := Block71424.hp904999, r := 14385, t := 816502, hrt := by decide, hc1 := Block71424.hc1904999, hpExp := Block71424.hpExp904999, ht := by decide },
  { original := ⟨71514, by norm_num⟩, p := 904999, hp := Block71424.hp904999, r := 681388, t := 541886, hrt := by decide, hc1 := Block71424.hc1904999, hpExp := Block71424.hpExp904999, ht := by decide },
  { original := ⟨71515, by norm_num⟩, p := 904999, hp := Block71424.hp904999, r := 886643, t := 451610, hrt := by decide, hc1 := Block71424.hc1904999, hpExp := Block71424.hpExp904999, ht := by decide },
  { original := ⟨71516, by norm_num⟩, p := 905053, hp := Block71424.hp905053, r := 295347, t := 119068, hrt := by decide, hc1 := Block71424.hc1905053, hpExp := Block71424.hpExp905053, ht := by decide },
  { original := ⟨71517, by norm_num⟩, p := 905059, hp := Block71424.hp905059, r := 508365, t := 723807, hrt := by decide, hc1 := Block71424.hc1905059, hpExp := Block71424.hpExp905059, ht := by decide },
  { original := ⟨71518, by norm_num⟩, p := 905071, hp := Block71424.hp905071, r := 143792, t := 607345, hrt := by decide, hc1 := Block71424.hc1905071, hpExp := Block71424.hpExp905071, ht := by decide },
  { original := ⟨71519, by norm_num⟩, p := 905087, hp := Block71424.hp905087, r := 480348, t := 405528, hrt := by decide, hc1 := Block71424.hc1905087, hpExp := Block71424.hpExp905087, ht := by decide },
  { original := ⟨71520, by norm_num⟩, p := 905087, hp := Block71424.hp905087, r := 597735, t := 351832, hrt := by decide, hc1 := Block71424.hc1905087, hpExp := Block71424.hpExp905087, ht := by decide },
  { original := ⟨71521, by norm_num⟩, p := 905087, hp := Block71424.hp905087, r := 690691, t := 147727, hrt := by decide, hc1 := Block71424.hc1905087, hpExp := Block71424.hpExp905087, ht := by decide },
  { original := ⟨71522, by norm_num⟩, p := 905111, hp := Block71424.hp905111, r := 310440, t := 791181, hrt := by decide, hc1 := Block71424.hc1905111, hpExp := Block71424.hpExp905111, ht := by decide },
  { original := ⟨71523, by norm_num⟩, p := 905123, hp := Block71424.hp905123, r := 183203, t := 249096, hrt := by decide, hc1 := Block71424.hc1905123, hpExp := Block71424.hpExp905123, ht := by decide },
  { original := ⟨71524, by norm_num⟩, p := 905143, hp := Block71424.hp905143, r := 253087, t := 905126, hrt := by decide, hc1 := Block71424.hc1905143, hpExp := Block71424.hpExp905143, ht := by decide },
  { original := ⟨71525, by norm_num⟩, p := 905143, hp := Block71424.hp905143, r := 416318, t := 682110, hrt := by decide, hc1 := Block71424.hc1905143, hpExp := Block71424.hpExp905143, ht := by decide },
  { original := ⟨71526, by norm_num⟩, p := 905143, hp := Block71424.hp905143, r := 453518, t := 223050, hrt := by decide, hc1 := Block71424.hc1905143, hpExp := Block71424.hpExp905143, ht := by decide },
  { original := ⟨71527, by norm_num⟩, p := 905161, hp := Block71424.hp905161, r := 477382, t := 397141, hrt := by decide, hc1 := Block71424.hc1905161, hpExp := Block71424.hpExp905161, ht := by decide },
  { original := ⟨71528, by norm_num⟩, p := 905171, hp := Block71424.hp905171, r := 250454, t := 168641, hrt := by decide, hc1 := Block71424.hc1905171, hpExp := Block71424.hpExp905171, ht := by decide },
  { original := ⟨71529, by norm_num⟩, p := 905197, hp := Block71424.hp905197, r := 65149, t := 427148, hrt := by decide, hc1 := Block71424.hc1905197, hpExp := Block71424.hpExp905197, ht := by decide },
  { original := ⟨71530, by norm_num⟩, p := 905207, hp := Block71424.hp905207, r := 76766, t := 883601, hrt := by decide, hc1 := Block71424.hc1905207, hpExp := Block71424.hpExp905207, ht := by decide },
  { original := ⟨71531, by norm_num⟩, p := 905207, hp := Block71424.hp905207, r := 585178, t := 34983, hrt := by decide, hc1 := Block71424.hc1905207, hpExp := Block71424.hpExp905207, ht := by decide },
  { original := ⟨71532, by norm_num⟩, p := 905207, hp := Block71424.hp905207, r := 604237, t := 891830, hrt := by decide, hc1 := Block71424.hc1905207, hpExp := Block71424.hpExp905207, ht := by decide },
  { original := ⟨71533, by norm_num⟩, p := 905209, hp := Block71424.hp905209, r := 888054, t := 354436, hrt := by decide, hc1 := Block71424.hc1905209, hpExp := Block71424.hpExp905209, ht := by decide },
  { original := ⟨71534, by norm_num⟩, p := 905213, hp := Block71424.hp905213, r := 320488, t := 161294, hrt := by decide, hc1 := Block71424.hc1905213, hpExp := Block71424.hpExp905213, ht := by decide },
  { original := ⟨71535, by norm_num⟩, p := 905227, hp := Block71424.hp905227, r := 663613, t := 627753, hrt := by decide, hc1 := Block71424.hc1905227, hpExp := Block71424.hpExp905227, ht := by decide },
  { original := ⟨71536, by norm_num⟩, p := 905269, hp := Block71424.hp905269, r := 478783, t := 28259, hrt := by decide, hc1 := Block71424.hc1905269, hpExp := Block71424.hpExp905269, ht := by decide },
  { original := ⟨71537, by norm_num⟩, p := 905269, hp := Block71424.hp905269, r := 585624, t := 672757, hrt := by decide, hc1 := Block71424.hc1905269, hpExp := Block71424.hpExp905269, ht := by decide },
  { original := ⟨71538, by norm_num⟩, p := 905269, hp := Block71424.hp905269, r := 614689, t := 204253, hrt := by decide, hc1 := Block71424.hc1905269, hpExp := Block71424.hpExp905269, ht := by decide },
  { original := ⟨71539, by norm_num⟩, p := 905299, hp := Block71424.hp905299, r := 574986, t := 795831, hrt := by decide, hc1 := Block71424.hc1905299, hpExp := Block71424.hpExp905299, ht := by decide },
  { original := ⟨71540, by norm_num⟩, p := 905329, hp := Block71424.hp905329, r := 399875, t := 49895, hrt := by decide, hc1 := Block71424.hc1905329, hpExp := Block71424.hpExp905329, ht := by decide },
  { original := ⟨71541, by norm_num⟩, p := 905339, hp := Block71424.hp905339, r := 27326, t := 168516, hrt := by decide, hc1 := Block71424.hc1905339, hpExp := Block71424.hpExp905339, ht := by decide },
  { original := ⟨71542, by norm_num⟩, p := 905339, hp := Block71424.hp905339, r := 284667, t := 651018, hrt := by decide, hc1 := Block71424.hc1905339, hpExp := Block71424.hpExp905339, ht := by decide },
  { original := ⟨71543, by norm_num⟩, p := 905339, hp := Block71424.hp905339, r := 331287, t := 85805, hrt := by decide, hc1 := Block71424.hc1905339, hpExp := Block71424.hpExp905339, ht := by decide },
  { original := ⟨71544, by norm_num⟩, p := 905347, hp := Block71424.hp905347, r := 4860, t := 752004, hrt := by decide, hc1 := Block71424.hc1905347, hpExp := Block71424.hpExp905347, ht := by decide },
  { original := ⟨71545, by norm_num⟩, p := 905381, hp := Block71424.hp905381, r := 416870, t := 866865, hrt := by decide, hc1 := Block71424.hc1905381, hpExp := Block71424.hpExp905381, ht := by decide },
  { original := ⟨71546, by norm_num⟩, p := 905413, hp := Block71424.hp905413, r := 159460, t := 488466, hrt := by decide, hc1 := Block71424.hc1905413, hpExp := Block71424.hpExp905413, ht := by decide },
  { original := ⟨71547, by norm_num⟩, p := 905413, hp := Block71424.hp905413, r := 562759, t := 525616, hrt := by decide, hc1 := Block71424.hc1905413, hpExp := Block71424.hpExp905413, ht := by decide },
  { original := ⟨71548, by norm_num⟩, p := 905413, hp := Block71424.hp905413, r := 601140, t := 796744, hrt := by decide, hc1 := Block71424.hc1905413, hpExp := Block71424.hpExp905413, ht := by decide },
  { original := ⟨71549, by norm_num⟩, p := 905449, hp := Block71424.hp905449, r := 77747, t := 783151, hrt := by decide, hc1 := Block71424.hc1905449, hpExp := Block71424.hpExp905449, ht := by decide },
  { original := ⟨71550, by norm_num⟩, p := 905461, hp := Block71424.hp905461, r := 715735, t := 288884, hrt := by decide, hc1 := Block71424.hc1905461, hpExp := Block71424.hpExp905461, ht := by decide },
  { original := ⟨71551, by norm_num⟩, p := 905477, hp := Block71424.hp905477, r := 837088, t := 378940, hrt := by decide, hc1 := Block71424.hc1905477, hpExp := Block71424.hpExp905477, ht := by decide },
  { original := ⟨71552, by norm_num⟩, p := 905491, hp := Block71424.hp905491, r := 165982, t := 683798, hrt := by decide, hc1 := Block71424.hc1905491, hpExp := Block71424.hpExp905491, ht := by decide },
  { original := ⟨71553, by norm_num⟩, p := 905491, hp := Block71424.hp905491, r := 660273, t := 702275, hrt := by decide, hc1 := Block71424.hc1905491, hpExp := Block71424.hpExp905491, ht := by decide },
  { original := ⟨71554, by norm_num⟩, p := 905491, hp := Block71424.hp905491, r := 803468, t := 424909, hrt := by decide, hc1 := Block71424.hc1905491, hpExp := Block71424.hpExp905491, ht := by decide },
  { original := ⟨71555, by norm_num⟩, p := 905497, hp := Block71424.hp905497, r := 71634, t := 747702, hrt := by decide, hc1 := Block71424.hc1905497, hpExp := Block71424.hpExp905497, ht := by decide },
  { original := ⟨71556, by norm_num⟩, p := 905497, hp := Block71424.hp905497, r := 203328, t := 621356, hrt := by decide, hc1 := Block71424.hc1905497, hpExp := Block71424.hpExp905497, ht := by decide },
  { original := ⟨71557, by norm_num⟩, p := 905497, hp := Block71424.hp905497, r := 467271, t := 441936, hrt := by decide, hc1 := Block71424.hc1905497, hpExp := Block71424.hpExp905497, ht := by decide },
  { original := ⟨71558, by norm_num⟩, p := 905551, hp := Block71424.hp905551, r := 122313, t := 83624, hrt := by decide, hc1 := Block71424.hc1905551, hpExp := Block71424.hpExp905551, ht := by decide },
  { original := ⟨71559, by norm_num⟩, p := 905581, hp := Block71424.hp905581, r := 128728, t := 481881, hrt := by decide, hc1 := Block71424.hc1905581, hpExp := Block71424.hpExp905581, ht := by decide },
  { original := ⟨71560, by norm_num⟩, p := 905581, hp := Block71424.hp905581, r := 220496, t := 332936, hrt := by decide, hc1 := Block71424.hc1905581, hpExp := Block71424.hpExp905581, ht := by decide },
  { original := ⟨71561, by norm_num⟩, p := 905581, hp := Block71424.hp905581, r := 476674, t := 90764, hrt := by decide, hc1 := Block71424.hc1905581, hpExp := Block71424.hpExp905581, ht := by decide },
  { original := ⟨71562, by norm_num⟩, p := 905587, hp := Block71424.hp905587, r := 376632, t := 611405, hrt := by decide, hc1 := Block71424.hc1905587, hpExp := Block71424.hpExp905587, ht := by decide },
  { original := ⟨71563, by norm_num⟩, p := 905599, hp := Block71424.hp905599, r := 583514, t := 456270, hrt := by decide, hc1 := Block71424.hc1905599, hpExp := Block71424.hpExp905599, ht := by decide },
  { original := ⟨71564, by norm_num⟩, p := 905617, hp := Block71424.hp905617, r := 314373, t := 275835, hrt := by decide, hc1 := Block71424.hc1905617, hpExp := Block71424.hpExp905617, ht := by decide },
  { original := ⟨71565, by norm_num⟩, p := 905629, hp := Block71424.hp905629, r := 660287, t := 761067, hrt := by decide, hc1 := Block71424.hc1905629, hpExp := Block71424.hpExp905629, ht := by decide },
  { original := ⟨71566, by norm_num⟩, p := 905647, hp := Block71424.hp905647, r := 270141, t := 599370, hrt := by decide, hc1 := Block71424.hc1905647, hpExp := Block71424.hpExp905647, ht := by decide },
  { original := ⟨71567, by norm_num⟩, p := 905647, hp := Block71424.hp905647, r := 707920, t := 676087, hrt := by decide, hc1 := Block71424.hc1905647, hpExp := Block71424.hpExp905647, ht := by decide },
  { original := ⟨71568, by norm_num⟩, p := 905647, hp := Block71424.hp905647, r := 903787, t := 535837, hrt := by decide, hc1 := Block71424.hc1905647, hpExp := Block71424.hpExp905647, ht := by decide },
  { original := ⟨71569, by norm_num⟩, p := 905651, hp := Block71424.hp905651, r := 165636, t := 673830, hrt := by decide, hc1 := Block71424.hc1905651, hpExp := Block71424.hpExp905651, ht := by decide },
  { original := ⟨71570, by norm_num⟩, p := 905651, hp := Block71424.hp905651, r := 366608, t := 1703, hrt := by decide, hc1 := Block71424.hc1905651, hpExp := Block71424.hpExp905651, ht := by decide },
  { original := ⟨71571, by norm_num⟩, p := 905651, hp := Block71424.hp905651, r := 785900, t := 230118, hrt := by decide, hc1 := Block71424.hc1905651, hpExp := Block71424.hpExp905651, ht := by decide },
  { original := ⟨71572, by norm_num⟩, p := 905659, hp := Block71424.hp905659, r := 750150, t := 774039, hrt := by decide, hc1 := Block71424.hc1905659, hpExp := Block71424.hpExp905659, ht := by decide },
  { original := ⟨71573, by norm_num⟩, p := 905677, hp := Block71424.hp905677, r := 482361, t := 329245, hrt := by decide, hc1 := Block71424.hc1905677, hpExp := Block71424.hpExp905677, ht := by decide },
  { original := ⟨71574, by norm_num⟩, p := 905683, hp := Block71424.hp905683, r := 892916, t := 774220, hrt := by decide, hc1 := Block71424.hc1905683, hpExp := Block71424.hpExp905683, ht := by decide },
  { original := ⟨71575, by norm_num⟩, p := 905687, hp := Block71424.hp905687, r := 10284, t := 700794, hrt := by decide, hc1 := Block71424.hc1905687, hpExp := Block71424.hpExp905687, ht := by decide },
  { original := ⟨71576, by norm_num⟩, p := 905687, hp := Block71424.hp905687, r := 263221, t := 37158, hrt := by decide, hc1 := Block71424.hc1905687, hpExp := Block71424.hpExp905687, ht := by decide },
  { original := ⟨71577, by norm_num⟩, p := 905687, hp := Block71424.hp905687, r := 445342, t := 167735, hrt := by decide, hc1 := Block71424.hc1905687, hpExp := Block71424.hpExp905687, ht := by decide },
  { original := ⟨71578, by norm_num⟩, p := 905693, hp := Block71424.hp905693, r := 428429, t := 139420, hrt := by decide, hc1 := Block71424.hc1905693, hpExp := Block71424.hpExp905693, ht := by decide },
  { original := ⟨71579, by norm_num⟩, p := 905713, hp := Block71424.hp905713, r := 886819, t := 555800, hrt := by decide, hc1 := Block71424.hc1905713, hpExp := Block71424.hpExp905713, ht := by decide },
  { original := ⟨71580, by norm_num⟩, p := 905759, hp := Block71424.hp905759, r := 800571, t := 553127, hrt := by decide, hc1 := Block71424.hc1905759, hpExp := Block71424.hpExp905759, ht := by decide },
  { original := ⟨71581, by norm_num⟩, p := 905761, hp := Block71424.hp905761, r := 856392, t := 882633, hrt := by decide, hc1 := Block71424.hc1905761, hpExp := Block71424.hpExp905761, ht := by decide },
  { original := ⟨71582, by norm_num⟩, p := 905767, hp := Block71424.hp905767, r := 431435, t := 696870, hrt := by decide, hc1 := Block71424.hc1905767, hpExp := Block71424.hpExp905767, ht := by decide },
  { original := ⟨71583, by norm_num⟩, p := 905803, hp := Block71424.hp905803, r := 784033, t := 27712, hrt := by decide, hc1 := Block71424.hc1905803, hpExp := Block71424.hpExp905803, ht := by decide },
  { original := ⟨71584, by norm_num⟩, p := 905819, hp := Block71424.hp905819, r := 338180, t := 22115, hrt := by decide, hc1 := Block71424.hc1905819, hpExp := Block71424.hpExp905819, ht := by decide },
  { original := ⟨71585, by norm_num⟩, p := 905833, hp := Block71424.hp905833, r := 367632, t := 695285, hrt := by decide, hc1 := Block71424.hc1905833, hpExp := Block71424.hpExp905833, ht := by decide },
  { original := ⟨71586, by norm_num⟩, p := 905843, hp := Block71424.hp905843, r := 271749, t := 235582, hrt := by decide, hc1 := Block71424.hc1905843, hpExp := Block71424.hpExp905843, ht := by decide },
  { original := ⟨71587, by norm_num⟩, p := 905897, hp := Block71424.hp905897, r := 47296, t := 664140, hrt := by decide, hc1 := Block71424.hc1905897, hpExp := Block71424.hpExp905897, ht := by decide },
  { original := ⟨71588, by norm_num⟩, p := 905897, hp := Block71424.hp905897, r := 320682, t := 474772, hrt := by decide, hc1 := Block71424.hc1905897, hpExp := Block71424.hpExp905897, ht := by decide },
  { original := ⟨71589, by norm_num⟩, p := 905897, hp := Block71424.hp905897, r := 474191, t := 672882, hrt := by decide, hc1 := Block71424.hc1905897, hpExp := Block71424.hpExp905897, ht := by decide },
  { original := ⟨71590, by norm_num⟩, p := 905909, hp := Block71424.hp905909, r := 453382, t := 377195, hrt := by decide, hc1 := Block71424.hc1905909, hpExp := Block71424.hpExp905909, ht := by decide },
  { original := ⟨71591, by norm_num⟩, p := 905917, hp := Block71424.hp905917, r := 290703, t := 592270, hrt := by decide, hc1 := Block71424.hc1905917, hpExp := Block71424.hpExp905917, ht := by decide },
  { original := ⟨71592, by norm_num⟩, p := 905923, hp := Block71424.hp905923, r := 560937, t := 254305, hrt := by decide, hc1 := Block71424.hc1905923, hpExp := Block71424.hpExp905923, ht := by decide },
  { original := ⟨71593, by norm_num⟩, p := 905951, hp := Block71424.hp905951, r := 845838, t := 435013, hrt := by decide, hc1 := Block71424.hc1905951, hpExp := Block71424.hpExp905951, ht := by decide },
  { original := ⟨71594, by norm_num⟩, p := 905959, hp := Block71424.hp905959, r := 517687, t := 36248, hrt := by decide, hc1 := Block71424.hc1905959, hpExp := Block71424.hpExp905959, ht := by decide },
  { original := ⟨71595, by norm_num⟩, p := 905963, hp := Block71424.hp905963, r := 667707, t := 96650, hrt := by decide, hc1 := Block71424.hc1905963, hpExp := Block71424.hpExp905963, ht := by decide },
  { original := ⟨71596, by norm_num⟩, p := 906011, hp := Block71424.hp906011, r := 354135, t := 776860, hrt := by decide, hc1 := Block71424.hc1906011, hpExp := Block71424.hpExp906011, ht := by decide },
  { original := ⟨71597, by norm_num⟩, p := 906013, hp := Block71424.hp906013, r := 88307, t := 675364, hrt := by decide, hc1 := Block71424.hc1906013, hpExp := Block71424.hpExp906013, ht := by decide },
  { original := ⟨71598, by norm_num⟩, p := 906013, hp := Block71424.hp906013, r := 145190, t := 337569, hrt := by decide, hc1 := Block71424.hc1906013, hpExp := Block71424.hpExp906013, ht := by decide },
  { original := ⟨71599, by norm_num⟩, p := 906013, hp := Block71424.hp906013, r := 271687, t := 799093, hrt := by decide, hc1 := Block71424.hc1906013, hpExp := Block71424.hpExp906013, ht := by decide },
  { original := ⟨71600, by norm_num⟩, p := 906023, hp := Block71424.hp906023, r := 124676, t := 255610, hrt := by decide, hc1 := Block71424.hc1906023, hpExp := Block71424.hpExp906023, ht := by decide },
  { original := ⟨71601, by norm_num⟩, p := 906023, hp := Block71424.hp906023, r := 161404, t := 522733, hrt := by decide, hc1 := Block71424.hc1906023, hpExp := Block71424.hpExp906023, ht := by decide },
  { original := ⟨71602, by norm_num⟩, p := 906023, hp := Block71424.hp906023, r := 368881, t := 127680, hrt := by decide, hc1 := Block71424.hc1906023, hpExp := Block71424.hpExp906023, ht := by decide },
  { original := ⟨71603, by norm_num⟩, p := 906029, hp := Block71424.hp906029, r := 493415, t := 482846, hrt := by decide, hc1 := Block71424.hc1906029, hpExp := Block71424.hpExp906029, ht := by decide },
  { original := ⟨71604, by norm_num⟩, p := 906043, hp := Block71424.hp906043, r := 362901, t := 165223, hrt := by decide, hc1 := Block71424.hc1906043, hpExp := Block71424.hpExp906043, ht := by decide },
  { original := ⟨71605, by norm_num⟩, p := 906089, hp := Block71424.hp906089, r := 184123, t := 183334, hrt := by decide, hc1 := Block71424.hc1906089, hpExp := Block71424.hpExp906089, ht := by decide },
  { original := ⟨71606, by norm_num⟩, p := 906089, hp := Block71424.hp906089, r := 241937, t := 704942, hrt := by decide, hc1 := Block71424.hc1906089, hpExp := Block71424.hpExp906089, ht := by decide },
  { original := ⟨71607, by norm_num⟩, p := 906089, hp := Block71424.hp906089, r := 473575, t := 17813, hrt := by decide, hc1 := Block71424.hc1906089, hpExp := Block71424.hpExp906089, ht := by decide },
  { original := ⟨71608, by norm_num⟩, p := 906107, hp := Block71424.hp906107, r := 418132, t := 146421, hrt := by decide, hc1 := Block71424.hc1906107, hpExp := Block71424.hpExp906107, ht := by decide },
  { original := ⟨71609, by norm_num⟩, p := 906119, hp := Block71424.hp906119, r := 270261, t := 503017, hrt := by decide, hc1 := Block71424.hc1906119, hpExp := Block71424.hpExp906119, ht := by decide },
  { original := ⟨71610, by norm_num⟩, p := 906133, hp := Block71424.hp906133, r := 326516, t := 66125, hrt := by decide, hc1 := Block71424.hc1906133, hpExp := Block71424.hpExp906133, ht := by decide },
  { original := ⟨71611, by norm_num⟩, p := 906179, hp := Block71424.hp906179, r := 820931, t := 619746, hrt := by decide, hc1 := Block71424.hc1906179, hpExp := Block71424.hpExp906179, ht := by decide },
  { original := ⟨71612, by norm_num⟩, p := 906187, hp := Block71424.hp906187, r := 66195, t := 724084, hrt := by decide, hc1 := Block71424.hc1906187, hpExp := Block71424.hpExp906187, ht := by decide },
  { original := ⟨71613, by norm_num⟩, p := 906197, hp := Block71424.hp906197, r := 166702, t := 821691, hrt := by decide, hc1 := Block71424.hc1906197, hpExp := Block71424.hpExp906197, ht := by decide },
  { original := ⟨71614, by norm_num⟩, p := 906197, hp := Block71424.hp906197, r := 308960, t := 382992, hrt := by decide, hc1 := Block71424.hc1906197, hpExp := Block71424.hpExp906197, ht := by decide },
  { original := ⟨71615, by norm_num⟩, p := 906197, hp := Block71424.hp906197, r := 904911, t := 607711, hrt := by decide, hc1 := Block71424.hc1906197, hpExp := Block71424.hpExp906197, ht := by decide },
  { original := ⟨71616, by norm_num⟩, p := 906229, hp := Block71424.hp906229, r := 31262, t := 84848, hrt := by decide, hc1 := Block71424.hc1906229, hpExp := Block71424.hpExp906229, ht := by decide },
  { original := ⟨71617, by norm_num⟩, p := 906233, hp := Block71424.hp906233, r := 484071, t := 260649, hrt := by decide, hc1 := Block71424.hc1906233, hpExp := Block71424.hpExp906233, ht := by decide },
  { original := ⟨71618, by norm_num⟩, p := 906259, hp := Block71424.hp906259, r := 94637, t := 395280, hrt := by decide, hc1 := Block71424.hc1906259, hpExp := Block71424.hpExp906259, ht := by decide },
  { original := ⟨71619, by norm_num⟩, p := 906293, hp := Block71424.hp906293, r := 881561, t := 683643, hrt := by decide, hc1 := Block71424.hc1906293, hpExp := Block71424.hpExp906293, ht := by decide },
  { original := ⟨71620, by norm_num⟩, p := 906317, hp := Block71424.hp906317, r := 19326, t := 820652, hrt := by decide, hc1 := Block71424.hc1906317, hpExp := Block71424.hpExp906317, ht := by decide },
  { original := ⟨71621, by norm_num⟩, p := 906317, hp := Block71424.hp906317, r := 135370, t := 60641, hrt := by decide, hc1 := Block71424.hc1906317, hpExp := Block71424.hpExp906317, ht := by decide },
  { original := ⟨71622, by norm_num⟩, p := 906317, hp := Block71424.hp906317, r := 138527, t := 25024, hrt := by decide, hc1 := Block71424.hc1906317, hpExp := Block71424.hpExp906317, ht := by decide },
  { original := ⟨71623, by norm_num⟩, p := 906329, hp := Block71424.hp906329, r := 882555, t := 275428, hrt := by decide, hc1 := Block71424.hc1906329, hpExp := Block71424.hpExp906329, ht := by decide },
  { original := ⟨71624, by norm_num⟩, p := 906331, hp := Block71424.hp906331, r := 239450, t := 751029, hrt := by decide, hc1 := Block71424.hc1906331, hpExp := Block71424.hpExp906331, ht := by decide },
  { original := ⟨71625, by norm_num⟩, p := 906331, hp := Block71424.hp906331, r := 310546, t := 253692, hrt := by decide, hc1 := Block71424.hc1906331, hpExp := Block71424.hpExp906331, ht := by decide },
  { original := ⟨71626, by norm_num⟩, p := 906331, hp := Block71424.hp906331, r := 798375, t := 807941, hrt := by decide, hc1 := Block71424.hc1906331, hpExp := Block71424.hpExp906331, ht := by decide },
  { original := ⟨71627, by norm_num⟩, p := 906343, hp := Block71424.hp906343, r := 847769, t := 11972, hrt := by decide, hc1 := Block71424.hc1906343, hpExp := Block71424.hpExp906343, ht := by decide },
  { original := ⟨71628, by norm_num⟩, p := 906377, hp := Block71424.hp906377, r := 898062, t := 394343, hrt := by decide, hc1 := Block71424.hc1906377, hpExp := Block71424.hpExp906377, ht := by decide },
  { original := ⟨71629, by norm_num⟩, p := 906391, hp := Block71424.hp906391, r := 239733, t := 286518, hrt := by decide, hc1 := Block71424.hc1906391, hpExp := Block71424.hpExp906391, ht := by decide },
  { original := ⟨71630, by norm_num⟩, p := 906403, hp := Block71424.hp906403, r := 847634, t := 701831, hrt := by decide, hc1 := Block71424.hc1906403, hpExp := Block71424.hpExp906403, ht := by decide },
  { original := ⟨71631, by norm_num⟩, p := 906421, hp := Block71424.hp906421, r := 84586, t := 250661, hrt := by decide, hc1 := Block71424.hc1906421, hpExp := Block71424.hpExp906421, ht := by decide },
  { original := ⟨71632, by norm_num⟩, p := 906427, hp := Block71424.hp906427, r := 124049, t := 664149, hrt := by decide, hc1 := Block71424.hc1906427, hpExp := Block71424.hpExp906427, ht := by decide },
  { original := ⟨71633, by norm_num⟩, p := 906461, hp := Block71424.hp906461, r := 450608, t := 593406, hrt := by decide, hc1 := Block71424.hc1906461, hpExp := Block71424.hpExp906461, ht := by decide },
  { original := ⟨71634, by norm_num⟩, p := 906473, hp := Block71424.hp906473, r := 739397, t := 449447, hrt := by decide, hc1 := Block71424.hc1906473, hpExp := Block71424.hpExp906473, ht := by decide },
  { original := ⟨71635, by norm_num⟩, p := 906481, hp := Block71424.hp906481, r := 530220, t := 707722, hrt := by decide, hc1 := Block71424.hc1906481, hpExp := Block71424.hpExp906481, ht := by decide },
  { original := ⟨71636, by norm_num⟩, p := 906487, hp := Block71424.hp906487, r := 335293, t := 411231, hrt := by decide, hc1 := Block71424.hc1906487, hpExp := Block71424.hpExp906487, ht := by decide },
  { original := ⟨71637, by norm_num⟩, p := 906497, hp := Block71424.hp906497, r := 778424, t := 287232, hrt := by decide, hc1 := Block71424.hc1906497, hpExp := Block71424.hpExp906497, ht := by decide },
  { original := ⟨71638, by norm_num⟩, p := 906523, hp := Block71424.hp906523, r := 163623, t := 373609, hrt := by decide, hc1 := Block71424.hc1906523, hpExp := Block71424.hpExp906523, ht := by decide },
  { original := ⟨71639, by norm_num⟩, p := 906523, hp := Block71424.hp906523, r := 219554, t := 500134, hrt := by decide, hc1 := Block71424.hc1906523, hpExp := Block71424.hpExp906523, ht := by decide },
  { original := ⟨71640, by norm_num⟩, p := 906523, hp := Block71424.hp906523, r := 745470, t := 32780, hrt := by decide, hc1 := Block71424.hc1906523, hpExp := Block71424.hpExp906523, ht := by decide },
  { original := ⟨71641, by norm_num⟩, p := 906541, hp := Block71424.hp906541, r := 21423, t := 302053, hrt := by decide, hc1 := Block71424.hc1906541, hpExp := Block71424.hpExp906541, ht := by decide },
  { original := ⟨71642, by norm_num⟩, p := 906541, hp := Block71424.hp906541, r := 450642, t := 5122, hrt := by decide, hc1 := Block71424.hc1906541, hpExp := Block71424.hpExp906541, ht := by decide },
  { original := ⟨71643, by norm_num⟩, p := 906541, hp := Block71424.hp906541, r := 774633, t := 599366, hrt := by decide, hc1 := Block71424.hc1906541, hpExp := Block71424.hpExp906541, ht := by decide },
  { original := ⟨71644, by norm_num⟩, p := 906557, hp := Block71424.hp906557, r := 356642, t := 285453, hrt := by decide, hc1 := Block71424.hc1906557, hpExp := Block71424.hpExp906557, ht := by decide },
  { original := ⟨71645, by norm_num⟩, p := 906557, hp := Block71424.hp906557, r := 601002, t := 687744, hrt := by decide, hc1 := Block71424.hc1906557, hpExp := Block71424.hpExp906557, ht := by decide },
  { original := ⟨71646, by norm_num⟩, p := 906557, hp := Block71424.hp906557, r := 676739, t := 839917, hrt := by decide, hc1 := Block71424.hc1906557, hpExp := Block71424.hpExp906557, ht := by decide },
  { original := ⟨71647, by norm_num⟩, p := 906601, hp := Block71424.hp906601, r := 593776, t := 303710, hrt := by decide, hc1 := Block71424.hc1906601, hpExp := Block71424.hpExp906601, ht := by decide },
  { original := ⟨71648, by norm_num⟩, p := 906613, hp := Block71424.hp906613, r := 326036, t := 527548, hrt := by decide, hc1 := Block71424.hc1906613, hpExp := Block71424.hpExp906613, ht := by decide },
  { original := ⟨71649, by norm_num⟩, p := 906641, hp := Block71424.hp906641, r := 863790, t := 79007, hrt := by decide, hc1 := Block71424.hc1906641, hpExp := Block71424.hpExp906641, ht := by decide },
  { original := ⟨71650, by norm_num⟩, p := 906649, hp := Block71424.hp906649, r := 63464, t := 785869, hrt := by decide, hc1 := Block71424.hc1906649, hpExp := Block71424.hpExp906649, ht := by decide },
  { original := ⟨71651, by norm_num⟩, p := 906649, hp := Block71424.hp906649, r := 163910, t := 486089, hrt := by decide, hc1 := Block71424.hc1906649, hpExp := Block71424.hpExp906649, ht := by decide },
  { original := ⟨71652, by norm_num⟩, p := 906649, hp := Block71424.hp906649, r := 534617, t := 541340, hrt := by decide, hc1 := Block71424.hc1906649, hpExp := Block71424.hpExp906649, ht := by decide },
  { original := ⟨71653, by norm_num⟩, p := 906673, hp := Block71424.hp906673, r := 676073, t := 489696, hrt := by decide, hc1 := Block71424.hc1906673, hpExp := Block71424.hpExp906673, ht := by decide },
  { original := ⟨71654, by norm_num⟩, p := 906679, hp := Block71424.hp906679, r := 849640, t := 597532, hrt := by decide, hc1 := Block71424.hc1906679, hpExp := Block71424.hpExp906679, ht := by decide },
  { original := ⟨71655, by norm_num⟩, p := 906701, hp := Block71424.hp906701, r := 36379, t := 453344, hrt := by decide, hc1 := Block71424.hc1906701, hpExp := Block71424.hpExp906701, ht := by decide },
  { original := ⟨71656, by norm_num⟩, p := 906707, hp := Block71424.hp906707, r := 788234, t := 425852, hrt := by decide, hc1 := Block71424.hc1906707, hpExp := Block71424.hpExp906707, ht := by decide },
  { original := ⟨71657, by norm_num⟩, p := 906713, hp := Block71424.hp906713, r := 155759, t := 427405, hrt := by decide, hc1 := Block71424.hc1906713, hpExp := Block71424.hpExp906713, ht := by decide },
  { original := ⟨71658, by norm_num⟩, p := 906749, hp := Block71424.hp906749, r := 250415, t := 83831, hrt := by decide, hc1 := Block71424.hc1906749, hpExp := Block71424.hpExp906749, ht := by decide },
  { original := ⟨71659, by norm_num⟩, p := 906757, hp := Block71424.hp906757, r := 77576, t := 43879, hrt := by decide, hc1 := Block71424.hc1906757, hpExp := Block71424.hpExp906757, ht := by decide },
  { original := ⟨71660, by norm_num⟩, p := 906757, hp := Block71424.hp906757, r := 514519, t := 320957, hrt := by decide, hc1 := Block71424.hc1906757, hpExp := Block71424.hpExp906757, ht := by decide },
  { original := ⟨71661, by norm_num⟩, p := 906757, hp := Block71424.hp906757, r := 664098, t := 541921, hrt := by decide, hc1 := Block71424.hc1906757, hpExp := Block71424.hpExp906757, ht := by decide },
  { original := ⟨71662, by norm_num⟩, p := 906779, hp := Block71424.hp906779, r := 819956, t := 778966, hrt := by decide, hc1 := Block71424.hc1906779, hpExp := Block71424.hpExp906779, ht := by decide },
  { original := ⟨71663, by norm_num⟩, p := 906793, hp := Block71424.hp906793, r := 56758, t := 349085, hrt := by decide, hc1 := Block71424.hc1906793, hpExp := Block71424.hpExp906793, ht := by decide },
  { original := ⟨71664, by norm_num⟩, p := 906817, hp := Block71424.hp906817, r := 692159, t := 491098, hrt := by decide, hc1 := Block71424.hc1906817, hpExp := Block71424.hpExp906817, ht := by decide },
  { original := ⟨71665, by norm_num⟩, p := 906869, hp := Block71424.hp906869, r := 190730, t := 232702, hrt := by decide, hc1 := Block71424.hc1906869, hpExp := Block71424.hpExp906869, ht := by decide },
  { original := ⟨71666, by norm_num⟩, p := 906869, hp := Block71424.hp906869, r := 286790, t := 57158, hrt := by decide, hc1 := Block71424.hc1906869, hpExp := Block71424.hpExp906869, ht := by decide },
  { original := ⟨71667, by norm_num⟩, p := 906869, hp := Block71424.hp906869, r := 388860, t := 617009, hrt := by decide, hc1 := Block71424.hc1906869, hpExp := Block71424.hpExp906869, ht := by decide },
  { original := ⟨71668, by norm_num⟩, p := 906881, hp := Block71424.hp906881, r := 477209, t := 416105, hrt := by decide, hc1 := Block71424.hc1906881, hpExp := Block71424.hpExp906881, ht := by decide },
  { original := ⟨71669, by norm_num⟩, p := 906901, hp := Block71424.hp906901, r := 819250, t := 584033, hrt := by decide, hc1 := Block71424.hc1906901, hpExp := Block71424.hpExp906901, ht := by decide },
  { original := ⟨71670, by norm_num⟩, p := 906911, hp := Block71424.hp906911, r := 35428, t := 893582, hrt := by decide, hc1 := Block71424.hc1906911, hpExp := Block71424.hpExp906911, ht := by decide },
  { original := ⟨71671, by norm_num⟩, p := 906929, hp := Block71424.hp906929, r := 687122, t := 844252, hrt := by decide, hc1 := Block71424.hc1906929, hpExp := Block71424.hpExp906929, ht := by decide },
  { original := ⟨71672, by norm_num⟩, p := 906949, hp := Block71424.hp906949, r := 21513, t := 566959, hrt := by decide, hc1 := Block71424.hc1906949, hpExp := Block71424.hpExp906949, ht := by decide },
  { original := ⟨71673, by norm_num⟩, p := 906949, hp := Block71424.hp906949, r := 639444, t := 491006, hrt := by decide, hc1 := Block71424.hc1906949, hpExp := Block71424.hpExp906949, ht := by decide },
  { original := ⟨71674, by norm_num⟩, p := 906949, hp := Block71424.hp906949, r := 783039, t := 755933, hrt := by decide, hc1 := Block71424.hc1906949, hpExp := Block71424.hpExp906949, ht := by decide },
  { original := ⟨71675, by norm_num⟩, p := 906973, hp := Block71424.hp906973, r := 7634, t := 357062, hrt := by decide, hc1 := Block71424.hc1906973, hpExp := Block71424.hpExp906973, ht := by decide },
  { original := ⟨71676, by norm_num⟩, p := 906973, hp := Block71424.hp906973, r := 306925, t := 332776, hrt := by decide, hc1 := Block71424.hc1906973, hpExp := Block71424.hpExp906973, ht := by decide },
  { original := ⟨71677, by norm_num⟩, p := 906973, hp := Block71424.hp906973, r := 892549, t := 217135, hrt := by decide, hc1 := Block71424.hc1906973, hpExp := Block71424.hpExp906973, ht := by decide },
  { original := ⟨71678, by norm_num⟩, p := 907021, hp := Block71424.hp907021, r := 568970, t := 497964, hrt := by decide, hc1 := Block71424.hc1907021, hpExp := Block71424.hpExp907021, ht := by decide },
  { original := ⟨71679, by norm_num⟩, p := 907073, hp := Block71424.hp907073, r := 14711, t := 40866, hrt := by decide, hc1 := Block71424.hc1907073, hpExp := Block71424.hpExp907073, ht := by decide },
  { original := ⟨71680, by norm_num⟩, p := 907073, hp := Block71424.hp907073, r := 375375, t := 760249, hrt := by decide, hc1 := Block71424.hc1907073, hpExp := Block71424.hpExp907073, ht := by decide },
  { original := ⟨71681, by norm_num⟩, p := 907073, hp := Block71424.hp907073, r := 621591, t := 105958, hrt := by decide, hc1 := Block71424.hc1907073, hpExp := Block71424.hpExp907073, ht := by decide },
  { original := ⟨71682, by norm_num⟩, p := 907099, hp := Block71424.hp907099, r := 467877, t := 354867, hrt := by decide, hc1 := Block71424.hc1907099, hpExp := Block71424.hpExp907099, ht := by decide },
  { original := ⟨71683, by norm_num⟩, p := 907111, hp := Block71424.hp907111, r := 616176, t := 701105, hrt := by decide, hc1 := Block71424.hc1907111, hpExp := Block71424.hpExp907111, ht := by decide },
  { original := ⟨71684, by norm_num⟩, p := 907139, hp := Block71424.hp907139, r := 401766, t := 618989, hrt := by decide, hc1 := Block71424.hc1907139, hpExp := Block71424.hpExp907139, ht := by decide },
  { original := ⟨71685, by norm_num⟩, p := 907163, hp := Block71424.hp907163, r := 718162, t := 107537, hrt := by decide, hc1 := Block71424.hc1907163, hpExp := Block71424.hpExp907163, ht := by decide },
  { original := ⟨71686, by norm_num⟩, p := 907163, hp := Block71424.hp907163, r := 807962, t := 582695, hrt := by decide, hc1 := Block71424.hc1907163, hpExp := Block71424.hpExp907163, ht := by decide },
  { original := ⟨71687, by norm_num⟩, p := 907163, hp := Block71424.hp907163, r := 848053, t := 216931, hrt := by decide, hc1 := Block71424.hc1907163, hpExp := Block71424.hpExp907163, ht := by decide },
  { original := ⟨71688, by norm_num⟩, p := 907183, hp := Block71424.hp907183, r := 214564, t := 588045, hrt := by decide, hc1 := Block71424.hc1907183, hpExp := Block71424.hpExp907183, ht := by decide },
  { original := ⟨71689, by norm_num⟩, p := 907183, hp := Block71424.hp907183, r := 398443, t := 258872, hrt := by decide, hc1 := Block71424.hc1907183, hpExp := Block71424.hpExp907183, ht := by decide },
  { original := ⟨71690, by norm_num⟩, p := 907183, hp := Block71424.hp907183, r := 666814, t := 60266, hrt := by decide, hc1 := Block71424.hc1907183, hpExp := Block71424.hpExp907183, ht := by decide },
  { original := ⟨71691, by norm_num⟩, p := 907199, hp := Block71424.hp907199, r := 545348, t := 18043, hrt := by decide, hc1 := Block71424.hc1907199, hpExp := Block71424.hpExp907199, ht := by decide },
  { original := ⟨71692, by norm_num⟩, p := 907211, hp := Block71424.hp907211, r := 188113, t := 285154, hrt := by decide, hc1 := Block71424.hc1907211, hpExp := Block71424.hpExp907211, ht := by decide },
  { original := ⟨71693, by norm_num⟩, p := 907213, hp := Block71424.hp907213, r := 345819, t := 292325, hrt := by decide, hc1 := Block71424.hc1907213, hpExp := Block71424.hpExp907213, ht := by decide },
  { original := ⟨71694, by norm_num⟩, p := 907217, hp := Block71424.hp907217, r := 93862, t := 684772, hrt := by decide, hc1 := Block71424.hc1907217, hpExp := Block71424.hpExp907217, ht := by decide },
  { original := ⟨71695, by norm_num⟩, p := 907217, hp := Block71424.hp907217, r := 309538, t := 58346, hrt := by decide, hc1 := Block71424.hc1907217, hpExp := Block71424.hpExp907217, ht := by decide },
  { original := ⟨71696, by norm_num⟩, p := 907217, hp := Block71424.hp907217, r := 810979, t := 164099, hrt := by decide, hc1 := Block71424.hc1907217, hpExp := Block71424.hpExp907217, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime71424 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert71424 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert71424_original : CertSeq 71424 cert71424 := by intro i; fin_cases i <;> rfl

theorem cert71424_rawRoot (i : Fin 256) : rawEval (cert71424 i).p (cert71424 i).r = 0 := by
  exact cert_rawRoot (cert71424 i)

@[simp] theorem prime71424_absNorm (i : Fin 256) :
    (prime71424 i).asIdeal.absNorm = (cert71424 i).p := by
  simp [prime71424]

@[simp] theorem prime71424_inertiaDeg (i : Fin 256) :
    (prime71424 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime71424]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert71424_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert71424_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime71424_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime71424_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
