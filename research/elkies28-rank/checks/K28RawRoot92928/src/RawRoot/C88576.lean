import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block88576
theorem hp1141813 : Nat.Prime 1141813 := by norm_num
theorem hc11141813 : (K28Cubic.c1 : ZMod 1141813) ≠ 0 := by decide
theorem hpExp1141813 : ¬ 1141813 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1141813 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1141837 : Nat.Prime 1141837 := by norm_num
theorem hc11141837 : (K28Cubic.c1 : ZMod 1141837) ≠ 0 := by decide
theorem hpExp1141837 : ¬ 1141837 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1141837 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1141853 : Nat.Prime 1141853 := by norm_num
theorem hc11141853 : (K28Cubic.c1 : ZMod 1141853) ≠ 0 := by decide
theorem hpExp1141853 : ¬ 1141853 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1141853 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1141867 : Nat.Prime 1141867 := by norm_num
theorem hc11141867 : (K28Cubic.c1 : ZMod 1141867) ≠ 0 := by decide
theorem hpExp1141867 : ¬ 1141867 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1141867 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1141871 : Nat.Prime 1141871 := by norm_num
theorem hc11141871 : (K28Cubic.c1 : ZMod 1141871) ≠ 0 := by decide
theorem hpExp1141871 : ¬ 1141871 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1141871 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1141909 : Nat.Prime 1141909 := by norm_num
theorem hc11141909 : (K28Cubic.c1 : ZMod 1141909) ≠ 0 := by decide
theorem hpExp1141909 : ¬ 1141909 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1141909 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1141963 : Nat.Prime 1141963 := by norm_num
theorem hc11141963 : (K28Cubic.c1 : ZMod 1141963) ≠ 0 := by decide
theorem hpExp1141963 : ¬ 1141963 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1141963 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1141969 : Nat.Prime 1141969 := by norm_num
theorem hc11141969 : (K28Cubic.c1 : ZMod 1141969) ≠ 0 := by decide
theorem hpExp1141969 : ¬ 1141969 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1141969 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1141999 : Nat.Prime 1141999 := by norm_num
theorem hc11141999 : (K28Cubic.c1 : ZMod 1141999) ≠ 0 := by decide
theorem hpExp1141999 : ¬ 1141999 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1141999 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1142003 : Nat.Prime 1142003 := by norm_num
theorem hc11142003 : (K28Cubic.c1 : ZMod 1142003) ≠ 0 := by decide
theorem hpExp1142003 : ¬ 1142003 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1142003 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1142017 : Nat.Prime 1142017 := by norm_num
theorem hc11142017 : (K28Cubic.c1 : ZMod 1142017) ≠ 0 := by decide
theorem hpExp1142017 : ¬ 1142017 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1142017 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1142069 : Nat.Prime 1142069 := by norm_num
theorem hc11142069 : (K28Cubic.c1 : ZMod 1142069) ≠ 0 := by decide
theorem hpExp1142069 : ¬ 1142069 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1142069 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1142083 : Nat.Prime 1142083 := by norm_num
theorem hc11142083 : (K28Cubic.c1 : ZMod 1142083) ≠ 0 := by decide
theorem hpExp1142083 : ¬ 1142083 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1142083 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1142129 : Nat.Prime 1142129 := by norm_num
theorem hc11142129 : (K28Cubic.c1 : ZMod 1142129) ≠ 0 := by decide
theorem hpExp1142129 : ¬ 1142129 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1142129 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1142159 : Nat.Prime 1142159 := by norm_num
theorem hc11142159 : (K28Cubic.c1 : ZMod 1142159) ≠ 0 := by decide
theorem hpExp1142159 : ¬ 1142159 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1142159 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1142161 : Nat.Prime 1142161 := by norm_num
theorem hc11142161 : (K28Cubic.c1 : ZMod 1142161) ≠ 0 := by decide
theorem hpExp1142161 : ¬ 1142161 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1142161 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1142191 : Nat.Prime 1142191 := by norm_num
theorem hc11142191 : (K28Cubic.c1 : ZMod 1142191) ≠ 0 := by decide
theorem hpExp1142191 : ¬ 1142191 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1142191 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1142201 : Nat.Prime 1142201 := by norm_num
theorem hc11142201 : (K28Cubic.c1 : ZMod 1142201) ≠ 0 := by decide
theorem hpExp1142201 : ¬ 1142201 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1142201 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1142243 : Nat.Prime 1142243 := by norm_num
theorem hc11142243 : (K28Cubic.c1 : ZMod 1142243) ≠ 0 := by decide
theorem hpExp1142243 : ¬ 1142243 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1142243 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1142269 : Nat.Prime 1142269 := by norm_num
theorem hc11142269 : (K28Cubic.c1 : ZMod 1142269) ≠ 0 := by decide
theorem hpExp1142269 : ¬ 1142269 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1142269 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1142287 : Nat.Prime 1142287 := by norm_num
theorem hc11142287 : (K28Cubic.c1 : ZMod 1142287) ≠ 0 := by decide
theorem hpExp1142287 : ¬ 1142287 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1142287 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1142311 : Nat.Prime 1142311 := by norm_num
theorem hc11142311 : (K28Cubic.c1 : ZMod 1142311) ≠ 0 := by decide
theorem hpExp1142311 : ¬ 1142311 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1142311 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1142321 : Nat.Prime 1142321 := by norm_num
theorem hc11142321 : (K28Cubic.c1 : ZMod 1142321) ≠ 0 := by decide
theorem hpExp1142321 : ¬ 1142321 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1142321 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1142333 : Nat.Prime 1142333 := by norm_num
theorem hc11142333 : (K28Cubic.c1 : ZMod 1142333) ≠ 0 := by decide
theorem hpExp1142333 : ¬ 1142333 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1142333 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1142357 : Nat.Prime 1142357 := by norm_num
theorem hc11142357 : (K28Cubic.c1 : ZMod 1142357) ≠ 0 := by decide
theorem hpExp1142357 : ¬ 1142357 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1142357 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1142359 : Nat.Prime 1142359 := by norm_num
theorem hc11142359 : (K28Cubic.c1 : ZMod 1142359) ≠ 0 := by decide
theorem hpExp1142359 : ¬ 1142359 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1142359 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1142363 : Nat.Prime 1142363 := by norm_num
theorem hc11142363 : (K28Cubic.c1 : ZMod 1142363) ≠ 0 := by decide
theorem hpExp1142363 : ¬ 1142363 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1142363 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1142389 : Nat.Prime 1142389 := by norm_num
theorem hc11142389 : (K28Cubic.c1 : ZMod 1142389) ≠ 0 := by decide
theorem hpExp1142389 : ¬ 1142389 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1142389 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1142473 : Nat.Prime 1142473 := by norm_num
theorem hc11142473 : (K28Cubic.c1 : ZMod 1142473) ≠ 0 := by decide
theorem hpExp1142473 : ¬ 1142473 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1142473 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1142483 : Nat.Prime 1142483 := by norm_num
theorem hc11142483 : (K28Cubic.c1 : ZMod 1142483) ≠ 0 := by decide
theorem hpExp1142483 : ¬ 1142483 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1142483 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1142503 : Nat.Prime 1142503 := by norm_num
theorem hc11142503 : (K28Cubic.c1 : ZMod 1142503) ≠ 0 := by decide
theorem hpExp1142503 : ¬ 1142503 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1142503 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1142507 : Nat.Prime 1142507 := by norm_num
theorem hc11142507 : (K28Cubic.c1 : ZMod 1142507) ≠ 0 := by decide
theorem hpExp1142507 : ¬ 1142507 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1142507 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1142509 : Nat.Prime 1142509 := by norm_num
theorem hc11142509 : (K28Cubic.c1 : ZMod 1142509) ≠ 0 := by decide
theorem hpExp1142509 : ¬ 1142509 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1142509 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1142539 : Nat.Prime 1142539 := by norm_num
theorem hc11142539 : (K28Cubic.c1 : ZMod 1142539) ≠ 0 := by decide
theorem hpExp1142539 : ¬ 1142539 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1142539 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1142549 : Nat.Prime 1142549 := by norm_num
theorem hc11142549 : (K28Cubic.c1 : ZMod 1142549) ≠ 0 := by decide
theorem hpExp1142549 : ¬ 1142549 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1142549 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1142569 : Nat.Prime 1142569 := by norm_num
theorem hc11142569 : (K28Cubic.c1 : ZMod 1142569) ≠ 0 := by decide
theorem hpExp1142569 : ¬ 1142569 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1142569 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1142633 : Nat.Prime 1142633 := by norm_num
theorem hc11142633 : (K28Cubic.c1 : ZMod 1142633) ≠ 0 := by decide
theorem hpExp1142633 : ¬ 1142633 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1142633 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1142677 : Nat.Prime 1142677 := by norm_num
theorem hc11142677 : (K28Cubic.c1 : ZMod 1142677) ≠ 0 := by decide
theorem hpExp1142677 : ¬ 1142677 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1142677 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1142693 : Nat.Prime 1142693 := by norm_num
theorem hc11142693 : (K28Cubic.c1 : ZMod 1142693) ≠ 0 := by decide
theorem hpExp1142693 : ¬ 1142693 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1142693 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1142737 : Nat.Prime 1142737 := by norm_num
theorem hc11142737 : (K28Cubic.c1 : ZMod 1142737) ≠ 0 := by decide
theorem hpExp1142737 : ¬ 1142737 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1142737 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1142783 : Nat.Prime 1142783 := by norm_num
theorem hc11142783 : (K28Cubic.c1 : ZMod 1142783) ≠ 0 := by decide
theorem hpExp1142783 : ¬ 1142783 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1142783 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1142809 : Nat.Prime 1142809 := by norm_num
theorem hc11142809 : (K28Cubic.c1 : ZMod 1142809) ≠ 0 := by decide
theorem hpExp1142809 : ¬ 1142809 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1142809 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1142833 : Nat.Prime 1142833 := by norm_num
theorem hc11142833 : (K28Cubic.c1 : ZMod 1142833) ≠ 0 := by decide
theorem hpExp1142833 : ¬ 1142833 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1142833 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1142851 : Nat.Prime 1142851 := by norm_num
theorem hc11142851 : (K28Cubic.c1 : ZMod 1142851) ≠ 0 := by decide
theorem hpExp1142851 : ¬ 1142851 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1142851 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1142881 : Nat.Prime 1142881 := by norm_num
theorem hc11142881 : (K28Cubic.c1 : ZMod 1142881) ≠ 0 := by decide
theorem hpExp1142881 : ¬ 1142881 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1142881 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1142891 : Nat.Prime 1142891 := by norm_num
theorem hc11142891 : (K28Cubic.c1 : ZMod 1142891) ≠ 0 := by decide
theorem hpExp1142891 : ¬ 1142891 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1142891 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1142909 : Nat.Prime 1142909 := by norm_num
theorem hc11142909 : (K28Cubic.c1 : ZMod 1142909) ≠ 0 := by decide
theorem hpExp1142909 : ¬ 1142909 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1142909 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1142917 : Nat.Prime 1142917 := by norm_num
theorem hc11142917 : (K28Cubic.c1 : ZMod 1142917) ≠ 0 := by decide
theorem hpExp1142917 : ¬ 1142917 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1142917 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1142929 : Nat.Prime 1142929 := by norm_num
theorem hc11142929 : (K28Cubic.c1 : ZMod 1142929) ≠ 0 := by decide
theorem hpExp1142929 : ¬ 1142929 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1142929 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1142941 : Nat.Prime 1142941 := by norm_num
theorem hc11142941 : (K28Cubic.c1 : ZMod 1142941) ≠ 0 := by decide
theorem hpExp1142941 : ¬ 1142941 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1142941 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1142959 : Nat.Prime 1142959 := by norm_num
theorem hc11142959 : (K28Cubic.c1 : ZMod 1142959) ≠ 0 := by decide
theorem hpExp1142959 : ¬ 1142959 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1142959 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1142971 : Nat.Prime 1142971 := by norm_num
theorem hc11142971 : (K28Cubic.c1 : ZMod 1142971) ≠ 0 := by decide
theorem hpExp1142971 : ¬ 1142971 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1142971 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1143013 : Nat.Prime 1143013 := by norm_num
theorem hc11143013 : (K28Cubic.c1 : ZMod 1143013) ≠ 0 := by decide
theorem hpExp1143013 : ¬ 1143013 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1143013 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1143019 : Nat.Prime 1143019 := by norm_num
theorem hc11143019 : (K28Cubic.c1 : ZMod 1143019) ≠ 0 := by decide
theorem hpExp1143019 : ¬ 1143019 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1143019 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1143047 : Nat.Prime 1143047 := by norm_num
theorem hc11143047 : (K28Cubic.c1 : ZMod 1143047) ≠ 0 := by decide
theorem hpExp1143047 : ¬ 1143047 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1143047 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1143049 : Nat.Prime 1143049 := by norm_num
theorem hc11143049 : (K28Cubic.c1 : ZMod 1143049) ≠ 0 := by decide
theorem hpExp1143049 : ¬ 1143049 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1143049 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1143053 : Nat.Prime 1143053 := by norm_num
theorem hc11143053 : (K28Cubic.c1 : ZMod 1143053) ≠ 0 := by decide
theorem hpExp1143053 : ¬ 1143053 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1143053 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1143061 : Nat.Prime 1143061 := by norm_num
theorem hc11143061 : (K28Cubic.c1 : ZMod 1143061) ≠ 0 := by decide
theorem hpExp1143061 : ¬ 1143061 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1143061 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1143067 : Nat.Prime 1143067 := by norm_num
theorem hc11143067 : (K28Cubic.c1 : ZMod 1143067) ≠ 0 := by decide
theorem hpExp1143067 : ¬ 1143067 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1143067 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1143071 : Nat.Prime 1143071 := by norm_num
theorem hc11143071 : (K28Cubic.c1 : ZMod 1143071) ≠ 0 := by decide
theorem hpExp1143071 : ¬ 1143071 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1143071 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1143101 : Nat.Prime 1143101 := by norm_num
theorem hc11143101 : (K28Cubic.c1 : ZMod 1143101) ≠ 0 := by decide
theorem hpExp1143101 : ¬ 1143101 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1143101 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1143113 : Nat.Prime 1143113 := by norm_num
theorem hc11143113 : (K28Cubic.c1 : ZMod 1143113) ≠ 0 := by decide
theorem hpExp1143113 : ¬ 1143113 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1143113 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1143143 : Nat.Prime 1143143 := by norm_num
theorem hc11143143 : (K28Cubic.c1 : ZMod 1143143) ≠ 0 := by decide
theorem hpExp1143143 : ¬ 1143143 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1143143 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1143193 : Nat.Prime 1143193 := by norm_num
theorem hc11143193 : (K28Cubic.c1 : ZMod 1143193) ≠ 0 := by decide
theorem hpExp1143193 : ¬ 1143193 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1143193 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1143223 : Nat.Prime 1143223 := by norm_num
theorem hc11143223 : (K28Cubic.c1 : ZMod 1143223) ≠ 0 := by decide
theorem hpExp1143223 : ¬ 1143223 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1143223 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1143227 : Nat.Prime 1143227 := by norm_num
theorem hc11143227 : (K28Cubic.c1 : ZMod 1143227) ≠ 0 := by decide
theorem hpExp1143227 : ¬ 1143227 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1143227 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1143239 : Nat.Prime 1143239 := by norm_num
theorem hc11143239 : (K28Cubic.c1 : ZMod 1143239) ≠ 0 := by decide
theorem hpExp1143239 : ¬ 1143239 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1143239 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1143269 : Nat.Prime 1143269 := by norm_num
theorem hc11143269 : (K28Cubic.c1 : ZMod 1143269) ≠ 0 := by decide
theorem hpExp1143269 : ¬ 1143269 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1143269 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1143283 : Nat.Prime 1143283 := by norm_num
theorem hc11143283 : (K28Cubic.c1 : ZMod 1143283) ≠ 0 := by decide
theorem hpExp1143283 : ¬ 1143283 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1143283 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1143341 : Nat.Prime 1143341 := by norm_num
theorem hc11143341 : (K28Cubic.c1 : ZMod 1143341) ≠ 0 := by decide
theorem hpExp1143341 : ¬ 1143341 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1143341 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1143391 : Nat.Prime 1143391 := by norm_num
theorem hc11143391 : (K28Cubic.c1 : ZMod 1143391) ≠ 0 := by decide
theorem hpExp1143391 : ¬ 1143391 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1143391 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1143473 : Nat.Prime 1143473 := by norm_num
theorem hc11143473 : (K28Cubic.c1 : ZMod 1143473) ≠ 0 := by decide
theorem hpExp1143473 : ¬ 1143473 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1143473 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1143487 : Nat.Prime 1143487 := by norm_num
theorem hc11143487 : (K28Cubic.c1 : ZMod 1143487) ≠ 0 := by decide
theorem hpExp1143487 : ¬ 1143487 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1143487 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1143529 : Nat.Prime 1143529 := by norm_num
theorem hc11143529 : (K28Cubic.c1 : ZMod 1143529) ≠ 0 := by decide
theorem hpExp1143529 : ¬ 1143529 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1143529 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1143563 : Nat.Prime 1143563 := by norm_num
theorem hc11143563 : (K28Cubic.c1 : ZMod 1143563) ≠ 0 := by decide
theorem hpExp1143563 : ¬ 1143563 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1143563 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1143577 : Nat.Prime 1143577 := by norm_num
theorem hc11143577 : (K28Cubic.c1 : ZMod 1143577) ≠ 0 := by decide
theorem hpExp1143577 : ¬ 1143577 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1143577 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1143587 : Nat.Prime 1143587 := by norm_num
theorem hc11143587 : (K28Cubic.c1 : ZMod 1143587) ≠ 0 := by decide
theorem hpExp1143587 : ¬ 1143587 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1143587 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1143589 : Nat.Prime 1143589 := by norm_num
theorem hc11143589 : (K28Cubic.c1 : ZMod 1143589) ≠ 0 := by decide
theorem hpExp1143589 : ¬ 1143589 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1143589 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1143619 : Nat.Prime 1143619 := by norm_num
theorem hc11143619 : (K28Cubic.c1 : ZMod 1143619) ≠ 0 := by decide
theorem hpExp1143619 : ¬ 1143619 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1143619 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1143647 : Nat.Prime 1143647 := by norm_num
theorem hc11143647 : (K28Cubic.c1 : ZMod 1143647) ≠ 0 := by decide
theorem hpExp1143647 : ¬ 1143647 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1143647 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1143661 : Nat.Prime 1143661 := by norm_num
theorem hc11143661 : (K28Cubic.c1 : ZMod 1143661) ≠ 0 := by decide
theorem hpExp1143661 : ¬ 1143661 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1143661 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1143679 : Nat.Prime 1143679 := by norm_num
theorem hc11143679 : (K28Cubic.c1 : ZMod 1143679) ≠ 0 := by decide
theorem hpExp1143679 : ¬ 1143679 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1143679 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1143697 : Nat.Prime 1143697 := by norm_num
theorem hc11143697 : (K28Cubic.c1 : ZMod 1143697) ≠ 0 := by decide
theorem hpExp1143697 : ¬ 1143697 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1143697 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1143719 : Nat.Prime 1143719 := by norm_num
theorem hc11143719 : (K28Cubic.c1 : ZMod 1143719) ≠ 0 := by decide
theorem hpExp1143719 : ¬ 1143719 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1143719 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1143749 : Nat.Prime 1143749 := by norm_num
theorem hc11143749 : (K28Cubic.c1 : ZMod 1143749) ≠ 0 := by decide
theorem hpExp1143749 : ¬ 1143749 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1143749 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1143763 : Nat.Prime 1143763 := by norm_num
theorem hc11143763 : (K28Cubic.c1 : ZMod 1143763) ≠ 0 := by decide
theorem hpExp1143763 : ¬ 1143763 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1143763 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1143799 : Nat.Prime 1143799 := by norm_num
theorem hc11143799 : (K28Cubic.c1 : ZMod 1143799) ≠ 0 := by decide
theorem hpExp1143799 : ¬ 1143799 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1143799 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1143803 : Nat.Prime 1143803 := by norm_num
theorem hc11143803 : (K28Cubic.c1 : ZMod 1143803) ≠ 0 := by decide
theorem hpExp1143803 : ¬ 1143803 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1143803 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1143809 : Nat.Prime 1143809 := by norm_num
theorem hc11143809 : (K28Cubic.c1 : ZMod 1143809) ≠ 0 := by decide
theorem hpExp1143809 : ¬ 1143809 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1143809 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1143817 : Nat.Prime 1143817 := by norm_num
theorem hc11143817 : (K28Cubic.c1 : ZMod 1143817) ≠ 0 := by decide
theorem hpExp1143817 : ¬ 1143817 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1143817 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1143829 : Nat.Prime 1143829 := by norm_num
theorem hc11143829 : (K28Cubic.c1 : ZMod 1143829) ≠ 0 := by decide
theorem hpExp1143829 : ¬ 1143829 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1143829 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1143851 : Nat.Prime 1143851 := by norm_num
theorem hc11143851 : (K28Cubic.c1 : ZMod 1143851) ≠ 0 := by decide
theorem hpExp1143851 : ¬ 1143851 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1143851 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1143893 : Nat.Prime 1143893 := by norm_num
theorem hc11143893 : (K28Cubic.c1 : ZMod 1143893) ≠ 0 := by decide
theorem hpExp1143893 : ¬ 1143893 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1143893 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1143949 : Nat.Prime 1143949 := by norm_num
theorem hc11143949 : (K28Cubic.c1 : ZMod 1143949) ≠ 0 := by decide
theorem hpExp1143949 : ¬ 1143949 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1143949 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1143977 : Nat.Prime 1143977 := by norm_num
theorem hc11143977 : (K28Cubic.c1 : ZMod 1143977) ≠ 0 := by decide
theorem hpExp1143977 : ¬ 1143977 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1143977 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1144007 : Nat.Prime 1144007 := by norm_num
theorem hc11144007 : (K28Cubic.c1 : ZMod 1144007) ≠ 0 := by decide
theorem hpExp1144007 : ¬ 1144007 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1144007 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1144037 : Nat.Prime 1144037 := by norm_num
theorem hc11144037 : (K28Cubic.c1 : ZMod 1144037) ≠ 0 := by decide
theorem hpExp1144037 : ¬ 1144037 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1144037 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1144081 : Nat.Prime 1144081 := by norm_num
theorem hc11144081 : (K28Cubic.c1 : ZMod 1144081) ≠ 0 := by decide
theorem hpExp1144081 : ¬ 1144081 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1144081 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1144103 : Nat.Prime 1144103 := by norm_num
theorem hc11144103 : (K28Cubic.c1 : ZMod 1144103) ≠ 0 := by decide
theorem hpExp1144103 : ¬ 1144103 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1144103 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1144139 : Nat.Prime 1144139 := by norm_num
theorem hc11144139 : (K28Cubic.c1 : ZMod 1144139) ≠ 0 := by decide
theorem hpExp1144139 : ¬ 1144139 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1144139 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1144141 : Nat.Prime 1144141 := by norm_num
theorem hc11144141 : (K28Cubic.c1 : ZMod 1144141) ≠ 0 := by decide
theorem hpExp1144141 : ¬ 1144141 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1144141 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1144153 : Nat.Prime 1144153 := by norm_num
theorem hc11144153 : (K28Cubic.c1 : ZMod 1144153) ≠ 0 := by decide
theorem hpExp1144153 : ¬ 1144153 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1144153 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1144163 : Nat.Prime 1144163 := by norm_num
theorem hc11144163 : (K28Cubic.c1 : ZMod 1144163) ≠ 0 := by decide
theorem hpExp1144163 : ¬ 1144163 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1144163 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1144223 : Nat.Prime 1144223 := by norm_num
theorem hc11144223 : (K28Cubic.c1 : ZMod 1144223) ≠ 0 := by decide
theorem hpExp1144223 : ¬ 1144223 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1144223 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1144243 : Nat.Prime 1144243 := by norm_num
theorem hc11144243 : (K28Cubic.c1 : ZMod 1144243) ≠ 0 := by decide
theorem hpExp1144243 : ¬ 1144243 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1144243 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1144327 : Nat.Prime 1144327 := by norm_num
theorem hc11144327 : (K28Cubic.c1 : ZMod 1144327) ≠ 0 := by decide
theorem hpExp1144327 : ¬ 1144327 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1144327 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1144343 : Nat.Prime 1144343 := by norm_num
theorem hc11144343 : (K28Cubic.c1 : ZMod 1144343) ≠ 0 := by decide
theorem hpExp1144343 : ¬ 1144343 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1144343 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1144349 : Nat.Prime 1144349 := by norm_num
theorem hc11144349 : (K28Cubic.c1 : ZMod 1144349) ≠ 0 := by decide
theorem hpExp1144349 : ¬ 1144349 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1144349 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1144357 : Nat.Prime 1144357 := by norm_num
theorem hc11144357 : (K28Cubic.c1 : ZMod 1144357) ≠ 0 := by decide
theorem hpExp1144357 : ¬ 1144357 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1144357 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1144393 : Nat.Prime 1144393 := by norm_num
theorem hc11144393 : (K28Cubic.c1 : ZMod 1144393) ≠ 0 := by decide
theorem hpExp1144393 : ¬ 1144393 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1144393 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1144399 : Nat.Prime 1144399 := by norm_num
theorem hc11144399 : (K28Cubic.c1 : ZMod 1144399) ≠ 0 := by decide
theorem hpExp1144399 : ¬ 1144399 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1144399 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1144417 : Nat.Prime 1144417 := by norm_num
theorem hc11144417 : (K28Cubic.c1 : ZMod 1144417) ≠ 0 := by decide
theorem hpExp1144417 : ¬ 1144417 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1144417 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1144441 : Nat.Prime 1144441 := by norm_num
theorem hc11144441 : (K28Cubic.c1 : ZMod 1144441) ≠ 0 := by decide
theorem hpExp1144441 : ¬ 1144441 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1144441 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1144453 : Nat.Prime 1144453 := by norm_num
theorem hc11144453 : (K28Cubic.c1 : ZMod 1144453) ≠ 0 := by decide
theorem hpExp1144453 : ¬ 1144453 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1144453 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1144477 : Nat.Prime 1144477 := by norm_num
theorem hc11144477 : (K28Cubic.c1 : ZMod 1144477) ≠ 0 := by decide
theorem hpExp1144477 : ¬ 1144477 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1144477 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1144483 : Nat.Prime 1144483 := by norm_num
theorem hc11144483 : (K28Cubic.c1 : ZMod 1144483) ≠ 0 := by decide
theorem hpExp1144483 : ¬ 1144483 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1144483 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1144499 : Nat.Prime 1144499 := by norm_num
theorem hc11144499 : (K28Cubic.c1 : ZMod 1144499) ≠ 0 := by decide
theorem hpExp1144499 : ¬ 1144499 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1144499 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1144519 : Nat.Prime 1144519 := by norm_num
theorem hc11144519 : (K28Cubic.c1 : ZMod 1144519) ≠ 0 := by decide
theorem hpExp1144519 : ¬ 1144519 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1144519 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1144523 : Nat.Prime 1144523 := by norm_num
theorem hc11144523 : (K28Cubic.c1 : ZMod 1144523) ≠ 0 := by decide
theorem hpExp1144523 : ¬ 1144523 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1144523 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1144529 : Nat.Prime 1144529 := by norm_num
theorem hc11144529 : (K28Cubic.c1 : ZMod 1144529) ≠ 0 := by decide
theorem hpExp1144529 : ¬ 1144529 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1144529 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1144537 : Nat.Prime 1144537 := by norm_num
theorem hc11144537 : (K28Cubic.c1 : ZMod 1144537) ≠ 0 := by decide
theorem hpExp1144537 : ¬ 1144537 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1144537 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1144603 : Nat.Prime 1144603 := by norm_num
theorem hc11144603 : (K28Cubic.c1 : ZMod 1144603) ≠ 0 := by decide
theorem hpExp1144603 : ¬ 1144603 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1144603 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1144607 : Nat.Prime 1144607 := by norm_num
theorem hc11144607 : (K28Cubic.c1 : ZMod 1144607) ≠ 0 := by decide
theorem hpExp1144607 : ¬ 1144607 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1144607 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1144621 : Nat.Prime 1144621 := by norm_num
theorem hc11144621 : (K28Cubic.c1 : ZMod 1144621) ≠ 0 := by decide
theorem hpExp1144621 : ¬ 1144621 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1144621 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1144643 : Nat.Prime 1144643 := by norm_num
theorem hc11144643 : (K28Cubic.c1 : ZMod 1144643) ≠ 0 := by decide
theorem hpExp1144643 : ¬ 1144643 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1144643 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1144657 : Nat.Prime 1144657 := by norm_num
theorem hc11144657 : (K28Cubic.c1 : ZMod 1144657) ≠ 0 := by decide
theorem hpExp1144657 : ¬ 1144657 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1144657 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1144667 : Nat.Prime 1144667 := by norm_num
theorem hc11144667 : (K28Cubic.c1 : ZMod 1144667) ≠ 0 := by decide
theorem hpExp1144667 : ¬ 1144667 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1144667 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1144691 : Nat.Prime 1144691 := by norm_num
theorem hc11144691 : (K28Cubic.c1 : ZMod 1144691) ≠ 0 := by decide
theorem hpExp1144691 : ¬ 1144691 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1144691 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1144721 : Nat.Prime 1144721 := by norm_num
theorem hc11144721 : (K28Cubic.c1 : ZMod 1144721) ≠ 0 := by decide
theorem hpExp1144721 : ¬ 1144721 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1144721 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1144727 : Nat.Prime 1144727 := by norm_num
theorem hc11144727 : (K28Cubic.c1 : ZMod 1144727) ≠ 0 := by decide
theorem hpExp1144727 : ¬ 1144727 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1144727 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1144739 : Nat.Prime 1144739 := by norm_num
theorem hc11144739 : (K28Cubic.c1 : ZMod 1144739) ≠ 0 := by decide
theorem hpExp1144739 : ¬ 1144739 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1144739 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1144783 : Nat.Prime 1144783 := by norm_num
theorem hc11144783 : (K28Cubic.c1 : ZMod 1144783) ≠ 0 := by decide
theorem hpExp1144783 : ¬ 1144783 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1144783 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1144837 : Nat.Prime 1144837 := by norm_num
theorem hc11144837 : (K28Cubic.c1 : ZMod 1144837) ≠ 0 := by decide
theorem hpExp1144837 : ¬ 1144837 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1144837 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1144877 : Nat.Prime 1144877 := by norm_num
theorem hc11144877 : (K28Cubic.c1 : ZMod 1144877) ≠ 0 := by decide
theorem hpExp1144877 : ¬ 1144877 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1144877 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1144879 : Nat.Prime 1144879 := by norm_num
theorem hc11144879 : (K28Cubic.c1 : ZMod 1144879) ≠ 0 := by decide
theorem hpExp1144879 : ¬ 1144879 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1144879 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1144889 : Nat.Prime 1144889 := by norm_num
theorem hc11144889 : (K28Cubic.c1 : ZMod 1144889) ≠ 0 := by decide
theorem hpExp1144889 : ¬ 1144889 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1144889 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1144901 : Nat.Prime 1144901 := by norm_num
theorem hc11144901 : (K28Cubic.c1 : ZMod 1144901) ≠ 0 := by decide
theorem hpExp1144901 : ¬ 1144901 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1144901 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1144903 : Nat.Prime 1144903 := by norm_num
theorem hc11144903 : (K28Cubic.c1 : ZMod 1144903) ≠ 0 := by decide
theorem hpExp1144903 : ¬ 1144903 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1144903 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1144907 : Nat.Prime 1144907 := by norm_num
theorem hc11144907 : (K28Cubic.c1 : ZMod 1144907) ≠ 0 := by decide
theorem hpExp1144907 : ¬ 1144907 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1144907 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1144931 : Nat.Prime 1144931 := by norm_num
theorem hc11144931 : (K28Cubic.c1 : ZMod 1144931) ≠ 0 := by decide
theorem hpExp1144931 : ¬ 1144931 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1144931 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1144973 : Nat.Prime 1144973 := by norm_num
theorem hc11144973 : (K28Cubic.c1 : ZMod 1144973) ≠ 0 := by decide
theorem hpExp1144973 : ¬ 1144973 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1144973 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1144981 : Nat.Prime 1144981 := by norm_num
theorem hc11144981 : (K28Cubic.c1 : ZMod 1144981) ≠ 0 := by decide
theorem hpExp1144981 : ¬ 1144981 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1144981 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1145003 : Nat.Prime 1145003 := by norm_num
theorem hc11145003 : (K28Cubic.c1 : ZMod 1145003) ≠ 0 := by decide
theorem hpExp1145003 : ¬ 1145003 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1145003 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1145021 : Nat.Prime 1145021 := by norm_num
theorem hc11145021 : (K28Cubic.c1 : ZMod 1145021) ≠ 0 := by decide
theorem hpExp1145021 : ¬ 1145021 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1145021 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1145057 : Nat.Prime 1145057 := by norm_num
theorem hc11145057 : (K28Cubic.c1 : ZMod 1145057) ≠ 0 := by decide
theorem hpExp1145057 : ¬ 1145057 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1145057 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1145059 : Nat.Prime 1145059 := by norm_num
theorem hc11145059 : (K28Cubic.c1 : ZMod 1145059) ≠ 0 := by decide
theorem hpExp1145059 : ¬ 1145059 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1145059 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1145107 : Nat.Prime 1145107 := by norm_num
theorem hc11145107 : (K28Cubic.c1 : ZMod 1145107) ≠ 0 := by decide
theorem hpExp1145107 : ¬ 1145107 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1145107 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1145129 : Nat.Prime 1145129 := by norm_num
theorem hc11145129 : (K28Cubic.c1 : ZMod 1145129) ≠ 0 := by decide
theorem hpExp1145129 : ¬ 1145129 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1145129 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1145143 : Nat.Prime 1145143 := by norm_num
theorem hc11145143 : (K28Cubic.c1 : ZMod 1145143) ≠ 0 := by decide
theorem hpExp1145143 : ¬ 1145143 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1145143 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1145189 : Nat.Prime 1145189 := by norm_num
theorem hc11145189 : (K28Cubic.c1 : ZMod 1145189) ≠ 0 := by decide
theorem hpExp1145189 : ¬ 1145189 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1145189 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1145191 : Nat.Prime 1145191 := by norm_num
theorem hc11145191 : (K28Cubic.c1 : ZMod 1145191) ≠ 0 := by decide
theorem hpExp1145191 : ¬ 1145191 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1145191 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1145203 : Nat.Prime 1145203 := by norm_num
theorem hc11145203 : (K28Cubic.c1 : ZMod 1145203) ≠ 0 := by decide
theorem hpExp1145203 : ¬ 1145203 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1145203 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1145227 : Nat.Prime 1145227 := by norm_num
theorem hc11145227 : (K28Cubic.c1 : ZMod 1145227) ≠ 0 := by decide
theorem hpExp1145227 : ¬ 1145227 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1145227 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1145269 : Nat.Prime 1145269 := by norm_num
theorem hc11145269 : (K28Cubic.c1 : ZMod 1145269) ≠ 0 := by decide
theorem hpExp1145269 : ¬ 1145269 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1145269 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1145281 : Nat.Prime 1145281 := by norm_num
theorem hc11145281 : (K28Cubic.c1 : ZMod 1145281) ≠ 0 := by decide
theorem hpExp1145281 : ¬ 1145281 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1145281 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1145293 : Nat.Prime 1145293 := by norm_num
theorem hc11145293 : (K28Cubic.c1 : ZMod 1145293) ≠ 0 := by decide
theorem hpExp1145293 : ¬ 1145293 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1145293 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1145299 : Nat.Prime 1145299 := by norm_num
theorem hc11145299 : (K28Cubic.c1 : ZMod 1145299) ≠ 0 := by decide
theorem hpExp1145299 : ¬ 1145299 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1145299 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1145311 : Nat.Prime 1145311 := by norm_num
theorem hc11145311 : (K28Cubic.c1 : ZMod 1145311) ≠ 0 := by decide
theorem hpExp1145311 : ¬ 1145311 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1145311 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1145329 : Nat.Prime 1145329 := by norm_num
theorem hc11145329 : (K28Cubic.c1 : ZMod 1145329) ≠ 0 := by decide
theorem hpExp1145329 : ¬ 1145329 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1145329 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1145359 : Nat.Prime 1145359 := by norm_num
theorem hc11145359 : (K28Cubic.c1 : ZMod 1145359) ≠ 0 := by decide
theorem hpExp1145359 : ¬ 1145359 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1145359 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1145369 : Nat.Prime 1145369 := by norm_num
theorem hc11145369 : (K28Cubic.c1 : ZMod 1145369) ≠ 0 := by decide
theorem hpExp1145369 : ¬ 1145369 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1145369 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1145371 : Nat.Prime 1145371 := by norm_num
theorem hc11145371 : (K28Cubic.c1 : ZMod 1145371) ≠ 0 := by decide
theorem hpExp1145371 : ¬ 1145371 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1145371 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1145381 : Nat.Prime 1145381 := by norm_num
theorem hc11145381 : (K28Cubic.c1 : ZMod 1145381) ≠ 0 := by decide
theorem hpExp1145381 : ¬ 1145381 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1145381 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1145387 : Nat.Prime 1145387 := by norm_num
theorem hc11145387 : (K28Cubic.c1 : ZMod 1145387) ≠ 0 := by decide
theorem hpExp1145387 : ¬ 1145387 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1145387 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1145393 : Nat.Prime 1145393 := by norm_num
theorem hc11145393 : (K28Cubic.c1 : ZMod 1145393) ≠ 0 := by decide
theorem hpExp1145393 : ¬ 1145393 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1145393 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1145411 : Nat.Prime 1145411 := by norm_num
theorem hc11145411 : (K28Cubic.c1 : ZMod 1145411) ≠ 0 := by decide
theorem hpExp1145411 : ¬ 1145411 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1145411 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1145461 : Nat.Prime 1145461 := by norm_num
theorem hc11145461 : (K28Cubic.c1 : ZMod 1145461) ≠ 0 := by decide
theorem hpExp1145461 : ¬ 1145461 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1145461 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1145479 : Nat.Prime 1145479 := by norm_num
theorem hc11145479 : (K28Cubic.c1 : ZMod 1145479) ≠ 0 := by decide
theorem hpExp1145479 : ¬ 1145479 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1145479 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1145533 : Nat.Prime 1145533 := by norm_num
theorem hc11145533 : (K28Cubic.c1 : ZMod 1145533) ≠ 0 := by decide
theorem hpExp1145533 : ¬ 1145533 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1145533 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block88576

/-- Raw-root certificates 88576 through 88831; original columns are stored explicitly. -/
def cert88576 : Fin 256 → RootCert := ![
  { original := ⟨88593, by norm_num⟩, p := 1141813, hp := Block88576.hp1141813, r := 210420, t := 104774, hrt := by decide, hc1 := Block88576.hc11141813, hpExp := Block88576.hpExp1141813, ht := by decide },
  { original := ⟨88594, by norm_num⟩, p := 1141813, hp := Block88576.hp1141813, r := 810200, t := 985066, hrt := by decide, hc1 := Block88576.hc11141813, hpExp := Block88576.hpExp1141813, ht := by decide },
  { original := ⟨88595, by norm_num⟩, p := 1141837, hp := Block88576.hp1141837, r := 473654, t := 269071, hrt := by decide, hc1 := Block88576.hc11141837, hpExp := Block88576.hpExp1141837, ht := by decide },
  { original := ⟨88596, by norm_num⟩, p := 1141853, hp := Block88576.hp1141853, r := 880604, t := 1117788, hrt := by decide, hc1 := Block88576.hc11141853, hpExp := Block88576.hpExp1141853, ht := by decide },
  { original := ⟨88597, by norm_num⟩, p := 1141867, hp := Block88576.hp1141867, r := 756263, t := 693738, hrt := by decide, hc1 := Block88576.hc11141867, hpExp := Block88576.hpExp1141867, ht := by decide },
  { original := ⟨88598, by norm_num⟩, p := 1141871, hp := Block88576.hp1141871, r := 483255, t := 1022683, hrt := by decide, hc1 := Block88576.hc11141871, hpExp := Block88576.hpExp1141871, ht := by decide },
  { original := ⟨88599, by norm_num⟩, p := 1141909, hp := Block88576.hp1141909, r := 949944, t := 548754, hrt := by decide, hc1 := Block88576.hc11141909, hpExp := Block88576.hpExp1141909, ht := by decide },
  { original := ⟨88600, by norm_num⟩, p := 1141963, hp := Block88576.hp1141963, r := 414017, t := 1062373, hrt := by decide, hc1 := Block88576.hc11141963, hpExp := Block88576.hpExp1141963, ht := by decide },
  { original := ⟨88601, by norm_num⟩, p := 1141969, hp := Block88576.hp1141969, r := 297846, t := 342731, hrt := by decide, hc1 := Block88576.hc11141969, hpExp := Block88576.hpExp1141969, ht := by decide },
  { original := ⟨88602, by norm_num⟩, p := 1141999, hp := Block88576.hp1141999, r := 848584, t := 351673, hrt := by decide, hc1 := Block88576.hc11141999, hpExp := Block88576.hpExp1141999, ht := by decide },
  { original := ⟨88603, by norm_num⟩, p := 1142003, hp := Block88576.hp1142003, r := 902142, t := 718250, hrt := by decide, hc1 := Block88576.hc11142003, hpExp := Block88576.hpExp1142003, ht := by decide },
  { original := ⟨88604, by norm_num⟩, p := 1142017, hp := Block88576.hp1142017, r := 34209, t := 890896, hrt := by decide, hc1 := Block88576.hc11142017, hpExp := Block88576.hpExp1142017, ht := by decide },
  { original := ⟨88605, by norm_num⟩, p := 1142017, hp := Block88576.hp1142017, r := 530266, t := 916672, hrt := by decide, hc1 := Block88576.hc11142017, hpExp := Block88576.hpExp1142017, ht := by decide },
  { original := ⟨88606, by norm_num⟩, p := 1142017, hp := Block88576.hp1142017, r := 988299, t := 476466, hrt := by decide, hc1 := Block88576.hc11142017, hpExp := Block88576.hpExp1142017, ht := by decide },
  { original := ⟨88607, by norm_num⟩, p := 1142069, hp := Block88576.hp1142069, r := 399292, t := 316112, hrt := by decide, hc1 := Block88576.hc11142069, hpExp := Block88576.hpExp1142069, ht := by decide },
  { original := ⟨88608, by norm_num⟩, p := 1142083, hp := Block88576.hp1142083, r := 1128179, t := 315852, hrt := by decide, hc1 := Block88576.hc11142083, hpExp := Block88576.hpExp1142083, ht := by decide },
  { original := ⟨88609, by norm_num⟩, p := 1142129, hp := Block88576.hp1142129, r := 199336, t := 1077661, hrt := by decide, hc1 := Block88576.hc11142129, hpExp := Block88576.hpExp1142129, ht := by decide },
  { original := ⟨88610, by norm_num⟩, p := 1142159, hp := Block88576.hp1142159, r := 197070, t := 286609, hrt := by decide, hc1 := Block88576.hc11142159, hpExp := Block88576.hpExp1142159, ht := by decide },
  { original := ⟨88611, by norm_num⟩, p := 1142161, hp := Block88576.hp1142161, r := 591070, t := 1044945, hrt := by decide, hc1 := Block88576.hc11142161, hpExp := Block88576.hpExp1142161, ht := by decide },
  { original := ⟨88612, by norm_num⟩, p := 1142191, hp := Block88576.hp1142191, r := 386759, t := 639144, hrt := by decide, hc1 := Block88576.hc11142191, hpExp := Block88576.hpExp1142191, ht := by decide },
  { original := ⟨88613, by norm_num⟩, p := 1142201, hp := Block88576.hp1142201, r := 497099, t := 73191, hrt := by decide, hc1 := Block88576.hc11142201, hpExp := Block88576.hpExp1142201, ht := by decide },
  { original := ⟨88614, by norm_num⟩, p := 1142243, hp := Block88576.hp1142243, r := 618888, t := 1092589, hrt := by decide, hc1 := Block88576.hc11142243, hpExp := Block88576.hpExp1142243, ht := by decide },
  { original := ⟨88615, by norm_num⟩, p := 1142269, hp := Block88576.hp1142269, r := 461749, t := 660205, hrt := by decide, hc1 := Block88576.hc11142269, hpExp := Block88576.hpExp1142269, ht := by decide },
  { original := ⟨88616, by norm_num⟩, p := 1142287, hp := Block88576.hp1142287, r := 6661, t := 549237, hrt := by decide, hc1 := Block88576.hc11142287, hpExp := Block88576.hpExp1142287, ht := by decide },
  { original := ⟨88617, by norm_num⟩, p := 1142287, hp := Block88576.hp1142287, r := 349975, t := 560302, hrt := by decide, hc1 := Block88576.hc11142287, hpExp := Block88576.hpExp1142287, ht := by decide },
  { original := ⟨88618, by norm_num⟩, p := 1142287, hp := Block88576.hp1142287, r := 697029, t := 32748, hrt := by decide, hc1 := Block88576.hc11142287, hpExp := Block88576.hpExp1142287, ht := by decide },
  { original := ⟨88619, by norm_num⟩, p := 1142311, hp := Block88576.hp1142311, r := 433662, t := 1029618, hrt := by decide, hc1 := Block88576.hc11142311, hpExp := Block88576.hpExp1142311, ht := by decide },
  { original := ⟨88620, by norm_num⟩, p := 1142321, hp := Block88576.hp1142321, r := 753766, t := 219323, hrt := by decide, hc1 := Block88576.hc11142321, hpExp := Block88576.hpExp1142321, ht := by decide },
  { original := ⟨88621, by norm_num⟩, p := 1142321, hp := Block88576.hp1142321, r := 1074380, t := 374099, hrt := by decide, hc1 := Block88576.hc11142321, hpExp := Block88576.hpExp1142321, ht := by decide },
  { original := ⟨88622, by norm_num⟩, p := 1142321, hp := Block88576.hp1142321, r := 1100868, t := 548899, hrt := by decide, hc1 := Block88576.hc11142321, hpExp := Block88576.hpExp1142321, ht := by decide },
  { original := ⟨88623, by norm_num⟩, p := 1142333, hp := Block88576.hp1142333, r := 366369, t := 566770, hrt := by decide, hc1 := Block88576.hc11142333, hpExp := Block88576.hpExp1142333, ht := by decide },
  { original := ⟨88624, by norm_num⟩, p := 1142357, hp := Block88576.hp1142357, r := 955237, t := 89750, hrt := by decide, hc1 := Block88576.hc11142357, hpExp := Block88576.hpExp1142357, ht := by decide },
  { original := ⟨88625, by norm_num⟩, p := 1142359, hp := Block88576.hp1142359, r := 593092, t := 46737, hrt := by decide, hc1 := Block88576.hc11142359, hpExp := Block88576.hpExp1142359, ht := by decide },
  { original := ⟨88626, by norm_num⟩, p := 1142363, hp := Block88576.hp1142363, r := 833095, t := 791628, hrt := by decide, hc1 := Block88576.hc11142363, hpExp := Block88576.hpExp1142363, ht := by decide },
  { original := ⟨88627, by norm_num⟩, p := 1142389, hp := Block88576.hp1142389, r := 174025, t := 851756, hrt := by decide, hc1 := Block88576.hc11142389, hpExp := Block88576.hpExp1142389, ht := by decide },
  { original := ⟨88628, by norm_num⟩, p := 1142389, hp := Block88576.hp1142389, r := 633230, t := 523751, hrt := by decide, hc1 := Block88576.hc11142389, hpExp := Block88576.hpExp1142389, ht := by decide },
  { original := ⟨88629, by norm_num⟩, p := 1142389, hp := Block88576.hp1142389, r := 817552, t := 909271, hrt := by decide, hc1 := Block88576.hc11142389, hpExp := Block88576.hpExp1142389, ht := by decide },
  { original := ⟨88630, by norm_num⟩, p := 1142473, hp := Block88576.hp1142473, r := 303079, t := 543450, hrt := by decide, hc1 := Block88576.hc11142473, hpExp := Block88576.hpExp1142473, ht := by decide },
  { original := ⟨88631, by norm_num⟩, p := 1142483, hp := Block88576.hp1142483, r := 477203, t := 566507, hrt := by decide, hc1 := Block88576.hc11142483, hpExp := Block88576.hpExp1142483, ht := by decide },
  { original := ⟨88632, by norm_num⟩, p := 1142503, hp := Block88576.hp1142503, r := 630621, t := 603876, hrt := by decide, hc1 := Block88576.hc11142503, hpExp := Block88576.hpExp1142503, ht := by decide },
  { original := ⟨88633, by norm_num⟩, p := 1142507, hp := Block88576.hp1142507, r := 287868, t := 385594, hrt := by decide, hc1 := Block88576.hc11142507, hpExp := Block88576.hpExp1142507, ht := by decide },
  { original := ⟨88634, by norm_num⟩, p := 1142509, hp := Block88576.hp1142509, r := 156993, t := 508997, hrt := by decide, hc1 := Block88576.hc11142509, hpExp := Block88576.hpExp1142509, ht := by decide },
  { original := ⟨88635, by norm_num⟩, p := 1142509, hp := Block88576.hp1142509, r := 410537, t := 34174, hrt := by decide, hc1 := Block88576.hc11142509, hpExp := Block88576.hpExp1142509, ht := by decide },
  { original := ⟨88636, by norm_num⟩, p := 1142509, hp := Block88576.hp1142509, r := 813352, t := 599338, hrt := by decide, hc1 := Block88576.hc11142509, hpExp := Block88576.hpExp1142509, ht := by decide },
  { original := ⟨88637, by norm_num⟩, p := 1142539, hp := Block88576.hp1142539, r := 855735, t := 910847, hrt := by decide, hc1 := Block88576.hc11142539, hpExp := Block88576.hpExp1142539, ht := by decide },
  { original := ⟨88638, by norm_num⟩, p := 1142549, hp := Block88576.hp1142549, r := 537332, t := 58556, hrt := by decide, hc1 := Block88576.hc11142549, hpExp := Block88576.hpExp1142549, ht := by decide },
  { original := ⟨88639, by norm_num⟩, p := 1142569, hp := Block88576.hp1142569, r := 40337, t := 686864, hrt := by decide, hc1 := Block88576.hc11142569, hpExp := Block88576.hpExp1142569, ht := by decide },
  { original := ⟨88640, by norm_num⟩, p := 1142633, hp := Block88576.hp1142633, r := 104690, t := 1079677, hrt := by decide, hc1 := Block88576.hc11142633, hpExp := Block88576.hpExp1142633, ht := by decide },
  { original := ⟨88641, by norm_num⟩, p := 1142677, hp := Block88576.hp1142677, r := 71047, t := 279895, hrt := by decide, hc1 := Block88576.hc11142677, hpExp := Block88576.hpExp1142677, ht := by decide },
  { original := ⟨88642, by norm_num⟩, p := 1142693, hp := Block88576.hp1142693, r := 50264, t := 578163, hrt := by decide, hc1 := Block88576.hc11142693, hpExp := Block88576.hpExp1142693, ht := by decide },
  { original := ⟨88643, by norm_num⟩, p := 1142737, hp := Block88576.hp1142737, r := 158943, t := 768389, hrt := by decide, hc1 := Block88576.hc11142737, hpExp := Block88576.hpExp1142737, ht := by decide },
  { original := ⟨88644, by norm_num⟩, p := 1142783, hp := Block88576.hp1142783, r := 982408, t := 483598, hrt := by decide, hc1 := Block88576.hc11142783, hpExp := Block88576.hpExp1142783, ht := by decide },
  { original := ⟨88645, by norm_num⟩, p := 1142809, hp := Block88576.hp1142809, r := 576964, t := 844638, hrt := by decide, hc1 := Block88576.hc11142809, hpExp := Block88576.hpExp1142809, ht := by decide },
  { original := ⟨88646, by norm_num⟩, p := 1142809, hp := Block88576.hp1142809, r := 706329, t := 369138, hrt := by decide, hc1 := Block88576.hc11142809, hpExp := Block88576.hpExp1142809, ht := by decide },
  { original := ⟨88647, by norm_num⟩, p := 1142809, hp := Block88576.hp1142809, r := 715689, t := 1071842, hrt := by decide, hc1 := Block88576.hc11142809, hpExp := Block88576.hpExp1142809, ht := by decide },
  { original := ⟨88648, by norm_num⟩, p := 1142833, hp := Block88576.hp1142833, r := 725459, t := 902237, hrt := by decide, hc1 := Block88576.hc11142833, hpExp := Block88576.hpExp1142833, ht := by decide },
  { original := ⟨88649, by norm_num⟩, p := 1142851, hp := Block88576.hp1142851, r := 1017450, t := 1133598, hrt := by decide, hc1 := Block88576.hc11142851, hpExp := Block88576.hpExp1142851, ht := by decide },
  { original := ⟨88650, by norm_num⟩, p := 1142881, hp := Block88576.hp1142881, r := 874053, t := 903612, hrt := by decide, hc1 := Block88576.hc11142881, hpExp := Block88576.hpExp1142881, ht := by decide },
  { original := ⟨88651, by norm_num⟩, p := 1142891, hp := Block88576.hp1142891, r := 377044, t := 655363, hrt := by decide, hc1 := Block88576.hc11142891, hpExp := Block88576.hpExp1142891, ht := by decide },
  { original := ⟨88652, by norm_num⟩, p := 1142909, hp := Block88576.hp1142909, r := 1115074, t := 531641, hrt := by decide, hc1 := Block88576.hc11142909, hpExp := Block88576.hpExp1142909, ht := by decide },
  { original := ⟨88653, by norm_num⟩, p := 1142917, hp := Block88576.hp1142917, r := 116523, t := 242790, hrt := by decide, hc1 := Block88576.hc11142917, hpExp := Block88576.hpExp1142917, ht := by decide },
  { original := ⟨88654, by norm_num⟩, p := 1142929, hp := Block88576.hp1142929, r := 1111938, t := 87720, hrt := by decide, hc1 := Block88576.hc11142929, hpExp := Block88576.hpExp1142929, ht := by decide },
  { original := ⟨88655, by norm_num⟩, p := 1142941, hp := Block88576.hp1142941, r := 300038, t := 144551, hrt := by decide, hc1 := Block88576.hc11142941, hpExp := Block88576.hpExp1142941, ht := by decide },
  { original := ⟨88656, by norm_num⟩, p := 1142959, hp := Block88576.hp1142959, r := 274016, t := 1025743, hrt := by decide, hc1 := Block88576.hc11142959, hpExp := Block88576.hpExp1142959, ht := by decide },
  { original := ⟨88657, by norm_num⟩, p := 1142971, hp := Block88576.hp1142971, r := 217678, t := 419408, hrt := by decide, hc1 := Block88576.hc11142971, hpExp := Block88576.hpExp1142971, ht := by decide },
  { original := ⟨88658, by norm_num⟩, p := 1143013, hp := Block88576.hp1143013, r := 338514, t := 206517, hrt := by decide, hc1 := Block88576.hc11143013, hpExp := Block88576.hpExp1143013, ht := by decide },
  { original := ⟨88659, by norm_num⟩, p := 1143019, hp := Block88576.hp1143019, r := 146588, t := 115913, hrt := by decide, hc1 := Block88576.hc11143019, hpExp := Block88576.hpExp1143019, ht := by decide },
  { original := ⟨88660, by norm_num⟩, p := 1143019, hp := Block88576.hp1143019, r := 652802, t := 449804, hrt := by decide, hc1 := Block88576.hc11143019, hpExp := Block88576.hpExp1143019, ht := by decide },
  { original := ⟨88661, by norm_num⟩, p := 1143019, hp := Block88576.hp1143019, r := 823149, t := 577302, hrt := by decide, hc1 := Block88576.hc11143019, hpExp := Block88576.hpExp1143019, ht := by decide },
  { original := ⟨88662, by norm_num⟩, p := 1143047, hp := Block88576.hp1143047, r := 531931, t := 159430, hrt := by decide, hc1 := Block88576.hc11143047, hpExp := Block88576.hpExp1143047, ht := by decide },
  { original := ⟨88663, by norm_num⟩, p := 1143049, hp := Block88576.hp1143049, r := 242092, t := 1086833, hrt := by decide, hc1 := Block88576.hc11143049, hpExp := Block88576.hpExp1143049, ht := by decide },
  { original := ⟨88664, by norm_num⟩, p := 1143049, hp := Block88576.hp1143049, r := 457503, t := 932617, hrt := by decide, hc1 := Block88576.hc11143049, hpExp := Block88576.hpExp1143049, ht := by decide },
  { original := ⟨88665, by norm_num⟩, p := 1143049, hp := Block88576.hp1143049, r := 548499, t := 266648, hrt := by decide, hc1 := Block88576.hc11143049, hpExp := Block88576.hpExp1143049, ht := by decide },
  { original := ⟨88666, by norm_num⟩, p := 1143053, hp := Block88576.hp1143053, r := 419644, t := 801631, hrt := by decide, hc1 := Block88576.hc11143053, hpExp := Block88576.hpExp1143053, ht := by decide },
  { original := ⟨88667, by norm_num⟩, p := 1143053, hp := Block88576.hp1143053, r := 482152, t := 183717, hrt := by decide, hc1 := Block88576.hc11143053, hpExp := Block88576.hpExp1143053, ht := by decide },
  { original := ⟨88668, by norm_num⟩, p := 1143053, hp := Block88576.hp1143053, r := 848458, t := 157705, hrt := by decide, hc1 := Block88576.hc11143053, hpExp := Block88576.hpExp1143053, ht := by decide },
  { original := ⟨88669, by norm_num⟩, p := 1143061, hp := Block88576.hp1143061, r := 680739, t := 1001093, hrt := by decide, hc1 := Block88576.hc11143061, hpExp := Block88576.hpExp1143061, ht := by decide },
  { original := ⟨88670, by norm_num⟩, p := 1143067, hp := Block88576.hp1143067, r := 613955, t := 940918, hrt := by decide, hc1 := Block88576.hc11143067, hpExp := Block88576.hpExp1143067, ht := by decide },
  { original := ⟨88671, by norm_num⟩, p := 1143071, hp := Block88576.hp1143071, r := 247741, t := 248226, hrt := by decide, hc1 := Block88576.hc11143071, hpExp := Block88576.hpExp1143071, ht := by decide },
  { original := ⟨88672, by norm_num⟩, p := 1143071, hp := Block88576.hp1143071, r := 285193, t := 511019, hrt := by decide, hc1 := Block88576.hc11143071, hpExp := Block88576.hpExp1143071, ht := by decide },
  { original := ⟨88673, by norm_num⟩, p := 1143071, hp := Block88576.hp1143071, r := 1133831, t := 383826, hrt := by decide, hc1 := Block88576.hc11143071, hpExp := Block88576.hpExp1143071, ht := by decide },
  { original := ⟨88674, by norm_num⟩, p := 1143101, hp := Block88576.hp1143101, r := 826678, t := 194928, hrt := by decide, hc1 := Block88576.hc11143101, hpExp := Block88576.hpExp1143101, ht := by decide },
  { original := ⟨88675, by norm_num⟩, p := 1143113, hp := Block88576.hp1143113, r := 44325, t := 301400, hrt := by decide, hc1 := Block88576.hc11143113, hpExp := Block88576.hpExp1143113, ht := by decide },
  { original := ⟨88676, by norm_num⟩, p := 1143113, hp := Block88576.hp1143113, r := 709457, t := 950010, hrt := by decide, hc1 := Block88576.hc11143113, hpExp := Block88576.hpExp1143113, ht := by decide },
  { original := ⟨88677, by norm_num⟩, p := 1143113, hp := Block88576.hp1143113, r := 926746, t := 1034816, hrt := by decide, hc1 := Block88576.hc11143113, hpExp := Block88576.hpExp1143113, ht := by decide },
  { original := ⟨88678, by norm_num⟩, p := 1143143, hp := Block88576.hp1143143, r := 630857, t := 278032, hrt := by decide, hc1 := Block88576.hc11143143, hpExp := Block88576.hpExp1143143, ht := by decide },
  { original := ⟨88679, by norm_num⟩, p := 1143193, hp := Block88576.hp1143193, r := 968338, t := 865656, hrt := by decide, hc1 := Block88576.hc11143193, hpExp := Block88576.hpExp1143193, ht := by decide },
  { original := ⟨88680, by norm_num⟩, p := 1143223, hp := Block88576.hp1143223, r := 507697, t := 816468, hrt := by decide, hc1 := Block88576.hc11143223, hpExp := Block88576.hpExp1143223, ht := by decide },
  { original := ⟨88681, by norm_num⟩, p := 1143227, hp := Block88576.hp1143227, r := 676054, t := 865316, hrt := by decide, hc1 := Block88576.hc11143227, hpExp := Block88576.hpExp1143227, ht := by decide },
  { original := ⟨88682, by norm_num⟩, p := 1143239, hp := Block88576.hp1143239, r := 754362, t := 563508, hrt := by decide, hc1 := Block88576.hc11143239, hpExp := Block88576.hpExp1143239, ht := by decide },
  { original := ⟨88683, by norm_num⟩, p := 1143269, hp := Block88576.hp1143269, r := 47483, t := 885118, hrt := by decide, hc1 := Block88576.hc11143269, hpExp := Block88576.hpExp1143269, ht := by decide },
  { original := ⟨88684, by norm_num⟩, p := 1143269, hp := Block88576.hp1143269, r := 144699, t := 841221, hrt := by decide, hc1 := Block88576.hc11143269, hpExp := Block88576.hpExp1143269, ht := by decide },
  { original := ⟨88685, by norm_num⟩, p := 1143269, hp := Block88576.hp1143269, r := 736980, t := 560199, hrt := by decide, hc1 := Block88576.hc11143269, hpExp := Block88576.hpExp1143269, ht := by decide },
  { original := ⟨88686, by norm_num⟩, p := 1143283, hp := Block88576.hp1143283, r := 385459, t := 33141, hrt := by decide, hc1 := Block88576.hc11143283, hpExp := Block88576.hpExp1143283, ht := by decide },
  { original := ⟨88687, by norm_num⟩, p := 1143283, hp := Block88576.hp1143283, r := 830169, t := 987114, hrt := by decide, hc1 := Block88576.hc11143283, hpExp := Block88576.hpExp1143283, ht := by decide },
  { original := ⟨88688, by norm_num⟩, p := 1143283, hp := Block88576.hp1143283, r := 864224, t := 123028, hrt := by decide, hc1 := Block88576.hc11143283, hpExp := Block88576.hpExp1143283, ht := by decide },
  { original := ⟨88689, by norm_num⟩, p := 1143341, hp := Block88576.hp1143341, r := 419204, t := 247952, hrt := by decide, hc1 := Block88576.hc11143341, hpExp := Block88576.hpExp1143341, ht := by decide },
  { original := ⟨88690, by norm_num⟩, p := 1143341, hp := Block88576.hp1143341, r := 785962, t := 393700, hrt := by decide, hc1 := Block88576.hc11143341, hpExp := Block88576.hpExp1143341, ht := by decide },
  { original := ⟨88691, by norm_num⟩, p := 1143341, hp := Block88576.hp1143341, r := 1134346, t := 501689, hrt := by decide, hc1 := Block88576.hc11143341, hpExp := Block88576.hpExp1143341, ht := by decide },
  { original := ⟨88692, by norm_num⟩, p := 1143391, hp := Block88576.hp1143391, r := 197689, t := 671309, hrt := by decide, hc1 := Block88576.hc11143391, hpExp := Block88576.hpExp1143391, ht := by decide },
  { original := ⟨88693, by norm_num⟩, p := 1143473, hp := Block88576.hp1143473, r := 267063, t := 488019, hrt := by decide, hc1 := Block88576.hc11143473, hpExp := Block88576.hpExp1143473, ht := by decide },
  { original := ⟨88694, by norm_num⟩, p := 1143487, hp := Block88576.hp1143487, r := 590253, t := 956423, hrt := by decide, hc1 := Block88576.hc11143487, hpExp := Block88576.hpExp1143487, ht := by decide },
  { original := ⟨88695, by norm_num⟩, p := 1143529, hp := Block88576.hp1143529, r := 811867, t := 292784, hrt := by decide, hc1 := Block88576.hc11143529, hpExp := Block88576.hpExp1143529, ht := by decide },
  { original := ⟨88696, by norm_num⟩, p := 1143563, hp := Block88576.hp1143563, r := 378421, t := 664614, hrt := by decide, hc1 := Block88576.hc11143563, hpExp := Block88576.hpExp1143563, ht := by decide },
  { original := ⟨88697, by norm_num⟩, p := 1143577, hp := Block88576.hp1143577, r := 215060, t := 616194, hrt := by decide, hc1 := Block88576.hc11143577, hpExp := Block88576.hpExp1143577, ht := by decide },
  { original := ⟨88698, by norm_num⟩, p := 1143577, hp := Block88576.hp1143577, r := 499265, t := 20525, hrt := by decide, hc1 := Block88576.hc11143577, hpExp := Block88576.hpExp1143577, ht := by decide },
  { original := ⟨88699, by norm_num⟩, p := 1143577, hp := Block88576.hp1143577, r := 704350, t := 506858, hrt := by decide, hc1 := Block88576.hc11143577, hpExp := Block88576.hpExp1143577, ht := by decide },
  { original := ⟨88700, by norm_num⟩, p := 1143587, hp := Block88576.hp1143587, r := 129512, t := 750796, hrt := by decide, hc1 := Block88576.hc11143587, hpExp := Block88576.hpExp1143587, ht := by decide },
  { original := ⟨88701, by norm_num⟩, p := 1143587, hp := Block88576.hp1143587, r := 187706, t := 709416, hrt := by decide, hc1 := Block88576.hc11143587, hpExp := Block88576.hpExp1143587, ht := by decide },
  { original := ⟨88702, by norm_num⟩, p := 1143587, hp := Block88576.hp1143587, r := 201259, t := 826962, hrt := by decide, hc1 := Block88576.hc11143587, hpExp := Block88576.hpExp1143587, ht := by decide },
  { original := ⟨88703, by norm_num⟩, p := 1143589, hp := Block88576.hp1143589, r := 186591, t := 705113, hrt := by decide, hc1 := Block88576.hc11143589, hpExp := Block88576.hpExp1143589, ht := by decide },
  { original := ⟨88704, by norm_num⟩, p := 1143619, hp := Block88576.hp1143619, r := 500079, t := 1118346, hrt := by decide, hc1 := Block88576.hc11143619, hpExp := Block88576.hpExp1143619, ht := by decide },
  { original := ⟨88705, by norm_num⟩, p := 1143619, hp := Block88576.hp1143619, r := 551658, t := 550231, hrt := by decide, hc1 := Block88576.hc11143619, hpExp := Block88576.hpExp1143619, ht := by decide },
  { original := ⟨88706, by norm_num⟩, p := 1143619, hp := Block88576.hp1143619, r := 928933, t := 618661, hrt := by decide, hc1 := Block88576.hc11143619, hpExp := Block88576.hpExp1143619, ht := by decide },
  { original := ⟨88707, by norm_num⟩, p := 1143647, hp := Block88576.hp1143647, r := 37900, t := 550744, hrt := by decide, hc1 := Block88576.hc11143647, hpExp := Block88576.hpExp1143647, ht := by decide },
  { original := ⟨88708, by norm_num⟩, p := 1143661, hp := Block88576.hp1143661, r := 1120312, t := 561490, hrt := by decide, hc1 := Block88576.hc11143661, hpExp := Block88576.hpExp1143661, ht := by decide },
  { original := ⟨88709, by norm_num⟩, p := 1143679, hp := Block88576.hp1143679, r := 673754, t := 795210, hrt := by decide, hc1 := Block88576.hc11143679, hpExp := Block88576.hpExp1143679, ht := by decide },
  { original := ⟨88710, by norm_num⟩, p := 1143697, hp := Block88576.hp1143697, r := 477815, t := 931295, hrt := by decide, hc1 := Block88576.hc11143697, hpExp := Block88576.hpExp1143697, ht := by decide },
  { original := ⟨88711, by norm_num⟩, p := 1143719, hp := Block88576.hp1143719, r := 926981, t := 285383, hrt := by decide, hc1 := Block88576.hc11143719, hpExp := Block88576.hpExp1143719, ht := by decide },
  { original := ⟨88712, by norm_num⟩, p := 1143749, hp := Block88576.hp1143749, r := 783967, t := 1046788, hrt := by decide, hc1 := Block88576.hc11143749, hpExp := Block88576.hpExp1143749, ht := by decide },
  { original := ⟨88713, by norm_num⟩, p := 1143763, hp := Block88576.hp1143763, r := 441071, t := 193623, hrt := by decide, hc1 := Block88576.hc11143763, hpExp := Block88576.hpExp1143763, ht := by decide },
  { original := ⟨88714, by norm_num⟩, p := 1143763, hp := Block88576.hp1143763, r := 925811, t := 733589, hrt := by decide, hc1 := Block88576.hc11143763, hpExp := Block88576.hpExp1143763, ht := by decide },
  { original := ⟨88715, by norm_num⟩, p := 1143763, hp := Block88576.hp1143763, r := 974431, t := 216551, hrt := by decide, hc1 := Block88576.hc11143763, hpExp := Block88576.hpExp1143763, ht := by decide },
  { original := ⟨88716, by norm_num⟩, p := 1143799, hp := Block88576.hp1143799, r := 1081607, t := 993258, hrt := by decide, hc1 := Block88576.hc11143799, hpExp := Block88576.hpExp1143799, ht := by decide },
  { original := ⟨88717, by norm_num⟩, p := 1143803, hp := Block88576.hp1143803, r := 833432, t := 126629, hrt := by decide, hc1 := Block88576.hc11143803, hpExp := Block88576.hpExp1143803, ht := by decide },
  { original := ⟨88718, by norm_num⟩, p := 1143809, hp := Block88576.hp1143809, r := 895428, t := 1141839, hrt := by decide, hc1 := Block88576.hc11143809, hpExp := Block88576.hpExp1143809, ht := by decide },
  { original := ⟨88719, by norm_num⟩, p := 1143817, hp := Block88576.hp1143817, r := 599486, t := 1142069, hrt := by decide, hc1 := Block88576.hc11143817, hpExp := Block88576.hpExp1143817, ht := by decide },
  { original := ⟨88720, by norm_num⟩, p := 1143829, hp := Block88576.hp1143829, r := 141199, t := 430672, hrt := by decide, hc1 := Block88576.hc11143829, hpExp := Block88576.hpExp1143829, ht := by decide },
  { original := ⟨88721, by norm_num⟩, p := 1143851, hp := Block88576.hp1143851, r := 91526, t := 1091058, hrt := by decide, hc1 := Block88576.hc11143851, hpExp := Block88576.hpExp1143851, ht := by decide },
  { original := ⟨88722, by norm_num⟩, p := 1143893, hp := Block88576.hp1143893, r := 774110, t := 539970, hrt := by decide, hc1 := Block88576.hc11143893, hpExp := Block88576.hpExp1143893, ht := by decide },
  { original := ⟨88723, by norm_num⟩, p := 1143893, hp := Block88576.hp1143893, r := 914093, t := 622621, hrt := by decide, hc1 := Block88576.hc11143893, hpExp := Block88576.hpExp1143893, ht := by decide },
  { original := ⟨88724, by norm_num⟩, p := 1143893, hp := Block88576.hp1143893, r := 958161, t := 1125195, hrt := by decide, hc1 := Block88576.hc11143893, hpExp := Block88576.hpExp1143893, ht := by decide },
  { original := ⟨88725, by norm_num⟩, p := 1143949, hp := Block88576.hp1143949, r := 131710, t := 303909, hrt := by decide, hc1 := Block88576.hc11143949, hpExp := Block88576.hpExp1143949, ht := by decide },
  { original := ⟨88726, by norm_num⟩, p := 1143977, hp := Block88576.hp1143977, r := 298102, t := 687151, hrt := by decide, hc1 := Block88576.hc11143977, hpExp := Block88576.hpExp1143977, ht := by decide },
  { original := ⟨88727, by norm_num⟩, p := 1143977, hp := Block88576.hp1143977, r := 447151, t := 378024, hrt := by decide, hc1 := Block88576.hc11143977, hpExp := Block88576.hpExp1143977, ht := by decide },
  { original := ⟨88728, by norm_num⟩, p := 1143977, hp := Block88576.hp1143977, r := 541739, t := 78802, hrt := by decide, hc1 := Block88576.hc11143977, hpExp := Block88576.hpExp1143977, ht := by decide },
  { original := ⟨88729, by norm_num⟩, p := 1144007, hp := Block88576.hp1144007, r := 777779, t := 133713, hrt := by decide, hc1 := Block88576.hc11144007, hpExp := Block88576.hpExp1144007, ht := by decide },
  { original := ⟨88730, by norm_num⟩, p := 1144037, hp := Block88576.hp1144037, r := 607102, t := 921253, hrt := by decide, hc1 := Block88576.hc11144037, hpExp := Block88576.hpExp1144037, ht := by decide },
  { original := ⟨88731, by norm_num⟩, p := 1144081, hp := Block88576.hp1144081, r := 653350, t := 564749, hrt := by decide, hc1 := Block88576.hc11144081, hpExp := Block88576.hpExp1144081, ht := by decide },
  { original := ⟨88732, by norm_num⟩, p := 1144103, hp := Block88576.hp1144103, r := 283031, t := 90995, hrt := by decide, hc1 := Block88576.hc11144103, hpExp := Block88576.hpExp1144103, ht := by decide },
  { original := ⟨88733, by norm_num⟩, p := 1144103, hp := Block88576.hp1144103, r := 322674, t := 475072, hrt := by decide, hc1 := Block88576.hc11144103, hpExp := Block88576.hpExp1144103, ht := by decide },
  { original := ⟨88734, by norm_num⟩, p := 1144103, hp := Block88576.hp1144103, r := 796061, t := 578036, hrt := by decide, hc1 := Block88576.hc11144103, hpExp := Block88576.hpExp1144103, ht := by decide },
  { original := ⟨88735, by norm_num⟩, p := 1144139, hp := Block88576.hp1144139, r := 493827, t := 381432, hrt := by decide, hc1 := Block88576.hc11144139, hpExp := Block88576.hpExp1144139, ht := by decide },
  { original := ⟨88736, by norm_num⟩, p := 1144141, hp := Block88576.hp1144141, r := 694099, t := 1019530, hrt := by decide, hc1 := Block88576.hc11144141, hpExp := Block88576.hpExp1144141, ht := by decide },
  { original := ⟨88737, by norm_num⟩, p := 1144153, hp := Block88576.hp1144153, r := 401976, t := 923715, hrt := by decide, hc1 := Block88576.hc11144153, hpExp := Block88576.hpExp1144153, ht := by decide },
  { original := ⟨88738, by norm_num⟩, p := 1144163, hp := Block88576.hp1144163, r := 297227, t := 233501, hrt := by decide, hc1 := Block88576.hc11144163, hpExp := Block88576.hpExp1144163, ht := by decide },
  { original := ⟨88739, by norm_num⟩, p := 1144163, hp := Block88576.hp1144163, r := 333901, t := 331422, hrt := by decide, hc1 := Block88576.hc11144163, hpExp := Block88576.hpExp1144163, ht := by decide },
  { original := ⟨88740, by norm_num⟩, p := 1144163, hp := Block88576.hp1144163, r := 921673, t := 579240, hrt := by decide, hc1 := Block88576.hc11144163, hpExp := Block88576.hpExp1144163, ht := by decide },
  { original := ⟨88741, by norm_num⟩, p := 1144223, hp := Block88576.hp1144223, r := 208182, t := 960468, hrt := by decide, hc1 := Block88576.hc11144223, hpExp := Block88576.hpExp1144223, ht := by decide },
  { original := ⟨88742, by norm_num⟩, p := 1144223, hp := Block88576.hp1144223, r := 404244, t := 831527, hrt := by decide, hc1 := Block88576.hc11144223, hpExp := Block88576.hpExp1144223, ht := by decide },
  { original := ⟨88743, by norm_num⟩, p := 1144223, hp := Block88576.hp1144223, r := 862880, t := 496451, hrt := by decide, hc1 := Block88576.hc11144223, hpExp := Block88576.hpExp1144223, ht := by decide },
  { original := ⟨88744, by norm_num⟩, p := 1144243, hp := Block88576.hp1144243, r := 600253, t := 399446, hrt := by decide, hc1 := Block88576.hc11144243, hpExp := Block88576.hpExp1144243, ht := by decide },
  { original := ⟨88745, by norm_num⟩, p := 1144327, hp := Block88576.hp1144327, r := 12302, t := 309248, hrt := by decide, hc1 := Block88576.hc11144327, hpExp := Block88576.hpExp1144327, ht := by decide },
  { original := ⟨88746, by norm_num⟩, p := 1144343, hp := Block88576.hp1144343, r := 260487, t := 980300, hrt := by decide, hc1 := Block88576.hc11144343, hpExp := Block88576.hpExp1144343, ht := by decide },
  { original := ⟨88747, by norm_num⟩, p := 1144349, hp := Block88576.hp1144349, r := 1072271, t := 664642, hrt := by decide, hc1 := Block88576.hc11144349, hpExp := Block88576.hpExp1144349, ht := by decide },
  { original := ⟨88748, by norm_num⟩, p := 1144357, hp := Block88576.hp1144357, r := 886390, t := 745707, hrt := by decide, hc1 := Block88576.hc11144357, hpExp := Block88576.hpExp1144357, ht := by decide },
  { original := ⟨88749, by norm_num⟩, p := 1144393, hp := Block88576.hp1144393, r := 411638, t := 456167, hrt := by decide, hc1 := Block88576.hc11144393, hpExp := Block88576.hpExp1144393, ht := by decide },
  { original := ⟨88750, by norm_num⟩, p := 1144393, hp := Block88576.hp1144393, r := 575399, t := 131447, hrt := by decide, hc1 := Block88576.hc11144393, hpExp := Block88576.hpExp1144393, ht := by decide },
  { original := ⟨88751, by norm_num⟩, p := 1144393, hp := Block88576.hp1144393, r := 837390, t := 556779, hrt := by decide, hc1 := Block88576.hc11144393, hpExp := Block88576.hpExp1144393, ht := by decide },
  { original := ⟨88752, by norm_num⟩, p := 1144399, hp := Block88576.hp1144399, r := 326186, t := 883467, hrt := by decide, hc1 := Block88576.hc11144399, hpExp := Block88576.hpExp1144399, ht := by decide },
  { original := ⟨88753, by norm_num⟩, p := 1144417, hp := Block88576.hp1144417, r := 410941, t := 1060287, hrt := by decide, hc1 := Block88576.hc11144417, hpExp := Block88576.hpExp1144417, ht := by decide },
  { original := ⟨88754, by norm_num⟩, p := 1144417, hp := Block88576.hp1144417, r := 888215, t := 85730, hrt := by decide, hc1 := Block88576.hc11144417, hpExp := Block88576.hpExp1144417, ht := by decide },
  { original := ⟨88755, by norm_num⟩, p := 1144417, hp := Block88576.hp1144417, r := 1144098, t := 1142817, hrt := by decide, hc1 := Block88576.hc11144417, hpExp := Block88576.hpExp1144417, ht := by decide },
  { original := ⟨88756, by norm_num⟩, p := 1144441, hp := Block88576.hp1144441, r := 291179, t := 28443, hrt := by decide, hc1 := Block88576.hc11144441, hpExp := Block88576.hpExp1144441, ht := by decide },
  { original := ⟨88757, by norm_num⟩, p := 1144453, hp := Block88576.hp1144453, r := 79907, t := 443294, hrt := by decide, hc1 := Block88576.hc11144453, hpExp := Block88576.hpExp1144453, ht := by decide },
  { original := ⟨88758, by norm_num⟩, p := 1144477, hp := Block88576.hp1144477, r := 700638, t := 1039302, hrt := by decide, hc1 := Block88576.hc11144477, hpExp := Block88576.hpExp1144477, ht := by decide },
  { original := ⟨88759, by norm_num⟩, p := 1144483, hp := Block88576.hp1144483, r := 48294, t := 197904, hrt := by decide, hc1 := Block88576.hc11144483, hpExp := Block88576.hpExp1144483, ht := by decide },
  { original := ⟨88760, by norm_num⟩, p := 1144483, hp := Block88576.hp1144483, r := 136581, t := 807497, hrt := by decide, hc1 := Block88576.hc11144483, hpExp := Block88576.hpExp1144483, ht := by decide },
  { original := ⟨88761, by norm_num⟩, p := 1144483, hp := Block88576.hp1144483, r := 917787, t := 139082, hrt := by decide, hc1 := Block88576.hc11144483, hpExp := Block88576.hpExp1144483, ht := by decide },
  { original := ⟨88762, by norm_num⟩, p := 1144499, hp := Block88576.hp1144499, r := 642631, t := 386188, hrt := by decide, hc1 := Block88576.hc11144499, hpExp := Block88576.hpExp1144499, ht := by decide },
  { original := ⟨88763, by norm_num⟩, p := 1144519, hp := Block88576.hp1144519, r := 643745, t := 763394, hrt := by decide, hc1 := Block88576.hc11144519, hpExp := Block88576.hpExp1144519, ht := by decide },
  { original := ⟨88764, by norm_num⟩, p := 1144523, hp := Block88576.hp1144523, r := 401837, t := 476219, hrt := by decide, hc1 := Block88576.hc11144523, hpExp := Block88576.hpExp1144523, ht := by decide },
  { original := ⟨88765, by norm_num⟩, p := 1144523, hp := Block88576.hp1144523, r := 688637, t := 787507, hrt := by decide, hc1 := Block88576.hc11144523, hpExp := Block88576.hpExp1144523, ht := by decide },
  { original := ⟨88766, by norm_num⟩, p := 1144523, hp := Block88576.hp1144523, r := 689197, t := 1025320, hrt := by decide, hc1 := Block88576.hc11144523, hpExp := Block88576.hpExp1144523, ht := by decide },
  { original := ⟨88767, by norm_num⟩, p := 1144529, hp := Block88576.hp1144529, r := 534467, t := 965085, hrt := by decide, hc1 := Block88576.hc11144529, hpExp := Block88576.hpExp1144529, ht := by decide },
  { original := ⟨88768, by norm_num⟩, p := 1144537, hp := Block88576.hp1144537, r := 1076853, t := 661831, hrt := by decide, hc1 := Block88576.hc11144537, hpExp := Block88576.hpExp1144537, ht := by decide },
  { original := ⟨88769, by norm_num⟩, p := 1144603, hp := Block88576.hp1144603, r := 172267, t := 156863, hrt := by decide, hc1 := Block88576.hc11144603, hpExp := Block88576.hpExp1144603, ht := by decide },
  { original := ⟨88770, by norm_num⟩, p := 1144607, hp := Block88576.hp1144607, r := 751673, t := 329184, hrt := by decide, hc1 := Block88576.hc11144607, hpExp := Block88576.hpExp1144607, ht := by decide },
  { original := ⟨88771, by norm_num⟩, p := 1144621, hp := Block88576.hp1144621, r := 583288, t := 677655, hrt := by decide, hc1 := Block88576.hc11144621, hpExp := Block88576.hpExp1144621, ht := by decide },
  { original := ⟨88772, by norm_num⟩, p := 1144643, hp := Block88576.hp1144643, r := 260735, t := 978358, hrt := by decide, hc1 := Block88576.hc11144643, hpExp := Block88576.hpExp1144643, ht := by decide },
  { original := ⟨88773, by norm_num⟩, p := 1144657, hp := Block88576.hp1144657, r := 179516, t := 280506, hrt := by decide, hc1 := Block88576.hc11144657, hpExp := Block88576.hpExp1144657, ht := by decide },
  { original := ⟨88774, by norm_num⟩, p := 1144657, hp := Block88576.hp1144657, r := 634408, t := 847677, hrt := by decide, hc1 := Block88576.hc11144657, hpExp := Block88576.hpExp1144657, ht := by decide },
  { original := ⟨88775, by norm_num⟩, p := 1144657, hp := Block88576.hp1144657, r := 915923, t := 16474, hrt := by decide, hc1 := Block88576.hc11144657, hpExp := Block88576.hpExp1144657, ht := by decide },
  { original := ⟨88776, by norm_num⟩, p := 1144667, hp := Block88576.hp1144667, r := 131646, t := 747328, hrt := by decide, hc1 := Block88576.hc11144667, hpExp := Block88576.hpExp1144667, ht := by decide },
  { original := ⟨88777, by norm_num⟩, p := 1144667, hp := Block88576.hp1144667, r := 219818, t := 925761, hrt := by decide, hc1 := Block88576.hc11144667, hpExp := Block88576.hpExp1144667, ht := by decide },
  { original := ⟨88778, by norm_num⟩, p := 1144667, hp := Block88576.hp1144667, r := 855449, t := 616245, hrt := by decide, hc1 := Block88576.hc11144667, hpExp := Block88576.hpExp1144667, ht := by decide },
  { original := ⟨88779, by norm_num⟩, p := 1144691, hp := Block88576.hp1144691, r := 401253, t := 185045, hrt := by decide, hc1 := Block88576.hc11144691, hpExp := Block88576.hpExp1144691, ht := by decide },
  { original := ⟨88780, by norm_num⟩, p := 1144721, hp := Block88576.hp1144721, r := 1098656, t := 450384, hrt := by decide, hc1 := Block88576.hc11144721, hpExp := Block88576.hpExp1144721, ht := by decide },
  { original := ⟨88781, by norm_num⟩, p := 1144727, hp := Block88576.hp1144727, r := 80391, t := 405969, hrt := by decide, hc1 := Block88576.hc11144727, hpExp := Block88576.hpExp1144727, ht := by decide },
  { original := ⟨88782, by norm_num⟩, p := 1144739, hp := Block88576.hp1144739, r := 33397, t := 1101524, hrt := by decide, hc1 := Block88576.hc11144739, hpExp := Block88576.hpExp1144739, ht := by decide },
  { original := ⟨88783, by norm_num⟩, p := 1144739, hp := Block88576.hp1144739, r := 673203, t := 570605, hrt := by decide, hc1 := Block88576.hc11144739, hpExp := Block88576.hpExp1144739, ht := by decide },
  { original := ⟨88784, by norm_num⟩, p := 1144739, hp := Block88576.hp1144739, r := 989851, t := 617349, hrt := by decide, hc1 := Block88576.hc11144739, hpExp := Block88576.hpExp1144739, ht := by decide },
  { original := ⟨88785, by norm_num⟩, p := 1144783, hp := Block88576.hp1144783, r := 203870, t := 131468, hrt := by decide, hc1 := Block88576.hc11144783, hpExp := Block88576.hpExp1144783, ht := by decide },
  { original := ⟨88786, by norm_num⟩, p := 1144837, hp := Block88576.hp1144837, r := 118870, t := 1115476, hrt := by decide, hc1 := Block88576.hc11144837, hpExp := Block88576.hpExp1144837, ht := by decide },
  { original := ⟨88787, by norm_num⟩, p := 1144877, hp := Block88576.hp1144877, r := 183585, t := 712486, hrt := by decide, hc1 := Block88576.hc11144877, hpExp := Block88576.hpExp1144877, ht := by decide },
  { original := ⟨88788, by norm_num⟩, p := 1144877, hp := Block88576.hp1144877, r := 348279, t := 380383, hrt := by decide, hc1 := Block88576.hc11144877, hpExp := Block88576.hpExp1144877, ht := by decide },
  { original := ⟨88789, by norm_num⟩, p := 1144877, hp := Block88576.hp1144877, r := 477285, t := 52008, hrt := by decide, hc1 := Block88576.hc11144877, hpExp := Block88576.hpExp1144877, ht := by decide },
  { original := ⟨88790, by norm_num⟩, p := 1144879, hp := Block88576.hp1144879, r := 652676, t := 1008992, hrt := by decide, hc1 := Block88576.hc11144879, hpExp := Block88576.hpExp1144879, ht := by decide },
  { original := ⟨88791, by norm_num⟩, p := 1144889, hp := Block88576.hp1144889, r := 1123229, t := 863577, hrt := by decide, hc1 := Block88576.hc11144889, hpExp := Block88576.hpExp1144889, ht := by decide },
  { original := ⟨88792, by norm_num⟩, p := 1144901, hp := Block88576.hp1144901, r := 176333, t := 33159, hrt := by decide, hc1 := Block88576.hc11144901, hpExp := Block88576.hpExp1144901, ht := by decide },
  { original := ⟨88793, by norm_num⟩, p := 1144901, hp := Block88576.hp1144901, r := 234867, t := 832929, hrt := by decide, hc1 := Block88576.hc11144901, hpExp := Block88576.hpExp1144901, ht := by decide },
  { original := ⟨88794, by norm_num⟩, p := 1144901, hp := Block88576.hp1144901, r := 996480, t := 278813, hrt := by decide, hc1 := Block88576.hc11144901, hpExp := Block88576.hpExp1144901, ht := by decide },
  { original := ⟨88795, by norm_num⟩, p := 1144903, hp := Block88576.hp1144903, r := 492331, t := 315812, hrt := by decide, hc1 := Block88576.hc11144903, hpExp := Block88576.hpExp1144903, ht := by decide },
  { original := ⟨88796, by norm_num⟩, p := 1144907, hp := Block88576.hp1144907, r := 183057, t := 619912, hrt := by decide, hc1 := Block88576.hc11144907, hpExp := Block88576.hpExp1144907, ht := by decide },
  { original := ⟨88797, by norm_num⟩, p := 1144907, hp := Block88576.hp1144907, r := 230017, t := 123532, hrt := by decide, hc1 := Block88576.hc11144907, hpExp := Block88576.hpExp1144907, ht := by decide },
  { original := ⟨88798, by norm_num⟩, p := 1144907, hp := Block88576.hp1144907, r := 672822, t := 401463, hrt := by decide, hc1 := Block88576.hc11144907, hpExp := Block88576.hpExp1144907, ht := by decide },
  { original := ⟨88799, by norm_num⟩, p := 1144931, hp := Block88576.hp1144931, r := 1031229, t := 204124, hrt := by decide, hc1 := Block88576.hc11144931, hpExp := Block88576.hpExp1144931, ht := by decide },
  { original := ⟨88800, by norm_num⟩, p := 1144973, hp := Block88576.hp1144973, r := 139089, t := 637056, hrt := by decide, hc1 := Block88576.hc11144973, hpExp := Block88576.hpExp1144973, ht := by decide },
  { original := ⟨88801, by norm_num⟩, p := 1144981, hp := Block88576.hp1144981, r := 48432, t := 604363, hrt := by decide, hc1 := Block88576.hc11144981, hpExp := Block88576.hpExp1144981, ht := by decide },
  { original := ⟨88802, by norm_num⟩, p := 1145003, hp := Block88576.hp1145003, r := 56847, t := 345406, hrt := by decide, hc1 := Block88576.hc11145003, hpExp := Block88576.hpExp1145003, ht := by decide },
  { original := ⟨88803, by norm_num⟩, p := 1145021, hp := Block88576.hp1145021, r := 533241, t := 925765, hrt := by decide, hc1 := Block88576.hc11145021, hpExp := Block88576.hpExp1145021, ht := by decide },
  { original := ⟨88804, by norm_num⟩, p := 1145057, hp := Block88576.hp1145057, r := 511770, t := 476326, hrt := by decide, hc1 := Block88576.hc11145057, hpExp := Block88576.hpExp1145057, ht := by decide },
  { original := ⟨88805, by norm_num⟩, p := 1145059, hp := Block88576.hp1145059, r := 236303, t := 543430, hrt := by decide, hc1 := Block88576.hc11145059, hpExp := Block88576.hpExp1145059, ht := by decide },
  { original := ⟨88806, by norm_num⟩, p := 1145059, hp := Block88576.hp1145059, r := 805276, t := 310709, hrt := by decide, hc1 := Block88576.hc11145059, hpExp := Block88576.hpExp1145059, ht := by decide },
  { original := ⟨88807, by norm_num⟩, p := 1145059, hp := Block88576.hp1145059, r := 923831, t := 290920, hrt := by decide, hc1 := Block88576.hc11145059, hpExp := Block88576.hpExp1145059, ht := by decide },
  { original := ⟨88808, by norm_num⟩, p := 1145107, hp := Block88576.hp1145107, r := 79893, t := 913934, hrt := by decide, hc1 := Block88576.hc11145107, hpExp := Block88576.hpExp1145107, ht := by decide },
  { original := ⟨88809, by norm_num⟩, p := 1145129, hp := Block88576.hp1145129, r := 530394, t := 615194, hrt := by decide, hc1 := Block88576.hc11145129, hpExp := Block88576.hpExp1145129, ht := by decide },
  { original := ⟨88810, by norm_num⟩, p := 1145143, hp := Block88576.hp1145143, r := 100520, t := 340171, hrt := by decide, hc1 := Block88576.hc11145143, hpExp := Block88576.hpExp1145143, ht := by decide },
  { original := ⟨88811, by norm_num⟩, p := 1145143, hp := Block88576.hp1145143, r := 873183, t := 74949, hrt := by decide, hc1 := Block88576.hc11145143, hpExp := Block88576.hpExp1145143, ht := by decide },
  { original := ⟨88812, by norm_num⟩, p := 1145143, hp := Block88576.hp1145143, r := 923102, t := 730023, hrt := by decide, hc1 := Block88576.hc11145143, hpExp := Block88576.hpExp1145143, ht := by decide },
  { original := ⟨88813, by norm_num⟩, p := 1145189, hp := Block88576.hp1145189, r := 995091, t := 1116601, hrt := by decide, hc1 := Block88576.hc11145189, hpExp := Block88576.hpExp1145189, ht := by decide },
  { original := ⟨88814, by norm_num⟩, p := 1145191, hp := Block88576.hp1145191, r := 865127, t := 957946, hrt := by decide, hc1 := Block88576.hc11145191, hpExp := Block88576.hpExp1145191, ht := by decide },
  { original := ⟨88815, by norm_num⟩, p := 1145203, hp := Block88576.hp1145203, r := 152921, t := 900552, hrt := by decide, hc1 := Block88576.hc11145203, hpExp := Block88576.hpExp1145203, ht := by decide },
  { original := ⟨88816, by norm_num⟩, p := 1145203, hp := Block88576.hp1145203, r := 825881, t := 872434, hrt := by decide, hc1 := Block88576.hc11145203, hpExp := Block88576.hpExp1145203, ht := by decide },
  { original := ⟨88817, by norm_num⟩, p := 1145203, hp := Block88576.hp1145203, r := 970232, t := 517420, hrt := by decide, hc1 := Block88576.hc11145203, hpExp := Block88576.hpExp1145203, ht := by decide },
  { original := ⟨88818, by norm_num⟩, p := 1145227, hp := Block88576.hp1145227, r := 274519, t := 650444, hrt := by decide, hc1 := Block88576.hc11145227, hpExp := Block88576.hpExp1145227, ht := by decide },
  { original := ⟨88819, by norm_num⟩, p := 1145269, hp := Block88576.hp1145269, r := 316476, t := 1119345, hrt := by decide, hc1 := Block88576.hc11145269, hpExp := Block88576.hpExp1145269, ht := by decide },
  { original := ⟨88820, by norm_num⟩, p := 1145281, hp := Block88576.hp1145281, r := 26760, t := 1137614, hrt := by decide, hc1 := Block88576.hc11145281, hpExp := Block88576.hpExp1145281, ht := by decide },
  { original := ⟨88821, by norm_num⟩, p := 1145281, hp := Block88576.hp1145281, r := 123325, t := 746235, hrt := by decide, hc1 := Block88576.hc11145281, hpExp := Block88576.hpExp1145281, ht := by decide },
  { original := ⟨88822, by norm_num⟩, p := 1145281, hp := Block88576.hp1145281, r := 294266, t := 406713, hrt := by decide, hc1 := Block88576.hc11145281, hpExp := Block88576.hpExp1145281, ht := by decide },
  { original := ⟨88823, by norm_num⟩, p := 1145293, hp := Block88576.hp1145293, r := 48868, t := 664050, hrt := by decide, hc1 := Block88576.hc11145293, hpExp := Block88576.hpExp1145293, ht := by decide },
  { original := ⟨88824, by norm_num⟩, p := 1145299, hp := Block88576.hp1145299, r := 332429, t := 1117136, hrt := by decide, hc1 := Block88576.hc11145299, hpExp := Block88576.hpExp1145299, ht := by decide },
  { original := ⟨88825, by norm_num⟩, p := 1145299, hp := Block88576.hp1145299, r := 548164, t := 172682, hrt := by decide, hc1 := Block88576.hc11145299, hpExp := Block88576.hpExp1145299, ht := by decide },
  { original := ⟨88826, by norm_num⟩, p := 1145299, hp := Block88576.hp1145299, r := 698224, t := 1000780, hrt := by decide, hc1 := Block88576.hc11145299, hpExp := Block88576.hpExp1145299, ht := by decide },
  { original := ⟨88827, by norm_num⟩, p := 1145311, hp := Block88576.hp1145311, r := 339499, t := 463778, hrt := by decide, hc1 := Block88576.hc11145311, hpExp := Block88576.hpExp1145311, ht := by decide },
  { original := ⟨88828, by norm_num⟩, p := 1145311, hp := Block88576.hp1145311, r := 494211, t := 975547, hrt := by decide, hc1 := Block88576.hc11145311, hpExp := Block88576.hpExp1145311, ht := by decide },
  { original := ⟨88829, by norm_num⟩, p := 1145311, hp := Block88576.hp1145311, r := 992467, t := 851297, hrt := by decide, hc1 := Block88576.hc11145311, hpExp := Block88576.hpExp1145311, ht := by decide },
  { original := ⟨88830, by norm_num⟩, p := 1145329, hp := Block88576.hp1145329, r := 258799, t := 607209, hrt := by decide, hc1 := Block88576.hc11145329, hpExp := Block88576.hpExp1145329, ht := by decide },
  { original := ⟨88831, by norm_num⟩, p := 1145359, hp := Block88576.hp1145359, r := 859455, t := 252387, hrt := by decide, hc1 := Block88576.hc11145359, hpExp := Block88576.hpExp1145359, ht := by decide },
  { original := ⟨88832, by norm_num⟩, p := 1145369, hp := Block88576.hp1145369, r := 173994, t := 170390, hrt := by decide, hc1 := Block88576.hc11145369, hpExp := Block88576.hpExp1145369, ht := by decide },
  { original := ⟨88833, by norm_num⟩, p := 1145369, hp := Block88576.hp1145369, r := 439756, t := 558761, hrt := by decide, hc1 := Block88576.hc11145369, hpExp := Block88576.hpExp1145369, ht := by decide },
  { original := ⟨88834, by norm_num⟩, p := 1145369, hp := Block88576.hp1145369, r := 576342, t := 416218, hrt := by decide, hc1 := Block88576.hc11145369, hpExp := Block88576.hpExp1145369, ht := by decide },
  { original := ⟨88835, by norm_num⟩, p := 1145371, hp := Block88576.hp1145371, r := 630199, t := 738105, hrt := by decide, hc1 := Block88576.hc11145371, hpExp := Block88576.hpExp1145371, ht := by decide },
  { original := ⟨88836, by norm_num⟩, p := 1145381, hp := Block88576.hp1145381, r := 21672, t := 544730, hrt := by decide, hc1 := Block88576.hc11145381, hpExp := Block88576.hpExp1145381, ht := by decide },
  { original := ⟨88837, by norm_num⟩, p := 1145381, hp := Block88576.hp1145381, r := 265323, t := 25020, hrt := by decide, hc1 := Block88576.hc11145381, hpExp := Block88576.hpExp1145381, ht := by decide },
  { original := ⟨88838, by norm_num⟩, p := 1145381, hp := Block88576.hp1145381, r := 762172, t := 575631, hrt := by decide, hc1 := Block88576.hc11145381, hpExp := Block88576.hpExp1145381, ht := by decide },
  { original := ⟨88839, by norm_num⟩, p := 1145387, hp := Block88576.hp1145387, r := 216651, t := 241667, hrt := by decide, hc1 := Block88576.hc11145387, hpExp := Block88576.hpExp1145387, ht := by decide },
  { original := ⟨88840, by norm_num⟩, p := 1145393, hp := Block88576.hp1145393, r := 521953, t := 654778, hrt := by decide, hc1 := Block88576.hc11145393, hpExp := Block88576.hpExp1145393, ht := by decide },
  { original := ⟨88841, by norm_num⟩, p := 1145393, hp := Block88576.hp1145393, r := 741562, t := 632986, hrt := by decide, hc1 := Block88576.hc11145393, hpExp := Block88576.hpExp1145393, ht := by decide },
  { original := ⟨88842, by norm_num⟩, p := 1145393, hp := Block88576.hp1145393, r := 972832, t := 1003022, hrt := by decide, hc1 := Block88576.hc11145393, hpExp := Block88576.hpExp1145393, ht := by decide },
  { original := ⟨88843, by norm_num⟩, p := 1145411, hp := Block88576.hp1145411, r := 588803, t := 715424, hrt := by decide, hc1 := Block88576.hc11145411, hpExp := Block88576.hpExp1145411, ht := by decide },
  { original := ⟨88844, by norm_num⟩, p := 1145461, hp := Block88576.hp1145461, r := 998879, t := 69450, hrt := by decide, hc1 := Block88576.hc11145461, hpExp := Block88576.hpExp1145461, ht := by decide },
  { original := ⟨88845, by norm_num⟩, p := 1145479, hp := Block88576.hp1145479, r := 71826, t := 150486, hrt := by decide, hc1 := Block88576.hc11145479, hpExp := Block88576.hpExp1145479, ht := by decide },
  { original := ⟨88846, by norm_num⟩, p := 1145479, hp := Block88576.hp1145479, r := 467145, t := 527311, hrt := by decide, hc1 := Block88576.hc11145479, hpExp := Block88576.hpExp1145479, ht := by decide },
  { original := ⟨88847, by norm_num⟩, p := 1145479, hp := Block88576.hp1145479, r := 1006531, t := 467682, hrt := by decide, hc1 := Block88576.hc11145479, hpExp := Block88576.hpExp1145479, ht := by decide },
  { original := ⟨88848, by norm_num⟩, p := 1145533, hp := Block88576.hp1145533, r := 118874, t := 107050, hrt := by decide, hc1 := Block88576.hc11145533, hpExp := Block88576.hpExp1145533, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime88576 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert88576 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert88576_original : CertSeq 88576 cert88576 := by intro i; fin_cases i <;> rfl

theorem cert88576_rawRoot (i : Fin 256) : rawEval (cert88576 i).p (cert88576 i).r = 0 := by
  exact cert_rawRoot (cert88576 i)

@[simp] theorem prime88576_absNorm (i : Fin 256) :
    (prime88576 i).asIdeal.absNorm = (cert88576 i).p := by
  simp [prime88576]

@[simp] theorem prime88576_inertiaDeg (i : Fin 256) :
    (prime88576 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime88576]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert88576_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert88576_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime88576_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime88576_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
