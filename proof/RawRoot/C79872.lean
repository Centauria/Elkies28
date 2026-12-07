import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block79872
theorem hp1020353 : Nat.Prime 1020353 := by norm_num
theorem hc11020353 : (K28Cubic.c1 : ZMod 1020353) ≠ 0 := by decide
theorem hpExp1020353 : ¬ 1020353 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1020353 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1020389 : Nat.Prime 1020389 := by norm_num
theorem hc11020389 : (K28Cubic.c1 : ZMod 1020389) ≠ 0 := by decide
theorem hpExp1020389 : ¬ 1020389 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1020389 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1020401 : Nat.Prime 1020401 := by norm_num
theorem hc11020401 : (K28Cubic.c1 : ZMod 1020401) ≠ 0 := by decide
theorem hpExp1020401 : ¬ 1020401 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1020401 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1020413 : Nat.Prime 1020413 := by norm_num
theorem hc11020413 : (K28Cubic.c1 : ZMod 1020413) ≠ 0 := by decide
theorem hpExp1020413 : ¬ 1020413 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1020413 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1020431 : Nat.Prime 1020431 := by norm_num
theorem hc11020431 : (K28Cubic.c1 : ZMod 1020431) ≠ 0 := by decide
theorem hpExp1020431 : ¬ 1020431 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1020431 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1020451 : Nat.Prime 1020451 := by norm_num
theorem hc11020451 : (K28Cubic.c1 : ZMod 1020451) ≠ 0 := by decide
theorem hpExp1020451 : ¬ 1020451 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1020451 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1020457 : Nat.Prime 1020457 := by norm_num
theorem hc11020457 : (K28Cubic.c1 : ZMod 1020457) ≠ 0 := by decide
theorem hpExp1020457 : ¬ 1020457 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1020457 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1020491 : Nat.Prime 1020491 := by norm_num
theorem hc11020491 : (K28Cubic.c1 : ZMod 1020491) ≠ 0 := by decide
theorem hpExp1020491 : ¬ 1020491 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1020491 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1020517 : Nat.Prime 1020517 := by norm_num
theorem hc11020517 : (K28Cubic.c1 : ZMod 1020517) ≠ 0 := by decide
theorem hpExp1020517 : ¬ 1020517 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1020517 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1020529 : Nat.Prime 1020529 := by norm_num
theorem hc11020529 : (K28Cubic.c1 : ZMod 1020529) ≠ 0 := by decide
theorem hpExp1020529 : ¬ 1020529 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1020529 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1020541 : Nat.Prime 1020541 := by norm_num
theorem hc11020541 : (K28Cubic.c1 : ZMod 1020541) ≠ 0 := by decide
theorem hpExp1020541 : ¬ 1020541 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1020541 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1020557 : Nat.Prime 1020557 := by norm_num
theorem hc11020557 : (K28Cubic.c1 : ZMod 1020557) ≠ 0 := by decide
theorem hpExp1020557 : ¬ 1020557 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1020557 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1020583 : Nat.Prime 1020583 := by norm_num
theorem hc11020583 : (K28Cubic.c1 : ZMod 1020583) ≠ 0 := by decide
theorem hpExp1020583 : ¬ 1020583 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1020583 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1020619 : Nat.Prime 1020619 := by norm_num
theorem hc11020619 : (K28Cubic.c1 : ZMod 1020619) ≠ 0 := by decide
theorem hpExp1020619 : ¬ 1020619 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1020619 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1020683 : Nat.Prime 1020683 := by norm_num
theorem hc11020683 : (K28Cubic.c1 : ZMod 1020683) ≠ 0 := by decide
theorem hpExp1020683 : ¬ 1020683 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1020683 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1020689 : Nat.Prime 1020689 := by norm_num
theorem hc11020689 : (K28Cubic.c1 : ZMod 1020689) ≠ 0 := by decide
theorem hpExp1020689 : ¬ 1020689 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1020689 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1020707 : Nat.Prime 1020707 := by norm_num
theorem hc11020707 : (K28Cubic.c1 : ZMod 1020707) ≠ 0 := by decide
theorem hpExp1020707 : ¬ 1020707 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1020707 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1020709 : Nat.Prime 1020709 := by norm_num
theorem hc11020709 : (K28Cubic.c1 : ZMod 1020709) ≠ 0 := by decide
theorem hpExp1020709 : ¬ 1020709 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1020709 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1020751 : Nat.Prime 1020751 := by norm_num
theorem hc11020751 : (K28Cubic.c1 : ZMod 1020751) ≠ 0 := by decide
theorem hpExp1020751 : ¬ 1020751 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1020751 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1020779 : Nat.Prime 1020779 := by norm_num
theorem hc11020779 : (K28Cubic.c1 : ZMod 1020779) ≠ 0 := by decide
theorem hpExp1020779 : ¬ 1020779 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1020779 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1020797 : Nat.Prime 1020797 := by norm_num
theorem hc11020797 : (K28Cubic.c1 : ZMod 1020797) ≠ 0 := by decide
theorem hpExp1020797 : ¬ 1020797 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1020797 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1020821 : Nat.Prime 1020821 := by norm_num
theorem hc11020821 : (K28Cubic.c1 : ZMod 1020821) ≠ 0 := by decide
theorem hpExp1020821 : ¬ 1020821 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1020821 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1020823 : Nat.Prime 1020823 := by norm_num
theorem hc11020823 : (K28Cubic.c1 : ZMod 1020823) ≠ 0 := by decide
theorem hpExp1020823 : ¬ 1020823 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1020823 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1020827 : Nat.Prime 1020827 := by norm_num
theorem hc11020827 : (K28Cubic.c1 : ZMod 1020827) ≠ 0 := by decide
theorem hpExp1020827 : ¬ 1020827 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1020827 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1020839 : Nat.Prime 1020839 := by norm_num
theorem hc11020839 : (K28Cubic.c1 : ZMod 1020839) ≠ 0 := by decide
theorem hpExp1020839 : ¬ 1020839 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1020839 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1020841 : Nat.Prime 1020841 := by norm_num
theorem hc11020841 : (K28Cubic.c1 : ZMod 1020841) ≠ 0 := by decide
theorem hpExp1020841 : ¬ 1020841 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1020841 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1020847 : Nat.Prime 1020847 := by norm_num
theorem hc11020847 : (K28Cubic.c1 : ZMod 1020847) ≠ 0 := by decide
theorem hpExp1020847 : ¬ 1020847 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1020847 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1020853 : Nat.Prime 1020853 := by norm_num
theorem hc11020853 : (K28Cubic.c1 : ZMod 1020853) ≠ 0 := by decide
theorem hpExp1020853 : ¬ 1020853 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1020853 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1020881 : Nat.Prime 1020881 := by norm_num
theorem hc11020881 : (K28Cubic.c1 : ZMod 1020881) ≠ 0 := by decide
theorem hpExp1020881 : ¬ 1020881 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1020881 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1020893 : Nat.Prime 1020893 := by norm_num
theorem hc11020893 : (K28Cubic.c1 : ZMod 1020893) ≠ 0 := by decide
theorem hpExp1020893 : ¬ 1020893 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1020893 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1020913 : Nat.Prime 1020913 := by norm_num
theorem hc11020913 : (K28Cubic.c1 : ZMod 1020913) ≠ 0 := by decide
theorem hpExp1020913 : ¬ 1020913 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1020913 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1020959 : Nat.Prime 1020959 := by norm_num
theorem hc11020959 : (K28Cubic.c1 : ZMod 1020959) ≠ 0 := by decide
theorem hpExp1020959 : ¬ 1020959 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1020959 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1020961 : Nat.Prime 1020961 := by norm_num
theorem hc11020961 : (K28Cubic.c1 : ZMod 1020961) ≠ 0 := by decide
theorem hpExp1020961 : ¬ 1020961 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1020961 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1020973 : Nat.Prime 1020973 := by norm_num
theorem hc11020973 : (K28Cubic.c1 : ZMod 1020973) ≠ 0 := by decide
theorem hpExp1020973 : ¬ 1020973 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1020973 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1020977 : Nat.Prime 1020977 := by norm_num
theorem hc11020977 : (K28Cubic.c1 : ZMod 1020977) ≠ 0 := by decide
theorem hpExp1020977 : ¬ 1020977 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1020977 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1020979 : Nat.Prime 1020979 := by norm_num
theorem hc11020979 : (K28Cubic.c1 : ZMod 1020979) ≠ 0 := by decide
theorem hpExp1020979 : ¬ 1020979 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1020979 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1020989 : Nat.Prime 1020989 := by norm_num
theorem hc11020989 : (K28Cubic.c1 : ZMod 1020989) ≠ 0 := by decide
theorem hpExp1020989 : ¬ 1020989 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1020989 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1020991 : Nat.Prime 1020991 := by norm_num
theorem hc11020991 : (K28Cubic.c1 : ZMod 1020991) ≠ 0 := by decide
theorem hpExp1020991 : ¬ 1020991 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1020991 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1020997 : Nat.Prime 1020997 := by norm_num
theorem hc11020997 : (K28Cubic.c1 : ZMod 1020997) ≠ 0 := by decide
theorem hpExp1020997 : ¬ 1020997 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1020997 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1021001 : Nat.Prime 1021001 := by norm_num
theorem hc11021001 : (K28Cubic.c1 : ZMod 1021001) ≠ 0 := by decide
theorem hpExp1021001 : ¬ 1021001 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1021001 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1021019 : Nat.Prime 1021019 := by norm_num
theorem hc11021019 : (K28Cubic.c1 : ZMod 1021019) ≠ 0 := by decide
theorem hpExp1021019 : ¬ 1021019 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1021019 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1021043 : Nat.Prime 1021043 := by norm_num
theorem hc11021043 : (K28Cubic.c1 : ZMod 1021043) ≠ 0 := by decide
theorem hpExp1021043 : ¬ 1021043 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1021043 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1021067 : Nat.Prime 1021067 := by norm_num
theorem hc11021067 : (K28Cubic.c1 : ZMod 1021067) ≠ 0 := by decide
theorem hpExp1021067 : ¬ 1021067 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1021067 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1021081 : Nat.Prime 1021081 := by norm_num
theorem hc11021081 : (K28Cubic.c1 : ZMod 1021081) ≠ 0 := by decide
theorem hpExp1021081 : ¬ 1021081 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1021081 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1021093 : Nat.Prime 1021093 := by norm_num
theorem hc11021093 : (K28Cubic.c1 : ZMod 1021093) ≠ 0 := by decide
theorem hpExp1021093 : ¬ 1021093 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1021093 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1021123 : Nat.Prime 1021123 := by norm_num
theorem hc11021123 : (K28Cubic.c1 : ZMod 1021123) ≠ 0 := by decide
theorem hpExp1021123 : ¬ 1021123 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1021123 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1021159 : Nat.Prime 1021159 := by norm_num
theorem hc11021159 : (K28Cubic.c1 : ZMod 1021159) ≠ 0 := by decide
theorem hpExp1021159 : ¬ 1021159 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1021159 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1021183 : Nat.Prime 1021183 := by norm_num
theorem hc11021183 : (K28Cubic.c1 : ZMod 1021183) ≠ 0 := by decide
theorem hpExp1021183 : ¬ 1021183 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1021183 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1021199 : Nat.Prime 1021199 := by norm_num
theorem hc11021199 : (K28Cubic.c1 : ZMod 1021199) ≠ 0 := by decide
theorem hpExp1021199 : ¬ 1021199 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1021199 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1021243 : Nat.Prime 1021243 := by norm_num
theorem hc11021243 : (K28Cubic.c1 : ZMod 1021243) ≠ 0 := by decide
theorem hpExp1021243 : ¬ 1021243 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1021243 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1021253 : Nat.Prime 1021253 := by norm_num
theorem hc11021253 : (K28Cubic.c1 : ZMod 1021253) ≠ 0 := by decide
theorem hpExp1021253 : ¬ 1021253 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1021253 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1021259 : Nat.Prime 1021259 := by norm_num
theorem hc11021259 : (K28Cubic.c1 : ZMod 1021259) ≠ 0 := by decide
theorem hpExp1021259 : ¬ 1021259 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1021259 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1021261 : Nat.Prime 1021261 := by norm_num
theorem hc11021261 : (K28Cubic.c1 : ZMod 1021261) ≠ 0 := by decide
theorem hpExp1021261 : ¬ 1021261 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1021261 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1021283 : Nat.Prime 1021283 := by norm_num
theorem hc11021283 : (K28Cubic.c1 : ZMod 1021283) ≠ 0 := by decide
theorem hpExp1021283 : ¬ 1021283 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1021283 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1021291 : Nat.Prime 1021291 := by norm_num
theorem hc11021291 : (K28Cubic.c1 : ZMod 1021291) ≠ 0 := by decide
theorem hpExp1021291 : ¬ 1021291 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1021291 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1021297 : Nat.Prime 1021297 := by norm_num
theorem hc11021297 : (K28Cubic.c1 : ZMod 1021297) ≠ 0 := by decide
theorem hpExp1021297 : ¬ 1021297 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1021297 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1021303 : Nat.Prime 1021303 := by norm_num
theorem hc11021303 : (K28Cubic.c1 : ZMod 1021303) ≠ 0 := by decide
theorem hpExp1021303 : ¬ 1021303 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1021303 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1021327 : Nat.Prime 1021327 := by norm_num
theorem hc11021327 : (K28Cubic.c1 : ZMod 1021327) ≠ 0 := by decide
theorem hpExp1021327 : ¬ 1021327 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1021327 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1021367 : Nat.Prime 1021367 := by norm_num
theorem hc11021367 : (K28Cubic.c1 : ZMod 1021367) ≠ 0 := by decide
theorem hpExp1021367 : ¬ 1021367 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1021367 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1021373 : Nat.Prime 1021373 := by norm_num
theorem hc11021373 : (K28Cubic.c1 : ZMod 1021373) ≠ 0 := by decide
theorem hpExp1021373 : ¬ 1021373 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1021373 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1021381 : Nat.Prime 1021381 := by norm_num
theorem hc11021381 : (K28Cubic.c1 : ZMod 1021381) ≠ 0 := by decide
theorem hpExp1021381 : ¬ 1021381 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1021381 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1021417 : Nat.Prime 1021417 := by norm_num
theorem hc11021417 : (K28Cubic.c1 : ZMod 1021417) ≠ 0 := by decide
theorem hpExp1021417 : ¬ 1021417 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1021417 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1021457 : Nat.Prime 1021457 := by norm_num
theorem hc11021457 : (K28Cubic.c1 : ZMod 1021457) ≠ 0 := by decide
theorem hpExp1021457 : ¬ 1021457 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1021457 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1021463 : Nat.Prime 1021463 := by norm_num
theorem hc11021463 : (K28Cubic.c1 : ZMod 1021463) ≠ 0 := by decide
theorem hpExp1021463 : ¬ 1021463 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1021463 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1021483 : Nat.Prime 1021483 := by norm_num
theorem hc11021483 : (K28Cubic.c1 : ZMod 1021483) ≠ 0 := by decide
theorem hpExp1021483 : ¬ 1021483 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1021483 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1021541 : Nat.Prime 1021541 := by norm_num
theorem hc11021541 : (K28Cubic.c1 : ZMod 1021541) ≠ 0 := by decide
theorem hpExp1021541 : ¬ 1021541 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1021541 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1021561 : Nat.Prime 1021561 := by norm_num
theorem hc11021561 : (K28Cubic.c1 : ZMod 1021561) ≠ 0 := by decide
theorem hpExp1021561 : ¬ 1021561 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1021561 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1021577 : Nat.Prime 1021577 := by norm_num
theorem hc11021577 : (K28Cubic.c1 : ZMod 1021577) ≠ 0 := by decide
theorem hpExp1021577 : ¬ 1021577 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1021577 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1021627 : Nat.Prime 1021627 := by norm_num
theorem hc11021627 : (K28Cubic.c1 : ZMod 1021627) ≠ 0 := by decide
theorem hpExp1021627 : ¬ 1021627 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1021627 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1021651 : Nat.Prime 1021651 := by norm_num
theorem hc11021651 : (K28Cubic.c1 : ZMod 1021651) ≠ 0 := by decide
theorem hpExp1021651 : ¬ 1021651 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1021651 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1021663 : Nat.Prime 1021663 := by norm_num
theorem hc11021663 : (K28Cubic.c1 : ZMod 1021663) ≠ 0 := by decide
theorem hpExp1021663 : ¬ 1021663 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1021663 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1021673 : Nat.Prime 1021673 := by norm_num
theorem hc11021673 : (K28Cubic.c1 : ZMod 1021673) ≠ 0 := by decide
theorem hpExp1021673 : ¬ 1021673 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1021673 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1021697 : Nat.Prime 1021697 := by norm_num
theorem hc11021697 : (K28Cubic.c1 : ZMod 1021697) ≠ 0 := by decide
theorem hpExp1021697 : ¬ 1021697 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1021697 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1021747 : Nat.Prime 1021747 := by norm_num
theorem hc11021747 : (K28Cubic.c1 : ZMod 1021747) ≠ 0 := by decide
theorem hpExp1021747 : ¬ 1021747 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1021747 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1021753 : Nat.Prime 1021753 := by norm_num
theorem hc11021753 : (K28Cubic.c1 : ZMod 1021753) ≠ 0 := by decide
theorem hpExp1021753 : ¬ 1021753 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1021753 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1021759 : Nat.Prime 1021759 := by norm_num
theorem hc11021759 : (K28Cubic.c1 : ZMod 1021759) ≠ 0 := by decide
theorem hpExp1021759 : ¬ 1021759 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1021759 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1021777 : Nat.Prime 1021777 := by norm_num
theorem hc11021777 : (K28Cubic.c1 : ZMod 1021777) ≠ 0 := by decide
theorem hpExp1021777 : ¬ 1021777 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1021777 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1021793 : Nat.Prime 1021793 := by norm_num
theorem hc11021793 : (K28Cubic.c1 : ZMod 1021793) ≠ 0 := by decide
theorem hpExp1021793 : ¬ 1021793 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1021793 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1021861 : Nat.Prime 1021861 := by norm_num
theorem hc11021861 : (K28Cubic.c1 : ZMod 1021861) ≠ 0 := by decide
theorem hpExp1021861 : ¬ 1021861 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1021861 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1021879 : Nat.Prime 1021879 := by norm_num
theorem hc11021879 : (K28Cubic.c1 : ZMod 1021879) ≠ 0 := by decide
theorem hpExp1021879 : ¬ 1021879 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1021879 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1021897 : Nat.Prime 1021897 := by norm_num
theorem hc11021897 : (K28Cubic.c1 : ZMod 1021897) ≠ 0 := by decide
theorem hpExp1021897 : ¬ 1021897 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1021897 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1021907 : Nat.Prime 1021907 := by norm_num
theorem hc11021907 : (K28Cubic.c1 : ZMod 1021907) ≠ 0 := by decide
theorem hpExp1021907 : ¬ 1021907 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1021907 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1021919 : Nat.Prime 1021919 := by norm_num
theorem hc11021919 : (K28Cubic.c1 : ZMod 1021919) ≠ 0 := by decide
theorem hpExp1021919 : ¬ 1021919 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1021919 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1021961 : Nat.Prime 1021961 := by norm_num
theorem hc11021961 : (K28Cubic.c1 : ZMod 1021961) ≠ 0 := by decide
theorem hpExp1021961 : ¬ 1021961 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1021961 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1021963 : Nat.Prime 1021963 := by norm_num
theorem hc11021963 : (K28Cubic.c1 : ZMod 1021963) ≠ 0 := by decide
theorem hpExp1021963 : ¬ 1021963 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1021963 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1022011 : Nat.Prime 1022011 := by norm_num
theorem hc11022011 : (K28Cubic.c1 : ZMod 1022011) ≠ 0 := by decide
theorem hpExp1022011 : ¬ 1022011 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1022011 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1022017 : Nat.Prime 1022017 := by norm_num
theorem hc11022017 : (K28Cubic.c1 : ZMod 1022017) ≠ 0 := by decide
theorem hpExp1022017 : ¬ 1022017 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1022017 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1022053 : Nat.Prime 1022053 := by norm_num
theorem hc11022053 : (K28Cubic.c1 : ZMod 1022053) ≠ 0 := by decide
theorem hpExp1022053 : ¬ 1022053 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1022053 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1022059 : Nat.Prime 1022059 := by norm_num
theorem hc11022059 : (K28Cubic.c1 : ZMod 1022059) ≠ 0 := by decide
theorem hpExp1022059 : ¬ 1022059 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1022059 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1022083 : Nat.Prime 1022083 := by norm_num
theorem hc11022083 : (K28Cubic.c1 : ZMod 1022083) ≠ 0 := by decide
theorem hpExp1022083 : ¬ 1022083 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1022083 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1022113 : Nat.Prime 1022113 := by norm_num
theorem hc11022113 : (K28Cubic.c1 : ZMod 1022113) ≠ 0 := by decide
theorem hpExp1022113 : ¬ 1022113 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1022113 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1022123 : Nat.Prime 1022123 := by norm_num
theorem hc11022123 : (K28Cubic.c1 : ZMod 1022123) ≠ 0 := by decide
theorem hpExp1022123 : ¬ 1022123 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1022123 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1022129 : Nat.Prime 1022129 := by norm_num
theorem hc11022129 : (K28Cubic.c1 : ZMod 1022129) ≠ 0 := by decide
theorem hpExp1022129 : ¬ 1022129 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1022129 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1022137 : Nat.Prime 1022137 := by norm_num
theorem hc11022137 : (K28Cubic.c1 : ZMod 1022137) ≠ 0 := by decide
theorem hpExp1022137 : ¬ 1022137 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1022137 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1022167 : Nat.Prime 1022167 := by norm_num
theorem hc11022167 : (K28Cubic.c1 : ZMod 1022167) ≠ 0 := by decide
theorem hpExp1022167 : ¬ 1022167 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1022167 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1022179 : Nat.Prime 1022179 := by norm_num
theorem hc11022179 : (K28Cubic.c1 : ZMod 1022179) ≠ 0 := by decide
theorem hpExp1022179 : ¬ 1022179 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1022179 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1022183 : Nat.Prime 1022183 := by norm_num
theorem hc11022183 : (K28Cubic.c1 : ZMod 1022183) ≠ 0 := by decide
theorem hpExp1022183 : ¬ 1022183 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1022183 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1022191 : Nat.Prime 1022191 := by norm_num
theorem hc11022191 : (K28Cubic.c1 : ZMod 1022191) ≠ 0 := by decide
theorem hpExp1022191 : ¬ 1022191 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1022191 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1022201 : Nat.Prime 1022201 := by norm_num
theorem hc11022201 : (K28Cubic.c1 : ZMod 1022201) ≠ 0 := by decide
theorem hpExp1022201 : ¬ 1022201 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1022201 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1022209 : Nat.Prime 1022209 := by norm_num
theorem hc11022209 : (K28Cubic.c1 : ZMod 1022209) ≠ 0 := by decide
theorem hpExp1022209 : ¬ 1022209 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1022209 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1022237 : Nat.Prime 1022237 := by norm_num
theorem hc11022237 : (K28Cubic.c1 : ZMod 1022237) ≠ 0 := by decide
theorem hpExp1022237 : ¬ 1022237 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1022237 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1022243 : Nat.Prime 1022243 := by norm_num
theorem hc11022243 : (K28Cubic.c1 : ZMod 1022243) ≠ 0 := by decide
theorem hpExp1022243 : ¬ 1022243 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1022243 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1022249 : Nat.Prime 1022249 := by norm_num
theorem hc11022249 : (K28Cubic.c1 : ZMod 1022249) ≠ 0 := by decide
theorem hpExp1022249 : ¬ 1022249 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1022249 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1022291 : Nat.Prime 1022291 := by norm_num
theorem hc11022291 : (K28Cubic.c1 : ZMod 1022291) ≠ 0 := by decide
theorem hpExp1022291 : ¬ 1022291 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1022291 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1022303 : Nat.Prime 1022303 := by norm_num
theorem hc11022303 : (K28Cubic.c1 : ZMod 1022303) ≠ 0 := by decide
theorem hpExp1022303 : ¬ 1022303 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1022303 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1022341 : Nat.Prime 1022341 := by norm_num
theorem hc11022341 : (K28Cubic.c1 : ZMod 1022341) ≠ 0 := by decide
theorem hpExp1022341 : ¬ 1022341 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1022341 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1022377 : Nat.Prime 1022377 := by norm_num
theorem hc11022377 : (K28Cubic.c1 : ZMod 1022377) ≠ 0 := by decide
theorem hpExp1022377 : ¬ 1022377 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1022377 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1022381 : Nat.Prime 1022381 := by norm_num
theorem hc11022381 : (K28Cubic.c1 : ZMod 1022381) ≠ 0 := by decide
theorem hpExp1022381 : ¬ 1022381 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1022381 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1022387 : Nat.Prime 1022387 := by norm_num
theorem hc11022387 : (K28Cubic.c1 : ZMod 1022387) ≠ 0 := by decide
theorem hpExp1022387 : ¬ 1022387 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1022387 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1022443 : Nat.Prime 1022443 := by norm_num
theorem hc11022443 : (K28Cubic.c1 : ZMod 1022443) ≠ 0 := by decide
theorem hpExp1022443 : ¬ 1022443 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1022443 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1022449 : Nat.Prime 1022449 := by norm_num
theorem hc11022449 : (K28Cubic.c1 : ZMod 1022449) ≠ 0 := by decide
theorem hpExp1022449 : ¬ 1022449 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1022449 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1022501 : Nat.Prime 1022501 := by norm_num
theorem hc11022501 : (K28Cubic.c1 : ZMod 1022501) ≠ 0 := by decide
theorem hpExp1022501 : ¬ 1022501 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1022501 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1022503 : Nat.Prime 1022503 := by norm_num
theorem hc11022503 : (K28Cubic.c1 : ZMod 1022503) ≠ 0 := by decide
theorem hpExp1022503 : ¬ 1022503 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1022503 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1022507 : Nat.Prime 1022507 := by norm_num
theorem hc11022507 : (K28Cubic.c1 : ZMod 1022507) ≠ 0 := by decide
theorem hpExp1022507 : ¬ 1022507 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1022507 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1022509 : Nat.Prime 1022509 := by norm_num
theorem hc11022509 : (K28Cubic.c1 : ZMod 1022509) ≠ 0 := by decide
theorem hpExp1022509 : ¬ 1022509 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1022509 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1022513 : Nat.Prime 1022513 := by norm_num
theorem hc11022513 : (K28Cubic.c1 : ZMod 1022513) ≠ 0 := by decide
theorem hpExp1022513 : ¬ 1022513 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1022513 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1022531 : Nat.Prime 1022531 := by norm_num
theorem hc11022531 : (K28Cubic.c1 : ZMod 1022531) ≠ 0 := by decide
theorem hpExp1022531 : ¬ 1022531 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1022531 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1022573 : Nat.Prime 1022573 := by norm_num
theorem hc11022573 : (K28Cubic.c1 : ZMod 1022573) ≠ 0 := by decide
theorem hpExp1022573 : ¬ 1022573 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1022573 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1022629 : Nat.Prime 1022629 := by norm_num
theorem hc11022629 : (K28Cubic.c1 : ZMod 1022629) ≠ 0 := by decide
theorem hpExp1022629 : ¬ 1022629 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1022629 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1022639 : Nat.Prime 1022639 := by norm_num
theorem hc11022639 : (K28Cubic.c1 : ZMod 1022639) ≠ 0 := by decide
theorem hpExp1022639 : ¬ 1022639 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1022639 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1022653 : Nat.Prime 1022653 := by norm_num
theorem hc11022653 : (K28Cubic.c1 : ZMod 1022653) ≠ 0 := by decide
theorem hpExp1022653 : ¬ 1022653 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1022653 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1022677 : Nat.Prime 1022677 := by norm_num
theorem hc11022677 : (K28Cubic.c1 : ZMod 1022677) ≠ 0 := by decide
theorem hpExp1022677 : ¬ 1022677 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1022677 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1022683 : Nat.Prime 1022683 := by norm_num
theorem hc11022683 : (K28Cubic.c1 : ZMod 1022683) ≠ 0 := by decide
theorem hpExp1022683 : ¬ 1022683 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1022683 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1022689 : Nat.Prime 1022689 := by norm_num
theorem hc11022689 : (K28Cubic.c1 : ZMod 1022689) ≠ 0 := by decide
theorem hpExp1022689 : ¬ 1022689 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1022689 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1022701 : Nat.Prime 1022701 := by norm_num
theorem hc11022701 : (K28Cubic.c1 : ZMod 1022701) ≠ 0 := by decide
theorem hpExp1022701 : ¬ 1022701 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1022701 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1022719 : Nat.Prime 1022719 := by norm_num
theorem hc11022719 : (K28Cubic.c1 : ZMod 1022719) ≠ 0 := by decide
theorem hpExp1022719 : ¬ 1022719 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1022719 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1022761 : Nat.Prime 1022761 := by norm_num
theorem hc11022761 : (K28Cubic.c1 : ZMod 1022761) ≠ 0 := by decide
theorem hpExp1022761 : ¬ 1022761 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1022761 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1022797 : Nat.Prime 1022797 := by norm_num
theorem hc11022797 : (K28Cubic.c1 : ZMod 1022797) ≠ 0 := by decide
theorem hpExp1022797 : ¬ 1022797 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1022797 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1022821 : Nat.Prime 1022821 := by norm_num
theorem hc11022821 : (K28Cubic.c1 : ZMod 1022821) ≠ 0 := by decide
theorem hpExp1022821 : ¬ 1022821 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1022821 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1022837 : Nat.Prime 1022837 := by norm_num
theorem hc11022837 : (K28Cubic.c1 : ZMod 1022837) ≠ 0 := by decide
theorem hpExp1022837 : ¬ 1022837 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1022837 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1022849 : Nat.Prime 1022849 := by norm_num
theorem hc11022849 : (K28Cubic.c1 : ZMod 1022849) ≠ 0 := by decide
theorem hpExp1022849 : ¬ 1022849 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1022849 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1022869 : Nat.Prime 1022869 := by norm_num
theorem hc11022869 : (K28Cubic.c1 : ZMod 1022869) ≠ 0 := by decide
theorem hpExp1022869 : ¬ 1022869 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1022869 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1022881 : Nat.Prime 1022881 := by norm_num
theorem hc11022881 : (K28Cubic.c1 : ZMod 1022881) ≠ 0 := by decide
theorem hpExp1022881 : ¬ 1022881 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1022881 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1022911 : Nat.Prime 1022911 := by norm_num
theorem hc11022911 : (K28Cubic.c1 : ZMod 1022911) ≠ 0 := by decide
theorem hpExp1022911 : ¬ 1022911 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1022911 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1022929 : Nat.Prime 1022929 := by norm_num
theorem hc11022929 : (K28Cubic.c1 : ZMod 1022929) ≠ 0 := by decide
theorem hpExp1022929 : ¬ 1022929 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1022929 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1022963 : Nat.Prime 1022963 := by norm_num
theorem hc11022963 : (K28Cubic.c1 : ZMod 1022963) ≠ 0 := by decide
theorem hpExp1022963 : ¬ 1022963 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1022963 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1022977 : Nat.Prime 1022977 := by norm_num
theorem hc11022977 : (K28Cubic.c1 : ZMod 1022977) ≠ 0 := by decide
theorem hpExp1022977 : ¬ 1022977 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1022977 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1022981 : Nat.Prime 1022981 := by norm_num
theorem hc11022981 : (K28Cubic.c1 : ZMod 1022981) ≠ 0 := by decide
theorem hpExp1022981 : ¬ 1022981 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1022981 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1023019 : Nat.Prime 1023019 := by norm_num
theorem hc11023019 : (K28Cubic.c1 : ZMod 1023019) ≠ 0 := by decide
theorem hpExp1023019 : ¬ 1023019 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1023019 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1023041 : Nat.Prime 1023041 := by norm_num
theorem hc11023041 : (K28Cubic.c1 : ZMod 1023041) ≠ 0 := by decide
theorem hpExp1023041 : ¬ 1023041 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1023041 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1023047 : Nat.Prime 1023047 := by norm_num
theorem hc11023047 : (K28Cubic.c1 : ZMod 1023047) ≠ 0 := by decide
theorem hpExp1023047 : ¬ 1023047 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1023047 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1023079 : Nat.Prime 1023079 := by norm_num
theorem hc11023079 : (K28Cubic.c1 : ZMod 1023079) ≠ 0 := by decide
theorem hpExp1023079 : ¬ 1023079 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1023079 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1023083 : Nat.Prime 1023083 := by norm_num
theorem hc11023083 : (K28Cubic.c1 : ZMod 1023083) ≠ 0 := by decide
theorem hpExp1023083 : ¬ 1023083 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1023083 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1023101 : Nat.Prime 1023101 := by norm_num
theorem hc11023101 : (K28Cubic.c1 : ZMod 1023101) ≠ 0 := by decide
theorem hpExp1023101 : ¬ 1023101 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1023101 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1023133 : Nat.Prime 1023133 := by norm_num
theorem hc11023133 : (K28Cubic.c1 : ZMod 1023133) ≠ 0 := by decide
theorem hpExp1023133 : ¬ 1023133 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1023133 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1023163 : Nat.Prime 1023163 := by norm_num
theorem hc11023163 : (K28Cubic.c1 : ZMod 1023163) ≠ 0 := by decide
theorem hpExp1023163 : ¬ 1023163 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1023163 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1023167 : Nat.Prime 1023167 := by norm_num
theorem hc11023167 : (K28Cubic.c1 : ZMod 1023167) ≠ 0 := by decide
theorem hpExp1023167 : ¬ 1023167 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1023167 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1023173 : Nat.Prime 1023173 := by norm_num
theorem hc11023173 : (K28Cubic.c1 : ZMod 1023173) ≠ 0 := by decide
theorem hpExp1023173 : ¬ 1023173 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1023173 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1023199 : Nat.Prime 1023199 := by norm_num
theorem hc11023199 : (K28Cubic.c1 : ZMod 1023199) ≠ 0 := by decide
theorem hpExp1023199 : ¬ 1023199 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1023199 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1023203 : Nat.Prime 1023203 := by norm_num
theorem hc11023203 : (K28Cubic.c1 : ZMod 1023203) ≠ 0 := by decide
theorem hpExp1023203 : ¬ 1023203 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1023203 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1023257 : Nat.Prime 1023257 := by norm_num
theorem hc11023257 : (K28Cubic.c1 : ZMod 1023257) ≠ 0 := by decide
theorem hpExp1023257 : ¬ 1023257 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1023257 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1023259 : Nat.Prime 1023259 := by norm_num
theorem hc11023259 : (K28Cubic.c1 : ZMod 1023259) ≠ 0 := by decide
theorem hpExp1023259 : ¬ 1023259 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1023259 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1023277 : Nat.Prime 1023277 := by norm_num
theorem hc11023277 : (K28Cubic.c1 : ZMod 1023277) ≠ 0 := by decide
theorem hpExp1023277 : ¬ 1023277 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1023277 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1023289 : Nat.Prime 1023289 := by norm_num
theorem hc11023289 : (K28Cubic.c1 : ZMod 1023289) ≠ 0 := by decide
theorem hpExp1023289 : ¬ 1023289 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1023289 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1023301 : Nat.Prime 1023301 := by norm_num
theorem hc11023301 : (K28Cubic.c1 : ZMod 1023301) ≠ 0 := by decide
theorem hpExp1023301 : ¬ 1023301 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1023301 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1023311 : Nat.Prime 1023311 := by norm_num
theorem hc11023311 : (K28Cubic.c1 : ZMod 1023311) ≠ 0 := by decide
theorem hpExp1023311 : ¬ 1023311 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1023311 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1023313 : Nat.Prime 1023313 := by norm_num
theorem hc11023313 : (K28Cubic.c1 : ZMod 1023313) ≠ 0 := by decide
theorem hpExp1023313 : ¬ 1023313 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1023313 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1023317 : Nat.Prime 1023317 := by norm_num
theorem hc11023317 : (K28Cubic.c1 : ZMod 1023317) ≠ 0 := by decide
theorem hpExp1023317 : ¬ 1023317 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1023317 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1023329 : Nat.Prime 1023329 := by norm_num
theorem hc11023329 : (K28Cubic.c1 : ZMod 1023329) ≠ 0 := by decide
theorem hpExp1023329 : ¬ 1023329 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1023329 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1023353 : Nat.Prime 1023353 := by norm_num
theorem hc11023353 : (K28Cubic.c1 : ZMod 1023353) ≠ 0 := by decide
theorem hpExp1023353 : ¬ 1023353 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1023353 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block79872

/-- Raw-root certificates 79872 through 80127; original columns are stored explicitly. -/
def cert79872 : Fin 256 → RootCert := ![
  { original := ⟨79889, by norm_num⟩, p := 1020353, hp := Block79872.hp1020353, r := 422278, t := 938292, hrt := by decide, hc1 := Block79872.hc11020353, hpExp := Block79872.hpExp1020353, ht := by decide },
  { original := ⟨79890, by norm_num⟩, p := 1020353, hp := Block79872.hp1020353, r := 773996, t := 386888, hrt := by decide, hc1 := Block79872.hc11020353, hpExp := Block79872.hpExp1020353, ht := by decide },
  { original := ⟨79891, by norm_num⟩, p := 1020353, hp := Block79872.hp1020353, r := 941629, t := 715526, hrt := by decide, hc1 := Block79872.hc11020353, hpExp := Block79872.hpExp1020353, ht := by decide },
  { original := ⟨79892, by norm_num⟩, p := 1020389, hp := Block79872.hp1020389, r := 199615, t := 59786, hrt := by decide, hc1 := Block79872.hc11020389, hpExp := Block79872.hpExp1020389, ht := by decide },
  { original := ⟨79893, by norm_num⟩, p := 1020389, hp := Block79872.hp1020389, r := 255246, t := 500661, hrt := by decide, hc1 := Block79872.hc11020389, hpExp := Block79872.hpExp1020389, ht := by decide },
  { original := ⟨79894, by norm_num⟩, p := 1020389, hp := Block79872.hp1020389, r := 350963, t := 459942, hrt := by decide, hc1 := Block79872.hc11020389, hpExp := Block79872.hpExp1020389, ht := by decide },
  { original := ⟨79895, by norm_num⟩, p := 1020401, hp := Block79872.hp1020401, r := 359239, t := 26165, hrt := by decide, hc1 := Block79872.hc11020401, hpExp := Block79872.hpExp1020401, ht := by decide },
  { original := ⟨79896, by norm_num⟩, p := 1020413, hp := Block79872.hp1020413, r := 566848, t := 147497, hrt := by decide, hc1 := Block79872.hc11020413, hpExp := Block79872.hpExp1020413, ht := by decide },
  { original := ⟨79897, by norm_num⟩, p := 1020431, hp := Block79872.hp1020431, r := 833192, t := 839925, hrt := by decide, hc1 := Block79872.hc11020431, hpExp := Block79872.hpExp1020431, ht := by decide },
  { original := ⟨79898, by norm_num⟩, p := 1020451, hp := Block79872.hp1020451, r := 622767, t := 595669, hrt := by decide, hc1 := Block79872.hc11020451, hpExp := Block79872.hpExp1020451, ht := by decide },
  { original := ⟨79899, by norm_num⟩, p := 1020451, hp := Block79872.hp1020451, r := 627850, t := 614366, hrt := by decide, hc1 := Block79872.hc11020451, hpExp := Block79872.hpExp1020451, ht := by decide },
  { original := ⟨79900, by norm_num⟩, p := 1020451, hp := Block79872.hp1020451, r := 815022, t := 830867, hrt := by decide, hc1 := Block79872.hc11020451, hpExp := Block79872.hpExp1020451, ht := by decide },
  { original := ⟨79901, by norm_num⟩, p := 1020457, hp := Block79872.hp1020457, r := 576616, t := 744733, hrt := by decide, hc1 := Block79872.hc11020457, hpExp := Block79872.hpExp1020457, ht := by decide },
  { original := ⟨79902, by norm_num⟩, p := 1020491, hp := Block79872.hp1020491, r := 952973, t := 796867, hrt := by decide, hc1 := Block79872.hc11020491, hpExp := Block79872.hpExp1020491, ht := by decide },
  { original := ⟨79903, by norm_num⟩, p := 1020517, hp := Block79872.hp1020517, r := 72236, t := 449723, hrt := by decide, hc1 := Block79872.hc11020517, hpExp := Block79872.hpExp1020517, ht := by decide },
  { original := ⟨79904, by norm_num⟩, p := 1020529, hp := Block79872.hp1020529, r := 572179, t := 830037, hrt := by decide, hc1 := Block79872.hc11020529, hpExp := Block79872.hpExp1020529, ht := by decide },
  { original := ⟨79905, by norm_num⟩, p := 1020541, hp := Block79872.hp1020541, r := 278561, t := 669517, hrt := by decide, hc1 := Block79872.hc11020541, hpExp := Block79872.hpExp1020541, ht := by decide },
  { original := ⟨79906, by norm_num⟩, p := 1020557, hp := Block79872.hp1020557, r := 201595, t := 12015, hrt := by decide, hc1 := Block79872.hc11020557, hpExp := Block79872.hpExp1020557, ht := by decide },
  { original := ⟨79907, by norm_num⟩, p := 1020583, hp := Block79872.hp1020583, r := 232182, t := 832813, hrt := by decide, hc1 := Block79872.hc11020583, hpExp := Block79872.hpExp1020583, ht := by decide },
  { original := ⟨79908, by norm_num⟩, p := 1020619, hp := Block79872.hp1020619, r := 941791, t := 422934, hrt := by decide, hc1 := Block79872.hc11020619, hpExp := Block79872.hpExp1020619, ht := by decide },
  { original := ⟨79909, by norm_num⟩, p := 1020683, hp := Block79872.hp1020683, r := 938236, t := 287101, hrt := by decide, hc1 := Block79872.hc11020683, hpExp := Block79872.hpExp1020683, ht := by decide },
  { original := ⟨79910, by norm_num⟩, p := 1020689, hp := Block79872.hp1020689, r := 335164, t := 856883, hrt := by decide, hc1 := Block79872.hc11020689, hpExp := Block79872.hpExp1020689, ht := by decide },
  { original := ⟨79911, by norm_num⟩, p := 1020707, hp := Block79872.hp1020707, r := 395664, t := 239611, hrt := by decide, hc1 := Block79872.hc11020707, hpExp := Block79872.hpExp1020707, ht := by decide },
  { original := ⟨79912, by norm_num⟩, p := 1020709, hp := Block79872.hp1020709, r := 874068, t := 458401, hrt := by decide, hc1 := Block79872.hc11020709, hpExp := Block79872.hpExp1020709, ht := by decide },
  { original := ⟨79913, by norm_num⟩, p := 1020751, hp := Block79872.hp1020751, r := 861584, t := 107975, hrt := by decide, hc1 := Block79872.hc11020751, hpExp := Block79872.hpExp1020751, ht := by decide },
  { original := ⟨79914, by norm_num⟩, p := 1020779, hp := Block79872.hp1020779, r := 534962, t := 455800, hrt := by decide, hc1 := Block79872.hc11020779, hpExp := Block79872.hpExp1020779, ht := by decide },
  { original := ⟨79915, by norm_num⟩, p := 1020797, hp := Block79872.hp1020797, r := 544485, t := 845126, hrt := by decide, hc1 := Block79872.hc11020797, hpExp := Block79872.hpExp1020797, ht := by decide },
  { original := ⟨79916, by norm_num⟩, p := 1020821, hp := Block79872.hp1020821, r := 526987, t := 951408, hrt := by decide, hc1 := Block79872.hc11020821, hpExp := Block79872.hpExp1020821, ht := by decide },
  { original := ⟨79917, by norm_num⟩, p := 1020823, hp := Block79872.hp1020823, r := 105536, t := 28609, hrt := by decide, hc1 := Block79872.hc11020823, hpExp := Block79872.hpExp1020823, ht := by decide },
  { original := ⟨79918, by norm_num⟩, p := 1020823, hp := Block79872.hp1020823, r := 226990, t := 577705, hrt := by decide, hc1 := Block79872.hc11020823, hpExp := Block79872.hpExp1020823, ht := by decide },
  { original := ⟨79919, by norm_num⟩, p := 1020823, hp := Block79872.hp1020823, r := 657095, t := 414509, hrt := by decide, hc1 := Block79872.hc11020823, hpExp := Block79872.hpExp1020823, ht := by decide },
  { original := ⟨79920, by norm_num⟩, p := 1020827, hp := Block79872.hp1020827, r := 271852, t := 45746, hrt := by decide, hc1 := Block79872.hc11020827, hpExp := Block79872.hpExp1020827, ht := by decide },
  { original := ⟨79921, by norm_num⟩, p := 1020839, hp := Block79872.hp1020839, r := 375540, t := 823040, hrt := by decide, hc1 := Block79872.hc11020839, hpExp := Block79872.hpExp1020839, ht := by decide },
  { original := ⟨79922, by norm_num⟩, p := 1020841, hp := Block79872.hp1020841, r := 40673, t := 85997, hrt := by decide, hc1 := Block79872.hc11020841, hpExp := Block79872.hpExp1020841, ht := by decide },
  { original := ⟨79923, by norm_num⟩, p := 1020841, hp := Block79872.hp1020841, r := 313547, t := 938343, hrt := by decide, hc1 := Block79872.hc11020841, hpExp := Block79872.hpExp1020841, ht := by decide },
  { original := ⟨79924, by norm_num⟩, p := 1020841, hp := Block79872.hp1020841, r := 408390, t := 1017342, hrt := by decide, hc1 := Block79872.hc11020841, hpExp := Block79872.hpExp1020841, ht := by decide },
  { original := ⟨79925, by norm_num⟩, p := 1020847, hp := Block79872.hp1020847, r := 109308, t := 533536, hrt := by decide, hc1 := Block79872.hc11020847, hpExp := Block79872.hpExp1020847, ht := by decide },
  { original := ⟨79926, by norm_num⟩, p := 1020853, hp := Block79872.hp1020853, r := 68946, t := 293439, hrt := by decide, hc1 := Block79872.hc11020853, hpExp := Block79872.hpExp1020853, ht := by decide },
  { original := ⟨79927, by norm_num⟩, p := 1020853, hp := Block79872.hp1020853, r := 580460, t := 950492, hrt := by decide, hc1 := Block79872.hc11020853, hpExp := Block79872.hpExp1020853, ht := by decide },
  { original := ⟨79928, by norm_num⟩, p := 1020853, hp := Block79872.hp1020853, r := 784112, t := 797775, hrt := by decide, hc1 := Block79872.hc11020853, hpExp := Block79872.hpExp1020853, ht := by decide },
  { original := ⟨79929, by norm_num⟩, p := 1020881, hp := Block79872.hp1020881, r := 36587, t := 671454, hrt := by decide, hc1 := Block79872.hc11020881, hpExp := Block79872.hpExp1020881, ht := by decide },
  { original := ⟨79930, by norm_num⟩, p := 1020881, hp := Block79872.hp1020881, r := 653428, t := 235925, hrt := by decide, hc1 := Block79872.hc11020881, hpExp := Block79872.hpExp1020881, ht := by decide },
  { original := ⟨79931, by norm_num⟩, p := 1020881, hp := Block79872.hp1020881, r := 765068, t := 113502, hrt := by decide, hc1 := Block79872.hc11020881, hpExp := Block79872.hpExp1020881, ht := by decide },
  { original := ⟨79932, by norm_num⟩, p := 1020893, hp := Block79872.hp1020893, r := 299782, t := 313212, hrt := by decide, hc1 := Block79872.hc11020893, hpExp := Block79872.hpExp1020893, ht := by decide },
  { original := ⟨79933, by norm_num⟩, p := 1020913, hp := Block79872.hp1020913, r := 561521, t := 317096, hrt := by decide, hc1 := Block79872.hc11020913, hpExp := Block79872.hpExp1020913, ht := by decide },
  { original := ⟨79934, by norm_num⟩, p := 1020959, hp := Block79872.hp1020959, r := 265486, t := 406929, hrt := by decide, hc1 := Block79872.hc11020959, hpExp := Block79872.hpExp1020959, ht := by decide },
  { original := ⟨79935, by norm_num⟩, p := 1020961, hp := Block79872.hp1020961, r := 498869, t := 883337, hrt := by decide, hc1 := Block79872.hc11020961, hpExp := Block79872.hpExp1020961, ht := by decide },
  { original := ⟨79936, by norm_num⟩, p := 1020973, hp := Block79872.hp1020973, r := 274002, t := 383925, hrt := by decide, hc1 := Block79872.hc11020973, hpExp := Block79872.hpExp1020973, ht := by decide },
  { original := ⟨79937, by norm_num⟩, p := 1020973, hp := Block79872.hp1020973, r := 323434, t := 948513, hrt := by decide, hc1 := Block79872.hc11020973, hpExp := Block79872.hpExp1020973, ht := by decide },
  { original := ⟨79938, by norm_num⟩, p := 1020973, hp := Block79872.hp1020973, r := 790553, t := 709508, hrt := by decide, hc1 := Block79872.hc11020973, hpExp := Block79872.hpExp1020973, ht := by decide },
  { original := ⟨79939, by norm_num⟩, p := 1020977, hp := Block79872.hp1020977, r := 208095, t := 40401, hrt := by decide, hc1 := Block79872.hc11020977, hpExp := Block79872.hpExp1020977, ht := by decide },
  { original := ⟨79940, by norm_num⟩, p := 1020977, hp := Block79872.hp1020977, r := 313365, t := 71176, hrt := by decide, hc1 := Block79872.hc11020977, hpExp := Block79872.hpExp1020977, ht := by decide },
  { original := ⟨79941, by norm_num⟩, p := 1020977, hp := Block79872.hp1020977, r := 611509, t := 909400, hrt := by decide, hc1 := Block79872.hc11020977, hpExp := Block79872.hpExp1020977, ht := by decide },
  { original := ⟨79942, by norm_num⟩, p := 1020979, hp := Block79872.hp1020979, r := 172334, t := 334869, hrt := by decide, hc1 := Block79872.hc11020979, hpExp := Block79872.hpExp1020979, ht := by decide },
  { original := ⟨79943, by norm_num⟩, p := 1020979, hp := Block79872.hp1020979, r := 468801, t := 385288, hrt := by decide, hc1 := Block79872.hc11020979, hpExp := Block79872.hpExp1020979, ht := by decide },
  { original := ⟨79944, by norm_num⟩, p := 1020979, hp := Block79872.hp1020979, r := 624688, t := 300822, hrt := by decide, hc1 := Block79872.hc11020979, hpExp := Block79872.hpExp1020979, ht := by decide },
  { original := ⟨79945, by norm_num⟩, p := 1020989, hp := Block79872.hp1020989, r := 280502, t := 269633, hrt := by decide, hc1 := Block79872.hc11020989, hpExp := Block79872.hpExp1020989, ht := by decide },
  { original := ⟨79946, by norm_num⟩, p := 1020991, hp := Block79872.hp1020991, r := 826539, t := 465388, hrt := by decide, hc1 := Block79872.hc11020991, hpExp := Block79872.hpExp1020991, ht := by decide },
  { original := ⟨79947, by norm_num⟩, p := 1020997, hp := Block79872.hp1020997, r := 279452, t := 23422, hrt := by decide, hc1 := Block79872.hc11020997, hpExp := Block79872.hpExp1020997, ht := by decide },
  { original := ⟨79948, by norm_num⟩, p := 1021001, hp := Block79872.hp1021001, r := 92913, t := 394129, hrt := by decide, hc1 := Block79872.hc11021001, hpExp := Block79872.hpExp1021001, ht := by decide },
  { original := ⟨79949, by norm_num⟩, p := 1021001, hp := Block79872.hp1021001, r := 157661, t := 353482, hrt := by decide, hc1 := Block79872.hc11021001, hpExp := Block79872.hpExp1021001, ht := by decide },
  { original := ⟨79950, by norm_num⟩, p := 1021001, hp := Block79872.hp1021001, r := 637432, t := 273390, hrt := by decide, hc1 := Block79872.hc11021001, hpExp := Block79872.hpExp1021001, ht := by decide },
  { original := ⟨79951, by norm_num⟩, p := 1021019, hp := Block79872.hp1021019, r := 196918, t := 890756, hrt := by decide, hc1 := Block79872.hc11021019, hpExp := Block79872.hpExp1021019, ht := by decide },
  { original := ⟨79952, by norm_num⟩, p := 1021043, hp := Block79872.hp1021043, r := 338052, t := 515740, hrt := by decide, hc1 := Block79872.hc11021043, hpExp := Block79872.hpExp1021043, ht := by decide },
  { original := ⟨79953, by norm_num⟩, p := 1021067, hp := Block79872.hp1021067, r := 640554, t := 348244, hrt := by decide, hc1 := Block79872.hc11021067, hpExp := Block79872.hpExp1021067, ht := by decide },
  { original := ⟨79954, by norm_num⟩, p := 1021081, hp := Block79872.hp1021081, r := 510400, t := 693890, hrt := by decide, hc1 := Block79872.hc11021081, hpExp := Block79872.hpExp1021081, ht := by decide },
  { original := ⟨79955, by norm_num⟩, p := 1021093, hp := Block79872.hp1021093, r := 464131, t := 285433, hrt := by decide, hc1 := Block79872.hc11021093, hpExp := Block79872.hpExp1021093, ht := by decide },
  { original := ⟨79956, by norm_num⟩, p := 1021123, hp := Block79872.hp1021123, r := 744209, t := 978528, hrt := by decide, hc1 := Block79872.hc11021123, hpExp := Block79872.hpExp1021123, ht := by decide },
  { original := ⟨79957, by norm_num⟩, p := 1021159, hp := Block79872.hp1021159, r := 53508, t := 585536, hrt := by decide, hc1 := Block79872.hc11021159, hpExp := Block79872.hpExp1021159, ht := by decide },
  { original := ⟨79958, by norm_num⟩, p := 1021159, hp := Block79872.hp1021159, r := 184074, t := 944410, hrt := by decide, hc1 := Block79872.hc11021159, hpExp := Block79872.hpExp1021159, ht := by decide },
  { original := ⟨79959, by norm_num⟩, p := 1021159, hp := Block79872.hp1021159, r := 703999, t := 512372, hrt := by decide, hc1 := Block79872.hc11021159, hpExp := Block79872.hpExp1021159, ht := by decide },
  { original := ⟨79960, by norm_num⟩, p := 1021183, hp := Block79872.hp1021183, r := 154445, t := 988354, hrt := by decide, hc1 := Block79872.hc11021183, hpExp := Block79872.hpExp1021183, ht := by decide },
  { original := ⟨79961, by norm_num⟩, p := 1021183, hp := Block79872.hp1021183, r := 409421, t := 573777, hrt := by decide, hc1 := Block79872.hc11021183, hpExp := Block79872.hpExp1021183, ht := by decide },
  { original := ⟨79962, by norm_num⟩, p := 1021183, hp := Block79872.hp1021183, r := 868669, t := 480235, hrt := by decide, hc1 := Block79872.hc11021183, hpExp := Block79872.hpExp1021183, ht := by decide },
  { original := ⟨79963, by norm_num⟩, p := 1021199, hp := Block79872.hp1021199, r := 191439, t := 935860, hrt := by decide, hc1 := Block79872.hc11021199, hpExp := Block79872.hpExp1021199, ht := by decide },
  { original := ⟨79964, by norm_num⟩, p := 1021199, hp := Block79872.hp1021199, r := 247848, t := 442309, hrt := by decide, hc1 := Block79872.hc11021199, hpExp := Block79872.hpExp1021199, ht := by decide },
  { original := ⟨79965, by norm_num⟩, p := 1021199, hp := Block79872.hp1021199, r := 455635, t := 664229, hrt := by decide, hc1 := Block79872.hc11021199, hpExp := Block79872.hpExp1021199, ht := by decide },
  { original := ⟨79966, by norm_num⟩, p := 1021243, hp := Block79872.hp1021243, r := 960196, t := 298417, hrt := by decide, hc1 := Block79872.hc11021243, hpExp := Block79872.hpExp1021243, ht := by decide },
  { original := ⟨79967, by norm_num⟩, p := 1021253, hp := Block79872.hp1021253, r := 299078, t := 282567, hrt := by decide, hc1 := Block79872.hc11021253, hpExp := Block79872.hpExp1021253, ht := by decide },
  { original := ⟨79968, by norm_num⟩, p := 1021253, hp := Block79872.hp1021253, r := 876490, t := 131951, hrt := by decide, hc1 := Block79872.hc11021253, hpExp := Block79872.hpExp1021253, ht := by decide },
  { original := ⟨79969, by norm_num⟩, p := 1021253, hp := Block79872.hp1021253, r := 968157, t := 606735, hrt := by decide, hc1 := Block79872.hc11021253, hpExp := Block79872.hpExp1021253, ht := by decide },
  { original := ⟨79970, by norm_num⟩, p := 1021259, hp := Block79872.hp1021259, r := 264243, t := 295191, hrt := by decide, hc1 := Block79872.hc11021259, hpExp := Block79872.hpExp1021259, ht := by decide },
  { original := ⟨79971, by norm_num⟩, p := 1021259, hp := Block79872.hp1021259, r := 610324, t := 626838, hrt := by decide, hc1 := Block79872.hc11021259, hpExp := Block79872.hpExp1021259, ht := by decide },
  { original := ⟨79972, by norm_num⟩, p := 1021259, hp := Block79872.hp1021259, r := 664742, t := 99230, hrt := by decide, hc1 := Block79872.hc11021259, hpExp := Block79872.hpExp1021259, ht := by decide },
  { original := ⟨79973, by norm_num⟩, p := 1021261, hp := Block79872.hp1021261, r := 839718, t := 436729, hrt := by decide, hc1 := Block79872.hc11021261, hpExp := Block79872.hpExp1021261, ht := by decide },
  { original := ⟨79974, by norm_num⟩, p := 1021283, hp := Block79872.hp1021283, r := 6398, t := 431244, hrt := by decide, hc1 := Block79872.hc11021283, hpExp := Block79872.hpExp1021283, ht := by decide },
  { original := ⟨79975, by norm_num⟩, p := 1021291, hp := Block79872.hp1021291, r := 367087, t := 749446, hrt := by decide, hc1 := Block79872.hc11021291, hpExp := Block79872.hpExp1021291, ht := by decide },
  { original := ⟨79976, by norm_num⟩, p := 1021291, hp := Block79872.hp1021291, r := 912748, t := 942010, hrt := by decide, hc1 := Block79872.hc11021291, hpExp := Block79872.hpExp1021291, ht := by decide },
  { original := ⟨79977, by norm_num⟩, p := 1021291, hp := Block79872.hp1021291, r := 960010, t := 351126, hrt := by decide, hc1 := Block79872.hc11021291, hpExp := Block79872.hpExp1021291, ht := by decide },
  { original := ⟨79978, by norm_num⟩, p := 1021297, hp := Block79872.hp1021297, r := 211, t := 152494, hrt := by decide, hc1 := Block79872.hc11021297, hpExp := Block79872.hpExp1021297, ht := by decide },
  { original := ⟨79979, by norm_num⟩, p := 1021303, hp := Block79872.hp1021303, r := 808305, t := 68617, hrt := by decide, hc1 := Block79872.hc11021303, hpExp := Block79872.hpExp1021303, ht := by decide },
  { original := ⟨79980, by norm_num⟩, p := 1021303, hp := Block79872.hp1021303, r := 916934, t := 528795, hrt := by decide, hc1 := Block79872.hc11021303, hpExp := Block79872.hpExp1021303, ht := by decide },
  { original := ⟨79981, by norm_num⟩, p := 1021303, hp := Block79872.hp1021303, r := 974469, t := 423891, hrt := by decide, hc1 := Block79872.hc11021303, hpExp := Block79872.hpExp1021303, ht := by decide },
  { original := ⟨79982, by norm_num⟩, p := 1021327, hp := Block79872.hp1021327, r := 507742, t := 885940, hrt := by decide, hc1 := Block79872.hc11021327, hpExp := Block79872.hpExp1021327, ht := by decide },
  { original := ⟨79983, by norm_num⟩, p := 1021367, hp := Block79872.hp1021367, r := 946566, t := 214206, hrt := by decide, hc1 := Block79872.hc11021367, hpExp := Block79872.hpExp1021367, ht := by decide },
  { original := ⟨79984, by norm_num⟩, p := 1021373, hp := Block79872.hp1021373, r := 84621, t := 951404, hrt := by decide, hc1 := Block79872.hc11021373, hpExp := Block79872.hpExp1021373, ht := by decide },
  { original := ⟨79985, by norm_num⟩, p := 1021381, hp := Block79872.hp1021381, r := 214095, t := 845034, hrt := by decide, hc1 := Block79872.hc11021381, hpExp := Block79872.hpExp1021381, ht := by decide },
  { original := ⟨79986, by norm_num⟩, p := 1021417, hp := Block79872.hp1021417, r := 57679, t := 591454, hrt := by decide, hc1 := Block79872.hc11021417, hpExp := Block79872.hpExp1021417, ht := by decide },
  { original := ⟨79987, by norm_num⟩, p := 1021457, hp := Block79872.hp1021457, r := 52573, t := 128701, hrt := by decide, hc1 := Block79872.hc11021457, hpExp := Block79872.hpExp1021457, ht := by decide },
  { original := ⟨79988, by norm_num⟩, p := 1021457, hp := Block79872.hp1021457, r := 336900, t := 106523, hrt := by decide, hc1 := Block79872.hc11021457, hpExp := Block79872.hpExp1021457, ht := by decide },
  { original := ⟨79989, by norm_num⟩, p := 1021457, hp := Block79872.hp1021457, r := 388289, t := 786233, hrt := by decide, hc1 := Block79872.hc11021457, hpExp := Block79872.hpExp1021457, ht := by decide },
  { original := ⟨79990, by norm_num⟩, p := 1021463, hp := Block79872.hp1021463, r := 523694, t := 886832, hrt := by decide, hc1 := Block79872.hc11021463, hpExp := Block79872.hpExp1021463, ht := by decide },
  { original := ⟨79991, by norm_num⟩, p := 1021483, hp := Block79872.hp1021483, r := 29396, t := 956747, hrt := by decide, hc1 := Block79872.hc11021483, hpExp := Block79872.hpExp1021483, ht := by decide },
  { original := ⟨79992, by norm_num⟩, p := 1021541, hp := Block79872.hp1021541, r := 6955, t := 298420, hrt := by decide, hc1 := Block79872.hc11021541, hpExp := Block79872.hpExp1021541, ht := by decide },
  { original := ⟨79993, by norm_num⟩, p := 1021561, hp := Block79872.hp1021561, r := 634858, t := 827836, hrt := by decide, hc1 := Block79872.hc11021561, hpExp := Block79872.hpExp1021561, ht := by decide },
  { original := ⟨79994, by norm_num⟩, p := 1021577, hp := Block79872.hp1021577, r := 33180, t := 400011, hrt := by decide, hc1 := Block79872.hc11021577, hpExp := Block79872.hpExp1021577, ht := by decide },
  { original := ⟨79995, by norm_num⟩, p := 1021577, hp := Block79872.hp1021577, r := 194402, t := 993631, hrt := by decide, hc1 := Block79872.hc11021577, hpExp := Block79872.hpExp1021577, ht := by decide },
  { original := ⟨79996, by norm_num⟩, p := 1021577, hp := Block79872.hp1021577, r := 477643, t := 649512, hrt := by decide, hc1 := Block79872.hc11021577, hpExp := Block79872.hpExp1021577, ht := by decide },
  { original := ⟨79997, by norm_num⟩, p := 1021627, hp := Block79872.hp1021627, r := 154233, t := 771081, hrt := by decide, hc1 := Block79872.hc11021627, hpExp := Block79872.hpExp1021627, ht := by decide },
  { original := ⟨79998, by norm_num⟩, p := 1021627, hp := Block79872.hp1021627, r := 427395, t := 701044, hrt := by decide, hc1 := Block79872.hc11021627, hpExp := Block79872.hpExp1021627, ht := by decide },
  { original := ⟨79999, by norm_num⟩, p := 1021627, hp := Block79872.hp1021627, r := 845641, t := 571129, hrt := by decide, hc1 := Block79872.hc11021627, hpExp := Block79872.hpExp1021627, ht := by decide },
  { original := ⟨80000, by norm_num⟩, p := 1021651, hp := Block79872.hp1021651, r := 623125, t := 721045, hrt := by decide, hc1 := Block79872.hc11021651, hpExp := Block79872.hpExp1021651, ht := by decide },
  { original := ⟨80001, by norm_num⟩, p := 1021663, hp := Block79872.hp1021663, r := 497627, t := 726106, hrt := by decide, hc1 := Block79872.hc11021663, hpExp := Block79872.hpExp1021663, ht := by decide },
  { original := ⟨80002, by norm_num⟩, p := 1021673, hp := Block79872.hp1021673, r := 355279, t := 231819, hrt := by decide, hc1 := Block79872.hc11021673, hpExp := Block79872.hpExp1021673, ht := by decide },
  { original := ⟨80003, by norm_num⟩, p := 1021697, hp := Block79872.hp1021697, r := 423754, t := 970866, hrt := by decide, hc1 := Block79872.hc11021697, hpExp := Block79872.hpExp1021697, ht := by decide },
  { original := ⟨80004, by norm_num⟩, p := 1021747, hp := Block79872.hp1021747, r := 101507, t := 515999, hrt := by decide, hc1 := Block79872.hc11021747, hpExp := Block79872.hpExp1021747, ht := by decide },
  { original := ⟨80005, by norm_num⟩, p := 1021747, hp := Block79872.hp1021747, r := 310884, t := 1010346, hrt := by decide, hc1 := Block79872.hc11021747, hpExp := Block79872.hpExp1021747, ht := by decide },
  { original := ⟨80006, by norm_num⟩, p := 1021747, hp := Block79872.hp1021747, r := 409570, t := 517149, hrt := by decide, hc1 := Block79872.hc11021747, hpExp := Block79872.hpExp1021747, ht := by decide },
  { original := ⟨80007, by norm_num⟩, p := 1021753, hp := Block79872.hp1021753, r := 981850, t := 290601, hrt := by decide, hc1 := Block79872.hc11021753, hpExp := Block79872.hpExp1021753, ht := by decide },
  { original := ⟨80008, by norm_num⟩, p := 1021759, hp := Block79872.hp1021759, r := 135397, t := 10411, hrt := by decide, hc1 := Block79872.hc11021759, hpExp := Block79872.hpExp1021759, ht := by decide },
  { original := ⟨80009, by norm_num⟩, p := 1021777, hp := Block79872.hp1021777, r := 232609, t := 154765, hrt := by decide, hc1 := Block79872.hc11021777, hpExp := Block79872.hpExp1021777, ht := by decide },
  { original := ⟨80010, by norm_num⟩, p := 1021777, hp := Block79872.hp1021777, r := 419670, t := 825377, hrt := by decide, hc1 := Block79872.hc11021777, hpExp := Block79872.hpExp1021777, ht := by decide },
  { original := ⟨80011, by norm_num⟩, p := 1021777, hp := Block79872.hp1021777, r := 551775, t := 41635, hrt := by decide, hc1 := Block79872.hc11021777, hpExp := Block79872.hpExp1021777, ht := by decide },
  { original := ⟨80012, by norm_num⟩, p := 1021793, hp := Block79872.hp1021793, r := 505544, t := 93985, hrt := by decide, hc1 := Block79872.hc11021793, hpExp := Block79872.hpExp1021793, ht := by decide },
  { original := ⟨80013, by norm_num⟩, p := 1021793, hp := Block79872.hp1021793, r := 779329, t := 654936, hrt := by decide, hc1 := Block79872.hc11021793, hpExp := Block79872.hpExp1021793, ht := by decide },
  { original := ⟨80014, by norm_num⟩, p := 1021793, hp := Block79872.hp1021793, r := 969484, t := 272872, hrt := by decide, hc1 := Block79872.hc11021793, hpExp := Block79872.hpExp1021793, ht := by decide },
  { original := ⟨80015, by norm_num⟩, p := 1021861, hp := Block79872.hp1021861, r := 459115, t := 188439, hrt := by decide, hc1 := Block79872.hc11021861, hpExp := Block79872.hpExp1021861, ht := by decide },
  { original := ⟨80016, by norm_num⟩, p := 1021879, hp := Block79872.hp1021879, r := 49947, t := 793545, hrt := by decide, hc1 := Block79872.hc11021879, hpExp := Block79872.hpExp1021879, ht := by decide },
  { original := ⟨80017, by norm_num⟩, p := 1021897, hp := Block79872.hp1021897, r := 637547, t := 955305, hrt := by decide, hc1 := Block79872.hc11021897, hpExp := Block79872.hpExp1021897, ht := by decide },
  { original := ⟨80018, by norm_num⟩, p := 1021907, hp := Block79872.hp1021907, r := 432621, t := 864423, hrt := by decide, hc1 := Block79872.hc11021907, hpExp := Block79872.hpExp1021907, ht := by decide },
  { original := ⟨80019, by norm_num⟩, p := 1021907, hp := Block79872.hp1021907, r := 723270, t := 513932, hrt := by decide, hc1 := Block79872.hc11021907, hpExp := Block79872.hpExp1021907, ht := by decide },
  { original := ⟨80020, by norm_num⟩, p := 1021907, hp := Block79872.hp1021907, r := 920347, t := 665459, hrt := by decide, hc1 := Block79872.hc11021907, hpExp := Block79872.hpExp1021907, ht := by decide },
  { original := ⟨80021, by norm_num⟩, p := 1021919, hp := Block79872.hp1021919, r := 614182, t := 880028, hrt := by decide, hc1 := Block79872.hc11021919, hpExp := Block79872.hpExp1021919, ht := by decide },
  { original := ⟨80022, by norm_num⟩, p := 1021961, hp := Block79872.hp1021961, r := 588100, t := 535208, hrt := by decide, hc1 := Block79872.hc11021961, hpExp := Block79872.hpExp1021961, ht := by decide },
  { original := ⟨80023, by norm_num⟩, p := 1021963, hp := Block79872.hp1021963, r := 312392, t := 42338, hrt := by decide, hc1 := Block79872.hc11021963, hpExp := Block79872.hpExp1021963, ht := by decide },
  { original := ⟨80024, by norm_num⟩, p := 1022011, hp := Block79872.hp1022011, r := 234553, t := 341841, hrt := by decide, hc1 := Block79872.hc11022011, hpExp := Block79872.hpExp1022011, ht := by decide },
  { original := ⟨80025, by norm_num⟩, p := 1022017, hp := Block79872.hp1022017, r := 749808, t := 300585, hrt := by decide, hc1 := Block79872.hc11022017, hpExp := Block79872.hpExp1022017, ht := by decide },
  { original := ⟨80026, by norm_num⟩, p := 1022053, hp := Block79872.hp1022053, r := 879943, t := 715125, hrt := by decide, hc1 := Block79872.hc11022053, hpExp := Block79872.hpExp1022053, ht := by decide },
  { original := ⟨80027, by norm_num⟩, p := 1022059, hp := Block79872.hp1022059, r := 451409, t := 124302, hrt := by decide, hc1 := Block79872.hc11022059, hpExp := Block79872.hpExp1022059, ht := by decide },
  { original := ⟨80028, by norm_num⟩, p := 1022059, hp := Block79872.hp1022059, r := 558163, t := 232799, hrt := by decide, hc1 := Block79872.hc11022059, hpExp := Block79872.hpExp1022059, ht := by decide },
  { original := ⟨80029, by norm_num⟩, p := 1022059, hp := Block79872.hp1022059, r := 662265, t := 664958, hrt := by decide, hc1 := Block79872.hc11022059, hpExp := Block79872.hpExp1022059, ht := by decide },
  { original := ⟨80030, by norm_num⟩, p := 1022083, hp := Block79872.hp1022083, r := 994532, t := 99354, hrt := by decide, hc1 := Block79872.hc11022083, hpExp := Block79872.hpExp1022083, ht := by decide },
  { original := ⟨80031, by norm_num⟩, p := 1022113, hp := Block79872.hp1022113, r := 602439, t := 978164, hrt := by decide, hc1 := Block79872.hc11022113, hpExp := Block79872.hpExp1022113, ht := by decide },
  { original := ⟨80032, by norm_num⟩, p := 1022123, hp := Block79872.hp1022123, r := 389057, t := 815106, hrt := by decide, hc1 := Block79872.hc11022123, hpExp := Block79872.hpExp1022123, ht := by decide },
  { original := ⟨80033, by norm_num⟩, p := 1022129, hp := Block79872.hp1022129, r := 522300, t := 517850, hrt := by decide, hc1 := Block79872.hc11022129, hpExp := Block79872.hpExp1022129, ht := by decide },
  { original := ⟨80034, by norm_num⟩, p := 1022137, hp := Block79872.hp1022137, r := 62122, t := 488305, hrt := by decide, hc1 := Block79872.hc11022137, hpExp := Block79872.hpExp1022137, ht := by decide },
  { original := ⟨80035, by norm_num⟩, p := 1022167, hp := Block79872.hp1022167, r := 655412, t := 263167, hrt := by decide, hc1 := Block79872.hc11022167, hpExp := Block79872.hpExp1022167, ht := by decide },
  { original := ⟨80036, by norm_num⟩, p := 1022179, hp := Block79872.hp1022179, r := 107116, t := 382163, hrt := by decide, hc1 := Block79872.hc11022179, hpExp := Block79872.hpExp1022179, ht := by decide },
  { original := ⟨80037, by norm_num⟩, p := 1022179, hp := Block79872.hp1022179, r := 447496, t := 100820, hrt := by decide, hc1 := Block79872.hc11022179, hpExp := Block79872.hpExp1022179, ht := by decide },
  { original := ⟨80038, by norm_num⟩, p := 1022179, hp := Block79872.hp1022179, r := 707246, t := 539196, hrt := by decide, hc1 := Block79872.hc11022179, hpExp := Block79872.hpExp1022179, ht := by decide },
  { original := ⟨80039, by norm_num⟩, p := 1022183, hp := Block79872.hp1022183, r := 811864, t := 879959, hrt := by decide, hc1 := Block79872.hc11022183, hpExp := Block79872.hpExp1022183, ht := by decide },
  { original := ⟨80040, by norm_num⟩, p := 1022191, hp := Block79872.hp1022191, r := 241489, t := 105525, hrt := by decide, hc1 := Block79872.hc11022191, hpExp := Block79872.hpExp1022191, ht := by decide },
  { original := ⟨80041, by norm_num⟩, p := 1022201, hp := Block79872.hp1022201, r := 233083, t := 298732, hrt := by decide, hc1 := Block79872.hc11022201, hpExp := Block79872.hpExp1022201, ht := by decide },
  { original := ⟨80042, by norm_num⟩, p := 1022209, hp := Block79872.hp1022209, r := 132963, t := 233300, hrt := by decide, hc1 := Block79872.hc11022209, hpExp := Block79872.hpExp1022209, ht := by decide },
  { original := ⟨80043, by norm_num⟩, p := 1022237, hp := Block79872.hp1022237, r := 729941, t := 327302, hrt := by decide, hc1 := Block79872.hc11022237, hpExp := Block79872.hpExp1022237, ht := by decide },
  { original := ⟨80044, by norm_num⟩, p := 1022243, hp := Block79872.hp1022243, r := 236714, t := 967353, hrt := by decide, hc1 := Block79872.hc11022243, hpExp := Block79872.hpExp1022243, ht := by decide },
  { original := ⟨80045, by norm_num⟩, p := 1022249, hp := Block79872.hp1022249, r := 317629, t := 599034, hrt := by decide, hc1 := Block79872.hc11022249, hpExp := Block79872.hpExp1022249, ht := by decide },
  { original := ⟨80046, by norm_num⟩, p := 1022291, hp := Block79872.hp1022291, r := 24698, t := 104123, hrt := by decide, hc1 := Block79872.hc11022291, hpExp := Block79872.hpExp1022291, ht := by decide },
  { original := ⟨80047, by norm_num⟩, p := 1022303, hp := Block79872.hp1022303, r := 585542, t := 595386, hrt := by decide, hc1 := Block79872.hc11022303, hpExp := Block79872.hpExp1022303, ht := by decide },
  { original := ⟨80048, by norm_num⟩, p := 1022303, hp := Block79872.hp1022303, r := 613987, t := 1018868, hrt := by decide, hc1 := Block79872.hc11022303, hpExp := Block79872.hpExp1022303, ht := by decide },
  { original := ⟨80049, by norm_num⟩, p := 1022303, hp := Block79872.hp1022303, r := 1001042, t := 430352, hrt := by decide, hc1 := Block79872.hc11022303, hpExp := Block79872.hpExp1022303, ht := by decide },
  { original := ⟨80050, by norm_num⟩, p := 1022341, hp := Block79872.hp1022341, r := 115564, t := 200834, hrt := by decide, hc1 := Block79872.hc11022341, hpExp := Block79872.hpExp1022341, ht := by decide },
  { original := ⟨80051, by norm_num⟩, p := 1022341, hp := Block79872.hp1022341, r := 333798, t := 585464, hrt := by decide, hc1 := Block79872.hc11022341, hpExp := Block79872.hpExp1022341, ht := by decide },
  { original := ⟨80052, by norm_num⟩, p := 1022341, hp := Block79872.hp1022341, r := 861740, t := 236043, hrt := by decide, hc1 := Block79872.hc11022341, hpExp := Block79872.hpExp1022341, ht := by decide },
  { original := ⟨80053, by norm_num⟩, p := 1022377, hp := Block79872.hp1022377, r := 391498, t := 167305, hrt := by decide, hc1 := Block79872.hc11022377, hpExp := Block79872.hpExp1022377, ht := by decide },
  { original := ⟨80054, by norm_num⟩, p := 1022381, hp := Block79872.hp1022381, r := 383740, t := 853429, hrt := by decide, hc1 := Block79872.hc11022381, hpExp := Block79872.hpExp1022381, ht := by decide },
  { original := ⟨80055, by norm_num⟩, p := 1022387, hp := Block79872.hp1022387, r := 278937, t := 837332, hrt := by decide, hc1 := Block79872.hc11022387, hpExp := Block79872.hpExp1022387, ht := by decide },
  { original := ⟨80056, by norm_num⟩, p := 1022443, hp := Block79872.hp1022443, r := 737866, t := 568730, hrt := by decide, hc1 := Block79872.hc11022443, hpExp := Block79872.hpExp1022443, ht := by decide },
  { original := ⟨80057, by norm_num⟩, p := 1022449, hp := Block79872.hp1022449, r := 65421, t := 680305, hrt := by decide, hc1 := Block79872.hc11022449, hpExp := Block79872.hpExp1022449, ht := by decide },
  { original := ⟨80058, by norm_num⟩, p := 1022501, hp := Block79872.hp1022501, r := 349085, t := 789951, hrt := by decide, hc1 := Block79872.hc11022501, hpExp := Block79872.hpExp1022501, ht := by decide },
  { original := ⟨80059, by norm_num⟩, p := 1022503, hp := Block79872.hp1022503, r := 11332, t := 217281, hrt := by decide, hc1 := Block79872.hc11022503, hpExp := Block79872.hpExp1022503, ht := by decide },
  { original := ⟨80060, by norm_num⟩, p := 1022507, hp := Block79872.hp1022507, r := 297689, t := 278421, hrt := by decide, hc1 := Block79872.hc11022507, hpExp := Block79872.hpExp1022507, ht := by decide },
  { original := ⟨80061, by norm_num⟩, p := 1022507, hp := Block79872.hp1022507, r := 1004989, t := 259522, hrt := by decide, hc1 := Block79872.hc11022507, hpExp := Block79872.hpExp1022507, ht := by decide },
  { original := ⟨80062, by norm_num⟩, p := 1022507, hp := Block79872.hp1022507, r := 1008637, t := 484564, hrt := by decide, hc1 := Block79872.hc11022507, hpExp := Block79872.hpExp1022507, ht := by decide },
  { original := ⟨80063, by norm_num⟩, p := 1022509, hp := Block79872.hp1022509, r := 699345, t := 930481, hrt := by decide, hc1 := Block79872.hc11022509, hpExp := Block79872.hpExp1022509, ht := by decide },
  { original := ⟨80064, by norm_num⟩, p := 1022513, hp := Block79872.hp1022513, r := 919318, t := 355099, hrt := by decide, hc1 := Block79872.hc11022513, hpExp := Block79872.hpExp1022513, ht := by decide },
  { original := ⟨80065, by norm_num⟩, p := 1022531, hp := Block79872.hp1022531, r := 208183, t := 699423, hrt := by decide, hc1 := Block79872.hc11022531, hpExp := Block79872.hpExp1022531, ht := by decide },
  { original := ⟨80066, by norm_num⟩, p := 1022573, hp := Block79872.hp1022573, r := 493778, t := 994017, hrt := by decide, hc1 := Block79872.hc11022573, hpExp := Block79872.hpExp1022573, ht := by decide },
  { original := ⟨80067, by norm_num⟩, p := 1022629, hp := Block79872.hp1022629, r := 42968, t := 381157, hrt := by decide, hc1 := Block79872.hc11022629, hpExp := Block79872.hpExp1022629, ht := by decide },
  { original := ⟨80068, by norm_num⟩, p := 1022629, hp := Block79872.hp1022629, r := 286759, t := 710804, hrt := by decide, hc1 := Block79872.hc11022629, hpExp := Block79872.hpExp1022629, ht := by decide },
  { original := ⟨80069, by norm_num⟩, p := 1022629, hp := Block79872.hp1022629, r := 1002207, t := 953297, hrt := by decide, hc1 := Block79872.hc11022629, hpExp := Block79872.hpExp1022629, ht := by decide },
  { original := ⟨80070, by norm_num⟩, p := 1022639, hp := Block79872.hp1022639, r := 651963, t := 648282, hrt := by decide, hc1 := Block79872.hc11022639, hpExp := Block79872.hpExp1022639, ht := by decide },
  { original := ⟨80071, by norm_num⟩, p := 1022653, hp := Block79872.hp1022653, r := 203322, t := 255152, hrt := by decide, hc1 := Block79872.hc11022653, hpExp := Block79872.hpExp1022653, ht := by decide },
  { original := ⟨80072, by norm_num⟩, p := 1022677, hp := Block79872.hp1022677, r := 283342, t := 540594, hrt := by decide, hc1 := Block79872.hc11022677, hpExp := Block79872.hpExp1022677, ht := by decide },
  { original := ⟨80073, by norm_num⟩, p := 1022677, hp := Block79872.hp1022677, r := 674049, t := 829711, hrt := by decide, hc1 := Block79872.hc11022677, hpExp := Block79872.hpExp1022677, ht := by decide },
  { original := ⟨80074, by norm_num⟩, p := 1022677, hp := Block79872.hp1022677, r := 736458, t := 675049, hrt := by decide, hc1 := Block79872.hc11022677, hpExp := Block79872.hpExp1022677, ht := by decide },
  { original := ⟨80075, by norm_num⟩, p := 1022683, hp := Block79872.hp1022683, r := 276237, t := 680217, hrt := by decide, hc1 := Block79872.hc11022683, hpExp := Block79872.hpExp1022683, ht := by decide },
  { original := ⟨80076, by norm_num⟩, p := 1022683, hp := Block79872.hp1022683, r := 411218, t := 799274, hrt := by decide, hc1 := Block79872.hc11022683, hpExp := Block79872.hpExp1022683, ht := by decide },
  { original := ⟨80077, by norm_num⟩, p := 1022683, hp := Block79872.hp1022683, r := 839434, t := 565875, hrt := by decide, hc1 := Block79872.hc11022683, hpExp := Block79872.hpExp1022683, ht := by decide },
  { original := ⟨80078, by norm_num⟩, p := 1022689, hp := Block79872.hp1022689, r := 905849, t := 546326, hrt := by decide, hc1 := Block79872.hc11022689, hpExp := Block79872.hpExp1022689, ht := by decide },
  { original := ⟨80079, by norm_num⟩, p := 1022701, hp := Block79872.hp1022701, r := 807947, t := 944402, hrt := by decide, hc1 := Block79872.hc11022701, hpExp := Block79872.hpExp1022701, ht := by decide },
  { original := ⟨80080, by norm_num⟩, p := 1022719, hp := Block79872.hp1022719, r := 429082, t := 340422, hrt := by decide, hc1 := Block79872.hc11022719, hpExp := Block79872.hpExp1022719, ht := by decide },
  { original := ⟨80081, by norm_num⟩, p := 1022761, hp := Block79872.hp1022761, r := 378663, t := 962264, hrt := by decide, hc1 := Block79872.hc11022761, hpExp := Block79872.hpExp1022761, ht := by decide },
  { original := ⟨80082, by norm_num⟩, p := 1022797, hp := Block79872.hp1022797, r := 609590, t := 959798, hrt := by decide, hc1 := Block79872.hc11022797, hpExp := Block79872.hpExp1022797, ht := by decide },
  { original := ⟨80083, by norm_num⟩, p := 1022797, hp := Block79872.hp1022797, r := 877380, t := 993229, hrt := by decide, hc1 := Block79872.hc11022797, hpExp := Block79872.hpExp1022797, ht := by decide },
  { original := ⟨80084, by norm_num⟩, p := 1022797, hp := Block79872.hp1022797, r := 902545, t := 92567, hrt := by decide, hc1 := Block79872.hc11022797, hpExp := Block79872.hpExp1022797, ht := by decide },
  { original := ⟨80085, by norm_num⟩, p := 1022821, hp := Block79872.hp1022821, r := 944026, t := 993016, hrt := by decide, hc1 := Block79872.hc11022821, hpExp := Block79872.hpExp1022821, ht := by decide },
  { original := ⟨80086, by norm_num⟩, p := 1022837, hp := Block79872.hp1022837, r := 922253, t := 381698, hrt := by decide, hc1 := Block79872.hc11022837, hpExp := Block79872.hpExp1022837, ht := by decide },
  { original := ⟨80087, by norm_num⟩, p := 1022849, hp := Block79872.hp1022849, r := 103376, t := 508455, hrt := by decide, hc1 := Block79872.hc11022849, hpExp := Block79872.hpExp1022849, ht := by decide },
  { original := ⟨80088, by norm_num⟩, p := 1022849, hp := Block79872.hp1022849, r := 296446, t := 666831, hrt := by decide, hc1 := Block79872.hc11022849, hpExp := Block79872.hpExp1022849, ht := by decide },
  { original := ⟨80089, by norm_num⟩, p := 1022849, hp := Block79872.hp1022849, r := 655152, t := 870412, hrt := by decide, hc1 := Block79872.hc11022849, hpExp := Block79872.hpExp1022849, ht := by decide },
  { original := ⟨80090, by norm_num⟩, p := 1022869, hp := Block79872.hp1022869, r := 710783, t := 925242, hrt := by decide, hc1 := Block79872.hc11022869, hpExp := Block79872.hpExp1022869, ht := by decide },
  { original := ⟨80091, by norm_num⟩, p := 1022869, hp := Block79872.hp1022869, r := 762695, t := 354878, hrt := by decide, hc1 := Block79872.hc11022869, hpExp := Block79872.hpExp1022869, ht := by decide },
  { original := ⟨80092, by norm_num⟩, p := 1022869, hp := Block79872.hp1022869, r := 959718, t := 765618, hrt := by decide, hc1 := Block79872.hc11022869, hpExp := Block79872.hpExp1022869, ht := by decide },
  { original := ⟨80093, by norm_num⟩, p := 1022881, hp := Block79872.hp1022881, r := 96474, t := 218835, hrt := by decide, hc1 := Block79872.hc11022881, hpExp := Block79872.hpExp1022881, ht := by decide },
  { original := ⟨80094, by norm_num⟩, p := 1022881, hp := Block79872.hp1022881, r := 499584, t := 872630, hrt := by decide, hc1 := Block79872.hc11022881, hpExp := Block79872.hpExp1022881, ht := by decide },
  { original := ⟨80095, by norm_num⟩, p := 1022881, hp := Block79872.hp1022881, r := 511184, t := 954297, hrt := by decide, hc1 := Block79872.hc11022881, hpExp := Block79872.hpExp1022881, ht := by decide },
  { original := ⟨80096, by norm_num⟩, p := 1022911, hp := Block79872.hp1022911, r := 907757, t := 914612, hrt := by decide, hc1 := Block79872.hc11022911, hpExp := Block79872.hpExp1022911, ht := by decide },
  { original := ⟨80097, by norm_num⟩, p := 1022929, hp := Block79872.hp1022929, r := 425574, t := 419762, hrt := by decide, hc1 := Block79872.hc11022929, hpExp := Block79872.hpExp1022929, ht := by decide },
  { original := ⟨80098, by norm_num⟩, p := 1022963, hp := Block79872.hp1022963, r := 173941, t := 32630, hrt := by decide, hc1 := Block79872.hc11022963, hpExp := Block79872.hpExp1022963, ht := by decide },
  { original := ⟨80099, by norm_num⟩, p := 1022963, hp := Block79872.hp1022963, r := 511554, t := 901863, hrt := by decide, hc1 := Block79872.hc11022963, hpExp := Block79872.hpExp1022963, ht := by decide },
  { original := ⟨80100, by norm_num⟩, p := 1022963, hp := Block79872.hp1022963, r := 982775, t := 88470, hrt := by decide, hc1 := Block79872.hc11022963, hpExp := Block79872.hpExp1022963, ht := by decide },
  { original := ⟨80101, by norm_num⟩, p := 1022977, hp := Block79872.hp1022977, r := 144657, t := 32602, hrt := by decide, hc1 := Block79872.hc11022977, hpExp := Block79872.hpExp1022977, ht := by decide },
  { original := ⟨80102, by norm_num⟩, p := 1022977, hp := Block79872.hp1022977, r := 414763, t := 554167, hrt := by decide, hc1 := Block79872.hc11022977, hpExp := Block79872.hpExp1022977, ht := by decide },
  { original := ⟨80103, by norm_num⟩, p := 1022977, hp := Block79872.hp1022977, r := 949089, t := 436208, hrt := by decide, hc1 := Block79872.hc11022977, hpExp := Block79872.hpExp1022977, ht := by decide },
  { original := ⟨80104, by norm_num⟩, p := 1022981, hp := Block79872.hp1022981, r := 76416, t := 232784, hrt := by decide, hc1 := Block79872.hc11022981, hpExp := Block79872.hpExp1022981, ht := by decide },
  { original := ⟨80105, by norm_num⟩, p := 1022981, hp := Block79872.hp1022981, r := 149550, t := 136278, hrt := by decide, hc1 := Block79872.hc11022981, hpExp := Block79872.hpExp1022981, ht := by decide },
  { original := ⟨80106, by norm_num⟩, p := 1022981, hp := Block79872.hp1022981, r := 824562, t := 653919, hrt := by decide, hc1 := Block79872.hc11022981, hpExp := Block79872.hpExp1022981, ht := by decide },
  { original := ⟨80107, by norm_num⟩, p := 1023019, hp := Block79872.hp1023019, r := 267815, t := 470437, hrt := by decide, hc1 := Block79872.hc11023019, hpExp := Block79872.hpExp1023019, ht := by decide },
  { original := ⟨80108, by norm_num⟩, p := 1023041, hp := Block79872.hp1023041, r := 307765, t := 135655, hrt := by decide, hc1 := Block79872.hc11023041, hpExp := Block79872.hpExp1023041, ht := by decide },
  { original := ⟨80109, by norm_num⟩, p := 1023041, hp := Block79872.hp1023041, r := 560794, t := 386511, hrt := by decide, hc1 := Block79872.hc11023041, hpExp := Block79872.hpExp1023041, ht := by decide },
  { original := ⟨80110, by norm_num⟩, p := 1023041, hp := Block79872.hp1023041, r := 786048, t := 500875, hrt := by decide, hc1 := Block79872.hc11023041, hpExp := Block79872.hpExp1023041, ht := by decide },
  { original := ⟨80111, by norm_num⟩, p := 1023047, hp := Block79872.hp1023047, r := 22693, t := 460259, hrt := by decide, hc1 := Block79872.hc11023047, hpExp := Block79872.hpExp1023047, ht := by decide },
  { original := ⟨80112, by norm_num⟩, p := 1023079, hp := Block79872.hp1023079, r := 51868, t := 761026, hrt := by decide, hc1 := Block79872.hc11023079, hpExp := Block79872.hpExp1023079, ht := by decide },
  { original := ⟨80113, by norm_num⟩, p := 1023083, hp := Block79872.hp1023083, r := 522193, t := 887094, hrt := by decide, hc1 := Block79872.hc11023083, hpExp := Block79872.hpExp1023083, ht := by decide },
  { original := ⟨80114, by norm_num⟩, p := 1023101, hp := Block79872.hp1023101, r := 432919, t := 347370, hrt := by decide, hc1 := Block79872.hc11023101, hpExp := Block79872.hpExp1023101, ht := by decide },
  { original := ⟨80115, by norm_num⟩, p := 1023101, hp := Block79872.hp1023101, r := 507156, t := 849636, hrt := by decide, hc1 := Block79872.hc11023101, hpExp := Block79872.hpExp1023101, ht := by decide },
  { original := ⟨80116, by norm_num⟩, p := 1023101, hp := Block79872.hp1023101, r := 929799, t := 849196, hrt := by decide, hc1 := Block79872.hc11023101, hpExp := Block79872.hpExp1023101, ht := by decide },
  { original := ⟨80117, by norm_num⟩, p := 1023133, hp := Block79872.hp1023133, r := 72024, t := 304607, hrt := by decide, hc1 := Block79872.hc11023133, hpExp := Block79872.hpExp1023133, ht := by decide },
  { original := ⟨80118, by norm_num⟩, p := 1023163, hp := Block79872.hp1023163, r := 165733, t := 285511, hrt := by decide, hc1 := Block79872.hc11023163, hpExp := Block79872.hpExp1023163, ht := by decide },
  { original := ⟨80119, by norm_num⟩, p := 1023163, hp := Block79872.hp1023163, r := 327176, t := 753625, hrt := by decide, hc1 := Block79872.hc11023163, hpExp := Block79872.hpExp1023163, ht := by decide },
  { original := ⟨80120, by norm_num⟩, p := 1023163, hp := Block79872.hp1023163, r := 602529, t := 1007190, hrt := by decide, hc1 := Block79872.hc11023163, hpExp := Block79872.hpExp1023163, ht := by decide },
  { original := ⟨80121, by norm_num⟩, p := 1023167, hp := Block79872.hp1023167, r := 616763, t := 362212, hrt := by decide, hc1 := Block79872.hc11023167, hpExp := Block79872.hpExp1023167, ht := by decide },
  { original := ⟨80122, by norm_num⟩, p := 1023173, hp := Block79872.hp1023173, r := 60211, t := 685444, hrt := by decide, hc1 := Block79872.hc11023173, hpExp := Block79872.hpExp1023173, ht := by decide },
  { original := ⟨80123, by norm_num⟩, p := 1023173, hp := Block79872.hp1023173, r := 107629, t := 795588, hrt := by decide, hc1 := Block79872.hc11023173, hpExp := Block79872.hpExp1023173, ht := by decide },
  { original := ⟨80124, by norm_num⟩, p := 1023173, hp := Block79872.hp1023173, r := 902990, t := 565314, hrt := by decide, hc1 := Block79872.hc11023173, hpExp := Block79872.hpExp1023173, ht := by decide },
  { original := ⟨80125, by norm_num⟩, p := 1023199, hp := Block79872.hp1023199, r := 269260, t := 415142, hrt := by decide, hc1 := Block79872.hc11023199, hpExp := Block79872.hpExp1023199, ht := by decide },
  { original := ⟨80126, by norm_num⟩, p := 1023203, hp := Block79872.hp1023203, r := 304293, t := 435778, hrt := by decide, hc1 := Block79872.hc11023203, hpExp := Block79872.hpExp1023203, ht := by decide },
  { original := ⟨80127, by norm_num⟩, p := 1023203, hp := Block79872.hp1023203, r := 433871, t := 462131, hrt := by decide, hc1 := Block79872.hc11023203, hpExp := Block79872.hpExp1023203, ht := by decide },
  { original := ⟨80128, by norm_num⟩, p := 1023203, hp := Block79872.hp1023203, r := 998611, t := 125294, hrt := by decide, hc1 := Block79872.hc11023203, hpExp := Block79872.hpExp1023203, ht := by decide },
  { original := ⟨80129, by norm_num⟩, p := 1023257, hp := Block79872.hp1023257, r := 381054, t := 310305, hrt := by decide, hc1 := Block79872.hc11023257, hpExp := Block79872.hpExp1023257, ht := by decide },
  { original := ⟨80130, by norm_num⟩, p := 1023257, hp := Block79872.hp1023257, r := 807342, t := 895419, hrt := by decide, hc1 := Block79872.hc11023257, hpExp := Block79872.hpExp1023257, ht := by decide },
  { original := ⟨80131, by norm_num⟩, p := 1023257, hp := Block79872.hp1023257, r := 882418, t := 840790, hrt := by decide, hc1 := Block79872.hc11023257, hpExp := Block79872.hpExp1023257, ht := by decide },
  { original := ⟨80132, by norm_num⟩, p := 1023259, hp := Block79872.hp1023259, r := 307234, t := 731371, hrt := by decide, hc1 := Block79872.hc11023259, hpExp := Block79872.hpExp1023259, ht := by decide },
  { original := ⟨80133, by norm_num⟩, p := 1023277, hp := Block79872.hp1023277, r := 345445, t := 492543, hrt := by decide, hc1 := Block79872.hc11023277, hpExp := Block79872.hpExp1023277, ht := by decide },
  { original := ⟨80134, by norm_num⟩, p := 1023289, hp := Block79872.hp1023289, r := 179542, t := 650887, hrt := by decide, hc1 := Block79872.hc11023289, hpExp := Block79872.hpExp1023289, ht := by decide },
  { original := ⟨80135, by norm_num⟩, p := 1023301, hp := Block79872.hp1023301, r := 372069, t := 130606, hrt := by decide, hc1 := Block79872.hc11023301, hpExp := Block79872.hpExp1023301, ht := by decide },
  { original := ⟨80136, by norm_num⟩, p := 1023311, hp := Block79872.hp1023311, r := 37269, t := 744859, hrt := by decide, hc1 := Block79872.hc11023311, hpExp := Block79872.hpExp1023311, ht := by decide },
  { original := ⟨80137, by norm_num⟩, p := 1023311, hp := Block79872.hp1023311, r := 370369, t := 549287, hrt := by decide, hc1 := Block79872.hc11023311, hpExp := Block79872.hpExp1023311, ht := by decide },
  { original := ⟨80138, by norm_num⟩, p := 1023311, hp := Block79872.hp1023311, r := 817988, t := 752476, hrt := by decide, hc1 := Block79872.hc11023311, hpExp := Block79872.hpExp1023311, ht := by decide },
  { original := ⟨80139, by norm_num⟩, p := 1023313, hp := Block79872.hp1023313, r := 272807, t := 745568, hrt := by decide, hc1 := Block79872.hc11023313, hpExp := Block79872.hpExp1023313, ht := by decide },
  { original := ⟨80140, by norm_num⟩, p := 1023317, hp := Block79872.hp1023317, r := 821930, t := 92318, hrt := by decide, hc1 := Block79872.hc11023317, hpExp := Block79872.hpExp1023317, ht := by decide },
  { original := ⟨80141, by norm_num⟩, p := 1023329, hp := Block79872.hp1023329, r := 254480, t := 446077, hrt := by decide, hc1 := Block79872.hc11023329, hpExp := Block79872.hpExp1023329, ht := by decide },
  { original := ⟨80142, by norm_num⟩, p := 1023353, hp := Block79872.hp1023353, r := 157293, t := 697958, hrt := by decide, hc1 := Block79872.hc11023353, hpExp := Block79872.hpExp1023353, ht := by decide },
  { original := ⟨80143, by norm_num⟩, p := 1023353, hp := Block79872.hp1023353, r := 318649, t := 1000809, hrt := by decide, hc1 := Block79872.hc11023353, hpExp := Block79872.hpExp1023353, ht := by decide },
  { original := ⟨80144, by norm_num⟩, p := 1023353, hp := Block79872.hp1023353, r := 645815, t := 347939, hrt := by decide, hc1 := Block79872.hc11023353, hpExp := Block79872.hpExp1023353, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime79872 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert79872 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert79872_original : CertSeq 79872 cert79872 := by intro i; fin_cases i <;> rfl

theorem cert79872_rawRoot (i : Fin 256) : rawEval (cert79872 i).p (cert79872 i).r = 0 := by
  exact cert_rawRoot (cert79872 i)

@[simp] theorem prime79872_absNorm (i : Fin 256) :
    (prime79872 i).asIdeal.absNorm = (cert79872 i).p := by
  simp [prime79872]

@[simp] theorem prime79872_inertiaDeg (i : Fin 256) :
    (prime79872 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime79872]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert79872_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert79872_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime79872_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime79872_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
