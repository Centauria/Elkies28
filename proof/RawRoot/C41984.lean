import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block41984
theorem hp507827 : Nat.Prime 507827 := by norm_num
theorem hc1507827 : (K28Cubic.c1 : ZMod 507827) ≠ 0 := by decide
theorem hpExp507827 : ¬ 507827 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 507827 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp507839 : Nat.Prime 507839 := by norm_num
theorem hc1507839 : (K28Cubic.c1 : ZMod 507839) ≠ 0 := by decide
theorem hpExp507839 : ¬ 507839 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 507839 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp507883 : Nat.Prime 507883 := by norm_num
theorem hc1507883 : (K28Cubic.c1 : ZMod 507883) ≠ 0 := by decide
theorem hpExp507883 : ¬ 507883 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 507883 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp507901 : Nat.Prime 507901 := by norm_num
theorem hc1507901 : (K28Cubic.c1 : ZMod 507901) ≠ 0 := by decide
theorem hpExp507901 : ¬ 507901 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 507901 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp507917 : Nat.Prime 507917 := by norm_num
theorem hc1507917 : (K28Cubic.c1 : ZMod 507917) ≠ 0 := by decide
theorem hpExp507917 : ¬ 507917 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 507917 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp507937 : Nat.Prime 507937 := by norm_num
theorem hc1507937 : (K28Cubic.c1 : ZMod 507937) ≠ 0 := by decide
theorem hpExp507937 : ¬ 507937 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 507937 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp507953 : Nat.Prime 507953 := by norm_num
theorem hc1507953 : (K28Cubic.c1 : ZMod 507953) ≠ 0 := by decide
theorem hpExp507953 : ¬ 507953 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 507953 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp507961 : Nat.Prime 507961 := by norm_num
theorem hc1507961 : (K28Cubic.c1 : ZMod 507961) ≠ 0 := by decide
theorem hpExp507961 : ¬ 507961 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 507961 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp507971 : Nat.Prime 507971 := by norm_num
theorem hc1507971 : (K28Cubic.c1 : ZMod 507971) ≠ 0 := by decide
theorem hpExp507971 : ¬ 507971 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 507971 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp507979 : Nat.Prime 507979 := by norm_num
theorem hc1507979 : (K28Cubic.c1 : ZMod 507979) ≠ 0 := by decide
theorem hpExp507979 : ¬ 507979 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 507979 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp508019 : Nat.Prime 508019 := by norm_num
theorem hc1508019 : (K28Cubic.c1 : ZMod 508019) ≠ 0 := by decide
theorem hpExp508019 : ¬ 508019 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 508019 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp508033 : Nat.Prime 508033 := by norm_num
theorem hc1508033 : (K28Cubic.c1 : ZMod 508033) ≠ 0 := by decide
theorem hpExp508033 : ¬ 508033 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 508033 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp508037 : Nat.Prime 508037 := by norm_num
theorem hc1508037 : (K28Cubic.c1 : ZMod 508037) ≠ 0 := by decide
theorem hpExp508037 : ¬ 508037 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 508037 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp508073 : Nat.Prime 508073 := by norm_num
theorem hc1508073 : (K28Cubic.c1 : ZMod 508073) ≠ 0 := by decide
theorem hpExp508073 : ¬ 508073 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 508073 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp508103 : Nat.Prime 508103 := by norm_num
theorem hc1508103 : (K28Cubic.c1 : ZMod 508103) ≠ 0 := by decide
theorem hpExp508103 : ¬ 508103 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 508103 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp508129 : Nat.Prime 508129 := by norm_num
theorem hc1508129 : (K28Cubic.c1 : ZMod 508129) ≠ 0 := by decide
theorem hpExp508129 : ¬ 508129 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 508129 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp508171 : Nat.Prime 508171 := by norm_num
theorem hc1508171 : (K28Cubic.c1 : ZMod 508171) ≠ 0 := by decide
theorem hpExp508171 : ¬ 508171 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 508171 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp508229 : Nat.Prime 508229 := by norm_num
theorem hc1508229 : (K28Cubic.c1 : ZMod 508229) ≠ 0 := by decide
theorem hpExp508229 : ¬ 508229 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 508229 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp508259 : Nat.Prime 508259 := by norm_num
theorem hc1508259 : (K28Cubic.c1 : ZMod 508259) ≠ 0 := by decide
theorem hpExp508259 : ¬ 508259 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 508259 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp508271 : Nat.Prime 508271 := by norm_num
theorem hc1508271 : (K28Cubic.c1 : ZMod 508271) ≠ 0 := by decide
theorem hpExp508271 : ¬ 508271 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 508271 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp508273 : Nat.Prime 508273 := by norm_num
theorem hc1508273 : (K28Cubic.c1 : ZMod 508273) ≠ 0 := by decide
theorem hpExp508273 : ¬ 508273 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 508273 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp508297 : Nat.Prime 508297 := by norm_num
theorem hc1508297 : (K28Cubic.c1 : ZMod 508297) ≠ 0 := by decide
theorem hpExp508297 : ¬ 508297 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 508297 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp508301 : Nat.Prime 508301 := by norm_num
theorem hc1508301 : (K28Cubic.c1 : ZMod 508301) ≠ 0 := by decide
theorem hpExp508301 : ¬ 508301 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 508301 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp508327 : Nat.Prime 508327 := by norm_num
theorem hc1508327 : (K28Cubic.c1 : ZMod 508327) ≠ 0 := by decide
theorem hpExp508327 : ¬ 508327 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 508327 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp508367 : Nat.Prime 508367 := by norm_num
theorem hc1508367 : (K28Cubic.c1 : ZMod 508367) ≠ 0 := by decide
theorem hpExp508367 : ¬ 508367 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 508367 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp508439 : Nat.Prime 508439 := by norm_num
theorem hc1508439 : (K28Cubic.c1 : ZMod 508439) ≠ 0 := by decide
theorem hpExp508439 : ¬ 508439 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 508439 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp508451 : Nat.Prime 508451 := by norm_num
theorem hc1508451 : (K28Cubic.c1 : ZMod 508451) ≠ 0 := by decide
theorem hpExp508451 : ¬ 508451 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 508451 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp508531 : Nat.Prime 508531 := by norm_num
theorem hc1508531 : (K28Cubic.c1 : ZMod 508531) ≠ 0 := by decide
theorem hpExp508531 : ¬ 508531 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 508531 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp508549 : Nat.Prime 508549 := by norm_num
theorem hc1508549 : (K28Cubic.c1 : ZMod 508549) ≠ 0 := by decide
theorem hpExp508549 : ¬ 508549 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 508549 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp508559 : Nat.Prime 508559 := by norm_num
theorem hc1508559 : (K28Cubic.c1 : ZMod 508559) ≠ 0 := by decide
theorem hpExp508559 : ¬ 508559 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 508559 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp508577 : Nat.Prime 508577 := by norm_num
theorem hc1508577 : (K28Cubic.c1 : ZMod 508577) ≠ 0 := by decide
theorem hpExp508577 : ¬ 508577 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 508577 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp508619 : Nat.Prime 508619 := by norm_num
theorem hc1508619 : (K28Cubic.c1 : ZMod 508619) ≠ 0 := by decide
theorem hpExp508619 : ¬ 508619 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 508619 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp508621 : Nat.Prime 508621 := by norm_num
theorem hc1508621 : (K28Cubic.c1 : ZMod 508621) ≠ 0 := by decide
theorem hpExp508621 : ¬ 508621 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 508621 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp508727 : Nat.Prime 508727 := by norm_num
theorem hc1508727 : (K28Cubic.c1 : ZMod 508727) ≠ 0 := by decide
theorem hpExp508727 : ¬ 508727 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 508727 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp508771 : Nat.Prime 508771 := by norm_num
theorem hc1508771 : (K28Cubic.c1 : ZMod 508771) ≠ 0 := by decide
theorem hpExp508771 : ¬ 508771 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 508771 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp508789 : Nat.Prime 508789 := by norm_num
theorem hc1508789 : (K28Cubic.c1 : ZMod 508789) ≠ 0 := by decide
theorem hpExp508789 : ¬ 508789 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 508789 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp508799 : Nat.Prime 508799 := by norm_num
theorem hc1508799 : (K28Cubic.c1 : ZMod 508799) ≠ 0 := by decide
theorem hpExp508799 : ¬ 508799 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 508799 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp508811 : Nat.Prime 508811 := by norm_num
theorem hc1508811 : (K28Cubic.c1 : ZMod 508811) ≠ 0 := by decide
theorem hpExp508811 : ¬ 508811 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 508811 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp508817 : Nat.Prime 508817 := by norm_num
theorem hc1508817 : (K28Cubic.c1 : ZMod 508817) ≠ 0 := by decide
theorem hpExp508817 : ¬ 508817 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 508817 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp508841 : Nat.Prime 508841 := by norm_num
theorem hc1508841 : (K28Cubic.c1 : ZMod 508841) ≠ 0 := by decide
theorem hpExp508841 : ¬ 508841 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 508841 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp508867 : Nat.Prime 508867 := by norm_num
theorem hc1508867 : (K28Cubic.c1 : ZMod 508867) ≠ 0 := by decide
theorem hpExp508867 : ¬ 508867 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 508867 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp508901 : Nat.Prime 508901 := by norm_num
theorem hc1508901 : (K28Cubic.c1 : ZMod 508901) ≠ 0 := by decide
theorem hpExp508901 : ¬ 508901 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 508901 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp508903 : Nat.Prime 508903 := by norm_num
theorem hc1508903 : (K28Cubic.c1 : ZMod 508903) ≠ 0 := by decide
theorem hpExp508903 : ¬ 508903 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 508903 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp508913 : Nat.Prime 508913 := by norm_num
theorem hc1508913 : (K28Cubic.c1 : ZMod 508913) ≠ 0 := by decide
theorem hpExp508913 : ¬ 508913 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 508913 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp508919 : Nat.Prime 508919 := by norm_num
theorem hc1508919 : (K28Cubic.c1 : ZMod 508919) ≠ 0 := by decide
theorem hpExp508919 : ¬ 508919 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 508919 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp508943 : Nat.Prime 508943 := by norm_num
theorem hc1508943 : (K28Cubic.c1 : ZMod 508943) ≠ 0 := by decide
theorem hpExp508943 : ¬ 508943 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 508943 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp508951 : Nat.Prime 508951 := by norm_num
theorem hc1508951 : (K28Cubic.c1 : ZMod 508951) ≠ 0 := by decide
theorem hpExp508951 : ¬ 508951 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 508951 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp508957 : Nat.Prime 508957 := by norm_num
theorem hc1508957 : (K28Cubic.c1 : ZMod 508957) ≠ 0 := by decide
theorem hpExp508957 : ¬ 508957 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 508957 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp508961 : Nat.Prime 508961 := by norm_num
theorem hc1508961 : (K28Cubic.c1 : ZMod 508961) ≠ 0 := by decide
theorem hpExp508961 : ¬ 508961 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 508961 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp508969 : Nat.Prime 508969 := by norm_num
theorem hc1508969 : (K28Cubic.c1 : ZMod 508969) ≠ 0 := by decide
theorem hpExp508969 : ¬ 508969 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 508969 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp508973 : Nat.Prime 508973 := by norm_num
theorem hc1508973 : (K28Cubic.c1 : ZMod 508973) ≠ 0 := by decide
theorem hpExp508973 : ¬ 508973 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 508973 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp509023 : Nat.Prime 509023 := by norm_num
theorem hc1509023 : (K28Cubic.c1 : ZMod 509023) ≠ 0 := by decide
theorem hpExp509023 : ¬ 509023 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 509023 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp509053 : Nat.Prime 509053 := by norm_num
theorem hc1509053 : (K28Cubic.c1 : ZMod 509053) ≠ 0 := by decide
theorem hpExp509053 : ¬ 509053 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 509053 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp509063 : Nat.Prime 509063 := by norm_num
theorem hc1509063 : (K28Cubic.c1 : ZMod 509063) ≠ 0 := by decide
theorem hpExp509063 : ¬ 509063 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 509063 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp509087 : Nat.Prime 509087 := by norm_num
theorem hc1509087 : (K28Cubic.c1 : ZMod 509087) ≠ 0 := by decide
theorem hpExp509087 : ¬ 509087 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 509087 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp509137 : Nat.Prime 509137 := by norm_num
theorem hc1509137 : (K28Cubic.c1 : ZMod 509137) ≠ 0 := by decide
theorem hpExp509137 : ¬ 509137 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 509137 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp509147 : Nat.Prime 509147 := by norm_num
theorem hc1509147 : (K28Cubic.c1 : ZMod 509147) ≠ 0 := by decide
theorem hpExp509147 : ¬ 509147 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 509147 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp509203 : Nat.Prime 509203 := by norm_num
theorem hc1509203 : (K28Cubic.c1 : ZMod 509203) ≠ 0 := by decide
theorem hpExp509203 : ¬ 509203 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 509203 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp509221 : Nat.Prime 509221 := by norm_num
theorem hc1509221 : (K28Cubic.c1 : ZMod 509221) ≠ 0 := by decide
theorem hpExp509221 : ¬ 509221 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 509221 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp509263 : Nat.Prime 509263 := by norm_num
theorem hc1509263 : (K28Cubic.c1 : ZMod 509263) ≠ 0 := by decide
theorem hpExp509263 : ¬ 509263 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 509263 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp509293 : Nat.Prime 509293 := by norm_num
theorem hc1509293 : (K28Cubic.c1 : ZMod 509293) ≠ 0 := by decide
theorem hpExp509293 : ¬ 509293 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 509293 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp509359 : Nat.Prime 509359 := by norm_num
theorem hc1509359 : (K28Cubic.c1 : ZMod 509359) ≠ 0 := by decide
theorem hpExp509359 : ¬ 509359 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 509359 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp509389 : Nat.Prime 509389 := by norm_num
theorem hc1509389 : (K28Cubic.c1 : ZMod 509389) ≠ 0 := by decide
theorem hpExp509389 : ¬ 509389 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 509389 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp509413 : Nat.Prime 509413 := by norm_num
theorem hc1509413 : (K28Cubic.c1 : ZMod 509413) ≠ 0 := by decide
theorem hpExp509413 : ¬ 509413 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 509413 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp509441 : Nat.Prime 509441 := by norm_num
theorem hc1509441 : (K28Cubic.c1 : ZMod 509441) ≠ 0 := by decide
theorem hpExp509441 : ¬ 509441 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 509441 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp509477 : Nat.Prime 509477 := by norm_num
theorem hc1509477 : (K28Cubic.c1 : ZMod 509477) ≠ 0 := by decide
theorem hpExp509477 : ¬ 509477 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 509477 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp509513 : Nat.Prime 509513 := by norm_num
theorem hc1509513 : (K28Cubic.c1 : ZMod 509513) ≠ 0 := by decide
theorem hpExp509513 : ¬ 509513 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 509513 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp509521 : Nat.Prime 509521 := by norm_num
theorem hc1509521 : (K28Cubic.c1 : ZMod 509521) ≠ 0 := by decide
theorem hpExp509521 : ¬ 509521 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 509521 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp509563 : Nat.Prime 509563 := by norm_num
theorem hc1509563 : (K28Cubic.c1 : ZMod 509563) ≠ 0 := by decide
theorem hpExp509563 : ¬ 509563 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 509563 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp509569 : Nat.Prime 509569 := by norm_num
theorem hc1509569 : (K28Cubic.c1 : ZMod 509569) ≠ 0 := by decide
theorem hpExp509569 : ¬ 509569 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 509569 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp509581 : Nat.Prime 509581 := by norm_num
theorem hc1509581 : (K28Cubic.c1 : ZMod 509581) ≠ 0 := by decide
theorem hpExp509581 : ¬ 509581 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 509581 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp509603 : Nat.Prime 509603 := by norm_num
theorem hc1509603 : (K28Cubic.c1 : ZMod 509603) ≠ 0 := by decide
theorem hpExp509603 : ¬ 509603 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 509603 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp509623 : Nat.Prime 509623 := by norm_num
theorem hc1509623 : (K28Cubic.c1 : ZMod 509623) ≠ 0 := by decide
theorem hpExp509623 : ¬ 509623 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 509623 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp509647 : Nat.Prime 509647 := by norm_num
theorem hc1509647 : (K28Cubic.c1 : ZMod 509647) ≠ 0 := by decide
theorem hpExp509647 : ¬ 509647 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 509647 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp509653 : Nat.Prime 509653 := by norm_num
theorem hc1509653 : (K28Cubic.c1 : ZMod 509653) ≠ 0 := by decide
theorem hpExp509653 : ¬ 509653 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 509653 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp509659 : Nat.Prime 509659 := by norm_num
theorem hc1509659 : (K28Cubic.c1 : ZMod 509659) ≠ 0 := by decide
theorem hpExp509659 : ¬ 509659 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 509659 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp509681 : Nat.Prime 509681 := by norm_num
theorem hc1509681 : (K28Cubic.c1 : ZMod 509681) ≠ 0 := by decide
theorem hpExp509681 : ¬ 509681 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 509681 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp509687 : Nat.Prime 509687 := by norm_num
theorem hc1509687 : (K28Cubic.c1 : ZMod 509687) ≠ 0 := by decide
theorem hpExp509687 : ¬ 509687 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 509687 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp509689 : Nat.Prime 509689 := by norm_num
theorem hc1509689 : (K28Cubic.c1 : ZMod 509689) ≠ 0 := by decide
theorem hpExp509689 : ¬ 509689 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 509689 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp509699 : Nat.Prime 509699 := by norm_num
theorem hc1509699 : (K28Cubic.c1 : ZMod 509699) ≠ 0 := by decide
theorem hpExp509699 : ¬ 509699 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 509699 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp509723 : Nat.Prime 509723 := by norm_num
theorem hc1509723 : (K28Cubic.c1 : ZMod 509723) ≠ 0 := by decide
theorem hpExp509723 : ¬ 509723 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 509723 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp509731 : Nat.Prime 509731 := by norm_num
theorem hc1509731 : (K28Cubic.c1 : ZMod 509731) ≠ 0 := by decide
theorem hpExp509731 : ¬ 509731 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 509731 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp509737 : Nat.Prime 509737 := by norm_num
theorem hc1509737 : (K28Cubic.c1 : ZMod 509737) ≠ 0 := by decide
theorem hpExp509737 : ¬ 509737 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 509737 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp509767 : Nat.Prime 509767 := by norm_num
theorem hc1509767 : (K28Cubic.c1 : ZMod 509767) ≠ 0 := by decide
theorem hpExp509767 : ¬ 509767 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 509767 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp509783 : Nat.Prime 509783 := by norm_num
theorem hc1509783 : (K28Cubic.c1 : ZMod 509783) ≠ 0 := by decide
theorem hpExp509783 : ¬ 509783 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 509783 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp509797 : Nat.Prime 509797 := by norm_num
theorem hc1509797 : (K28Cubic.c1 : ZMod 509797) ≠ 0 := by decide
theorem hpExp509797 : ¬ 509797 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 509797 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp509801 : Nat.Prime 509801 := by norm_num
theorem hc1509801 : (K28Cubic.c1 : ZMod 509801) ≠ 0 := by decide
theorem hpExp509801 : ¬ 509801 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 509801 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp509863 : Nat.Prime 509863 := by norm_num
theorem hc1509863 : (K28Cubic.c1 : ZMod 509863) ≠ 0 := by decide
theorem hpExp509863 : ¬ 509863 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 509863 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp509867 : Nat.Prime 509867 := by norm_num
theorem hc1509867 : (K28Cubic.c1 : ZMod 509867) ≠ 0 := by decide
theorem hpExp509867 : ¬ 509867 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 509867 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp509879 : Nat.Prime 509879 := by norm_num
theorem hc1509879 : (K28Cubic.c1 : ZMod 509879) ≠ 0 := by decide
theorem hpExp509879 : ¬ 509879 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 509879 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp509909 : Nat.Prime 509909 := by norm_num
theorem hc1509909 : (K28Cubic.c1 : ZMod 509909) ≠ 0 := by decide
theorem hpExp509909 : ¬ 509909 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 509909 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp509911 : Nat.Prime 509911 := by norm_num
theorem hc1509911 : (K28Cubic.c1 : ZMod 509911) ≠ 0 := by decide
theorem hpExp509911 : ¬ 509911 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 509911 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp509947 : Nat.Prime 509947 := by norm_num
theorem hc1509947 : (K28Cubic.c1 : ZMod 509947) ≠ 0 := by decide
theorem hpExp509947 : ¬ 509947 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 509947 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp509959 : Nat.Prime 509959 := by norm_num
theorem hc1509959 : (K28Cubic.c1 : ZMod 509959) ≠ 0 := by decide
theorem hpExp509959 : ¬ 509959 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 509959 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp509989 : Nat.Prime 509989 := by norm_num
theorem hc1509989 : (K28Cubic.c1 : ZMod 509989) ≠ 0 := by decide
theorem hpExp509989 : ¬ 509989 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 509989 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp510007 : Nat.Prime 510007 := by norm_num
theorem hc1510007 : (K28Cubic.c1 : ZMod 510007) ≠ 0 := by decide
theorem hpExp510007 : ¬ 510007 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 510007 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp510047 : Nat.Prime 510047 := by norm_num
theorem hc1510047 : (K28Cubic.c1 : ZMod 510047) ≠ 0 := by decide
theorem hpExp510047 : ¬ 510047 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 510047 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp510061 : Nat.Prime 510061 := by norm_num
theorem hc1510061 : (K28Cubic.c1 : ZMod 510061) ≠ 0 := by decide
theorem hpExp510061 : ¬ 510061 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 510061 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp510067 : Nat.Prime 510067 := by norm_num
theorem hc1510067 : (K28Cubic.c1 : ZMod 510067) ≠ 0 := by decide
theorem hpExp510067 : ¬ 510067 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 510067 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp510073 : Nat.Prime 510073 := by norm_num
theorem hc1510073 : (K28Cubic.c1 : ZMod 510073) ≠ 0 := by decide
theorem hpExp510073 : ¬ 510073 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 510073 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp510077 : Nat.Prime 510077 := by norm_num
theorem hc1510077 : (K28Cubic.c1 : ZMod 510077) ≠ 0 := by decide
theorem hpExp510077 : ¬ 510077 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 510077 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp510079 : Nat.Prime 510079 := by norm_num
theorem hc1510079 : (K28Cubic.c1 : ZMod 510079) ≠ 0 := by decide
theorem hpExp510079 : ¬ 510079 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 510079 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp510089 : Nat.Prime 510089 := by norm_num
theorem hc1510089 : (K28Cubic.c1 : ZMod 510089) ≠ 0 := by decide
theorem hpExp510089 : ¬ 510089 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 510089 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp510101 : Nat.Prime 510101 := by norm_num
theorem hc1510101 : (K28Cubic.c1 : ZMod 510101) ≠ 0 := by decide
theorem hpExp510101 : ¬ 510101 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 510101 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp510157 : Nat.Prime 510157 := by norm_num
theorem hc1510157 : (K28Cubic.c1 : ZMod 510157) ≠ 0 := by decide
theorem hpExp510157 : ¬ 510157 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 510157 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp510179 : Nat.Prime 510179 := by norm_num
theorem hc1510179 : (K28Cubic.c1 : ZMod 510179) ≠ 0 := by decide
theorem hpExp510179 : ¬ 510179 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 510179 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp510199 : Nat.Prime 510199 := by norm_num
theorem hc1510199 : (K28Cubic.c1 : ZMod 510199) ≠ 0 := by decide
theorem hpExp510199 : ¬ 510199 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 510199 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp510217 : Nat.Prime 510217 := by norm_num
theorem hc1510217 : (K28Cubic.c1 : ZMod 510217) ≠ 0 := by decide
theorem hpExp510217 : ¬ 510217 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 510217 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp510241 : Nat.Prime 510241 := by norm_num
theorem hc1510241 : (K28Cubic.c1 : ZMod 510241) ≠ 0 := by decide
theorem hpExp510241 : ¬ 510241 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 510241 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp510247 : Nat.Prime 510247 := by norm_num
theorem hc1510247 : (K28Cubic.c1 : ZMod 510247) ≠ 0 := by decide
theorem hpExp510247 : ¬ 510247 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 510247 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp510271 : Nat.Prime 510271 := by norm_num
theorem hc1510271 : (K28Cubic.c1 : ZMod 510271) ≠ 0 := by decide
theorem hpExp510271 : ¬ 510271 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 510271 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp510287 : Nat.Prime 510287 := by norm_num
theorem hc1510287 : (K28Cubic.c1 : ZMod 510287) ≠ 0 := by decide
theorem hpExp510287 : ¬ 510287 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 510287 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp510311 : Nat.Prime 510311 := by norm_num
theorem hc1510311 : (K28Cubic.c1 : ZMod 510311) ≠ 0 := by decide
theorem hpExp510311 : ¬ 510311 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 510311 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp510319 : Nat.Prime 510319 := by norm_num
theorem hc1510319 : (K28Cubic.c1 : ZMod 510319) ≠ 0 := by decide
theorem hpExp510319 : ¬ 510319 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 510319 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp510331 : Nat.Prime 510331 := by norm_num
theorem hc1510331 : (K28Cubic.c1 : ZMod 510331) ≠ 0 := by decide
theorem hpExp510331 : ¬ 510331 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 510331 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp510361 : Nat.Prime 510361 := by norm_num
theorem hc1510361 : (K28Cubic.c1 : ZMod 510361) ≠ 0 := by decide
theorem hpExp510361 : ¬ 510361 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 510361 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp510403 : Nat.Prime 510403 := by norm_num
theorem hc1510403 : (K28Cubic.c1 : ZMod 510403) ≠ 0 := by decide
theorem hpExp510403 : ¬ 510403 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 510403 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp510449 : Nat.Prime 510449 := by norm_num
theorem hc1510449 : (K28Cubic.c1 : ZMod 510449) ≠ 0 := by decide
theorem hpExp510449 : ¬ 510449 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 510449 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp510451 : Nat.Prime 510451 := by norm_num
theorem hc1510451 : (K28Cubic.c1 : ZMod 510451) ≠ 0 := by decide
theorem hpExp510451 : ¬ 510451 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 510451 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp510457 : Nat.Prime 510457 := by norm_num
theorem hc1510457 : (K28Cubic.c1 : ZMod 510457) ≠ 0 := by decide
theorem hpExp510457 : ¬ 510457 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 510457 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp510529 : Nat.Prime 510529 := by norm_num
theorem hc1510529 : (K28Cubic.c1 : ZMod 510529) ≠ 0 := by decide
theorem hpExp510529 : ¬ 510529 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 510529 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp510551 : Nat.Prime 510551 := by norm_num
theorem hc1510551 : (K28Cubic.c1 : ZMod 510551) ≠ 0 := by decide
theorem hpExp510551 : ¬ 510551 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 510551 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp510553 : Nat.Prime 510553 := by norm_num
theorem hc1510553 : (K28Cubic.c1 : ZMod 510553) ≠ 0 := by decide
theorem hpExp510553 : ¬ 510553 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 510553 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp510569 : Nat.Prime 510569 := by norm_num
theorem hc1510569 : (K28Cubic.c1 : ZMod 510569) ≠ 0 := by decide
theorem hpExp510569 : ¬ 510569 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 510569 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp510581 : Nat.Prime 510581 := by norm_num
theorem hc1510581 : (K28Cubic.c1 : ZMod 510581) ≠ 0 := by decide
theorem hpExp510581 : ¬ 510581 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 510581 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp510583 : Nat.Prime 510583 := by norm_num
theorem hc1510583 : (K28Cubic.c1 : ZMod 510583) ≠ 0 := by decide
theorem hpExp510583 : ¬ 510583 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 510583 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp510589 : Nat.Prime 510589 := by norm_num
theorem hc1510589 : (K28Cubic.c1 : ZMod 510589) ≠ 0 := by decide
theorem hpExp510589 : ¬ 510589 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 510589 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp510611 : Nat.Prime 510611 := by norm_num
theorem hc1510611 : (K28Cubic.c1 : ZMod 510611) ≠ 0 := by decide
theorem hpExp510611 : ¬ 510611 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 510611 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp510613 : Nat.Prime 510613 := by norm_num
theorem hc1510613 : (K28Cubic.c1 : ZMod 510613) ≠ 0 := by decide
theorem hpExp510613 : ¬ 510613 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 510613 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp510677 : Nat.Prime 510677 := by norm_num
theorem hc1510677 : (K28Cubic.c1 : ZMod 510677) ≠ 0 := by decide
theorem hpExp510677 : ¬ 510677 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 510677 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp510683 : Nat.Prime 510683 := by norm_num
theorem hc1510683 : (K28Cubic.c1 : ZMod 510683) ≠ 0 := by decide
theorem hpExp510683 : ¬ 510683 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 510683 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp510707 : Nat.Prime 510707 := by norm_num
theorem hc1510707 : (K28Cubic.c1 : ZMod 510707) ≠ 0 := by decide
theorem hpExp510707 : ¬ 510707 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 510707 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp510793 : Nat.Prime 510793 := by norm_num
theorem hc1510793 : (K28Cubic.c1 : ZMod 510793) ≠ 0 := by decide
theorem hpExp510793 : ¬ 510793 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 510793 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp510803 : Nat.Prime 510803 := by norm_num
theorem hc1510803 : (K28Cubic.c1 : ZMod 510803) ≠ 0 := by decide
theorem hpExp510803 : ¬ 510803 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 510803 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp510817 : Nat.Prime 510817 := by norm_num
theorem hc1510817 : (K28Cubic.c1 : ZMod 510817) ≠ 0 := by decide
theorem hpExp510817 : ¬ 510817 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 510817 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp510823 : Nat.Prime 510823 := by norm_num
theorem hc1510823 : (K28Cubic.c1 : ZMod 510823) ≠ 0 := by decide
theorem hpExp510823 : ¬ 510823 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 510823 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp510827 : Nat.Prime 510827 := by norm_num
theorem hc1510827 : (K28Cubic.c1 : ZMod 510827) ≠ 0 := by decide
theorem hpExp510827 : ¬ 510827 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 510827 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp510847 : Nat.Prime 510847 := by norm_num
theorem hc1510847 : (K28Cubic.c1 : ZMod 510847) ≠ 0 := by decide
theorem hpExp510847 : ¬ 510847 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 510847 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp510889 : Nat.Prime 510889 := by norm_num
theorem hc1510889 : (K28Cubic.c1 : ZMod 510889) ≠ 0 := by decide
theorem hpExp510889 : ¬ 510889 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 510889 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp510907 : Nat.Prime 510907 := by norm_num
theorem hc1510907 : (K28Cubic.c1 : ZMod 510907) ≠ 0 := by decide
theorem hpExp510907 : ¬ 510907 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 510907 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp510919 : Nat.Prime 510919 := by norm_num
theorem hc1510919 : (K28Cubic.c1 : ZMod 510919) ≠ 0 := by decide
theorem hpExp510919 : ¬ 510919 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 510919 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp510941 : Nat.Prime 510941 := by norm_num
theorem hc1510941 : (K28Cubic.c1 : ZMod 510941) ≠ 0 := by decide
theorem hpExp510941 : ¬ 510941 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 510941 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp510943 : Nat.Prime 510943 := by norm_num
theorem hc1510943 : (K28Cubic.c1 : ZMod 510943) ≠ 0 := by decide
theorem hpExp510943 : ¬ 510943 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 510943 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp510989 : Nat.Prime 510989 := by norm_num
theorem hc1510989 : (K28Cubic.c1 : ZMod 510989) ≠ 0 := by decide
theorem hpExp510989 : ¬ 510989 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 510989 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp511019 : Nat.Prime 511019 := by norm_num
theorem hc1511019 : (K28Cubic.c1 : ZMod 511019) ≠ 0 := by decide
theorem hpExp511019 : ¬ 511019 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 511019 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp511033 : Nat.Prime 511033 := by norm_num
theorem hc1511033 : (K28Cubic.c1 : ZMod 511033) ≠ 0 := by decide
theorem hpExp511033 : ¬ 511033 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 511033 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp511039 : Nat.Prime 511039 := by norm_num
theorem hc1511039 : (K28Cubic.c1 : ZMod 511039) ≠ 0 := by decide
theorem hpExp511039 : ¬ 511039 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 511039 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp511057 : Nat.Prime 511057 := by norm_num
theorem hc1511057 : (K28Cubic.c1 : ZMod 511057) ≠ 0 := by decide
theorem hpExp511057 : ¬ 511057 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 511057 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp511061 : Nat.Prime 511061 := by norm_num
theorem hc1511061 : (K28Cubic.c1 : ZMod 511061) ≠ 0 := by decide
theorem hpExp511061 : ¬ 511061 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 511061 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp511109 : Nat.Prime 511109 := by norm_num
theorem hc1511109 : (K28Cubic.c1 : ZMod 511109) ≠ 0 := by decide
theorem hpExp511109 : ¬ 511109 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 511109 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp511111 : Nat.Prime 511111 := by norm_num
theorem hc1511111 : (K28Cubic.c1 : ZMod 511111) ≠ 0 := by decide
theorem hpExp511111 : ¬ 511111 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 511111 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp511123 : Nat.Prime 511123 := by norm_num
theorem hc1511123 : (K28Cubic.c1 : ZMod 511123) ≠ 0 := by decide
theorem hpExp511123 : ¬ 511123 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 511123 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp511153 : Nat.Prime 511153 := by norm_num
theorem hc1511153 : (K28Cubic.c1 : ZMod 511153) ≠ 0 := by decide
theorem hpExp511153 : ¬ 511153 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 511153 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp511163 : Nat.Prime 511163 := by norm_num
theorem hc1511163 : (K28Cubic.c1 : ZMod 511163) ≠ 0 := by decide
theorem hpExp511163 : ¬ 511163 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 511163 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp511171 : Nat.Prime 511171 := by norm_num
theorem hc1511171 : (K28Cubic.c1 : ZMod 511171) ≠ 0 := by decide
theorem hpExp511171 : ¬ 511171 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 511171 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp511193 : Nat.Prime 511193 := by norm_num
theorem hc1511193 : (K28Cubic.c1 : ZMod 511193) ≠ 0 := by decide
theorem hpExp511193 : ¬ 511193 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 511193 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp511201 : Nat.Prime 511201 := by norm_num
theorem hc1511201 : (K28Cubic.c1 : ZMod 511201) ≠ 0 := by decide
theorem hpExp511201 : ¬ 511201 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 511201 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp511211 : Nat.Prime 511211 := by norm_num
theorem hc1511211 : (K28Cubic.c1 : ZMod 511211) ≠ 0 := by decide
theorem hpExp511211 : ¬ 511211 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 511211 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp511223 : Nat.Prime 511223 := by norm_num
theorem hc1511223 : (K28Cubic.c1 : ZMod 511223) ≠ 0 := by decide
theorem hpExp511223 : ¬ 511223 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 511223 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp511243 : Nat.Prime 511243 := by norm_num
theorem hc1511243 : (K28Cubic.c1 : ZMod 511243) ≠ 0 := by decide
theorem hpExp511243 : ¬ 511243 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 511243 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp511261 : Nat.Prime 511261 := by norm_num
theorem hc1511261 : (K28Cubic.c1 : ZMod 511261) ≠ 0 := by decide
theorem hpExp511261 : ¬ 511261 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 511261 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp511279 : Nat.Prime 511279 := by norm_num
theorem hc1511279 : (K28Cubic.c1 : ZMod 511279) ≠ 0 := by decide
theorem hpExp511279 : ¬ 511279 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 511279 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp511289 : Nat.Prime 511289 := by norm_num
theorem hc1511289 : (K28Cubic.c1 : ZMod 511289) ≠ 0 := by decide
theorem hpExp511289 : ¬ 511289 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 511289 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp511297 : Nat.Prime 511297 := by norm_num
theorem hc1511297 : (K28Cubic.c1 : ZMod 511297) ≠ 0 := by decide
theorem hpExp511297 : ¬ 511297 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 511297 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp511327 : Nat.Prime 511327 := by norm_num
theorem hc1511327 : (K28Cubic.c1 : ZMod 511327) ≠ 0 := by decide
theorem hpExp511327 : ¬ 511327 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 511327 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp511333 : Nat.Prime 511333 := by norm_num
theorem hc1511333 : (K28Cubic.c1 : ZMod 511333) ≠ 0 := by decide
theorem hpExp511333 : ¬ 511333 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 511333 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block41984

/-- Raw-root certificates 41984 through 42239; original columns are stored explicitly. -/
def cert41984 : Fin 256 → RootCert := ![
  { original := ⟨42001, by norm_num⟩, p := 507827, hp := Block41984.hp507827, r := 19499, t := 253105, hrt := by decide, hc1 := Block41984.hc1507827, hpExp := Block41984.hpExp507827, ht := by decide },
  { original := ⟨42002, by norm_num⟩, p := 507827, hp := Block41984.hp507827, r := 47988, t := 271358, hrt := by decide, hc1 := Block41984.hc1507827, hpExp := Block41984.hpExp507827, ht := by decide },
  { original := ⟨42003, by norm_num⟩, p := 507827, hp := Block41984.hp507827, r := 424458, t := 491191, hrt := by decide, hc1 := Block41984.hc1507827, hpExp := Block41984.hpExp507827, ht := by decide },
  { original := ⟨42004, by norm_num⟩, p := 507839, hp := Block41984.hp507839, r := 76298, t := 99118, hrt := by decide, hc1 := Block41984.hc1507839, hpExp := Block41984.hpExp507839, ht := by decide },
  { original := ⟨42005, by norm_num⟩, p := 507839, hp := Block41984.hp507839, r := 244300, t := 281232, hrt := by decide, hc1 := Block41984.hc1507839, hpExp := Block41984.hpExp507839, ht := by decide },
  { original := ⟨42006, by norm_num⟩, p := 507839, hp := Block41984.hp507839, r := 319974, t := 127489, hrt := by decide, hc1 := Block41984.hc1507839, hpExp := Block41984.hpExp507839, ht := by decide },
  { original := ⟨42007, by norm_num⟩, p := 507883, hp := Block41984.hp507883, r := 6440, t := 299028, hrt := by decide, hc1 := Block41984.hc1507883, hpExp := Block41984.hpExp507883, ht := by decide },
  { original := ⟨42008, by norm_num⟩, p := 507901, hp := Block41984.hp507901, r := 435732, t := 156646, hrt := by decide, hc1 := Block41984.hc1507901, hpExp := Block41984.hpExp507901, ht := by decide },
  { original := ⟨42009, by norm_num⟩, p := 507917, hp := Block41984.hp507917, r := 269370, t := 415085, hrt := by decide, hc1 := Block41984.hc1507917, hpExp := Block41984.hpExp507917, ht := by decide },
  { original := ⟨42010, by norm_num⟩, p := 507937, hp := Block41984.hp507937, r := 319248, t := 5972, hrt := by decide, hc1 := Block41984.hc1507937, hpExp := Block41984.hpExp507937, ht := by decide },
  { original := ⟨42011, by norm_num⟩, p := 507953, hp := Block41984.hp507953, r := 457198, t := 57777, hrt := by decide, hc1 := Block41984.hc1507953, hpExp := Block41984.hpExp507953, ht := by decide },
  { original := ⟨42012, by norm_num⟩, p := 507961, hp := Block41984.hp507961, r := 115443, t := 150285, hrt := by decide, hc1 := Block41984.hc1507961, hpExp := Block41984.hpExp507961, ht := by decide },
  { original := ⟨42013, by norm_num⟩, p := 507961, hp := Block41984.hp507961, r := 238194, t := 134012, hrt := by decide, hc1 := Block41984.hc1507961, hpExp := Block41984.hpExp507961, ht := by decide },
  { original := ⟨42014, by norm_num⟩, p := 507961, hp := Block41984.hp507961, r := 427082, t := 223664, hrt := by decide, hc1 := Block41984.hc1507961, hpExp := Block41984.hpExp507961, ht := by decide },
  { original := ⟨42015, by norm_num⟩, p := 507971, hp := Block41984.hp507971, r := 474160, t := 34505, hrt := by decide, hc1 := Block41984.hc1507971, hpExp := Block41984.hpExp507971, ht := by decide },
  { original := ⟨42016, by norm_num⟩, p := 507979, hp := Block41984.hp507979, r := 251229, t := 23878, hrt := by decide, hc1 := Block41984.hc1507979, hpExp := Block41984.hpExp507979, ht := by decide },
  { original := ⟨42017, by norm_num⟩, p := 508019, hp := Block41984.hp508019, r := 411061, t := 406521, hrt := by decide, hc1 := Block41984.hc1508019, hpExp := Block41984.hpExp508019, ht := by decide },
  { original := ⟨42018, by norm_num⟩, p := 508033, hp := Block41984.hp508033, r := 6123, t := 394667, hrt := by decide, hc1 := Block41984.hc1508033, hpExp := Block41984.hpExp508033, ht := by decide },
  { original := ⟨42019, by norm_num⟩, p := 508033, hp := Block41984.hp508033, r := 348165, t := 248271, hrt := by decide, hc1 := Block41984.hc1508033, hpExp := Block41984.hpExp508033, ht := by decide },
  { original := ⟨42020, by norm_num⟩, p := 508033, hp := Block41984.hp508033, r := 376704, t := 373128, hrt := by decide, hc1 := Block41984.hc1508033, hpExp := Block41984.hpExp508033, ht := by decide },
  { original := ⟨42021, by norm_num⟩, p := 508037, hp := Block41984.hp508037, r := 302702, t := 59063, hrt := by decide, hc1 := Block41984.hc1508037, hpExp := Block41984.hpExp508037, ht := by decide },
  { original := ⟨42022, by norm_num⟩, p := 508073, hp := Block41984.hp508073, r := 91192, t := 330175, hrt := by decide, hc1 := Block41984.hc1508073, hpExp := Block41984.hpExp508073, ht := by decide },
  { original := ⟨42023, by norm_num⟩, p := 508103, hp := Block41984.hp508103, r := 25881, t := 81696, hrt := by decide, hc1 := Block41984.hc1508103, hpExp := Block41984.hpExp508103, ht := by decide },
  { original := ⟨42024, by norm_num⟩, p := 508103, hp := Block41984.hp508103, r := 263148, t := 389365, hrt := by decide, hc1 := Block41984.hc1508103, hpExp := Block41984.hpExp508103, ht := by decide },
  { original := ⟨42025, by norm_num⟩, p := 508103, hp := Block41984.hp508103, r := 449943, t := 37042, hrt := by decide, hc1 := Block41984.hc1508103, hpExp := Block41984.hpExp508103, ht := by decide },
  { original := ⟨42026, by norm_num⟩, p := 508129, hp := Block41984.hp508129, r := 225187, t := 182380, hrt := by decide, hc1 := Block41984.hc1508129, hpExp := Block41984.hpExp508129, ht := by decide },
  { original := ⟨42027, by norm_num⟩, p := 508129, hp := Block41984.hp508129, r := 273690, t := 406662, hrt := by decide, hc1 := Block41984.hc1508129, hpExp := Block41984.hpExp508129, ht := by decide },
  { original := ⟨42028, by norm_num⟩, p := 508129, hp := Block41984.hp508129, r := 444193, t := 427216, hrt := by decide, hc1 := Block41984.hc1508129, hpExp := Block41984.hpExp508129, ht := by decide },
  { original := ⟨42029, by norm_num⟩, p := 508171, hp := Block41984.hp508171, r := 34462, t := 172638, hrt := by decide, hc1 := Block41984.hc1508171, hpExp := Block41984.hpExp508171, ht := by decide },
  { original := ⟨42030, by norm_num⟩, p := 508229, hp := Block41984.hp508229, r := 159042, t := 182824, hrt := by decide, hc1 := Block41984.hc1508229, hpExp := Block41984.hpExp508229, ht := by decide },
  { original := ⟨42031, by norm_num⟩, p := 508259, hp := Block41984.hp508259, r := 6981, t := 458781, hrt := by decide, hc1 := Block41984.hc1508259, hpExp := Block41984.hpExp508259, ht := by decide },
  { original := ⟨42032, by norm_num⟩, p := 508259, hp := Block41984.hp508259, r := 45744, t := 399413, hrt := by decide, hc1 := Block41984.hc1508259, hpExp := Block41984.hpExp508259, ht := by decide },
  { original := ⟨42033, by norm_num⟩, p := 508259, hp := Block41984.hp508259, r := 78978, t := 158324, hrt := by decide, hc1 := Block41984.hc1508259, hpExp := Block41984.hpExp508259, ht := by decide },
  { original := ⟨42034, by norm_num⟩, p := 508271, hp := Block41984.hp508271, r := 115907, t := 143222, hrt := by decide, hc1 := Block41984.hc1508271, hpExp := Block41984.hpExp508271, ht := by decide },
  { original := ⟨42035, by norm_num⟩, p := 508271, hp := Block41984.hp508271, r := 211531, t := 131201, hrt := by decide, hc1 := Block41984.hc1508271, hpExp := Block41984.hpExp508271, ht := by decide },
  { original := ⟨42036, by norm_num⟩, p := 508271, hp := Block41984.hp508271, r := 334124, t := 233848, hrt := by decide, hc1 := Block41984.hc1508271, hpExp := Block41984.hpExp508271, ht := by decide },
  { original := ⟨42037, by norm_num⟩, p := 508273, hp := Block41984.hp508273, r := 199465, t := 348706, hrt := by decide, hc1 := Block41984.hc1508273, hpExp := Block41984.hpExp508273, ht := by decide },
  { original := ⟨42038, by norm_num⟩, p := 508297, hp := Block41984.hp508297, r := 41434, t := 320698, hrt := by decide, hc1 := Block41984.hc1508297, hpExp := Block41984.hpExp508297, ht := by decide },
  { original := ⟨42039, by norm_num⟩, p := 508301, hp := Block41984.hp508301, r := 356304, t := 400328, hrt := by decide, hc1 := Block41984.hc1508301, hpExp := Block41984.hpExp508301, ht := by decide },
  { original := ⟨42040, by norm_num⟩, p := 508327, hp := Block41984.hp508327, r := 28270, t := 13287, hrt := by decide, hc1 := Block41984.hc1508327, hpExp := Block41984.hpExp508327, ht := by decide },
  { original := ⟨42041, by norm_num⟩, p := 508327, hp := Block41984.hp508327, r := 227751, t := 217052, hrt := by decide, hc1 := Block41984.hc1508327, hpExp := Block41984.hpExp508327, ht := by decide },
  { original := ⟨42042, by norm_num⟩, p := 508327, hp := Block41984.hp508327, r := 236769, t := 277988, hrt := by decide, hc1 := Block41984.hc1508327, hpExp := Block41984.hpExp508327, ht := by decide },
  { original := ⟨42043, by norm_num⟩, p := 508367, hp := Block41984.hp508367, r := 191504, t := 147480, hrt := by decide, hc1 := Block41984.hc1508367, hpExp := Block41984.hpExp508367, ht := by decide },
  { original := ⟨42044, by norm_num⟩, p := 508439, hp := Block41984.hp508439, r := 96770, t := 225877, hrt := by decide, hc1 := Block41984.hc1508439, hpExp := Block41984.hpExp508439, ht := by decide },
  { original := ⟨42045, by norm_num⟩, p := 508451, hp := Block41984.hp508451, r := 390139, t := 401125, hrt := by decide, hc1 := Block41984.hc1508451, hpExp := Block41984.hpExp508451, ht := by decide },
  { original := ⟨42046, by norm_num⟩, p := 508531, hp := Block41984.hp508531, r := 242087, t := 23752, hrt := by decide, hc1 := Block41984.hc1508531, hpExp := Block41984.hpExp508531, ht := by decide },
  { original := ⟨42047, by norm_num⟩, p := 508549, hp := Block41984.hp508549, r := 15186, t := 355678, hrt := by decide, hc1 := Block41984.hc1508549, hpExp := Block41984.hpExp508549, ht := by decide },
  { original := ⟨42048, by norm_num⟩, p := 508549, hp := Block41984.hp508549, r := 53221, t := 131766, hrt := by decide, hc1 := Block41984.hc1508549, hpExp := Block41984.hpExp508549, ht := by decide },
  { original := ⟨42049, by norm_num⟩, p := 508549, hp := Block41984.hp508549, r := 458570, t := 21105, hrt := by decide, hc1 := Block41984.hc1508549, hpExp := Block41984.hpExp508549, ht := by decide },
  { original := ⟨42050, by norm_num⟩, p := 508559, hp := Block41984.hp508559, r := 209646, t := 33219, hrt := by decide, hc1 := Block41984.hc1508559, hpExp := Block41984.hpExp508559, ht := by decide },
  { original := ⟨42051, by norm_num⟩, p := 508577, hp := Block41984.hp508577, r := 142167, t := 31435, hrt := by decide, hc1 := Block41984.hc1508577, hpExp := Block41984.hpExp508577, ht := by decide },
  { original := ⟨42052, by norm_num⟩, p := 508577, hp := Block41984.hp508577, r := 234067, t := 15085, hrt := by decide, hc1 := Block41984.hc1508577, hpExp := Block41984.hpExp508577, ht := by decide },
  { original := ⟨42053, by norm_num⟩, p := 508577, hp := Block41984.hp508577, r := 253727, t := 462057, hrt := by decide, hc1 := Block41984.hc1508577, hpExp := Block41984.hpExp508577, ht := by decide },
  { original := ⟨42054, by norm_num⟩, p := 508619, hp := Block41984.hp508619, r := 394690, t := 16113, hrt := by decide, hc1 := Block41984.hc1508619, hpExp := Block41984.hpExp508619, ht := by decide },
  { original := ⟨42055, by norm_num⟩, p := 508621, hp := Block41984.hp508621, r := 488947, t := 484432, hrt := by decide, hc1 := Block41984.hc1508621, hpExp := Block41984.hpExp508621, ht := by decide },
  { original := ⟨42056, by norm_num⟩, p := 508727, hp := Block41984.hp508727, r := 49959, t := 448940, hrt := by decide, hc1 := Block41984.hc1508727, hpExp := Block41984.hpExp508727, ht := by decide },
  { original := ⟨42057, by norm_num⟩, p := 508771, hp := Block41984.hp508771, r := 345724, t := 492099, hrt := by decide, hc1 := Block41984.hc1508771, hpExp := Block41984.hpExp508771, ht := by decide },
  { original := ⟨42058, by norm_num⟩, p := 508789, hp := Block41984.hp508789, r := 424191, t := 94110, hrt := by decide, hc1 := Block41984.hc1508789, hpExp := Block41984.hpExp508789, ht := by decide },
  { original := ⟨42059, by norm_num⟩, p := 508799, hp := Block41984.hp508799, r := 295682, t := 146002, hrt := by decide, hc1 := Block41984.hc1508799, hpExp := Block41984.hpExp508799, ht := by decide },
  { original := ⟨42060, by norm_num⟩, p := 508811, hp := Block41984.hp508811, r := 17107, t := 404070, hrt := by decide, hc1 := Block41984.hc1508811, hpExp := Block41984.hpExp508811, ht := by decide },
  { original := ⟨42061, by norm_num⟩, p := 508817, hp := Block41984.hp508817, r := 500772, t := 132873, hrt := by decide, hc1 := Block41984.hc1508817, hpExp := Block41984.hpExp508817, ht := by decide },
  { original := ⟨42062, by norm_num⟩, p := 508841, hp := Block41984.hp508841, r := 75911, t := 451705, hrt := by decide, hc1 := Block41984.hc1508841, hpExp := Block41984.hpExp508841, ht := by decide },
  { original := ⟨42063, by norm_num⟩, p := 508867, hp := Block41984.hp508867, r := 259159, t := 134845, hrt := by decide, hc1 := Block41984.hc1508867, hpExp := Block41984.hpExp508867, ht := by decide },
  { original := ⟨42064, by norm_num⟩, p := 508901, hp := Block41984.hp508901, r := 41850, t := 167416, hrt := by decide, hc1 := Block41984.hc1508901, hpExp := Block41984.hpExp508901, ht := by decide },
  { original := ⟨42065, by norm_num⟩, p := 508901, hp := Block41984.hp508901, r := 147248, t := 398613, hrt := by decide, hc1 := Block41984.hc1508901, hpExp := Block41984.hpExp508901, ht := by decide },
  { original := ⟨42066, by norm_num⟩, p := 508901, hp := Block41984.hp508901, r := 384931, t := 451773, hrt := by decide, hc1 := Block41984.hc1508901, hpExp := Block41984.hpExp508901, ht := by decide },
  { original := ⟨42067, by norm_num⟩, p := 508903, hp := Block41984.hp508903, r := 222938, t := 103007, hrt := by decide, hc1 := Block41984.hc1508903, hpExp := Block41984.hpExp508903, ht := by decide },
  { original := ⟨42068, by norm_num⟩, p := 508913, hp := Block41984.hp508913, r := 303133, t := 281295, hrt := by decide, hc1 := Block41984.hc1508913, hpExp := Block41984.hpExp508913, ht := by decide },
  { original := ⟨42069, by norm_num⟩, p := 508919, hp := Block41984.hp508919, r := 170938, t := 277467, hrt := by decide, hc1 := Block41984.hc1508919, hpExp := Block41984.hpExp508919, ht := by decide },
  { original := ⟨42070, by norm_num⟩, p := 508943, hp := Block41984.hp508943, r := 310402, t := 417577, hrt := by decide, hc1 := Block41984.hc1508943, hpExp := Block41984.hpExp508943, ht := by decide },
  { original := ⟨42071, by norm_num⟩, p := 508951, hp := Block41984.hp508951, r := 251457, t := 480311, hrt := by decide, hc1 := Block41984.hc1508951, hpExp := Block41984.hpExp508951, ht := by decide },
  { original := ⟨42072, by norm_num⟩, p := 508951, hp := Block41984.hp508951, r := 354311, t := 479792, hrt := by decide, hc1 := Block41984.hc1508951, hpExp := Block41984.hpExp508951, ht := by decide },
  { original := ⟨42073, by norm_num⟩, p := 508951, hp := Block41984.hp508951, r := 407895, t := 57799, hrt := by decide, hc1 := Block41984.hc1508951, hpExp := Block41984.hpExp508951, ht := by decide },
  { original := ⟨42074, by norm_num⟩, p := 508957, hp := Block41984.hp508957, r := 85590, t := 500233, hrt := by decide, hc1 := Block41984.hc1508957, hpExp := Block41984.hpExp508957, ht := by decide },
  { original := ⟨42075, by norm_num⟩, p := 508961, hp := Block41984.hp508961, r := 201565, t := 207170, hrt := by decide, hc1 := Block41984.hc1508961, hpExp := Block41984.hpExp508961, ht := by decide },
  { original := ⟨42076, by norm_num⟩, p := 508961, hp := Block41984.hp508961, r := 399091, t := 368213, hrt := by decide, hc1 := Block41984.hc1508961, hpExp := Block41984.hpExp508961, ht := by decide },
  { original := ⟨42077, by norm_num⟩, p := 508961, hp := Block41984.hp508961, r := 415543, t := 442539, hrt := by decide, hc1 := Block41984.hc1508961, hpExp := Block41984.hpExp508961, ht := by decide },
  { original := ⟨42078, by norm_num⟩, p := 508969, hp := Block41984.hp508969, r := 363420, t := 56615, hrt := by decide, hc1 := Block41984.hc1508969, hpExp := Block41984.hpExp508969, ht := by decide },
  { original := ⟨42079, by norm_num⟩, p := 508973, hp := Block41984.hp508973, r := 248394, t := 257903, hrt := by decide, hc1 := Block41984.hc1508973, hpExp := Block41984.hpExp508973, ht := by decide },
  { original := ⟨42080, by norm_num⟩, p := 509023, hp := Block41984.hp509023, r := 61891, t := 468350, hrt := by decide, hc1 := Block41984.hc1509023, hpExp := Block41984.hpExp509023, ht := by decide },
  { original := ⟨42081, by norm_num⟩, p := 509053, hp := Block41984.hp509053, r := 57840, t := 342701, hrt := by decide, hc1 := Block41984.hc1509053, hpExp := Block41984.hpExp509053, ht := by decide },
  { original := ⟨42082, by norm_num⟩, p := 509053, hp := Block41984.hp509053, r := 169617, t := 195788, hrt := by decide, hc1 := Block41984.hc1509053, hpExp := Block41984.hpExp509053, ht := by decide },
  { original := ⟨42083, by norm_num⟩, p := 509053, hp := Block41984.hp509053, r := 353398, t := 479617, hrt := by decide, hc1 := Block41984.hc1509053, hpExp := Block41984.hpExp509053, ht := by decide },
  { original := ⟨42084, by norm_num⟩, p := 509063, hp := Block41984.hp509063, r := 161017, t := 161101, hrt := by decide, hc1 := Block41984.hc1509063, hpExp := Block41984.hpExp509063, ht := by decide },
  { original := ⟨42085, by norm_num⟩, p := 509087, hp := Block41984.hp509087, r := 50203, t := 470445, hrt := by decide, hc1 := Block41984.hc1509087, hpExp := Block41984.hpExp509087, ht := by decide },
  { original := ⟨42086, by norm_num⟩, p := 509087, hp := Block41984.hp509087, r := 298332, t := 156349, hrt := by decide, hc1 := Block41984.hc1509087, hpExp := Block41984.hpExp509087, ht := by decide },
  { original := ⟨42087, by norm_num⟩, p := 509087, hp := Block41984.hp509087, r := 430795, t := 391380, hrt := by decide, hc1 := Block41984.hc1509087, hpExp := Block41984.hpExp509087, ht := by decide },
  { original := ⟨42088, by norm_num⟩, p := 509137, hp := Block41984.hp509137, r := 112899, t := 154617, hrt := by decide, hc1 := Block41984.hc1509137, hpExp := Block41984.hpExp509137, ht := by decide },
  { original := ⟨42089, by norm_num⟩, p := 509147, hp := Block41984.hp509147, r := 63748, t := 114044, hrt := by decide, hc1 := Block41984.hc1509147, hpExp := Block41984.hpExp509147, ht := by decide },
  { original := ⟨42090, by norm_num⟩, p := 509203, hp := Block41984.hp509203, r := 225881, t := 498075, hrt := by decide, hc1 := Block41984.hc1509203, hpExp := Block41984.hpExp509203, ht := by decide },
  { original := ⟨42091, by norm_num⟩, p := 509221, hp := Block41984.hp509221, r := 231462, t := 219250, hrt := by decide, hc1 := Block41984.hc1509221, hpExp := Block41984.hpExp509221, ht := by decide },
  { original := ⟨42092, by norm_num⟩, p := 509263, hp := Block41984.hp509263, r := 323751, t := 344383, hrt := by decide, hc1 := Block41984.hc1509263, hpExp := Block41984.hpExp509263, ht := by decide },
  { original := ⟨42093, by norm_num⟩, p := 509293, hp := Block41984.hp509293, r := 84331, t := 62935, hrt := by decide, hc1 := Block41984.hc1509293, hpExp := Block41984.hpExp509293, ht := by decide },
  { original := ⟨42094, by norm_num⟩, p := 509359, hp := Block41984.hp509359, r := 264812, t := 335400, hrt := by decide, hc1 := Block41984.hc1509359, hpExp := Block41984.hpExp509359, ht := by decide },
  { original := ⟨42095, by norm_num⟩, p := 509389, hp := Block41984.hp509389, r := 477857, t := 374277, hrt := by decide, hc1 := Block41984.hc1509389, hpExp := Block41984.hpExp509389, ht := by decide },
  { original := ⟨42096, by norm_num⟩, p := 509413, hp := Block41984.hp509413, r := 11294, t := 270095, hrt := by decide, hc1 := Block41984.hc1509413, hpExp := Block41984.hpExp509413, ht := by decide },
  { original := ⟨42097, by norm_num⟩, p := 509413, hp := Block41984.hp509413, r := 231420, t := 305419, hrt := by decide, hc1 := Block41984.hc1509413, hpExp := Block41984.hpExp509413, ht := by decide },
  { original := ⟨42098, by norm_num⟩, p := 509413, hp := Block41984.hp509413, r := 461638, t := 443312, hrt := by decide, hc1 := Block41984.hc1509413, hpExp := Block41984.hpExp509413, ht := by decide },
  { original := ⟨42099, by norm_num⟩, p := 509441, hp := Block41984.hp509441, r := 128379, t := 332531, hrt := by decide, hc1 := Block41984.hc1509441, hpExp := Block41984.hpExp509441, ht := by decide },
  { original := ⟨42100, by norm_num⟩, p := 509441, hp := Block41984.hp509441, r := 183416, t := 24050, hrt := by decide, hc1 := Block41984.hc1509441, hpExp := Block41984.hpExp509441, ht := by decide },
  { original := ⟨42101, by norm_num⟩, p := 509441, hp := Block41984.hp509441, r := 211874, t := 152860, hrt := by decide, hc1 := Block41984.hc1509441, hpExp := Block41984.hpExp509441, ht := by decide },
  { original := ⟨42102, by norm_num⟩, p := 509477, hp := Block41984.hp509477, r := 57793, t := 35555, hrt := by decide, hc1 := Block41984.hc1509477, hpExp := Block41984.hpExp509477, ht := by decide },
  { original := ⟨42103, by norm_num⟩, p := 509477, hp := Block41984.hp509477, r := 100782, t := 506776, hrt := by decide, hc1 := Block41984.hc1509477, hpExp := Block41984.hpExp509477, ht := by decide },
  { original := ⟨42104, by norm_num⟩, p := 509477, hp := Block41984.hp509477, r := 451930, t := 476623, hrt := by decide, hc1 := Block41984.hc1509477, hpExp := Block41984.hpExp509477, ht := by decide },
  { original := ⟨42105, by norm_num⟩, p := 509513, hp := Block41984.hp509513, r := 45889, t := 68477, hrt := by decide, hc1 := Block41984.hc1509513, hpExp := Block41984.hpExp509513, ht := by decide },
  { original := ⟨42106, by norm_num⟩, p := 509513, hp := Block41984.hp509513, r := 227699, t := 364104, hrt := by decide, hc1 := Block41984.hc1509513, hpExp := Block41984.hpExp509513, ht := by decide },
  { original := ⟨42107, by norm_num⟩, p := 509513, hp := Block41984.hp509513, r := 267762, t := 76932, hrt := by decide, hc1 := Block41984.hc1509513, hpExp := Block41984.hpExp509513, ht := by decide },
  { original := ⟨42108, by norm_num⟩, p := 509521, hp := Block41984.hp509521, r := 217860, t := 440213, hrt := by decide, hc1 := Block41984.hc1509521, hpExp := Block41984.hpExp509521, ht := by decide },
  { original := ⟨42109, by norm_num⟩, p := 509563, hp := Block41984.hp509563, r := 413292, t := 406836, hrt := by decide, hc1 := Block41984.hc1509563, hpExp := Block41984.hpExp509563, ht := by decide },
  { original := ⟨42110, by norm_num⟩, p := 509569, hp := Block41984.hp509569, r := 186461, t := 102059, hrt := by decide, hc1 := Block41984.hc1509569, hpExp := Block41984.hpExp509569, ht := by decide },
  { original := ⟨42111, by norm_num⟩, p := 509581, hp := Block41984.hp509581, r := 164613, t := 69641, hrt := by decide, hc1 := Block41984.hc1509581, hpExp := Block41984.hpExp509581, ht := by decide },
  { original := ⟨42112, by norm_num⟩, p := 509603, hp := Block41984.hp509603, r := 71186, t := 366118, hrt := by decide, hc1 := Block41984.hc1509603, hpExp := Block41984.hpExp509603, ht := by decide },
  { original := ⟨42113, by norm_num⟩, p := 509623, hp := Block41984.hp509623, r := 345596, t := 105893, hrt := by decide, hc1 := Block41984.hc1509623, hpExp := Block41984.hpExp509623, ht := by decide },
  { original := ⟨42114, by norm_num⟩, p := 509647, hp := Block41984.hp509647, r := 409877, t := 254140, hrt := by decide, hc1 := Block41984.hc1509647, hpExp := Block41984.hpExp509647, ht := by decide },
  { original := ⟨42115, by norm_num⟩, p := 509653, hp := Block41984.hp509653, r := 276556, t := 101532, hrt := by decide, hc1 := Block41984.hc1509653, hpExp := Block41984.hpExp509653, ht := by decide },
  { original := ⟨42116, by norm_num⟩, p := 509659, hp := Block41984.hp509659, r := 442231, t := 251178, hrt := by decide, hc1 := Block41984.hc1509659, hpExp := Block41984.hpExp509659, ht := by decide },
  { original := ⟨42117, by norm_num⟩, p := 509681, hp := Block41984.hp509681, r := 347319, t := 342747, hrt := by decide, hc1 := Block41984.hc1509681, hpExp := Block41984.hpExp509681, ht := by decide },
  { original := ⟨42118, by norm_num⟩, p := 509687, hp := Block41984.hp509687, r := 62382, t := 67547, hrt := by decide, hc1 := Block41984.hc1509687, hpExp := Block41984.hpExp509687, ht := by decide },
  { original := ⟨42119, by norm_num⟩, p := 509687, hp := Block41984.hp509687, r := 83843, t := 353460, hrt := by decide, hc1 := Block41984.hc1509687, hpExp := Block41984.hpExp509687, ht := by decide },
  { original := ⟨42120, by norm_num⟩, p := 509687, hp := Block41984.hp509687, r := 322665, t := 88680, hrt := by decide, hc1 := Block41984.hc1509687, hpExp := Block41984.hpExp509687, ht := by decide },
  { original := ⟨42121, by norm_num⟩, p := 509689, hp := Block41984.hp509689, r := 185026, t := 483744, hrt := by decide, hc1 := Block41984.hc1509689, hpExp := Block41984.hpExp509689, ht := by decide },
  { original := ⟨42122, by norm_num⟩, p := 509689, hp := Block41984.hp509689, r := 464488, t := 20953, hrt := by decide, hc1 := Block41984.hc1509689, hpExp := Block41984.hpExp509689, ht := by decide },
  { original := ⟨42123, by norm_num⟩, p := 509689, hp := Block41984.hp509689, r := 474254, t := 4992, hrt := by decide, hc1 := Block41984.hc1509689, hpExp := Block41984.hpExp509689, ht := by decide },
  { original := ⟨42124, by norm_num⟩, p := 509699, hp := Block41984.hp509699, r := 15432, t := 404956, hrt := by decide, hc1 := Block41984.hc1509699, hpExp := Block41984.hpExp509699, ht := by decide },
  { original := ⟨42125, by norm_num⟩, p := 509699, hp := Block41984.hp509699, r := 186973, t := 174951, hrt := by decide, hc1 := Block41984.hc1509699, hpExp := Block41984.hpExp509699, ht := by decide },
  { original := ⟨42126, by norm_num⟩, p := 509699, hp := Block41984.hp509699, r := 217118, t := 439491, hrt := by decide, hc1 := Block41984.hc1509699, hpExp := Block41984.hpExp509699, ht := by decide },
  { original := ⟨42127, by norm_num⟩, p := 509723, hp := Block41984.hp509723, r := 314344, t := 243554, hrt := by decide, hc1 := Block41984.hc1509723, hpExp := Block41984.hpExp509723, ht := by decide },
  { original := ⟨42128, by norm_num⟩, p := 509731, hp := Block41984.hp509731, r := 480430, t := 8176, hrt := by decide, hc1 := Block41984.hc1509731, hpExp := Block41984.hpExp509731, ht := by decide },
  { original := ⟨42129, by norm_num⟩, p := 509737, hp := Block41984.hp509737, r := 482181, t := 28063, hrt := by decide, hc1 := Block41984.hc1509737, hpExp := Block41984.hpExp509737, ht := by decide },
  { original := ⟨42130, by norm_num⟩, p := 509767, hp := Block41984.hp509767, r := 460189, t := 322661, hrt := by decide, hc1 := Block41984.hc1509767, hpExp := Block41984.hpExp509767, ht := by decide },
  { original := ⟨42131, by norm_num⟩, p := 509783, hp := Block41984.hp509783, r := 158173, t := 245529, hrt := by decide, hc1 := Block41984.hc1509783, hpExp := Block41984.hpExp509783, ht := by decide },
  { original := ⟨42132, by norm_num⟩, p := 509797, hp := Block41984.hp509797, r := 407623, t := 449439, hrt := by decide, hc1 := Block41984.hc1509797, hpExp := Block41984.hpExp509797, ht := by decide },
  { original := ⟨42133, by norm_num⟩, p := 509801, hp := Block41984.hp509801, r := 6470, t := 414283, hrt := by decide, hc1 := Block41984.hc1509801, hpExp := Block41984.hpExp509801, ht := by decide },
  { original := ⟨42134, by norm_num⟩, p := 509863, hp := Block41984.hp509863, r := 227534, t := 138810, hrt := by decide, hc1 := Block41984.hc1509863, hpExp := Block41984.hpExp509863, ht := by decide },
  { original := ⟨42135, by norm_num⟩, p := 509867, hp := Block41984.hp509867, r := 113687, t := 127751, hrt := by decide, hc1 := Block41984.hc1509867, hpExp := Block41984.hpExp509867, ht := by decide },
  { original := ⟨42136, by norm_num⟩, p := 509879, hp := Block41984.hp509879, r := 410051, t := 353931, hrt := by decide, hc1 := Block41984.hc1509879, hpExp := Block41984.hpExp509879, ht := by decide },
  { original := ⟨42137, by norm_num⟩, p := 509909, hp := Block41984.hp509909, r := 330950, t := 120118, hrt := by decide, hc1 := Block41984.hc1509909, hpExp := Block41984.hpExp509909, ht := by decide },
  { original := ⟨42138, by norm_num⟩, p := 509909, hp := Block41984.hp509909, r := 389099, t := 77862, hrt := by decide, hc1 := Block41984.hc1509909, hpExp := Block41984.hpExp509909, ht := by decide },
  { original := ⟨42139, by norm_num⟩, p := 509909, hp := Block41984.hp509909, r := 437156, t := 311929, hrt := by decide, hc1 := Block41984.hc1509909, hpExp := Block41984.hpExp509909, ht := by decide },
  { original := ⟨42140, by norm_num⟩, p := 509911, hp := Block41984.hp509911, r := 31095, t := 345198, hrt := by decide, hc1 := Block41984.hc1509911, hpExp := Block41984.hpExp509911, ht := by decide },
  { original := ⟨42141, by norm_num⟩, p := 509947, hp := Block41984.hp509947, r := 472482, t := 398643, hrt := by decide, hc1 := Block41984.hc1509947, hpExp := Block41984.hpExp509947, ht := by decide },
  { original := ⟨42142, by norm_num⟩, p := 509959, hp := Block41984.hp509959, r := 55357, t := 158409, hrt := by decide, hc1 := Block41984.hc1509959, hpExp := Block41984.hpExp509959, ht := by decide },
  { original := ⟨42143, by norm_num⟩, p := 509989, hp := Block41984.hp509989, r := 180164, t := 83579, hrt := by decide, hc1 := Block41984.hc1509989, hpExp := Block41984.hpExp509989, ht := by decide },
  { original := ⟨42144, by norm_num⟩, p := 510007, hp := Block41984.hp510007, r := 312801, t := 374351, hrt := by decide, hc1 := Block41984.hc1510007, hpExp := Block41984.hpExp510007, ht := by decide },
  { original := ⟨42145, by norm_num⟩, p := 510047, hp := Block41984.hp510047, r := 25188, t := 342567, hrt := by decide, hc1 := Block41984.hc1510047, hpExp := Block41984.hpExp510047, ht := by decide },
  { original := ⟨42146, by norm_num⟩, p := 510061, hp := Block41984.hp510061, r := 65496, t := 17791, hrt := by decide, hc1 := Block41984.hc1510061, hpExp := Block41984.hpExp510061, ht := by decide },
  { original := ⟨42147, by norm_num⟩, p := 510061, hp := Block41984.hp510061, r := 162055, t := 354039, hrt := by decide, hc1 := Block41984.hc1510061, hpExp := Block41984.hpExp510061, ht := by decide },
  { original := ⟨42148, by norm_num⟩, p := 510061, hp := Block41984.hp510061, r := 502709, t := 138231, hrt := by decide, hc1 := Block41984.hc1510061, hpExp := Block41984.hpExp510061, ht := by decide },
  { original := ⟨42149, by norm_num⟩, p := 510067, hp := Block41984.hp510067, r := 58227, t := 238741, hrt := by decide, hc1 := Block41984.hc1510067, hpExp := Block41984.hpExp510067, ht := by decide },
  { original := ⟨42150, by norm_num⟩, p := 510073, hp := Block41984.hp510073, r := 26830, t := 505144, hrt := by decide, hc1 := Block41984.hc1510073, hpExp := Block41984.hpExp510073, ht := by decide },
  { original := ⟨42151, by norm_num⟩, p := 510073, hp := Block41984.hp510073, r := 57703, t := 383346, hrt := by decide, hc1 := Block41984.hc1510073, hpExp := Block41984.hpExp510073, ht := by decide },
  { original := ⟨42152, by norm_num⟩, p := 510073, hp := Block41984.hp510073, r := 151804, t := 131656, hrt := by decide, hc1 := Block41984.hc1510073, hpExp := Block41984.hpExp510073, ht := by decide },
  { original := ⟨42153, by norm_num⟩, p := 510077, hp := Block41984.hp510077, r := 13223, t := 265385, hrt := by decide, hc1 := Block41984.hc1510077, hpExp := Block41984.hpExp510077, ht := by decide },
  { original := ⟨42154, by norm_num⟩, p := 510079, hp := Block41984.hp510079, r := 161936, t := 144258, hrt := by decide, hc1 := Block41984.hc1510079, hpExp := Block41984.hpExp510079, ht := by decide },
  { original := ⟨42155, by norm_num⟩, p := 510089, hp := Block41984.hp510089, r := 104406, t := 52909, hrt := by decide, hc1 := Block41984.hc1510089, hpExp := Block41984.hpExp510089, ht := by decide },
  { original := ⟨42156, by norm_num⟩, p := 510089, hp := Block41984.hp510089, r := 122566, t := 97745, hrt := by decide, hc1 := Block41984.hc1510089, hpExp := Block41984.hpExp510089, ht := by decide },
  { original := ⟨42157, by norm_num⟩, p := 510089, hp := Block41984.hp510089, r := 172494, t := 359435, hrt := by decide, hc1 := Block41984.hc1510089, hpExp := Block41984.hpExp510089, ht := by decide },
  { original := ⟨42158, by norm_num⟩, p := 510101, hp := Block41984.hp510101, r := 243703, t := 203776, hrt := by decide, hc1 := Block41984.hc1510101, hpExp := Block41984.hpExp510101, ht := by decide },
  { original := ⟨42159, by norm_num⟩, p := 510157, hp := Block41984.hp510157, r := 108186, t := 149580, hrt := by decide, hc1 := Block41984.hc1510157, hpExp := Block41984.hpExp510157, ht := by decide },
  { original := ⟨42160, by norm_num⟩, p := 510179, hp := Block41984.hp510179, r := 121512, t := 1071, hrt := by decide, hc1 := Block41984.hc1510179, hpExp := Block41984.hpExp510179, ht := by decide },
  { original := ⟨42161, by norm_num⟩, p := 510199, hp := Block41984.hp510199, r := 80154, t := 381639, hrt := by decide, hc1 := Block41984.hc1510199, hpExp := Block41984.hpExp510199, ht := by decide },
  { original := ⟨42162, by norm_num⟩, p := 510199, hp := Block41984.hp510199, r := 190014, t := 140796, hrt := by decide, hc1 := Block41984.hc1510199, hpExp := Block41984.hpExp510199, ht := by decide },
  { original := ⟨42163, by norm_num⟩, p := 510199, hp := Block41984.hp510199, r := 422289, t := 497963, hrt := by decide, hc1 := Block41984.hc1510199, hpExp := Block41984.hpExp510199, ht := by decide },
  { original := ⟨42164, by norm_num⟩, p := 510217, hp := Block41984.hp510217, r := 133652, t := 123955, hrt := by decide, hc1 := Block41984.hc1510217, hpExp := Block41984.hpExp510217, ht := by decide },
  { original := ⟨42165, by norm_num⟩, p := 510241, hp := Block41984.hp510241, r := 243029, t := 414746, hrt := by decide, hc1 := Block41984.hc1510241, hpExp := Block41984.hpExp510241, ht := by decide },
  { original := ⟨42166, by norm_num⟩, p := 510241, hp := Block41984.hp510241, r := 364611, t := 509892, hrt := by decide, hc1 := Block41984.hc1510241, hpExp := Block41984.hpExp510241, ht := by decide },
  { original := ⟨42167, by norm_num⟩, p := 510241, hp := Block41984.hp510241, r := 466316, t := 95844, hrt := by decide, hc1 := Block41984.hc1510241, hpExp := Block41984.hpExp510241, ht := by decide },
  { original := ⟨42168, by norm_num⟩, p := 510247, hp := Block41984.hp510247, r := 33861, t := 202596, hrt := by decide, hc1 := Block41984.hc1510247, hpExp := Block41984.hpExp510247, ht := by decide },
  { original := ⟨42169, by norm_num⟩, p := 510247, hp := Block41984.hp510247, r := 217574, t := 500958, hrt := by decide, hc1 := Block41984.hc1510247, hpExp := Block41984.hpExp510247, ht := by decide },
  { original := ⟨42170, by norm_num⟩, p := 510247, hp := Block41984.hp510247, r := 225986, t := 316940, hrt := by decide, hc1 := Block41984.hc1510247, hpExp := Block41984.hpExp510247, ht := by decide },
  { original := ⟨42171, by norm_num⟩, p := 510271, hp := Block41984.hp510271, r := 85911, t := 392791, hrt := by decide, hc1 := Block41984.hc1510271, hpExp := Block41984.hpExp510271, ht := by decide },
  { original := ⟨42172, by norm_num⟩, p := 510287, hp := Block41984.hp510287, r := 10329, t := 86316, hrt := by decide, hc1 := Block41984.hc1510287, hpExp := Block41984.hpExp510287, ht := by decide },
  { original := ⟨42173, by norm_num⟩, p := 510311, hp := Block41984.hp510311, r := 43009, t := 215277, hrt := by decide, hc1 := Block41984.hc1510311, hpExp := Block41984.hpExp510311, ht := by decide },
  { original := ⟨42174, by norm_num⟩, p := 510319, hp := Block41984.hp510319, r := 460022, t := 175285, hrt := by decide, hc1 := Block41984.hc1510319, hpExp := Block41984.hpExp510319, ht := by decide },
  { original := ⟨42175, by norm_num⟩, p := 510331, hp := Block41984.hp510331, r := 349029, t := 340214, hrt := by decide, hc1 := Block41984.hc1510331, hpExp := Block41984.hpExp510331, ht := by decide },
  { original := ⟨42176, by norm_num⟩, p := 510361, hp := Block41984.hp510361, r := 245275, t := 435004, hrt := by decide, hc1 := Block41984.hc1510361, hpExp := Block41984.hpExp510361, ht := by decide },
  { original := ⟨42177, by norm_num⟩, p := 510361, hp := Block41984.hp510361, r := 381387, t := 227954, hrt := by decide, hc1 := Block41984.hc1510361, hpExp := Block41984.hpExp510361, ht := by decide },
  { original := ⟨42178, by norm_num⟩, p := 510361, hp := Block41984.hp510361, r := 403448, t := 357764, hrt := by decide, hc1 := Block41984.hc1510361, hpExp := Block41984.hpExp510361, ht := by decide },
  { original := ⟨42179, by norm_num⟩, p := 510403, hp := Block41984.hp510403, r := 438459, t := 198553, hrt := by decide, hc1 := Block41984.hc1510403, hpExp := Block41984.hpExp510403, ht := by decide },
  { original := ⟨42180, by norm_num⟩, p := 510449, hp := Block41984.hp510449, r := 27331, t := 91843, hrt := by decide, hc1 := Block41984.hc1510449, hpExp := Block41984.hpExp510449, ht := by decide },
  { original := ⟨42181, by norm_num⟩, p := 510449, hp := Block41984.hp510449, r := 132758, t := 272346, hrt := by decide, hc1 := Block41984.hc1510449, hpExp := Block41984.hpExp510449, ht := by decide },
  { original := ⟨42182, by norm_num⟩, p := 510449, hp := Block41984.hp510449, r := 487565, t := 146260, hrt := by decide, hc1 := Block41984.hc1510449, hpExp := Block41984.hpExp510449, ht := by decide },
  { original := ⟨42183, by norm_num⟩, p := 510451, hp := Block41984.hp510451, r := 173257, t := 217544, hrt := by decide, hc1 := Block41984.hc1510451, hpExp := Block41984.hpExp510451, ht := by decide },
  { original := ⟨42184, by norm_num⟩, p := 510451, hp := Block41984.hp510451, r := 325591, t := 284630, hrt := by decide, hc1 := Block41984.hc1510451, hpExp := Block41984.hpExp510451, ht := by decide },
  { original := ⟨42185, by norm_num⟩, p := 510451, hp := Block41984.hp510451, r := 328360, t := 8277, hrt := by decide, hc1 := Block41984.hc1510451, hpExp := Block41984.hpExp510451, ht := by decide },
  { original := ⟨42186, by norm_num⟩, p := 510457, hp := Block41984.hp510457, r := 172270, t := 319089, hrt := by decide, hc1 := Block41984.hc1510457, hpExp := Block41984.hpExp510457, ht := by decide },
  { original := ⟨42187, by norm_num⟩, p := 510457, hp := Block41984.hp510457, r := 315175, t := 284830, hrt := by decide, hc1 := Block41984.hc1510457, hpExp := Block41984.hpExp510457, ht := by decide },
  { original := ⟨42188, by norm_num⟩, p := 510457, hp := Block41984.hp510457, r := 508632, t := 416995, hrt := by decide, hc1 := Block41984.hc1510457, hpExp := Block41984.hpExp510457, ht := by decide },
  { original := ⟨42189, by norm_num⟩, p := 510529, hp := Block41984.hp510529, r := 197842, t := 156743, hrt := by decide, hc1 := Block41984.hc1510529, hpExp := Block41984.hpExp510529, ht := by decide },
  { original := ⟨42190, by norm_num⟩, p := 510551, hp := Block41984.hp510551, r := 217005, t := 268067, hrt := by decide, hc1 := Block41984.hc1510551, hpExp := Block41984.hpExp510551, ht := by decide },
  { original := ⟨42191, by norm_num⟩, p := 510553, hp := Block41984.hp510553, r := 79709, t := 168289, hrt := by decide, hc1 := Block41984.hc1510553, hpExp := Block41984.hpExp510553, ht := by decide },
  { original := ⟨42192, by norm_num⟩, p := 510553, hp := Block41984.hp510553, r := 172987, t := 270293, hrt := by decide, hc1 := Block41984.hc1510553, hpExp := Block41984.hpExp510553, ht := by decide },
  { original := ⟨42193, by norm_num⟩, p := 510553, hp := Block41984.hp510553, r := 174982, t := 71971, hrt := by decide, hc1 := Block41984.hc1510553, hpExp := Block41984.hpExp510553, ht := by decide },
  { original := ⟨42194, by norm_num⟩, p := 510569, hp := Block41984.hp510569, r := 473499, t := 46830, hrt := by decide, hc1 := Block41984.hc1510569, hpExp := Block41984.hpExp510569, ht := by decide },
  { original := ⟨42195, by norm_num⟩, p := 510581, hp := Block41984.hp510581, r := 343562, t := 58374, hrt := by decide, hc1 := Block41984.hc1510581, hpExp := Block41984.hpExp510581, ht := by decide },
  { original := ⟨42196, by norm_num⟩, p := 510583, hp := Block41984.hp510583, r := 185772, t := 2039, hrt := by decide, hc1 := Block41984.hc1510583, hpExp := Block41984.hpExp510583, ht := by decide },
  { original := ⟨42197, by norm_num⟩, p := 510589, hp := Block41984.hp510589, r := 119300, t := 21399, hrt := by decide, hc1 := Block41984.hc1510589, hpExp := Block41984.hpExp510589, ht := by decide },
  { original := ⟨42198, by norm_num⟩, p := 510611, hp := Block41984.hp510611, r := 65850, t := 228976, hrt := by decide, hc1 := Block41984.hc1510611, hpExp := Block41984.hpExp510611, ht := by decide },
  { original := ⟨42199, by norm_num⟩, p := 510613, hp := Block41984.hp510613, r := 190930, t := 363945, hrt := by decide, hc1 := Block41984.hc1510613, hpExp := Block41984.hpExp510613, ht := by decide },
  { original := ⟨42200, by norm_num⟩, p := 510677, hp := Block41984.hp510677, r := 145298, t := 111053, hrt := by decide, hc1 := Block41984.hc1510677, hpExp := Block41984.hpExp510677, ht := by decide },
  { original := ⟨42201, by norm_num⟩, p := 510683, hp := Block41984.hp510683, r := 358183, t := 347788, hrt := by decide, hc1 := Block41984.hc1510683, hpExp := Block41984.hpExp510683, ht := by decide },
  { original := ⟨42202, by norm_num⟩, p := 510707, hp := Block41984.hp510707, r := 379332, t := 380175, hrt := by decide, hc1 := Block41984.hc1510707, hpExp := Block41984.hpExp510707, ht := by decide },
  { original := ⟨42203, by norm_num⟩, p := 510793, hp := Block41984.hp510793, r := 48980, t := 210667, hrt := by decide, hc1 := Block41984.hc1510793, hpExp := Block41984.hpExp510793, ht := by decide },
  { original := ⟨42204, by norm_num⟩, p := 510803, hp := Block41984.hp510803, r := 299825, t := 328547, hrt := by decide, hc1 := Block41984.hc1510803, hpExp := Block41984.hpExp510803, ht := by decide },
  { original := ⟨42205, by norm_num⟩, p := 510817, hp := Block41984.hp510817, r := 77398, t := 178549, hrt := by decide, hc1 := Block41984.hc1510817, hpExp := Block41984.hpExp510817, ht := by decide },
  { original := ⟨42206, by norm_num⟩, p := 510817, hp := Block41984.hp510817, r := 233420, t := 318701, hrt := by decide, hc1 := Block41984.hc1510817, hpExp := Block41984.hpExp510817, ht := by decide },
  { original := ⟨42207, by norm_num⟩, p := 510817, hp := Block41984.hp510817, r := 489707, t := 13567, hrt := by decide, hc1 := Block41984.hc1510817, hpExp := Block41984.hpExp510817, ht := by decide },
  { original := ⟨42208, by norm_num⟩, p := 510823, hp := Block41984.hp510823, r := 20031, t := 71245, hrt := by decide, hc1 := Block41984.hc1510823, hpExp := Block41984.hpExp510823, ht := by decide },
  { original := ⟨42209, by norm_num⟩, p := 510827, hp := Block41984.hp510827, r := 390561, t := 101995, hrt := by decide, hc1 := Block41984.hc1510827, hpExp := Block41984.hpExp510827, ht := by decide },
  { original := ⟨42210, by norm_num⟩, p := 510827, hp := Block41984.hp510827, r := 412610, t := 1300, hrt := by decide, hc1 := Block41984.hc1510827, hpExp := Block41984.hpExp510827, ht := by decide },
  { original := ⟨42211, by norm_num⟩, p := 510827, hp := Block41984.hp510827, r := 471506, t := 407532, hrt := by decide, hc1 := Block41984.hc1510827, hpExp := Block41984.hpExp510827, ht := by decide },
  { original := ⟨42212, by norm_num⟩, p := 510847, hp := Block41984.hp510847, r := 85359, t := 402095, hrt := by decide, hc1 := Block41984.hc1510847, hpExp := Block41984.hpExp510847, ht := by decide },
  { original := ⟨42213, by norm_num⟩, p := 510847, hp := Block41984.hp510847, r := 165971, t := 331475, hrt := by decide, hc1 := Block41984.hc1510847, hpExp := Block41984.hpExp510847, ht := by decide },
  { original := ⟨42214, by norm_num⟩, p := 510847, hp := Block41984.hp510847, r := 309668, t := 288124, hrt := by decide, hc1 := Block41984.hc1510847, hpExp := Block41984.hpExp510847, ht := by decide },
  { original := ⟨42215, by norm_num⟩, p := 510889, hp := Block41984.hp510889, r := 168955, t := 239965, hrt := by decide, hc1 := Block41984.hc1510889, hpExp := Block41984.hpExp510889, ht := by decide },
  { original := ⟨42216, by norm_num⟩, p := 510907, hp := Block41984.hp510907, r := 505933, t := 503590, hrt := by decide, hc1 := Block41984.hc1510907, hpExp := Block41984.hpExp510907, ht := by decide },
  { original := ⟨42217, by norm_num⟩, p := 510919, hp := Block41984.hp510919, r := 323298, t := 450342, hrt := by decide, hc1 := Block41984.hc1510919, hpExp := Block41984.hpExp510919, ht := by decide },
  { original := ⟨42218, by norm_num⟩, p := 510941, hp := Block41984.hp510941, r := 127028, t := 284437, hrt := by decide, hc1 := Block41984.hc1510941, hpExp := Block41984.hpExp510941, ht := by decide },
  { original := ⟨42219, by norm_num⟩, p := 510943, hp := Block41984.hp510943, r := 85640, t := 321921, hrt := by decide, hc1 := Block41984.hc1510943, hpExp := Block41984.hpExp510943, ht := by decide },
  { original := ⟨42220, by norm_num⟩, p := 510989, hp := Block41984.hp510989, r := 55835, t := 263902, hrt := by decide, hc1 := Block41984.hc1510989, hpExp := Block41984.hpExp510989, ht := by decide },
  { original := ⟨42221, by norm_num⟩, p := 510989, hp := Block41984.hp510989, r := 227361, t := 279724, hrt := by decide, hc1 := Block41984.hc1510989, hpExp := Block41984.hpExp510989, ht := by decide },
  { original := ⟨42222, by norm_num⟩, p := 510989, hp := Block41984.hp510989, r := 296551, t := 478352, hrt := by decide, hc1 := Block41984.hc1510989, hpExp := Block41984.hpExp510989, ht := by decide },
  { original := ⟨42223, by norm_num⟩, p := 511019, hp := Block41984.hp511019, r := 266820, t := 192715, hrt := by decide, hc1 := Block41984.hc1511019, hpExp := Block41984.hpExp511019, ht := by decide },
  { original := ⟨42224, by norm_num⟩, p := 511033, hp := Block41984.hp511033, r := 81534, t := 169392, hrt := by decide, hc1 := Block41984.hc1511033, hpExp := Block41984.hpExp511033, ht := by decide },
  { original := ⟨42225, by norm_num⟩, p := 511033, hp := Block41984.hp511033, r := 298119, t := 323876, hrt := by decide, hc1 := Block41984.hc1511033, hpExp := Block41984.hpExp511033, ht := by decide },
  { original := ⟨42226, by norm_num⟩, p := 511033, hp := Block41984.hp511033, r := 500660, t := 17765, hrt := by decide, hc1 := Block41984.hc1511033, hpExp := Block41984.hpExp511033, ht := by decide },
  { original := ⟨42227, by norm_num⟩, p := 511039, hp := Block41984.hp511039, r := 471122, t := 305712, hrt := by decide, hc1 := Block41984.hc1511039, hpExp := Block41984.hpExp511039, ht := by decide },
  { original := ⟨42228, by norm_num⟩, p := 511057, hp := Block41984.hp511057, r := 133953, t := 333992, hrt := by decide, hc1 := Block41984.hc1511057, hpExp := Block41984.hpExp511057, ht := by decide },
  { original := ⟨42229, by norm_num⟩, p := 511061, hp := Block41984.hp511061, r := 57321, t := 195677, hrt := by decide, hc1 := Block41984.hc1511061, hpExp := Block41984.hpExp511061, ht := by decide },
  { original := ⟨42230, by norm_num⟩, p := 511109, hp := Block41984.hp511109, r := 299962, t := 15533, hrt := by decide, hc1 := Block41984.hc1511109, hpExp := Block41984.hpExp511109, ht := by decide },
  { original := ⟨42231, by norm_num⟩, p := 511109, hp := Block41984.hp511109, r := 329169, t := 197044, hrt := by decide, hc1 := Block41984.hc1511109, hpExp := Block41984.hpExp511109, ht := by decide },
  { original := ⟨42232, by norm_num⟩, p := 511109, hp := Block41984.hp511109, r := 477535, t := 298532, hrt := by decide, hc1 := Block41984.hc1511109, hpExp := Block41984.hpExp511109, ht := by decide },
  { original := ⟨42233, by norm_num⟩, p := 511111, hp := Block41984.hp511111, r := 53571, t := 428995, hrt := by decide, hc1 := Block41984.hc1511111, hpExp := Block41984.hpExp511111, ht := by decide },
  { original := ⟨42234, by norm_num⟩, p := 511123, hp := Block41984.hp511123, r := 495575, t := 490323, hrt := by decide, hc1 := Block41984.hc1511123, hpExp := Block41984.hpExp511123, ht := by decide },
  { original := ⟨42235, by norm_num⟩, p := 511153, hp := Block41984.hp511153, r := 103020, t := 278158, hrt := by decide, hc1 := Block41984.hc1511153, hpExp := Block41984.hpExp511153, ht := by decide },
  { original := ⟨42236, by norm_num⟩, p := 511163, hp := Block41984.hp511163, r := 80777, t := 475795, hrt := by decide, hc1 := Block41984.hc1511163, hpExp := Block41984.hpExp511163, ht := by decide },
  { original := ⟨42237, by norm_num⟩, p := 511163, hp := Block41984.hp511163, r := 452555, t := 86855, hrt := by decide, hc1 := Block41984.hc1511163, hpExp := Block41984.hpExp511163, ht := by decide },
  { original := ⟨42238, by norm_num⟩, p := 511163, hp := Block41984.hp511163, r := 480452, t := 459676, hrt := by decide, hc1 := Block41984.hc1511163, hpExp := Block41984.hpExp511163, ht := by decide },
  { original := ⟨42239, by norm_num⟩, p := 511171, hp := Block41984.hp511171, r := 170552, t := 30745, hrt := by decide, hc1 := Block41984.hc1511171, hpExp := Block41984.hpExp511171, ht := by decide },
  { original := ⟨42240, by norm_num⟩, p := 511193, hp := Block41984.hp511193, r := 5293, t := 417510, hrt := by decide, hc1 := Block41984.hc1511193, hpExp := Block41984.hpExp511193, ht := by decide },
  { original := ⟨42241, by norm_num⟩, p := 511201, hp := Block41984.hp511201, r := 441336, t := 125529, hrt := by decide, hc1 := Block41984.hc1511201, hpExp := Block41984.hpExp511201, ht := by decide },
  { original := ⟨42242, by norm_num⟩, p := 511211, hp := Block41984.hp511211, r := 473053, t := 4862, hrt := by decide, hc1 := Block41984.hc1511211, hpExp := Block41984.hpExp511211, ht := by decide },
  { original := ⟨42243, by norm_num⟩, p := 511223, hp := Block41984.hp511223, r := 12485, t := 426310, hrt := by decide, hc1 := Block41984.hc1511223, hpExp := Block41984.hpExp511223, ht := by decide },
  { original := ⟨42244, by norm_num⟩, p := 511223, hp := Block41984.hp511223, r := 50380, t := 440153, hrt := by decide, hc1 := Block41984.hc1511223, hpExp := Block41984.hpExp511223, ht := by decide },
  { original := ⟨42245, by norm_num⟩, p := 511223, hp := Block41984.hp511223, r := 195093, t := 155983, hrt := by decide, hc1 := Block41984.hc1511223, hpExp := Block41984.hpExp511223, ht := by decide },
  { original := ⟨42246, by norm_num⟩, p := 511243, hp := Block41984.hp511243, r := 283617, t := 58709, hrt := by decide, hc1 := Block41984.hc1511243, hpExp := Block41984.hpExp511243, ht := by decide },
  { original := ⟨42247, by norm_num⟩, p := 511261, hp := Block41984.hp511261, r := 112970, t := 286158, hrt := by decide, hc1 := Block41984.hc1511261, hpExp := Block41984.hpExp511261, ht := by decide },
  { original := ⟨42248, by norm_num⟩, p := 511279, hp := Block41984.hp511279, r := 371486, t := 79381, hrt := by decide, hc1 := Block41984.hc1511279, hpExp := Block41984.hpExp511279, ht := by decide },
  { original := ⟨42249, by norm_num⟩, p := 511289, hp := Block41984.hp511289, r := 34490, t := 252995, hrt := by decide, hc1 := Block41984.hc1511289, hpExp := Block41984.hpExp511289, ht := by decide },
  { original := ⟨42250, by norm_num⟩, p := 511289, hp := Block41984.hp511289, r := 113445, t := 378896, hrt := by decide, hc1 := Block41984.hc1511289, hpExp := Block41984.hpExp511289, ht := by decide },
  { original := ⟨42251, by norm_num⟩, p := 511289, hp := Block41984.hp511289, r := 260596, t := 390687, hrt := by decide, hc1 := Block41984.hc1511289, hpExp := Block41984.hpExp511289, ht := by decide },
  { original := ⟨42252, by norm_num⟩, p := 511297, hp := Block41984.hp511297, r := 272559, t := 445026, hrt := by decide, hc1 := Block41984.hc1511297, hpExp := Block41984.hpExp511297, ht := by decide },
  { original := ⟨42253, by norm_num⟩, p := 511327, hp := Block41984.hp511327, r := 206200, t := 146237, hrt := by decide, hc1 := Block41984.hc1511327, hpExp := Block41984.hpExp511327, ht := by decide },
  { original := ⟨42254, by norm_num⟩, p := 511327, hp := Block41984.hp511327, r := 429135, t := 294161, hrt := by decide, hc1 := Block41984.hc1511327, hpExp := Block41984.hpExp511327, ht := by decide },
  { original := ⟨42255, by norm_num⟩, p := 511327, hp := Block41984.hp511327, r := 452393, t := 70929, hrt := by decide, hc1 := Block41984.hc1511327, hpExp := Block41984.hpExp511327, ht := by decide },
  { original := ⟨42256, by norm_num⟩, p := 511333, hp := Block41984.hp511333, r := 382482, t := 351832, hrt := by decide, hc1 := Block41984.hc1511333, hpExp := Block41984.hpExp511333, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime41984 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert41984 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert41984_original : CertSeq 41984 cert41984 := by intro i; fin_cases i <;> rfl

theorem cert41984_rawRoot (i : Fin 256) : rawEval (cert41984 i).p (cert41984 i).r = 0 := by
  exact cert_rawRoot (cert41984 i)

@[simp] theorem prime41984_absNorm (i : Fin 256) :
    (prime41984 i).asIdeal.absNorm = (cert41984 i).p := by
  simp [prime41984]

@[simp] theorem prime41984_inertiaDeg (i : Fin 256) :
    (prime41984 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime41984]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert41984_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert41984_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime41984_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime41984_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
