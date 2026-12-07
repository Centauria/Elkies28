import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block89088
theorem hp1149209 : Nat.Prime 1149209 := by norm_num
theorem hc11149209 : (K28Cubic.c1 : ZMod 1149209) ≠ 0 := by decide
theorem hpExp1149209 : ¬ 1149209 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1149209 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1149229 : Nat.Prime 1149229 := by norm_num
theorem hc11149229 : (K28Cubic.c1 : ZMod 1149229) ≠ 0 := by decide
theorem hpExp1149229 : ¬ 1149229 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1149229 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1149259 : Nat.Prime 1149259 := by norm_num
theorem hc11149259 : (K28Cubic.c1 : ZMod 1149259) ≠ 0 := by decide
theorem hpExp1149259 : ¬ 1149259 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1149259 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1149307 : Nat.Prime 1149307 := by norm_num
theorem hc11149307 : (K28Cubic.c1 : ZMod 1149307) ≠ 0 := by decide
theorem hpExp1149307 : ¬ 1149307 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1149307 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1149341 : Nat.Prime 1149341 := by norm_num
theorem hc11149341 : (K28Cubic.c1 : ZMod 1149341) ≠ 0 := by decide
theorem hpExp1149341 : ¬ 1149341 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1149341 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1149349 : Nat.Prime 1149349 := by norm_num
theorem hc11149349 : (K28Cubic.c1 : ZMod 1149349) ≠ 0 := by decide
theorem hpExp1149349 : ¬ 1149349 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1149349 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1149361 : Nat.Prime 1149361 := by norm_num
theorem hc11149361 : (K28Cubic.c1 : ZMod 1149361) ≠ 0 := by decide
theorem hpExp1149361 : ¬ 1149361 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1149361 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1149373 : Nat.Prime 1149373 := by norm_num
theorem hc11149373 : (K28Cubic.c1 : ZMod 1149373) ≠ 0 := by decide
theorem hpExp1149373 : ¬ 1149373 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1149373 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1149403 : Nat.Prime 1149403 := by norm_num
theorem hc11149403 : (K28Cubic.c1 : ZMod 1149403) ≠ 0 := by decide
theorem hpExp1149403 : ¬ 1149403 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1149403 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1149409 : Nat.Prime 1149409 := by norm_num
theorem hc11149409 : (K28Cubic.c1 : ZMod 1149409) ≠ 0 := by decide
theorem hpExp1149409 : ¬ 1149409 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1149409 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1149413 : Nat.Prime 1149413 := by norm_num
theorem hc11149413 : (K28Cubic.c1 : ZMod 1149413) ≠ 0 := by decide
theorem hpExp1149413 : ¬ 1149413 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1149413 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1149427 : Nat.Prime 1149427 := by norm_num
theorem hc11149427 : (K28Cubic.c1 : ZMod 1149427) ≠ 0 := by decide
theorem hpExp1149427 : ¬ 1149427 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1149427 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1149457 : Nat.Prime 1149457 := by norm_num
theorem hc11149457 : (K28Cubic.c1 : ZMod 1149457) ≠ 0 := by decide
theorem hpExp1149457 : ¬ 1149457 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1149457 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1149469 : Nat.Prime 1149469 := by norm_num
theorem hc11149469 : (K28Cubic.c1 : ZMod 1149469) ≠ 0 := by decide
theorem hpExp1149469 : ¬ 1149469 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1149469 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1149487 : Nat.Prime 1149487 := by norm_num
theorem hc11149487 : (K28Cubic.c1 : ZMod 1149487) ≠ 0 := by decide
theorem hpExp1149487 : ¬ 1149487 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1149487 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1149493 : Nat.Prime 1149493 := by norm_num
theorem hc11149493 : (K28Cubic.c1 : ZMod 1149493) ≠ 0 := by decide
theorem hpExp1149493 : ¬ 1149493 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1149493 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1149503 : Nat.Prime 1149503 := by norm_num
theorem hc11149503 : (K28Cubic.c1 : ZMod 1149503) ≠ 0 := by decide
theorem hpExp1149503 : ¬ 1149503 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1149503 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1149509 : Nat.Prime 1149509 := by norm_num
theorem hc11149509 : (K28Cubic.c1 : ZMod 1149509) ≠ 0 := by decide
theorem hpExp1149509 : ¬ 1149509 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1149509 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1149521 : Nat.Prime 1149521 := by norm_num
theorem hc11149521 : (K28Cubic.c1 : ZMod 1149521) ≠ 0 := by decide
theorem hpExp1149521 : ¬ 1149521 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1149521 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1149527 : Nat.Prime 1149527 := by norm_num
theorem hc11149527 : (K28Cubic.c1 : ZMod 1149527) ≠ 0 := by decide
theorem hpExp1149527 : ¬ 1149527 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1149527 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1149539 : Nat.Prime 1149539 := by norm_num
theorem hc11149539 : (K28Cubic.c1 : ZMod 1149539) ≠ 0 := by decide
theorem hpExp1149539 : ¬ 1149539 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1149539 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1149569 : Nat.Prime 1149569 := by norm_num
theorem hc11149569 : (K28Cubic.c1 : ZMod 1149569) ≠ 0 := by decide
theorem hpExp1149569 : ¬ 1149569 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1149569 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1149581 : Nat.Prime 1149581 := by norm_num
theorem hc11149581 : (K28Cubic.c1 : ZMod 1149581) ≠ 0 := by decide
theorem hpExp1149581 : ¬ 1149581 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1149581 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1149587 : Nat.Prime 1149587 := by norm_num
theorem hc11149587 : (K28Cubic.c1 : ZMod 1149587) ≠ 0 := by decide
theorem hpExp1149587 : ¬ 1149587 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1149587 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1149593 : Nat.Prime 1149593 := by norm_num
theorem hc11149593 : (K28Cubic.c1 : ZMod 1149593) ≠ 0 := by decide
theorem hpExp1149593 : ¬ 1149593 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1149593 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1149637 : Nat.Prime 1149637 := by norm_num
theorem hc11149637 : (K28Cubic.c1 : ZMod 1149637) ≠ 0 := by decide
theorem hpExp1149637 : ¬ 1149637 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1149637 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1149679 : Nat.Prime 1149679 := by norm_num
theorem hc11149679 : (K28Cubic.c1 : ZMod 1149679) ≠ 0 := by decide
theorem hpExp1149679 : ¬ 1149679 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1149679 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1149749 : Nat.Prime 1149749 := by norm_num
theorem hc11149749 : (K28Cubic.c1 : ZMod 1149749) ≠ 0 := by decide
theorem hpExp1149749 : ¬ 1149749 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1149749 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1149773 : Nat.Prime 1149773 := by norm_num
theorem hc11149773 : (K28Cubic.c1 : ZMod 1149773) ≠ 0 := by decide
theorem hpExp1149773 : ¬ 1149773 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1149773 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1149817 : Nat.Prime 1149817 := by norm_num
theorem hc11149817 : (K28Cubic.c1 : ZMod 1149817) ≠ 0 := by decide
theorem hpExp1149817 : ¬ 1149817 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1149817 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1149857 : Nat.Prime 1149857 := by norm_num
theorem hc11149857 : (K28Cubic.c1 : ZMod 1149857) ≠ 0 := by decide
theorem hpExp1149857 : ¬ 1149857 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1149857 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1149859 : Nat.Prime 1149859 := by norm_num
theorem hc11149859 : (K28Cubic.c1 : ZMod 1149859) ≠ 0 := by decide
theorem hpExp1149859 : ¬ 1149859 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1149859 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1149887 : Nat.Prime 1149887 := by norm_num
theorem hc11149887 : (K28Cubic.c1 : ZMod 1149887) ≠ 0 := by decide
theorem hpExp1149887 : ¬ 1149887 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1149887 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1149901 : Nat.Prime 1149901 := by norm_num
theorem hc11149901 : (K28Cubic.c1 : ZMod 1149901) ≠ 0 := by decide
theorem hpExp1149901 : ¬ 1149901 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1149901 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1149913 : Nat.Prime 1149913 := by norm_num
theorem hc11149913 : (K28Cubic.c1 : ZMod 1149913) ≠ 0 := by decide
theorem hpExp1149913 : ¬ 1149913 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1149913 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1149917 : Nat.Prime 1149917 := by norm_num
theorem hc11149917 : (K28Cubic.c1 : ZMod 1149917) ≠ 0 := by decide
theorem hpExp1149917 : ¬ 1149917 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1149917 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1149919 : Nat.Prime 1149919 := by norm_num
theorem hc11149919 : (K28Cubic.c1 : ZMod 1149919) ≠ 0 := by decide
theorem hpExp1149919 : ¬ 1149919 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1149919 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1149943 : Nat.Prime 1149943 := by norm_num
theorem hc11149943 : (K28Cubic.c1 : ZMod 1149943) ≠ 0 := by decide
theorem hpExp1149943 : ¬ 1149943 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1149943 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1149971 : Nat.Prime 1149971 := by norm_num
theorem hc11149971 : (K28Cubic.c1 : ZMod 1149971) ≠ 0 := by decide
theorem hpExp1149971 : ¬ 1149971 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1149971 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1149989 : Nat.Prime 1149989 := by norm_num
theorem hc11149989 : (K28Cubic.c1 : ZMod 1149989) ≠ 0 := by decide
theorem hpExp1149989 : ¬ 1149989 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1149989 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1150027 : Nat.Prime 1150027 := by norm_num
theorem hc11150027 : (K28Cubic.c1 : ZMod 1150027) ≠ 0 := by decide
theorem hpExp1150027 : ¬ 1150027 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1150027 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1150031 : Nat.Prime 1150031 := by norm_num
theorem hc11150031 : (K28Cubic.c1 : ZMod 1150031) ≠ 0 := by decide
theorem hpExp1150031 : ¬ 1150031 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1150031 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1150057 : Nat.Prime 1150057 := by norm_num
theorem hc11150057 : (K28Cubic.c1 : ZMod 1150057) ≠ 0 := by decide
theorem hpExp1150057 : ¬ 1150057 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1150057 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1150063 : Nat.Prime 1150063 := by norm_num
theorem hc11150063 : (K28Cubic.c1 : ZMod 1150063) ≠ 0 := by decide
theorem hpExp1150063 : ¬ 1150063 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1150063 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1150073 : Nat.Prime 1150073 := by norm_num
theorem hc11150073 : (K28Cubic.c1 : ZMod 1150073) ≠ 0 := by decide
theorem hpExp1150073 : ¬ 1150073 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1150073 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1150117 : Nat.Prime 1150117 := by norm_num
theorem hc11150117 : (K28Cubic.c1 : ZMod 1150117) ≠ 0 := by decide
theorem hpExp1150117 : ¬ 1150117 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1150117 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1150141 : Nat.Prime 1150141 := by norm_num
theorem hc11150141 : (K28Cubic.c1 : ZMod 1150141) ≠ 0 := by decide
theorem hpExp1150141 : ¬ 1150141 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1150141 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1150151 : Nat.Prime 1150151 := by norm_num
theorem hc11150151 : (K28Cubic.c1 : ZMod 1150151) ≠ 0 := by decide
theorem hpExp1150151 : ¬ 1150151 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1150151 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1150159 : Nat.Prime 1150159 := by norm_num
theorem hc11150159 : (K28Cubic.c1 : ZMod 1150159) ≠ 0 := by decide
theorem hpExp1150159 : ¬ 1150159 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1150159 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1150183 : Nat.Prime 1150183 := by norm_num
theorem hc11150183 : (K28Cubic.c1 : ZMod 1150183) ≠ 0 := by decide
theorem hpExp1150183 : ¬ 1150183 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1150183 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1150211 : Nat.Prime 1150211 := by norm_num
theorem hc11150211 : (K28Cubic.c1 : ZMod 1150211) ≠ 0 := by decide
theorem hpExp1150211 : ¬ 1150211 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1150211 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1150229 : Nat.Prime 1150229 := by norm_num
theorem hc11150229 : (K28Cubic.c1 : ZMod 1150229) ≠ 0 := by decide
theorem hpExp1150229 : ¬ 1150229 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1150229 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1150249 : Nat.Prime 1150249 := by norm_num
theorem hc11150249 : (K28Cubic.c1 : ZMod 1150249) ≠ 0 := by decide
theorem hpExp1150249 : ¬ 1150249 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1150249 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1150309 : Nat.Prime 1150309 := by norm_num
theorem hc11150309 : (K28Cubic.c1 : ZMod 1150309) ≠ 0 := by decide
theorem hpExp1150309 : ¬ 1150309 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1150309 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1150351 : Nat.Prime 1150351 := by norm_num
theorem hc11150351 : (K28Cubic.c1 : ZMod 1150351) ≠ 0 := by decide
theorem hpExp1150351 : ¬ 1150351 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1150351 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1150363 : Nat.Prime 1150363 := by norm_num
theorem hc11150363 : (K28Cubic.c1 : ZMod 1150363) ≠ 0 := by decide
theorem hpExp1150363 : ¬ 1150363 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1150363 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1150397 : Nat.Prime 1150397 := by norm_num
theorem hc11150397 : (K28Cubic.c1 : ZMod 1150397) ≠ 0 := by decide
theorem hpExp1150397 : ¬ 1150397 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1150397 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1150411 : Nat.Prime 1150411 := by norm_num
theorem hc11150411 : (K28Cubic.c1 : ZMod 1150411) ≠ 0 := by decide
theorem hpExp1150411 : ¬ 1150411 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1150411 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1150417 : Nat.Prime 1150417 := by norm_num
theorem hc11150417 : (K28Cubic.c1 : ZMod 1150417) ≠ 0 := by decide
theorem hpExp1150417 : ¬ 1150417 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1150417 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1150421 : Nat.Prime 1150421 := by norm_num
theorem hc11150421 : (K28Cubic.c1 : ZMod 1150421) ≠ 0 := by decide
theorem hpExp1150421 : ¬ 1150421 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1150421 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1150423 : Nat.Prime 1150423 := by norm_num
theorem hc11150423 : (K28Cubic.c1 : ZMod 1150423) ≠ 0 := by decide
theorem hpExp1150423 : ¬ 1150423 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1150423 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1150447 : Nat.Prime 1150447 := by norm_num
theorem hc11150447 : (K28Cubic.c1 : ZMod 1150447) ≠ 0 := by decide
theorem hpExp1150447 : ¬ 1150447 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1150447 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1150489 : Nat.Prime 1150489 := by norm_num
theorem hc11150489 : (K28Cubic.c1 : ZMod 1150489) ≠ 0 := by decide
theorem hpExp1150489 : ¬ 1150489 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1150489 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1150519 : Nat.Prime 1150519 := by norm_num
theorem hc11150519 : (K28Cubic.c1 : ZMod 1150519) ≠ 0 := by decide
theorem hpExp1150519 : ¬ 1150519 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1150519 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1150531 : Nat.Prime 1150531 := by norm_num
theorem hc11150531 : (K28Cubic.c1 : ZMod 1150531) ≠ 0 := by decide
theorem hpExp1150531 : ¬ 1150531 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1150531 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1150537 : Nat.Prime 1150537 := by norm_num
theorem hc11150537 : (K28Cubic.c1 : ZMod 1150537) ≠ 0 := by decide
theorem hpExp1150537 : ¬ 1150537 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1150537 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1150547 : Nat.Prime 1150547 := by norm_num
theorem hc11150547 : (K28Cubic.c1 : ZMod 1150547) ≠ 0 := by decide
theorem hpExp1150547 : ¬ 1150547 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1150547 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1150561 : Nat.Prime 1150561 := by norm_num
theorem hc11150561 : (K28Cubic.c1 : ZMod 1150561) ≠ 0 := by decide
theorem hpExp1150561 : ¬ 1150561 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1150561 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1150579 : Nat.Prime 1150579 := by norm_num
theorem hc11150579 : (K28Cubic.c1 : ZMod 1150579) ≠ 0 := by decide
theorem hpExp1150579 : ¬ 1150579 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1150579 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1150609 : Nat.Prime 1150609 := by norm_num
theorem hc11150609 : (K28Cubic.c1 : ZMod 1150609) ≠ 0 := by decide
theorem hpExp1150609 : ¬ 1150609 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1150609 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1150631 : Nat.Prime 1150631 := by norm_num
theorem hc11150631 : (K28Cubic.c1 : ZMod 1150631) ≠ 0 := by decide
theorem hpExp1150631 : ¬ 1150631 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1150631 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1150651 : Nat.Prime 1150651 := by norm_num
theorem hc11150651 : (K28Cubic.c1 : ZMod 1150651) ≠ 0 := by decide
theorem hpExp1150651 : ¬ 1150651 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1150651 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1150687 : Nat.Prime 1150687 := by norm_num
theorem hc11150687 : (K28Cubic.c1 : ZMod 1150687) ≠ 0 := by decide
theorem hpExp1150687 : ¬ 1150687 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1150687 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1150703 : Nat.Prime 1150703 := by norm_num
theorem hc11150703 : (K28Cubic.c1 : ZMod 1150703) ≠ 0 := by decide
theorem hpExp1150703 : ¬ 1150703 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1150703 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1150729 : Nat.Prime 1150729 := by norm_num
theorem hc11150729 : (K28Cubic.c1 : ZMod 1150729) ≠ 0 := by decide
theorem hpExp1150729 : ¬ 1150729 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1150729 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1150739 : Nat.Prime 1150739 := by norm_num
theorem hc11150739 : (K28Cubic.c1 : ZMod 1150739) ≠ 0 := by decide
theorem hpExp1150739 : ¬ 1150739 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1150739 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1150741 : Nat.Prime 1150741 := by norm_num
theorem hc11150741 : (K28Cubic.c1 : ZMod 1150741) ≠ 0 := by decide
theorem hpExp1150741 : ¬ 1150741 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1150741 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1150757 : Nat.Prime 1150757 := by norm_num
theorem hc11150757 : (K28Cubic.c1 : ZMod 1150757) ≠ 0 := by decide
theorem hpExp1150757 : ¬ 1150757 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1150757 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1150763 : Nat.Prime 1150763 := by norm_num
theorem hc11150763 : (K28Cubic.c1 : ZMod 1150763) ≠ 0 := by decide
theorem hpExp1150763 : ¬ 1150763 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1150763 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1150769 : Nat.Prime 1150769 := by norm_num
theorem hc11150769 : (K28Cubic.c1 : ZMod 1150769) ≠ 0 := by decide
theorem hpExp1150769 : ¬ 1150769 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1150769 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1150777 : Nat.Prime 1150777 := by norm_num
theorem hc11150777 : (K28Cubic.c1 : ZMod 1150777) ≠ 0 := by decide
theorem hpExp1150777 : ¬ 1150777 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1150777 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1150823 : Nat.Prime 1150823 := by norm_num
theorem hc11150823 : (K28Cubic.c1 : ZMod 1150823) ≠ 0 := by decide
theorem hpExp1150823 : ¬ 1150823 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1150823 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1150847 : Nat.Prime 1150847 := by norm_num
theorem hc11150847 : (K28Cubic.c1 : ZMod 1150847) ≠ 0 := by decide
theorem hpExp1150847 : ¬ 1150847 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1150847 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1150861 : Nat.Prime 1150861 := by norm_num
theorem hc11150861 : (K28Cubic.c1 : ZMod 1150861) ≠ 0 := by decide
theorem hpExp1150861 : ¬ 1150861 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1150861 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1150867 : Nat.Prime 1150867 := by norm_num
theorem hc11150867 : (K28Cubic.c1 : ZMod 1150867) ≠ 0 := by decide
theorem hpExp1150867 : ¬ 1150867 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1150867 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1150871 : Nat.Prime 1150871 := by norm_num
theorem hc11150871 : (K28Cubic.c1 : ZMod 1150871) ≠ 0 := by decide
theorem hpExp1150871 : ¬ 1150871 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1150871 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1150879 : Nat.Prime 1150879 := by norm_num
theorem hc11150879 : (K28Cubic.c1 : ZMod 1150879) ≠ 0 := by decide
theorem hpExp1150879 : ¬ 1150879 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1150879 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1150921 : Nat.Prime 1150921 := by norm_num
theorem hc11150921 : (K28Cubic.c1 : ZMod 1150921) ≠ 0 := by decide
theorem hpExp1150921 : ¬ 1150921 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1150921 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1150939 : Nat.Prime 1150939 := by norm_num
theorem hc11150939 : (K28Cubic.c1 : ZMod 1150939) ≠ 0 := by decide
theorem hpExp1150939 : ¬ 1150939 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1150939 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1150949 : Nat.Prime 1150949 := by norm_num
theorem hc11150949 : (K28Cubic.c1 : ZMod 1150949) ≠ 0 := by decide
theorem hpExp1150949 : ¬ 1150949 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1150949 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1150957 : Nat.Prime 1150957 := by norm_num
theorem hc11150957 : (K28Cubic.c1 : ZMod 1150957) ≠ 0 := by decide
theorem hpExp1150957 : ¬ 1150957 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1150957 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1150973 : Nat.Prime 1150973 := by norm_num
theorem hc11150973 : (K28Cubic.c1 : ZMod 1150973) ≠ 0 := by decide
theorem hpExp1150973 : ¬ 1150973 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1150973 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1150987 : Nat.Prime 1150987 := by norm_num
theorem hc11150987 : (K28Cubic.c1 : ZMod 1150987) ≠ 0 := by decide
theorem hpExp1150987 : ¬ 1150987 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1150987 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1151021 : Nat.Prime 1151021 := by norm_num
theorem hc11151021 : (K28Cubic.c1 : ZMod 1151021) ≠ 0 := by decide
theorem hpExp1151021 : ¬ 1151021 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1151021 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1151041 : Nat.Prime 1151041 := by norm_num
theorem hc11151041 : (K28Cubic.c1 : ZMod 1151041) ≠ 0 := by decide
theorem hpExp1151041 : ¬ 1151041 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1151041 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1151047 : Nat.Prime 1151047 := by norm_num
theorem hc11151047 : (K28Cubic.c1 : ZMod 1151047) ≠ 0 := by decide
theorem hpExp1151047 : ¬ 1151047 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1151047 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1151063 : Nat.Prime 1151063 := by norm_num
theorem hc11151063 : (K28Cubic.c1 : ZMod 1151063) ≠ 0 := by decide
theorem hpExp1151063 : ¬ 1151063 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1151063 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1151069 : Nat.Prime 1151069 := by norm_num
theorem hc11151069 : (K28Cubic.c1 : ZMod 1151069) ≠ 0 := by decide
theorem hpExp1151069 : ¬ 1151069 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1151069 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1151089 : Nat.Prime 1151089 := by norm_num
theorem hc11151089 : (K28Cubic.c1 : ZMod 1151089) ≠ 0 := by decide
theorem hpExp1151089 : ¬ 1151089 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1151089 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1151113 : Nat.Prime 1151113 := by norm_num
theorem hc11151113 : (K28Cubic.c1 : ZMod 1151113) ≠ 0 := by decide
theorem hpExp1151113 : ¬ 1151113 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1151113 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1151141 : Nat.Prime 1151141 := by norm_num
theorem hc11151141 : (K28Cubic.c1 : ZMod 1151141) ≠ 0 := by decide
theorem hpExp1151141 : ¬ 1151141 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1151141 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1151147 : Nat.Prime 1151147 := by norm_num
theorem hc11151147 : (K28Cubic.c1 : ZMod 1151147) ≠ 0 := by decide
theorem hpExp1151147 : ¬ 1151147 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1151147 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1151177 : Nat.Prime 1151177 := by norm_num
theorem hc11151177 : (K28Cubic.c1 : ZMod 1151177) ≠ 0 := by decide
theorem hpExp1151177 : ¬ 1151177 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1151177 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1151179 : Nat.Prime 1151179 := by norm_num
theorem hc11151179 : (K28Cubic.c1 : ZMod 1151179) ≠ 0 := by decide
theorem hpExp1151179 : ¬ 1151179 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1151179 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1151209 : Nat.Prime 1151209 := by norm_num
theorem hc11151209 : (K28Cubic.c1 : ZMod 1151209) ≠ 0 := by decide
theorem hpExp1151209 : ¬ 1151209 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1151209 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1151221 : Nat.Prime 1151221 := by norm_num
theorem hc11151221 : (K28Cubic.c1 : ZMod 1151221) ≠ 0 := by decide
theorem hpExp1151221 : ¬ 1151221 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1151221 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1151237 : Nat.Prime 1151237 := by norm_num
theorem hc11151237 : (K28Cubic.c1 : ZMod 1151237) ≠ 0 := by decide
theorem hpExp1151237 : ¬ 1151237 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1151237 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1151287 : Nat.Prime 1151287 := by norm_num
theorem hc11151287 : (K28Cubic.c1 : ZMod 1151287) ≠ 0 := by decide
theorem hpExp1151287 : ¬ 1151287 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1151287 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1151303 : Nat.Prime 1151303 := by norm_num
theorem hc11151303 : (K28Cubic.c1 : ZMod 1151303) ≠ 0 := by decide
theorem hpExp1151303 : ¬ 1151303 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1151303 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1151327 : Nat.Prime 1151327 := by norm_num
theorem hc11151327 : (K28Cubic.c1 : ZMod 1151327) ≠ 0 := by decide
theorem hpExp1151327 : ¬ 1151327 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1151327 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1151333 : Nat.Prime 1151333 := by norm_num
theorem hc11151333 : (K28Cubic.c1 : ZMod 1151333) ≠ 0 := by decide
theorem hpExp1151333 : ¬ 1151333 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1151333 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1151363 : Nat.Prime 1151363 := by norm_num
theorem hc11151363 : (K28Cubic.c1 : ZMod 1151363) ≠ 0 := by decide
theorem hpExp1151363 : ¬ 1151363 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1151363 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1151383 : Nat.Prime 1151383 := by norm_num
theorem hc11151383 : (K28Cubic.c1 : ZMod 1151383) ≠ 0 := by decide
theorem hpExp1151383 : ¬ 1151383 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1151383 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1151389 : Nat.Prime 1151389 := by norm_num
theorem hc11151389 : (K28Cubic.c1 : ZMod 1151389) ≠ 0 := by decide
theorem hpExp1151389 : ¬ 1151389 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1151389 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1151399 : Nat.Prime 1151399 := by norm_num
theorem hc11151399 : (K28Cubic.c1 : ZMod 1151399) ≠ 0 := by decide
theorem hpExp1151399 : ¬ 1151399 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1151399 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1151413 : Nat.Prime 1151413 := by norm_num
theorem hc11151413 : (K28Cubic.c1 : ZMod 1151413) ≠ 0 := by decide
theorem hpExp1151413 : ¬ 1151413 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1151413 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1151417 : Nat.Prime 1151417 := by norm_num
theorem hc11151417 : (K28Cubic.c1 : ZMod 1151417) ≠ 0 := by decide
theorem hpExp1151417 : ¬ 1151417 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1151417 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1151431 : Nat.Prime 1151431 := by norm_num
theorem hc11151431 : (K28Cubic.c1 : ZMod 1151431) ≠ 0 := by decide
theorem hpExp1151431 : ¬ 1151431 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1151431 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1151441 : Nat.Prime 1151441 := by norm_num
theorem hc11151441 : (K28Cubic.c1 : ZMod 1151441) ≠ 0 := by decide
theorem hpExp1151441 : ¬ 1151441 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1151441 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1151443 : Nat.Prime 1151443 := by norm_num
theorem hc11151443 : (K28Cubic.c1 : ZMod 1151443) ≠ 0 := by decide
theorem hpExp1151443 : ¬ 1151443 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1151443 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1151471 : Nat.Prime 1151471 := by norm_num
theorem hc11151471 : (K28Cubic.c1 : ZMod 1151471) ≠ 0 := by decide
theorem hpExp1151471 : ¬ 1151471 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1151471 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1151537 : Nat.Prime 1151537 := by norm_num
theorem hc11151537 : (K28Cubic.c1 : ZMod 1151537) ≠ 0 := by decide
theorem hpExp1151537 : ¬ 1151537 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1151537 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1151569 : Nat.Prime 1151569 := by norm_num
theorem hc11151569 : (K28Cubic.c1 : ZMod 1151569) ≠ 0 := by decide
theorem hpExp1151569 : ¬ 1151569 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1151569 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1151581 : Nat.Prime 1151581 := by norm_num
theorem hc11151581 : (K28Cubic.c1 : ZMod 1151581) ≠ 0 := by decide
theorem hpExp1151581 : ¬ 1151581 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1151581 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1151593 : Nat.Prime 1151593 := by norm_num
theorem hc11151593 : (K28Cubic.c1 : ZMod 1151593) ≠ 0 := by decide
theorem hpExp1151593 : ¬ 1151593 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1151593 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1151599 : Nat.Prime 1151599 := by norm_num
theorem hc11151599 : (K28Cubic.c1 : ZMod 1151599) ≠ 0 := by decide
theorem hpExp1151599 : ¬ 1151599 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1151599 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1151603 : Nat.Prime 1151603 := by norm_num
theorem hc11151603 : (K28Cubic.c1 : ZMod 1151603) ≠ 0 := by decide
theorem hpExp1151603 : ¬ 1151603 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1151603 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1151611 : Nat.Prime 1151611 := by norm_num
theorem hc11151611 : (K28Cubic.c1 : ZMod 1151611) ≠ 0 := by decide
theorem hpExp1151611 : ¬ 1151611 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1151611 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1151629 : Nat.Prime 1151629 := by norm_num
theorem hc11151629 : (K28Cubic.c1 : ZMod 1151629) ≠ 0 := by decide
theorem hpExp1151629 : ¬ 1151629 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1151629 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1151639 : Nat.Prime 1151639 := by norm_num
theorem hc11151639 : (K28Cubic.c1 : ZMod 1151639) ≠ 0 := by decide
theorem hpExp1151639 : ¬ 1151639 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1151639 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1151651 : Nat.Prime 1151651 := by norm_num
theorem hc11151651 : (K28Cubic.c1 : ZMod 1151651) ≠ 0 := by decide
theorem hpExp1151651 : ¬ 1151651 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1151651 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1151653 : Nat.Prime 1151653 := by norm_num
theorem hc11151653 : (K28Cubic.c1 : ZMod 1151653) ≠ 0 := by decide
theorem hpExp1151653 : ¬ 1151653 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1151653 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1151659 : Nat.Prime 1151659 := by norm_num
theorem hc11151659 : (K28Cubic.c1 : ZMod 1151659) ≠ 0 := by decide
theorem hpExp1151659 : ¬ 1151659 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1151659 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1151671 : Nat.Prime 1151671 := by norm_num
theorem hc11151671 : (K28Cubic.c1 : ZMod 1151671) ≠ 0 := by decide
theorem hpExp1151671 : ¬ 1151671 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1151671 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1151687 : Nat.Prime 1151687 := by norm_num
theorem hc11151687 : (K28Cubic.c1 : ZMod 1151687) ≠ 0 := by decide
theorem hpExp1151687 : ¬ 1151687 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1151687 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1151701 : Nat.Prime 1151701 := by norm_num
theorem hc11151701 : (K28Cubic.c1 : ZMod 1151701) ≠ 0 := by decide
theorem hpExp1151701 : ¬ 1151701 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1151701 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1151713 : Nat.Prime 1151713 := by norm_num
theorem hc11151713 : (K28Cubic.c1 : ZMod 1151713) ≠ 0 := by decide
theorem hpExp1151713 : ¬ 1151713 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1151713 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1151729 : Nat.Prime 1151729 := by norm_num
theorem hc11151729 : (K28Cubic.c1 : ZMod 1151729) ≠ 0 := by decide
theorem hpExp1151729 : ¬ 1151729 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1151729 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1151737 : Nat.Prime 1151737 := by norm_num
theorem hc11151737 : (K28Cubic.c1 : ZMod 1151737) ≠ 0 := by decide
theorem hpExp1151737 : ¬ 1151737 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1151737 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1151747 : Nat.Prime 1151747 := by norm_num
theorem hc11151747 : (K28Cubic.c1 : ZMod 1151747) ≠ 0 := by decide
theorem hpExp1151747 : ¬ 1151747 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1151747 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1151779 : Nat.Prime 1151779 := by norm_num
theorem hc11151779 : (K28Cubic.c1 : ZMod 1151779) ≠ 0 := by decide
theorem hpExp1151779 : ¬ 1151779 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1151779 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1151807 : Nat.Prime 1151807 := by norm_num
theorem hc11151807 : (K28Cubic.c1 : ZMod 1151807) ≠ 0 := by decide
theorem hpExp1151807 : ¬ 1151807 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1151807 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1151861 : Nat.Prime 1151861 := by norm_num
theorem hc11151861 : (K28Cubic.c1 : ZMod 1151861) ≠ 0 := by decide
theorem hpExp1151861 : ¬ 1151861 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1151861 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1151873 : Nat.Prime 1151873 := by norm_num
theorem hc11151873 : (K28Cubic.c1 : ZMod 1151873) ≠ 0 := by decide
theorem hpExp1151873 : ¬ 1151873 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1151873 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1151881 : Nat.Prime 1151881 := by norm_num
theorem hc11151881 : (K28Cubic.c1 : ZMod 1151881) ≠ 0 := by decide
theorem hpExp1151881 : ¬ 1151881 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1151881 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1151933 : Nat.Prime 1151933 := by norm_num
theorem hc11151933 : (K28Cubic.c1 : ZMod 1151933) ≠ 0 := by decide
theorem hpExp1151933 : ¬ 1151933 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1151933 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1151987 : Nat.Prime 1151987 := by norm_num
theorem hc11151987 : (K28Cubic.c1 : ZMod 1151987) ≠ 0 := by decide
theorem hpExp1151987 : ¬ 1151987 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1151987 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1151993 : Nat.Prime 1151993 := by norm_num
theorem hc11151993 : (K28Cubic.c1 : ZMod 1151993) ≠ 0 := by decide
theorem hpExp1151993 : ¬ 1151993 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1151993 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1151999 : Nat.Prime 1151999 := by norm_num
theorem hc11151999 : (K28Cubic.c1 : ZMod 1151999) ≠ 0 := by decide
theorem hpExp1151999 : ¬ 1151999 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1151999 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1152029 : Nat.Prime 1152029 := by norm_num
theorem hc11152029 : (K28Cubic.c1 : ZMod 1152029) ≠ 0 := by decide
theorem hpExp1152029 : ¬ 1152029 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1152029 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1152037 : Nat.Prime 1152037 := by norm_num
theorem hc11152037 : (K28Cubic.c1 : ZMod 1152037) ≠ 0 := by decide
theorem hpExp1152037 : ¬ 1152037 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1152037 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1152071 : Nat.Prime 1152071 := by norm_num
theorem hc11152071 : (K28Cubic.c1 : ZMod 1152071) ≠ 0 := by decide
theorem hpExp1152071 : ¬ 1152071 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1152071 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1152077 : Nat.Prime 1152077 := by norm_num
theorem hc11152077 : (K28Cubic.c1 : ZMod 1152077) ≠ 0 := by decide
theorem hpExp1152077 : ¬ 1152077 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1152077 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1152079 : Nat.Prime 1152079 := by norm_num
theorem hc11152079 : (K28Cubic.c1 : ZMod 1152079) ≠ 0 := by decide
theorem hpExp1152079 : ¬ 1152079 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1152079 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1152091 : Nat.Prime 1152091 := by norm_num
theorem hc11152091 : (K28Cubic.c1 : ZMod 1152091) ≠ 0 := by decide
theorem hpExp1152091 : ¬ 1152091 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1152091 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1152113 : Nat.Prime 1152113 := by norm_num
theorem hc11152113 : (K28Cubic.c1 : ZMod 1152113) ≠ 0 := by decide
theorem hpExp1152113 : ¬ 1152113 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1152113 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1152119 : Nat.Prime 1152119 := by norm_num
theorem hc11152119 : (K28Cubic.c1 : ZMod 1152119) ≠ 0 := by decide
theorem hpExp1152119 : ¬ 1152119 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1152119 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1152121 : Nat.Prime 1152121 := by norm_num
theorem hc11152121 : (K28Cubic.c1 : ZMod 1152121) ≠ 0 := by decide
theorem hpExp1152121 : ¬ 1152121 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1152121 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1152157 : Nat.Prime 1152157 := by norm_num
theorem hc11152157 : (K28Cubic.c1 : ZMod 1152157) ≠ 0 := by decide
theorem hpExp1152157 : ¬ 1152157 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1152157 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1152161 : Nat.Prime 1152161 := by norm_num
theorem hc11152161 : (K28Cubic.c1 : ZMod 1152161) ≠ 0 := by decide
theorem hpExp1152161 : ¬ 1152161 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1152161 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1152163 : Nat.Prime 1152163 := by norm_num
theorem hc11152163 : (K28Cubic.c1 : ZMod 1152163) ≠ 0 := by decide
theorem hpExp1152163 : ¬ 1152163 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1152163 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1152181 : Nat.Prime 1152181 := by norm_num
theorem hc11152181 : (K28Cubic.c1 : ZMod 1152181) ≠ 0 := by decide
theorem hpExp1152181 : ¬ 1152181 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1152181 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1152227 : Nat.Prime 1152227 := by norm_num
theorem hc11152227 : (K28Cubic.c1 : ZMod 1152227) ≠ 0 := by decide
theorem hpExp1152227 : ¬ 1152227 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1152227 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1152233 : Nat.Prime 1152233 := by norm_num
theorem hc11152233 : (K28Cubic.c1 : ZMod 1152233) ≠ 0 := by decide
theorem hpExp1152233 : ¬ 1152233 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1152233 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1152287 : Nat.Prime 1152287 := by norm_num
theorem hc11152287 : (K28Cubic.c1 : ZMod 1152287) ≠ 0 := by decide
theorem hpExp1152287 : ¬ 1152287 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1152287 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1152317 : Nat.Prime 1152317 := by norm_num
theorem hc11152317 : (K28Cubic.c1 : ZMod 1152317) ≠ 0 := by decide
theorem hpExp1152317 : ¬ 1152317 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1152317 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1152337 : Nat.Prime 1152337 := by norm_num
theorem hc11152337 : (K28Cubic.c1 : ZMod 1152337) ≠ 0 := by decide
theorem hpExp1152337 : ¬ 1152337 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1152337 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1152343 : Nat.Prime 1152343 := by norm_num
theorem hc11152343 : (K28Cubic.c1 : ZMod 1152343) ≠ 0 := by decide
theorem hpExp1152343 : ¬ 1152343 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1152343 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1152367 : Nat.Prime 1152367 := by norm_num
theorem hc11152367 : (K28Cubic.c1 : ZMod 1152367) ≠ 0 := by decide
theorem hpExp1152367 : ¬ 1152367 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1152367 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block89088

/-- Raw-root certificates 89088 through 89343; original columns are stored explicitly. -/
def cert89088 : Fin 256 → RootCert := ![
  { original := ⟨89105, by norm_num⟩, p := 1149209, hp := Block89088.hp1149209, r := 207273, t := 31688, hrt := by decide, hc1 := Block89088.hc11149209, hpExp := Block89088.hpExp1149209, ht := by decide },
  { original := ⟨89106, by norm_num⟩, p := 1149209, hp := Block89088.hp1149209, r := 316260, t := 203606, hrt := by decide, hc1 := Block89088.hc11149209, hpExp := Block89088.hpExp1149209, ht := by decide },
  { original := ⟨89107, by norm_num⟩, p := 1149229, hp := Block89088.hp1149229, r := 1009418, t := 284969, hrt := by decide, hc1 := Block89088.hc11149229, hpExp := Block89088.hpExp1149229, ht := by decide },
  { original := ⟨89108, by norm_num⟩, p := 1149259, hp := Block89088.hp1149259, r := 491011, t := 1061705, hrt := by decide, hc1 := Block89088.hc11149259, hpExp := Block89088.hpExp1149259, ht := by decide },
  { original := ⟨89109, by norm_num⟩, p := 1149259, hp := Block89088.hp1149259, r := 565417, t := 52018, hrt := by decide, hc1 := Block89088.hc11149259, hpExp := Block89088.hpExp1149259, ht := by decide },
  { original := ⟨89110, by norm_num⟩, p := 1149259, hp := Block89088.hp1149259, r := 829346, t := 35536, hrt := by decide, hc1 := Block89088.hc11149259, hpExp := Block89088.hpExp1149259, ht := by decide },
  { original := ⟨89111, by norm_num⟩, p := 1149307, hp := Block89088.hp1149307, r := 347963, t := 1009270, hrt := by decide, hc1 := Block89088.hc11149307, hpExp := Block89088.hpExp1149307, ht := by decide },
  { original := ⟨89112, by norm_num⟩, p := 1149341, hp := Block89088.hp1149341, r := 327280, t := 532877, hrt := by decide, hc1 := Block89088.hc11149341, hpExp := Block89088.hpExp1149341, ht := by decide },
  { original := ⟨89113, by norm_num⟩, p := 1149341, hp := Block89088.hp1149341, r := 832283, t := 620833, hrt := by decide, hc1 := Block89088.hc11149341, hpExp := Block89088.hpExp1149341, ht := by decide },
  { original := ⟨89114, by norm_num⟩, p := 1149341, hp := Block89088.hp1149341, r := 933080, t := 1144972, hrt := by decide, hc1 := Block89088.hc11149341, hpExp := Block89088.hpExp1149341, ht := by decide },
  { original := ⟨89115, by norm_num⟩, p := 1149349, hp := Block89088.hp1149349, r := 549277, t := 1144595, hrt := by decide, hc1 := Block89088.hc11149349, hpExp := Block89088.hpExp1149349, ht := by decide },
  { original := ⟨89116, by norm_num⟩, p := 1149361, hp := Block89088.hp1149361, r := 249638, t := 755903, hrt := by decide, hc1 := Block89088.hc11149361, hpExp := Block89088.hpExp1149361, ht := by decide },
  { original := ⟨89117, by norm_num⟩, p := 1149361, hp := Block89088.hp1149361, r := 375749, t := 1005920, hrt := by decide, hc1 := Block89088.hc11149361, hpExp := Block89088.hpExp1149361, ht := by decide },
  { original := ⟨89118, by norm_num⟩, p := 1149361, hp := Block89088.hp1149361, r := 576123, t := 536899, hrt := by decide, hc1 := Block89088.hc11149361, hpExp := Block89088.hpExp1149361, ht := by decide },
  { original := ⟨89119, by norm_num⟩, p := 1149373, hp := Block89088.hp1149373, r := 461773, t := 949472, hrt := by decide, hc1 := Block89088.hc11149373, hpExp := Block89088.hpExp1149373, ht := by decide },
  { original := ⟨89120, by norm_num⟩, p := 1149403, hp := Block89088.hp1149403, r := 357939, t := 502780, hrt := by decide, hc1 := Block89088.hc11149403, hpExp := Block89088.hpExp1149403, ht := by decide },
  { original := ⟨89121, by norm_num⟩, p := 1149403, hp := Block89088.hp1149403, r := 373363, t := 533158, hrt := by decide, hc1 := Block89088.hc11149403, hpExp := Block89088.hpExp1149403, ht := by decide },
  { original := ⟨89122, by norm_num⟩, p := 1149403, hp := Block89088.hp1149403, r := 864789, t := 113465, hrt := by decide, hc1 := Block89088.hc11149403, hpExp := Block89088.hpExp1149403, ht := by decide },
  { original := ⟨89123, by norm_num⟩, p := 1149409, hp := Block89088.hp1149409, r := 989602, t := 605005, hrt := by decide, hc1 := Block89088.hc11149409, hpExp := Block89088.hpExp1149409, ht := by decide },
  { original := ⟨89124, by norm_num⟩, p := 1149413, hp := Block89088.hp1149413, r := 75700, t := 988441, hrt := by decide, hc1 := Block89088.hc11149413, hpExp := Block89088.hpExp1149413, ht := by decide },
  { original := ⟨89125, by norm_num⟩, p := 1149427, hp := Block89088.hp1149427, r := 513720, t := 144704, hrt := by decide, hc1 := Block89088.hc11149427, hpExp := Block89088.hpExp1149427, ht := by decide },
  { original := ⟨89126, by norm_num⟩, p := 1149457, hp := Block89088.hp1149457, r := 656167, t := 721934, hrt := by decide, hc1 := Block89088.hc11149457, hpExp := Block89088.hpExp1149457, ht := by decide },
  { original := ⟨89127, by norm_num⟩, p := 1149469, hp := Block89088.hp1149469, r := 92980, t := 893273, hrt := by decide, hc1 := Block89088.hc11149469, hpExp := Block89088.hpExp1149469, ht := by decide },
  { original := ⟨89128, by norm_num⟩, p := 1149469, hp := Block89088.hp1149469, r := 427329, t := 403445, hrt := by decide, hc1 := Block89088.hc11149469, hpExp := Block89088.hpExp1149469, ht := by decide },
  { original := ⟨89129, by norm_num⟩, p := 1149469, hp := Block89088.hp1149469, r := 455789, t := 1002220, hrt := by decide, hc1 := Block89088.hc11149469, hpExp := Block89088.hpExp1149469, ht := by decide },
  { original := ⟨89130, by norm_num⟩, p := 1149487, hp := Block89088.hp1149487, r := 787683, t := 270733, hrt := by decide, hc1 := Block89088.hc11149487, hpExp := Block89088.hpExp1149487, ht := by decide },
  { original := ⟨89131, by norm_num⟩, p := 1149493, hp := Block89088.hp1149493, r := 940533, t := 496262, hrt := by decide, hc1 := Block89088.hc11149493, hpExp := Block89088.hpExp1149493, ht := by decide },
  { original := ⟨89132, by norm_num⟩, p := 1149503, hp := Block89088.hp1149503, r := 1074896, t := 142558, hrt := by decide, hc1 := Block89088.hc11149503, hpExp := Block89088.hpExp1149503, ht := by decide },
  { original := ⟨89133, by norm_num⟩, p := 1149509, hp := Block89088.hp1149509, r := 405807, t := 558723, hrt := by decide, hc1 := Block89088.hc11149509, hpExp := Block89088.hpExp1149509, ht := by decide },
  { original := ⟨89134, by norm_num⟩, p := 1149509, hp := Block89088.hp1149509, r := 859826, t := 941005, hrt := by decide, hc1 := Block89088.hc11149509, hpExp := Block89088.hpExp1149509, ht := by decide },
  { original := ⟨89135, by norm_num⟩, p := 1149509, hp := Block89088.hp1149509, r := 967987, t := 799290, hrt := by decide, hc1 := Block89088.hc11149509, hpExp := Block89088.hpExp1149509, ht := by decide },
  { original := ⟨89136, by norm_num⟩, p := 1149521, hp := Block89088.hp1149521, r := 1084995, t := 468224, hrt := by decide, hc1 := Block89088.hc11149521, hpExp := Block89088.hpExp1149521, ht := by decide },
  { original := ⟨89137, by norm_num⟩, p := 1149527, hp := Block89088.hp1149527, r := 311037, t := 4701, hrt := by decide, hc1 := Block89088.hc11149527, hpExp := Block89088.hpExp1149527, ht := by decide },
  { original := ⟨89138, by norm_num⟩, p := 1149539, hp := Block89088.hp1149539, r := 80182, t := 567184, hrt := by decide, hc1 := Block89088.hc11149539, hpExp := Block89088.hpExp1149539, ht := by decide },
  { original := ⟨89139, by norm_num⟩, p := 1149539, hp := Block89088.hp1149539, r := 258322, t := 641636, hrt := by decide, hc1 := Block89088.hc11149539, hpExp := Block89088.hpExp1149539, ht := by decide },
  { original := ⟨89140, by norm_num⟩, p := 1149539, hp := Block89088.hp1149539, r := 722099, t := 1090258, hrt := by decide, hc1 := Block89088.hc11149539, hpExp := Block89088.hpExp1149539, ht := by decide },
  { original := ⟨89141, by norm_num⟩, p := 1149569, hp := Block89088.hp1149569, r := 95133, t := 73308, hrt := by decide, hc1 := Block89088.hc11149569, hpExp := Block89088.hpExp1149569, ht := by decide },
  { original := ⟨89142, by norm_num⟩, p := 1149569, hp := Block89088.hp1149569, r := 338918, t := 192271, hrt := by decide, hc1 := Block89088.hc11149569, hpExp := Block89088.hpExp1149569, ht := by decide },
  { original := ⟨89143, by norm_num⟩, p := 1149569, hp := Block89088.hp1149569, r := 438888, t := 883990, hrt := by decide, hc1 := Block89088.hc11149569, hpExp := Block89088.hpExp1149569, ht := by decide },
  { original := ⟨89144, by norm_num⟩, p := 1149581, hp := Block89088.hp1149581, r := 486176, t := 106437, hrt := by decide, hc1 := Block89088.hc11149581, hpExp := Block89088.hpExp1149581, ht := by decide },
  { original := ⟨89145, by norm_num⟩, p := 1149587, hp := Block89088.hp1149587, r := 550420, t := 952323, hrt := by decide, hc1 := Block89088.hc11149587, hpExp := Block89088.hpExp1149587, ht := by decide },
  { original := ⟨89146, by norm_num⟩, p := 1149593, hp := Block89088.hp1149593, r := 860414, t := 1084601, hrt := by decide, hc1 := Block89088.hc11149593, hpExp := Block89088.hpExp1149593, ht := by decide },
  { original := ⟨89147, by norm_num⟩, p := 1149637, hp := Block89088.hp1149637, r := 3855, t := 231965, hrt := by decide, hc1 := Block89088.hc11149637, hpExp := Block89088.hpExp1149637, ht := by decide },
  { original := ⟨89148, by norm_num⟩, p := 1149679, hp := Block89088.hp1149679, r := 227092, t := 798786, hrt := by decide, hc1 := Block89088.hc11149679, hpExp := Block89088.hpExp1149679, ht := by decide },
  { original := ⟨89149, by norm_num⟩, p := 1149679, hp := Block89088.hp1149679, r := 441022, t := 879260, hrt := by decide, hc1 := Block89088.hc11149679, hpExp := Block89088.hpExp1149679, ht := by decide },
  { original := ⟨89150, by norm_num⟩, p := 1149679, hp := Block89088.hp1149679, r := 481703, t := 621312, hrt := by decide, hc1 := Block89088.hc11149679, hpExp := Block89088.hpExp1149679, ht := by decide },
  { original := ⟨89151, by norm_num⟩, p := 1149749, hp := Block89088.hp1149749, r := 453384, t := 467719, hrt := by decide, hc1 := Block89088.hc11149749, hpExp := Block89088.hpExp1149749, ht := by decide },
  { original := ⟨89152, by norm_num⟩, p := 1149773, hp := Block89088.hp1149773, r := 358102, t := 392636, hrt := by decide, hc1 := Block89088.hc11149773, hpExp := Block89088.hpExp1149773, ht := by decide },
  { original := ⟨89153, by norm_num⟩, p := 1149773, hp := Block89088.hp1149773, r := 905899, t := 423042, hrt := by decide, hc1 := Block89088.hc11149773, hpExp := Block89088.hpExp1149773, ht := by decide },
  { original := ⟨89154, by norm_num⟩, p := 1149773, hp := Block89088.hp1149773, r := 958958, t := 334095, hrt := by decide, hc1 := Block89088.hc11149773, hpExp := Block89088.hpExp1149773, ht := by decide },
  { original := ⟨89155, by norm_num⟩, p := 1149817, hp := Block89088.hp1149817, r := 749040, t := 389024, hrt := by decide, hc1 := Block89088.hc11149817, hpExp := Block89088.hpExp1149817, ht := by decide },
  { original := ⟨89156, by norm_num⟩, p := 1149857, hp := Block89088.hp1149857, r := 1057757, t := 581796, hrt := by decide, hc1 := Block89088.hc11149857, hpExp := Block89088.hpExp1149857, ht := by decide },
  { original := ⟨89157, by norm_num⟩, p := 1149859, hp := Block89088.hp1149859, r := 422976, t := 749278, hrt := by decide, hc1 := Block89088.hc11149859, hpExp := Block89088.hpExp1149859, ht := by decide },
  { original := ⟨89158, by norm_num⟩, p := 1149887, hp := Block89088.hp1149887, r := 873220, t := 491743, hrt := by decide, hc1 := Block89088.hc11149887, hpExp := Block89088.hpExp1149887, ht := by decide },
  { original := ⟨89159, by norm_num⟩, p := 1149887, hp := Block89088.hp1149887, r := 1043396, t := 1148435, hrt := by decide, hc1 := Block89088.hc11149887, hpExp := Block89088.hpExp1149887, ht := by decide },
  { original := ⟨89160, by norm_num⟩, p := 1149887, hp := Block89088.hp1149887, r := 1104442, t := 659596, hrt := by decide, hc1 := Block89088.hc11149887, hpExp := Block89088.hpExp1149887, ht := by decide },
  { original := ⟨89161, by norm_num⟩, p := 1149901, hp := Block89088.hp1149901, r := 311217, t := 659260, hrt := by decide, hc1 := Block89088.hc11149901, hpExp := Block89088.hpExp1149901, ht := by decide },
  { original := ⟨89162, by norm_num⟩, p := 1149913, hp := Block89088.hp1149913, r := 176449, t := 495948, hrt := by decide, hc1 := Block89088.hc11149913, hpExp := Block89088.hpExp1149913, ht := by decide },
  { original := ⟨89163, by norm_num⟩, p := 1149917, hp := Block89088.hp1149917, r := 202805, t := 220979, hrt := by decide, hc1 := Block89088.hc11149917, hpExp := Block89088.hpExp1149917, ht := by decide },
  { original := ⟨89164, by norm_num⟩, p := 1149919, hp := Block89088.hp1149919, r := 104562, t := 427310, hrt := by decide, hc1 := Block89088.hc11149919, hpExp := Block89088.hpExp1149919, ht := by decide },
  { original := ⟨89165, by norm_num⟩, p := 1149943, hp := Block89088.hp1149943, r := 193171, t := 1045662, hrt := by decide, hc1 := Block89088.hc11149943, hpExp := Block89088.hpExp1149943, ht := by decide },
  { original := ⟨89166, by norm_num⟩, p := 1149971, hp := Block89088.hp1149971, r := 187846, t := 426140, hrt := by decide, hc1 := Block89088.hc11149971, hpExp := Block89088.hpExp1149971, ht := by decide },
  { original := ⟨89167, by norm_num⟩, p := 1149971, hp := Block89088.hp1149971, r := 200069, t := 292201, hrt := by decide, hc1 := Block89088.hc11149971, hpExp := Block89088.hpExp1149971, ht := by decide },
  { original := ⟨89168, by norm_num⟩, p := 1149971, hp := Block89088.hp1149971, r := 600012, t := 431630, hrt := by decide, hc1 := Block89088.hc11149971, hpExp := Block89088.hpExp1149971, ht := by decide },
  { original := ⟨89169, by norm_num⟩, p := 1149989, hp := Block89088.hp1149989, r := 214791, t := 7795, hrt := by decide, hc1 := Block89088.hc11149989, hpExp := Block89088.hpExp1149989, ht := by decide },
  { original := ⟨89170, by norm_num⟩, p := 1149989, hp := Block89088.hp1149989, r := 267371, t := 1011776, hrt := by decide, hc1 := Block89088.hc11149989, hpExp := Block89088.hpExp1149989, ht := by decide },
  { original := ⟨89171, by norm_num⟩, p := 1149989, hp := Block89088.hp1149989, r := 668251, t := 130418, hrt := by decide, hc1 := Block89088.hc11149989, hpExp := Block89088.hpExp1149989, ht := by decide },
  { original := ⟨89172, by norm_num⟩, p := 1150027, hp := Block89088.hp1150027, r := 491665, t := 59079, hrt := by decide, hc1 := Block89088.hc11150027, hpExp := Block89088.hpExp1150027, ht := by decide },
  { original := ⟨89173, by norm_num⟩, p := 1150031, hp := Block89088.hp1150031, r := 403299, t := 598034, hrt := by decide, hc1 := Block89088.hc11150031, hpExp := Block89088.hpExp1150031, ht := by decide },
  { original := ⟨89174, by norm_num⟩, p := 1150031, hp := Block89088.hp1150031, r := 511599, t := 1010593, hrt := by decide, hc1 := Block89088.hc11150031, hpExp := Block89088.hpExp1150031, ht := by decide },
  { original := ⟨89175, by norm_num⟩, p := 1150031, hp := Block89088.hp1150031, r := 1081948, t := 691435, hrt := by decide, hc1 := Block89088.hc11150031, hpExp := Block89088.hpExp1150031, ht := by decide },
  { original := ⟨89176, by norm_num⟩, p := 1150057, hp := Block89088.hp1150057, r := 161656, t := 669888, hrt := by decide, hc1 := Block89088.hc11150057, hpExp := Block89088.hpExp1150057, ht := by decide },
  { original := ⟨89177, by norm_num⟩, p := 1150063, hp := Block89088.hp1150063, r := 1034969, t := 468199, hrt := by decide, hc1 := Block89088.hc11150063, hpExp := Block89088.hpExp1150063, ht := by decide },
  { original := ⟨89178, by norm_num⟩, p := 1150073, hp := Block89088.hp1150073, r := 2699, t := 183724, hrt := by decide, hc1 := Block89088.hc11150073, hpExp := Block89088.hpExp1150073, ht := by decide },
  { original := ⟨89179, by norm_num⟩, p := 1150117, hp := Block89088.hp1150117, r := 252817, t := 798712, hrt := by decide, hc1 := Block89088.hc11150117, hpExp := Block89088.hpExp1150117, ht := by decide },
  { original := ⟨89180, by norm_num⟩, p := 1150117, hp := Block89088.hp1150117, r := 368044, t := 28397, hrt := by decide, hc1 := Block89088.hc11150117, hpExp := Block89088.hpExp1150117, ht := by decide },
  { original := ⟨89181, by norm_num⟩, p := 1150117, hp := Block89088.hp1150117, r := 884877, t := 323008, hrt := by decide, hc1 := Block89088.hc11150117, hpExp := Block89088.hpExp1150117, ht := by decide },
  { original := ⟨89182, by norm_num⟩, p := 1150141, hp := Block89088.hp1150141, r := 60748, t := 1126218, hrt := by decide, hc1 := Block89088.hc11150141, hpExp := Block89088.hpExp1150141, ht := by decide },
  { original := ⟨89183, by norm_num⟩, p := 1150151, hp := Block89088.hp1150151, r := 548624, t := 39209, hrt := by decide, hc1 := Block89088.hc11150151, hpExp := Block89088.hpExp1150151, ht := by decide },
  { original := ⟨89184, by norm_num⟩, p := 1150151, hp := Block89088.hp1150151, r := 764038, t := 191524, hrt := by decide, hc1 := Block89088.hc11150151, hpExp := Block89088.hpExp1150151, ht := by decide },
  { original := ⟨89185, by norm_num⟩, p := 1150151, hp := Block89088.hp1150151, r := 1129080, t := 919418, hrt := by decide, hc1 := Block89088.hc11150151, hpExp := Block89088.hpExp1150151, ht := by decide },
  { original := ⟨89186, by norm_num⟩, p := 1150159, hp := Block89088.hp1150159, r := 1107180, t := 1004613, hrt := by decide, hc1 := Block89088.hc11150159, hpExp := Block89088.hpExp1150159, ht := by decide },
  { original := ⟨89187, by norm_num⟩, p := 1150183, hp := Block89088.hp1150183, r := 557876, t := 1006631, hrt := by decide, hc1 := Block89088.hc11150183, hpExp := Block89088.hpExp1150183, ht := by decide },
  { original := ⟨89188, by norm_num⟩, p := 1150211, hp := Block89088.hp1150211, r := 372568, t := 964650, hrt := by decide, hc1 := Block89088.hc11150211, hpExp := Block89088.hpExp1150211, ht := by decide },
  { original := ⟨89189, by norm_num⟩, p := 1150229, hp := Block89088.hp1150229, r := 661400, t := 229226, hrt := by decide, hc1 := Block89088.hc11150229, hpExp := Block89088.hpExp1150229, ht := by decide },
  { original := ⟨89190, by norm_num⟩, p := 1150229, hp := Block89088.hp1150229, r := 809058, t := 1015865, hrt := by decide, hc1 := Block89088.hc11150229, hpExp := Block89088.hpExp1150229, ht := by decide },
  { original := ⟨89191, by norm_num⟩, p := 1150229, hp := Block89088.hp1150229, r := 1015583, t := 1055367, hrt := by decide, hc1 := Block89088.hc11150229, hpExp := Block89088.hpExp1150229, ht := by decide },
  { original := ⟨89192, by norm_num⟩, p := 1150249, hp := Block89088.hp1150249, r := 363519, t := 849766, hrt := by decide, hc1 := Block89088.hc11150249, hpExp := Block89088.hpExp1150249, ht := by decide },
  { original := ⟨89193, by norm_num⟩, p := 1150249, hp := Block89088.hp1150249, r := 844659, t := 479446, hrt := by decide, hc1 := Block89088.hc11150249, hpExp := Block89088.hpExp1150249, ht := by decide },
  { original := ⟨89194, by norm_num⟩, p := 1150249, hp := Block89088.hp1150249, r := 1097207, t := 971286, hrt := by decide, hc1 := Block89088.hc11150249, hpExp := Block89088.hpExp1150249, ht := by decide },
  { original := ⟨89195, by norm_num⟩, p := 1150309, hp := Block89088.hp1150309, r := 603031, t := 264222, hrt := by decide, hc1 := Block89088.hc11150309, hpExp := Block89088.hpExp1150309, ht := by decide },
  { original := ⟨89196, by norm_num⟩, p := 1150351, hp := Block89088.hp1150351, r := 133091, t := 635590, hrt := by decide, hc1 := Block89088.hc11150351, hpExp := Block89088.hpExp1150351, ht := by decide },
  { original := ⟨89197, by norm_num⟩, p := 1150351, hp := Block89088.hp1150351, r := 542015, t := 579516, hrt := by decide, hc1 := Block89088.hc11150351, hpExp := Block89088.hpExp1150351, ht := by decide },
  { original := ⟨89198, by norm_num⟩, p := 1150351, hp := Block89088.hp1150351, r := 1052382, t := 1085596, hrt := by decide, hc1 := Block89088.hc11150351, hpExp := Block89088.hpExp1150351, ht := by decide },
  { original := ⟨89199, by norm_num⟩, p := 1150363, hp := Block89088.hp1150363, r := 527977, t := 962287, hrt := by decide, hc1 := Block89088.hc11150363, hpExp := Block89088.hpExp1150363, ht := by decide },
  { original := ⟨89200, by norm_num⟩, p := 1150397, hp := Block89088.hp1150397, r := 457932, t := 248078, hrt := by decide, hc1 := Block89088.hc11150397, hpExp := Block89088.hpExp1150397, ht := by decide },
  { original := ⟨89201, by norm_num⟩, p := 1150411, hp := Block89088.hp1150411, r := 107468, t := 852602, hrt := by decide, hc1 := Block89088.hc11150411, hpExp := Block89088.hpExp1150411, ht := by decide },
  { original := ⟨89202, by norm_num⟩, p := 1150411, hp := Block89088.hp1150411, r := 860380, t := 604930, hrt := by decide, hc1 := Block89088.hc11150411, hpExp := Block89088.hpExp1150411, ht := by decide },
  { original := ⟨89203, by norm_num⟩, p := 1150411, hp := Block89088.hp1150411, r := 1072336, t := 843290, hrt := by decide, hc1 := Block89088.hc11150411, hpExp := Block89088.hpExp1150411, ht := by decide },
  { original := ⟨89204, by norm_num⟩, p := 1150417, hp := Block89088.hp1150417, r := 552228, t := 31521, hrt := by decide, hc1 := Block89088.hc11150417, hpExp := Block89088.hpExp1150417, ht := by decide },
  { original := ⟨89205, by norm_num⟩, p := 1150421, hp := Block89088.hp1150421, r := 772280, t := 942440, hrt := by decide, hc1 := Block89088.hc11150421, hpExp := Block89088.hpExp1150421, ht := by decide },
  { original := ⟨89206, by norm_num⟩, p := 1150421, hp := Block89088.hp1150421, r := 1037834, t := 163264, hrt := by decide, hc1 := Block89088.hc11150421, hpExp := Block89088.hpExp1150421, ht := by decide },
  { original := ⟨89207, by norm_num⟩, p := 1150421, hp := Block89088.hp1150421, r := 1060203, t := 44717, hrt := by decide, hc1 := Block89088.hc11150421, hpExp := Block89088.hpExp1150421, ht := by decide },
  { original := ⟨89208, by norm_num⟩, p := 1150423, hp := Block89088.hp1150423, r := 35179, t := 219374, hrt := by decide, hc1 := Block89088.hc11150423, hpExp := Block89088.hpExp1150423, ht := by decide },
  { original := ⟨89209, by norm_num⟩, p := 1150447, hp := Block89088.hp1150447, r := 170349, t := 147596, hrt := by decide, hc1 := Block89088.hc11150447, hpExp := Block89088.hpExp1150447, ht := by decide },
  { original := ⟨89210, by norm_num⟩, p := 1150447, hp := Block89088.hp1150447, r := 768766, t := 127882, hrt := by decide, hc1 := Block89088.hc11150447, hpExp := Block89088.hpExp1150447, ht := by decide },
  { original := ⟨89211, by norm_num⟩, p := 1150447, hp := Block89088.hp1150447, r := 906016, t := 874969, hrt := by decide, hc1 := Block89088.hc11150447, hpExp := Block89088.hpExp1150447, ht := by decide },
  { original := ⟨89212, by norm_num⟩, p := 1150489, hp := Block89088.hp1150489, r := 587790, t := 712232, hrt := by decide, hc1 := Block89088.hc11150489, hpExp := Block89088.hpExp1150489, ht := by decide },
  { original := ⟨89213, by norm_num⟩, p := 1150519, hp := Block89088.hp1150519, r := 994429, t := 1102013, hrt := by decide, hc1 := Block89088.hc11150519, hpExp := Block89088.hpExp1150519, ht := by decide },
  { original := ⟨89214, by norm_num⟩, p := 1150531, hp := Block89088.hp1150531, r := 598643, t := 232184, hrt := by decide, hc1 := Block89088.hc11150531, hpExp := Block89088.hpExp1150531, ht := by decide },
  { original := ⟨89215, by norm_num⟩, p := 1150537, hp := Block89088.hp1150537, r := 74267, t := 41983, hrt := by decide, hc1 := Block89088.hc11150537, hpExp := Block89088.hpExp1150537, ht := by decide },
  { original := ⟨89216, by norm_num⟩, p := 1150547, hp := Block89088.hp1150547, r := 544446, t := 614465, hrt := by decide, hc1 := Block89088.hc11150547, hpExp := Block89088.hpExp1150547, ht := by decide },
  { original := ⟨89217, by norm_num⟩, p := 1150561, hp := Block89088.hp1150561, r := 275146, t := 532370, hrt := by decide, hc1 := Block89088.hc11150561, hpExp := Block89088.hpExp1150561, ht := by decide },
  { original := ⟨89218, by norm_num⟩, p := 1150579, hp := Block89088.hp1150579, r := 579018, t := 668079, hrt := by decide, hc1 := Block89088.hc11150579, hpExp := Block89088.hpExp1150579, ht := by decide },
  { original := ⟨89219, by norm_num⟩, p := 1150609, hp := Block89088.hp1150609, r := 1040949, t := 411516, hrt := by decide, hc1 := Block89088.hc11150609, hpExp := Block89088.hpExp1150609, ht := by decide },
  { original := ⟨89220, by norm_num⟩, p := 1150631, hp := Block89088.hp1150631, r := 74428, t := 100548, hrt := by decide, hc1 := Block89088.hc11150631, hpExp := Block89088.hpExp1150631, ht := by decide },
  { original := ⟨89221, by norm_num⟩, p := 1150631, hp := Block89088.hp1150631, r := 91286, t := 1143927, hrt := by decide, hc1 := Block89088.hc11150631, hpExp := Block89088.hpExp1150631, ht := by decide },
  { original := ⟨89222, by norm_num⟩, p := 1150631, hp := Block89088.hp1150631, r := 950544, t := 1056787, hrt := by decide, hc1 := Block89088.hc11150631, hpExp := Block89088.hpExp1150631, ht := by decide },
  { original := ⟨89223, by norm_num⟩, p := 1150651, hp := Block89088.hp1150651, r := 41784, t := 517696, hrt := by decide, hc1 := Block89088.hc11150651, hpExp := Block89088.hpExp1150651, ht := by decide },
  { original := ⟨89224, by norm_num⟩, p := 1150687, hp := Block89088.hp1150687, r := 86569, t := 543876, hrt := by decide, hc1 := Block89088.hc11150687, hpExp := Block89088.hpExp1150687, ht := by decide },
  { original := ⟨89225, by norm_num⟩, p := 1150703, hp := Block89088.hp1150703, r := 490681, t := 1089948, hrt := by decide, hc1 := Block89088.hc11150703, hpExp := Block89088.hpExp1150703, ht := by decide },
  { original := ⟨89226, by norm_num⟩, p := 1150729, hp := Block89088.hp1150729, r := 559604, t := 893478, hrt := by decide, hc1 := Block89088.hc11150729, hpExp := Block89088.hpExp1150729, ht := by decide },
  { original := ⟨89227, by norm_num⟩, p := 1150729, hp := Block89088.hp1150729, r := 878486, t := 467232, hrt := by decide, hc1 := Block89088.hc11150729, hpExp := Block89088.hpExp1150729, ht := by decide },
  { original := ⟨89228, by norm_num⟩, p := 1150729, hp := Block89088.hp1150729, r := 913173, t := 940748, hrt := by decide, hc1 := Block89088.hc11150729, hpExp := Block89088.hpExp1150729, ht := by decide },
  { original := ⟨89229, by norm_num⟩, p := 1150739, hp := Block89088.hp1150739, r := 893392, t := 465968, hrt := by decide, hc1 := Block89088.hc11150739, hpExp := Block89088.hpExp1150739, ht := by decide },
  { original := ⟨89230, by norm_num⟩, p := 1150741, hp := Block89088.hp1150741, r := 328376, t := 580925, hrt := by decide, hc1 := Block89088.hc11150741, hpExp := Block89088.hpExp1150741, ht := by decide },
  { original := ⟨89231, by norm_num⟩, p := 1150741, hp := Block89088.hp1150741, r := 492543, t := 529434, hrt := by decide, hc1 := Block89088.hc11150741, hpExp := Block89088.hpExp1150741, ht := by decide },
  { original := ⟨89232, by norm_num⟩, p := 1150741, hp := Block89088.hp1150741, r := 933949, t := 40382, hrt := by decide, hc1 := Block89088.hc11150741, hpExp := Block89088.hpExp1150741, ht := by decide },
  { original := ⟨89233, by norm_num⟩, p := 1150757, hp := Block89088.hp1150757, r := 175002, t := 1029201, hrt := by decide, hc1 := Block89088.hc11150757, hpExp := Block89088.hpExp1150757, ht := by decide },
  { original := ⟨89234, by norm_num⟩, p := 1150757, hp := Block89088.hp1150757, r := 284131, t := 708161, hrt := by decide, hc1 := Block89088.hc11150757, hpExp := Block89088.hpExp1150757, ht := by decide },
  { original := ⟨89235, by norm_num⟩, p := 1150757, hp := Block89088.hp1150757, r := 335904, t := 564152, hrt := by decide, hc1 := Block89088.hc11150757, hpExp := Block89088.hpExp1150757, ht := by decide },
  { original := ⟨89236, by norm_num⟩, p := 1150763, hp := Block89088.hp1150763, r := 9390, t := 325641, hrt := by decide, hc1 := Block89088.hc11150763, hpExp := Block89088.hpExp1150763, ht := by decide },
  { original := ⟨89237, by norm_num⟩, p := 1150769, hp := Block89088.hp1150769, r := 555446, t := 443002, hrt := by decide, hc1 := Block89088.hc11150769, hpExp := Block89088.hpExp1150769, ht := by decide },
  { original := ⟨89238, by norm_num⟩, p := 1150777, hp := Block89088.hp1150777, r := 461378, t := 737701, hrt := by decide, hc1 := Block89088.hc11150777, hpExp := Block89088.hpExp1150777, ht := by decide },
  { original := ⟨89239, by norm_num⟩, p := 1150777, hp := Block89088.hp1150777, r := 586665, t := 543219, hrt := by decide, hc1 := Block89088.hc11150777, hpExp := Block89088.hpExp1150777, ht := by decide },
  { original := ⟨89240, by norm_num⟩, p := 1150777, hp := Block89088.hp1150777, r := 1049634, t := 1020634, hrt := by decide, hc1 := Block89088.hc11150777, hpExp := Block89088.hpExp1150777, ht := by decide },
  { original := ⟨89241, by norm_num⟩, p := 1150823, hp := Block89088.hp1150823, r := 738649, t := 326443, hrt := by decide, hc1 := Block89088.hc11150823, hpExp := Block89088.hpExp1150823, ht := by decide },
  { original := ⟨89242, by norm_num⟩, p := 1150847, hp := Block89088.hp1150847, r := 1029996, t := 408366, hrt := by decide, hc1 := Block89088.hc11150847, hpExp := Block89088.hpExp1150847, ht := by decide },
  { original := ⟨89243, by norm_num⟩, p := 1150861, hp := Block89088.hp1150861, r := 483791, t := 1101113, hrt := by decide, hc1 := Block89088.hc11150861, hpExp := Block89088.hpExp1150861, ht := by decide },
  { original := ⟨89244, by norm_num⟩, p := 1150867, hp := Block89088.hp1150867, r := 1095923, t := 707851, hrt := by decide, hc1 := Block89088.hc11150867, hpExp := Block89088.hpExp1150867, ht := by decide },
  { original := ⟨89245, by norm_num⟩, p := 1150871, hp := Block89088.hp1150871, r := 46266, t := 792062, hrt := by decide, hc1 := Block89088.hc11150871, hpExp := Block89088.hpExp1150871, ht := by decide },
  { original := ⟨89246, by norm_num⟩, p := 1150879, hp := Block89088.hp1150879, r := 988217, t := 573925, hrt := by decide, hc1 := Block89088.hc11150879, hpExp := Block89088.hpExp1150879, ht := by decide },
  { original := ⟨89247, by norm_num⟩, p := 1150921, hp := Block89088.hp1150921, r := 118194, t := 364414, hrt := by decide, hc1 := Block89088.hc11150921, hpExp := Block89088.hpExp1150921, ht := by decide },
  { original := ⟨89248, by norm_num⟩, p := 1150939, hp := Block89088.hp1150939, r := 73008, t := 553335, hrt := by decide, hc1 := Block89088.hc11150939, hpExp := Block89088.hpExp1150939, ht := by decide },
  { original := ⟨89249, by norm_num⟩, p := 1150939, hp := Block89088.hp1150939, r := 694194, t := 388755, hrt := by decide, hc1 := Block89088.hc11150939, hpExp := Block89088.hpExp1150939, ht := by decide },
  { original := ⟨89250, by norm_num⟩, p := 1150939, hp := Block89088.hp1150939, r := 1149416, t := 208849, hrt := by decide, hc1 := Block89088.hc11150939, hpExp := Block89088.hpExp1150939, ht := by decide },
  { original := ⟨89251, by norm_num⟩, p := 1150949, hp := Block89088.hp1150949, r := 965219, t := 704660, hrt := by decide, hc1 := Block89088.hc11150949, hpExp := Block89088.hpExp1150949, ht := by decide },
  { original := ⟨89252, by norm_num⟩, p := 1150957, hp := Block89088.hp1150957, r := 777854, t := 55112, hrt := by decide, hc1 := Block89088.hc11150957, hpExp := Block89088.hpExp1150957, ht := by decide },
  { original := ⟨89253, by norm_num⟩, p := 1150973, hp := Block89088.hp1150973, r := 839231, t := 1112123, hrt := by decide, hc1 := Block89088.hc11150973, hpExp := Block89088.hpExp1150973, ht := by decide },
  { original := ⟨89254, by norm_num⟩, p := 1150987, hp := Block89088.hp1150987, r := 110636, t := 450472, hrt := by decide, hc1 := Block89088.hc11150987, hpExp := Block89088.hpExp1150987, ht := by decide },
  { original := ⟨89255, by norm_num⟩, p := 1151021, hp := Block89088.hp1151021, r := 586529, t := 882685, hrt := by decide, hc1 := Block89088.hc11151021, hpExp := Block89088.hpExp1151021, ht := by decide },
  { original := ⟨89256, by norm_num⟩, p := 1151021, hp := Block89088.hp1151021, r := 650757, t := 605946, hrt := by decide, hc1 := Block89088.hc11151021, hpExp := Block89088.hpExp1151021, ht := by decide },
  { original := ⟨89257, by norm_num⟩, p := 1151021, hp := Block89088.hp1151021, r := 1050589, t := 813411, hrt := by decide, hc1 := Block89088.hc11151021, hpExp := Block89088.hpExp1151021, ht := by decide },
  { original := ⟨89258, by norm_num⟩, p := 1151041, hp := Block89088.hp1151041, r := 884751, t := 144615, hrt := by decide, hc1 := Block89088.hc11151041, hpExp := Block89088.hpExp1151041, ht := by decide },
  { original := ⟨89259, by norm_num⟩, p := 1151047, hp := Block89088.hp1151047, r := 65750, t := 552311, hrt := by decide, hc1 := Block89088.hc11151047, hpExp := Block89088.hpExp1151047, ht := by decide },
  { original := ⟨89260, by norm_num⟩, p := 1151063, hp := Block89088.hp1151063, r := 461694, t := 1124617, hrt := by decide, hc1 := Block89088.hc11151063, hpExp := Block89088.hpExp1151063, ht := by decide },
  { original := ⟨89261, by norm_num⟩, p := 1151069, hp := Block89088.hp1151069, r := 448523, t := 508324, hrt := by decide, hc1 := Block89088.hc11151069, hpExp := Block89088.hpExp1151069, ht := by decide },
  { original := ⟨89262, by norm_num⟩, p := 1151089, hp := Block89088.hp1151089, r := 443407, t := 45845, hrt := by decide, hc1 := Block89088.hc11151089, hpExp := Block89088.hpExp1151089, ht := by decide },
  { original := ⟨89263, by norm_num⟩, p := 1151113, hp := Block89088.hp1151113, r := 837073, t := 997028, hrt := by decide, hc1 := Block89088.hc11151113, hpExp := Block89088.hpExp1151113, ht := by decide },
  { original := ⟨89264, by norm_num⟩, p := 1151141, hp := Block89088.hp1151141, r := 118546, t := 490787, hrt := by decide, hc1 := Block89088.hc11151141, hpExp := Block89088.hpExp1151141, ht := by decide },
  { original := ⟨89265, by norm_num⟩, p := 1151147, hp := Block89088.hp1151147, r := 649010, t := 187196, hrt := by decide, hc1 := Block89088.hc11151147, hpExp := Block89088.hpExp1151147, ht := by decide },
  { original := ⟨89266, by norm_num⟩, p := 1151147, hp := Block89088.hp1151147, r := 875196, t := 280440, hrt := by decide, hc1 := Block89088.hc11151147, hpExp := Block89088.hpExp1151147, ht := by decide },
  { original := ⟨89267, by norm_num⟩, p := 1151147, hp := Block89088.hp1151147, r := 989422, t := 683511, hrt := by decide, hc1 := Block89088.hc11151147, hpExp := Block89088.hpExp1151147, ht := by decide },
  { original := ⟨89268, by norm_num⟩, p := 1151177, hp := Block89088.hp1151177, r := 815498, t := 621677, hrt := by decide, hc1 := Block89088.hc11151177, hpExp := Block89088.hpExp1151177, ht := by decide },
  { original := ⟨89269, by norm_num⟩, p := 1151179, hp := Block89088.hp1151179, r := 351620, t := 135212, hrt := by decide, hc1 := Block89088.hc11151179, hpExp := Block89088.hpExp1151179, ht := by decide },
  { original := ⟨89270, by norm_num⟩, p := 1151209, hp := Block89088.hp1151209, r := 234498, t := 417246, hrt := by decide, hc1 := Block89088.hc11151209, hpExp := Block89088.hpExp1151209, ht := by decide },
  { original := ⟨89271, by norm_num⟩, p := 1151221, hp := Block89088.hp1151221, r := 476989, t := 1087210, hrt := by decide, hc1 := Block89088.hc11151221, hpExp := Block89088.hpExp1151221, ht := by decide },
  { original := ⟨89272, by norm_num⟩, p := 1151237, hp := Block89088.hp1151237, r := 188052, t := 1117048, hrt := by decide, hc1 := Block89088.hc11151237, hpExp := Block89088.hpExp1151237, ht := by decide },
  { original := ⟨89273, by norm_num⟩, p := 1151287, hp := Block89088.hp1151287, r := 779263, t := 635288, hrt := by decide, hc1 := Block89088.hc11151287, hpExp := Block89088.hpExp1151287, ht := by decide },
  { original := ⟨89274, by norm_num⟩, p := 1151303, hp := Block89088.hp1151303, r := 454185, t := 836938, hrt := by decide, hc1 := Block89088.hc11151303, hpExp := Block89088.hpExp1151303, ht := by decide },
  { original := ⟨89275, by norm_num⟩, p := 1151303, hp := Block89088.hp1151303, r := 939931, t := 295703, hrt := by decide, hc1 := Block89088.hc11151303, hpExp := Block89088.hpExp1151303, ht := by decide },
  { original := ⟨89276, by norm_num⟩, p := 1151303, hp := Block89088.hp1151303, r := 1083982, t := 18662, hrt := by decide, hc1 := Block89088.hc11151303, hpExp := Block89088.hpExp1151303, ht := by decide },
  { original := ⟨89277, by norm_num⟩, p := 1151327, hp := Block89088.hp1151327, r := 975500, t := 380416, hrt := by decide, hc1 := Block89088.hc11151327, hpExp := Block89088.hpExp1151327, ht := by decide },
  { original := ⟨89278, by norm_num⟩, p := 1151333, hp := Block89088.hp1151333, r := 138050, t := 690487, hrt := by decide, hc1 := Block89088.hc11151333, hpExp := Block89088.hpExp1151333, ht := by decide },
  { original := ⟨89279, by norm_num⟩, p := 1151363, hp := Block89088.hp1151363, r := 139224, t := 385646, hrt := by decide, hc1 := Block89088.hc11151363, hpExp := Block89088.hpExp1151363, ht := by decide },
  { original := ⟨89280, by norm_num⟩, p := 1151363, hp := Block89088.hp1151363, r := 262813, t := 426197, hrt := by decide, hc1 := Block89088.hc11151363, hpExp := Block89088.hpExp1151363, ht := by decide },
  { original := ⟨89281, by norm_num⟩, p := 1151363, hp := Block89088.hp1151363, r := 904067, t := 339520, hrt := by decide, hc1 := Block89088.hc11151363, hpExp := Block89088.hpExp1151363, ht := by decide },
  { original := ⟨89282, by norm_num⟩, p := 1151383, hp := Block89088.hp1151383, r := 158147, t := 716610, hrt := by decide, hc1 := Block89088.hc11151383, hpExp := Block89088.hpExp1151383, ht := by decide },
  { original := ⟨89283, by norm_num⟩, p := 1151389, hp := Block89088.hp1151389, r := 343591, t := 678752, hrt := by decide, hc1 := Block89088.hc11151389, hpExp := Block89088.hpExp1151389, ht := by decide },
  { original := ⟨89284, by norm_num⟩, p := 1151399, hp := Block89088.hp1151399, r := 1078371, t := 494645, hrt := by decide, hc1 := Block89088.hc11151399, hpExp := Block89088.hpExp1151399, ht := by decide },
  { original := ⟨89285, by norm_num⟩, p := 1151413, hp := Block89088.hp1151413, r := 14535, t := 297635, hrt := by decide, hc1 := Block89088.hc11151413, hpExp := Block89088.hpExp1151413, ht := by decide },
  { original := ⟨89286, by norm_num⟩, p := 1151417, hp := Block89088.hp1151417, r := 761344, t := 124029, hrt := by decide, hc1 := Block89088.hc11151417, hpExp := Block89088.hpExp1151417, ht := by decide },
  { original := ⟨89287, by norm_num⟩, p := 1151431, hp := Block89088.hp1151431, r := 737692, t := 1027091, hrt := by decide, hc1 := Block89088.hc11151431, hpExp := Block89088.hpExp1151431, ht := by decide },
  { original := ⟨89288, by norm_num⟩, p := 1151441, hp := Block89088.hp1151441, r := 142769, t := 60696, hrt := by decide, hc1 := Block89088.hc11151441, hpExp := Block89088.hpExp1151441, ht := by decide },
  { original := ⟨89289, by norm_num⟩, p := 1151441, hp := Block89088.hp1151441, r := 168383, t := 770956, hrt := by decide, hc1 := Block89088.hc11151441, hpExp := Block89088.hpExp1151441, ht := by decide },
  { original := ⟨89290, by norm_num⟩, p := 1151441, hp := Block89088.hp1151441, r := 459156, t := 319789, hrt := by decide, hc1 := Block89088.hc11151441, hpExp := Block89088.hpExp1151441, ht := by decide },
  { original := ⟨89291, by norm_num⟩, p := 1151443, hp := Block89088.hp1151443, r := 100574, t := 999443, hrt := by decide, hc1 := Block89088.hc11151443, hpExp := Block89088.hpExp1151443, ht := by decide },
  { original := ⟨89292, by norm_num⟩, p := 1151443, hp := Block89088.hp1151443, r := 452042, t := 131877, hrt := by decide, hc1 := Block89088.hc11151443, hpExp := Block89088.hpExp1151443, ht := by decide },
  { original := ⟨89293, by norm_num⟩, p := 1151443, hp := Block89088.hp1151443, r := 524428, t := 20123, hrt := by decide, hc1 := Block89088.hc11151443, hpExp := Block89088.hpExp1151443, ht := by decide },
  { original := ⟨89294, by norm_num⟩, p := 1151471, hp := Block89088.hp1151471, r := 750806, t := 546809, hrt := by decide, hc1 := Block89088.hc11151471, hpExp := Block89088.hpExp1151471, ht := by decide },
  { original := ⟨89295, by norm_num⟩, p := 1151537, hp := Block89088.hp1151537, r := 90150, t := 699599, hrt := by decide, hc1 := Block89088.hc11151537, hpExp := Block89088.hpExp1151537, ht := by decide },
  { original := ⟨89296, by norm_num⟩, p := 1151569, hp := Block89088.hp1151569, r := 1132832, t := 17251, hrt := by decide, hc1 := Block89088.hc11151569, hpExp := Block89088.hpExp1151569, ht := by decide },
  { original := ⟨89297, by norm_num⟩, p := 1151581, hp := Block89088.hp1151581, r := 10854, t := 890841, hrt := by decide, hc1 := Block89088.hc11151581, hpExp := Block89088.hpExp1151581, ht := by decide },
  { original := ⟨89298, by norm_num⟩, p := 1151581, hp := Block89088.hp1151581, r := 42838, t := 905023, hrt := by decide, hc1 := Block89088.hc11151581, hpExp := Block89088.hpExp1151581, ht := by decide },
  { original := ⟨89299, by norm_num⟩, p := 1151581, hp := Block89088.hp1151581, r := 631506, t := 507298, hrt := by decide, hc1 := Block89088.hc11151581, hpExp := Block89088.hpExp1151581, ht := by decide },
  { original := ⟨89300, by norm_num⟩, p := 1151593, hp := Block89088.hp1151593, r := 406117, t := 1121731, hrt := by decide, hc1 := Block89088.hc11151593, hpExp := Block89088.hpExp1151593, ht := by decide },
  { original := ⟨89301, by norm_num⟩, p := 1151593, hp := Block89088.hp1151593, r := 721041, t := 1108497, hrt := by decide, hc1 := Block89088.hc11151593, hpExp := Block89088.hpExp1151593, ht := by decide },
  { original := ⟨89302, by norm_num⟩, p := 1151593, hp := Block89088.hp1151593, r := 727213, t := 72958, hrt := by decide, hc1 := Block89088.hc11151593, hpExp := Block89088.hpExp1151593, ht := by decide },
  { original := ⟨89303, by norm_num⟩, p := 1151599, hp := Block89088.hp1151599, r := 1083927, t := 175607, hrt := by decide, hc1 := Block89088.hc11151599, hpExp := Block89088.hpExp1151599, ht := by decide },
  { original := ⟨89304, by norm_num⟩, p := 1151603, hp := Block89088.hp1151603, r := 104522, t := 204836, hrt := by decide, hc1 := Block89088.hc11151603, hpExp := Block89088.hpExp1151603, ht := by decide },
  { original := ⟨89305, by norm_num⟩, p := 1151603, hp := Block89088.hp1151603, r := 258499, t := 210024, hrt := by decide, hc1 := Block89088.hc11151603, hpExp := Block89088.hpExp1151603, ht := by decide },
  { original := ⟨89306, by norm_num⟩, p := 1151603, hp := Block89088.hp1151603, r := 1133265, t := 736743, hrt := by decide, hc1 := Block89088.hc11151603, hpExp := Block89088.hpExp1151603, ht := by decide },
  { original := ⟨89307, by norm_num⟩, p := 1151611, hp := Block89088.hp1151611, r := 358658, t := 580803, hrt := by decide, hc1 := Block89088.hc11151611, hpExp := Block89088.hpExp1151611, ht := by decide },
  { original := ⟨89308, by norm_num⟩, p := 1151629, hp := Block89088.hp1151629, r := 240217, t := 853537, hrt := by decide, hc1 := Block89088.hc11151629, hpExp := Block89088.hpExp1151629, ht := by decide },
  { original := ⟨89309, by norm_num⟩, p := 1151629, hp := Block89088.hp1151629, r := 1056171, t := 634216, hrt := by decide, hc1 := Block89088.hc11151629, hpExp := Block89088.hpExp1151629, ht := by decide },
  { original := ⟨89310, by norm_num⟩, p := 1151629, hp := Block89088.hp1151629, r := 1088190, t := 815505, hrt := by decide, hc1 := Block89088.hc11151629, hpExp := Block89088.hpExp1151629, ht := by decide },
  { original := ⟨89311, by norm_num⟩, p := 1151639, hp := Block89088.hp1151639, r := 802797, t := 389132, hrt := by decide, hc1 := Block89088.hc11151639, hpExp := Block89088.hpExp1151639, ht := by decide },
  { original := ⟨89312, by norm_num⟩, p := 1151651, hp := Block89088.hp1151651, r := 710382, t := 279866, hrt := by decide, hc1 := Block89088.hc11151651, hpExp := Block89088.hpExp1151651, ht := by decide },
  { original := ⟨89313, by norm_num⟩, p := 1151653, hp := Block89088.hp1151653, r := 73160, t := 463633, hrt := by decide, hc1 := Block89088.hc11151653, hpExp := Block89088.hpExp1151653, ht := by decide },
  { original := ⟨89314, by norm_num⟩, p := 1151659, hp := Block89088.hp1151659, r := 712608, t := 866605, hrt := by decide, hc1 := Block89088.hc11151659, hpExp := Block89088.hpExp1151659, ht := by decide },
  { original := ⟨89315, by norm_num⟩, p := 1151671, hp := Block89088.hp1151671, r := 51019, t := 224516, hrt := by decide, hc1 := Block89088.hc11151671, hpExp := Block89088.hpExp1151671, ht := by decide },
  { original := ⟨89316, by norm_num⟩, p := 1151687, hp := Block89088.hp1151687, r := 867076, t := 1121087, hrt := by decide, hc1 := Block89088.hc11151687, hpExp := Block89088.hpExp1151687, ht := by decide },
  { original := ⟨89317, by norm_num⟩, p := 1151701, hp := Block89088.hp1151701, r := 222085, t := 988376, hrt := by decide, hc1 := Block89088.hc11151701, hpExp := Block89088.hpExp1151701, ht := by decide },
  { original := ⟨89318, by norm_num⟩, p := 1151713, hp := Block89088.hp1151713, r := 1039772, t := 589786, hrt := by decide, hc1 := Block89088.hc11151713, hpExp := Block89088.hpExp1151713, ht := by decide },
  { original := ⟨89319, by norm_num⟩, p := 1151729, hp := Block89088.hp1151729, r := 188004, t := 537948, hrt := by decide, hc1 := Block89088.hc11151729, hpExp := Block89088.hpExp1151729, ht := by decide },
  { original := ⟨89320, by norm_num⟩, p := 1151737, hp := Block89088.hp1151737, r := 202773, t := 651741, hrt := by decide, hc1 := Block89088.hc11151737, hpExp := Block89088.hpExp1151737, ht := by decide },
  { original := ⟨89321, by norm_num⟩, p := 1151747, hp := Block89088.hp1151747, r := 392819, t := 116234, hrt := by decide, hc1 := Block89088.hc11151747, hpExp := Block89088.hpExp1151747, ht := by decide },
  { original := ⟨89322, by norm_num⟩, p := 1151747, hp := Block89088.hp1151747, r := 417425, t := 276899, hrt := by decide, hc1 := Block89088.hc11151747, hpExp := Block89088.hpExp1151747, ht := by decide },
  { original := ⟨89323, by norm_num⟩, p := 1151747, hp := Block89088.hp1151747, r := 875295, t := 758614, hrt := by decide, hc1 := Block89088.hc11151747, hpExp := Block89088.hpExp1151747, ht := by decide },
  { original := ⟨89324, by norm_num⟩, p := 1151779, hp := Block89088.hp1151779, r := 193755, t := 432725, hrt := by decide, hc1 := Block89088.hc11151779, hpExp := Block89088.hpExp1151779, ht := by decide },
  { original := ⟨89325, by norm_num⟩, p := 1151807, hp := Block89088.hp1151807, r := 16393, t := 237837, hrt := by decide, hc1 := Block89088.hc11151807, hpExp := Block89088.hpExp1151807, ht := by decide },
  { original := ⟨89326, by norm_num⟩, p := 1151807, hp := Block89088.hp1151807, r := 681448, t := 404643, hrt := by decide, hc1 := Block89088.hc11151807, hpExp := Block89088.hpExp1151807, ht := by decide },
  { original := ⟨89327, by norm_num⟩, p := 1151807, hp := Block89088.hp1151807, r := 1132630, t := 509327, hrt := by decide, hc1 := Block89088.hc11151807, hpExp := Block89088.hpExp1151807, ht := by decide },
  { original := ⟨89328, by norm_num⟩, p := 1151861, hp := Block89088.hp1151861, r := 772954, t := 1883, hrt := by decide, hc1 := Block89088.hc11151861, hpExp := Block89088.hpExp1151861, ht := by decide },
  { original := ⟨89329, by norm_num⟩, p := 1151873, hp := Block89088.hp1151873, r := 413357, t := 434798, hrt := by decide, hc1 := Block89088.hc11151873, hpExp := Block89088.hpExp1151873, ht := by decide },
  { original := ⟨89330, by norm_num⟩, p := 1151881, hp := Block89088.hp1151881, r := 998170, t := 154999, hrt := by decide, hc1 := Block89088.hc11151881, hpExp := Block89088.hpExp1151881, ht := by decide },
  { original := ⟨89331, by norm_num⟩, p := 1151933, hp := Block89088.hp1151933, r := 953986, t := 917988, hrt := by decide, hc1 := Block89088.hc11151933, hpExp := Block89088.hpExp1151933, ht := by decide },
  { original := ⟨89332, by norm_num⟩, p := 1151987, hp := Block89088.hp1151987, r := 6180, t := 642056, hrt := by decide, hc1 := Block89088.hc11151987, hpExp := Block89088.hpExp1151987, ht := by decide },
  { original := ⟨89333, by norm_num⟩, p := 1151993, hp := Block89088.hp1151993, r := 1087364, t := 511773, hrt := by decide, hc1 := Block89088.hc11151993, hpExp := Block89088.hpExp1151993, ht := by decide },
  { original := ⟨89334, by norm_num⟩, p := 1151999, hp := Block89088.hp1151999, r := 447006, t := 628512, hrt := by decide, hc1 := Block89088.hc11151999, hpExp := Block89088.hpExp1151999, ht := by decide },
  { original := ⟨89335, by norm_num⟩, p := 1152029, hp := Block89088.hp1152029, r := 943120, t := 265273, hrt := by decide, hc1 := Block89088.hc11152029, hpExp := Block89088.hpExp1152029, ht := by decide },
  { original := ⟨89336, by norm_num⟩, p := 1152037, hp := Block89088.hp1152037, r := 180836, t := 969799, hrt := by decide, hc1 := Block89088.hc11152037, hpExp := Block89088.hpExp1152037, ht := by decide },
  { original := ⟨89337, by norm_num⟩, p := 1152037, hp := Block89088.hp1152037, r := 311739, t := 371466, hrt := by decide, hc1 := Block89088.hc11152037, hpExp := Block89088.hpExp1152037, ht := by decide },
  { original := ⟨89338, by norm_num⟩, p := 1152037, hp := Block89088.hp1152037, r := 336015, t := 962809, hrt := by decide, hc1 := Block89088.hc11152037, hpExp := Block89088.hpExp1152037, ht := by decide },
  { original := ⟨89339, by norm_num⟩, p := 1152071, hp := Block89088.hp1152071, r := 916611, t := 283509, hrt := by decide, hc1 := Block89088.hc11152071, hpExp := Block89088.hpExp1152071, ht := by decide },
  { original := ⟨89340, by norm_num⟩, p := 1152077, hp := Block89088.hp1152077, r := 872075, t := 65854, hrt := by decide, hc1 := Block89088.hc11152077, hpExp := Block89088.hpExp1152077, ht := by decide },
  { original := ⟨89341, by norm_num⟩, p := 1152079, hp := Block89088.hp1152079, r := 442390, t := 306944, hrt := by decide, hc1 := Block89088.hc11152079, hpExp := Block89088.hpExp1152079, ht := by decide },
  { original := ⟨89342, by norm_num⟩, p := 1152091, hp := Block89088.hp1152091, r := 30940, t := 370691, hrt := by decide, hc1 := Block89088.hc11152091, hpExp := Block89088.hpExp1152091, ht := by decide },
  { original := ⟨89343, by norm_num⟩, p := 1152091, hp := Block89088.hp1152091, r := 100178, t := 179927, hrt := by decide, hc1 := Block89088.hc11152091, hpExp := Block89088.hpExp1152091, ht := by decide },
  { original := ⟨89344, by norm_num⟩, p := 1152091, hp := Block89088.hp1152091, r := 1130818, t := 601473, hrt := by decide, hc1 := Block89088.hc11152091, hpExp := Block89088.hpExp1152091, ht := by decide },
  { original := ⟨89345, by norm_num⟩, p := 1152113, hp := Block89088.hp1152113, r := 775410, t := 285376, hrt := by decide, hc1 := Block89088.hc11152113, hpExp := Block89088.hpExp1152113, ht := by decide },
  { original := ⟨89346, by norm_num⟩, p := 1152119, hp := Block89088.hp1152119, r := 971842, t := 920112, hrt := by decide, hc1 := Block89088.hc11152119, hpExp := Block89088.hpExp1152119, ht := by decide },
  { original := ⟨89347, by norm_num⟩, p := 1152121, hp := Block89088.hp1152121, r := 355789, t := 1016841, hrt := by decide, hc1 := Block89088.hc11152121, hpExp := Block89088.hpExp1152121, ht := by decide },
  { original := ⟨89348, by norm_num⟩, p := 1152157, hp := Block89088.hp1152157, r := 416817, t := 375869, hrt := by decide, hc1 := Block89088.hc11152157, hpExp := Block89088.hpExp1152157, ht := by decide },
  { original := ⟨89349, by norm_num⟩, p := 1152157, hp := Block89088.hp1152157, r := 523389, t := 1148267, hrt := by decide, hc1 := Block89088.hc11152157, hpExp := Block89088.hpExp1152157, ht := by decide },
  { original := ⟨89350, by norm_num⟩, p := 1152157, hp := Block89088.hp1152157, r := 622657, t := 780178, hrt := by decide, hc1 := Block89088.hc11152157, hpExp := Block89088.hpExp1152157, ht := by decide },
  { original := ⟨89351, by norm_num⟩, p := 1152161, hp := Block89088.hp1152161, r := 198598, t := 685588, hrt := by decide, hc1 := Block89088.hc11152161, hpExp := Block89088.hpExp1152161, ht := by decide },
  { original := ⟨89352, by norm_num⟩, p := 1152163, hp := Block89088.hp1152163, r := 1074709, t := 64396, hrt := by decide, hc1 := Block89088.hc11152163, hpExp := Block89088.hpExp1152163, ht := by decide },
  { original := ⟨89353, by norm_num⟩, p := 1152181, hp := Block89088.hp1152181, r := 521393, t := 848178, hrt := by decide, hc1 := Block89088.hc11152181, hpExp := Block89088.hpExp1152181, ht := by decide },
  { original := ⟨89354, by norm_num⟩, p := 1152227, hp := Block89088.hp1152227, r := 13178, t := 716938, hrt := by decide, hc1 := Block89088.hc11152227, hpExp := Block89088.hpExp1152227, ht := by decide },
  { original := ⟨89355, by norm_num⟩, p := 1152233, hp := Block89088.hp1152233, r := 588878, t := 349791, hrt := by decide, hc1 := Block89088.hc11152233, hpExp := Block89088.hpExp1152233, ht := by decide },
  { original := ⟨89356, by norm_num⟩, p := 1152287, hp := Block89088.hp1152287, r := 148111, t := 663613, hrt := by decide, hc1 := Block89088.hc11152287, hpExp := Block89088.hpExp1152287, ht := by decide },
  { original := ⟨89357, by norm_num⟩, p := 1152317, hp := Block89088.hp1152317, r := 342945, t := 1143343, hrt := by decide, hc1 := Block89088.hc11152317, hpExp := Block89088.hpExp1152317, ht := by decide },
  { original := ⟨89358, by norm_num⟩, p := 1152337, hp := Block89088.hp1152337, r := 525965, t := 937187, hrt := by decide, hc1 := Block89088.hc11152337, hpExp := Block89088.hpExp1152337, ht := by decide },
  { original := ⟨89359, by norm_num⟩, p := 1152343, hp := Block89088.hp1152343, r := 429311, t := 633874, hrt := by decide, hc1 := Block89088.hc11152343, hpExp := Block89088.hpExp1152343, ht := by decide },
  { original := ⟨89360, by norm_num⟩, p := 1152367, hp := Block89088.hp1152367, r := 11398, t := 526364, hrt := by decide, hc1 := Block89088.hc11152367, hpExp := Block89088.hpExp1152367, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime89088 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert89088 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert89088_original : CertSeq 89088 cert89088 := by intro i; fin_cases i <;> rfl

theorem cert89088_rawRoot (i : Fin 256) : rawEval (cert89088 i).p (cert89088 i).r = 0 := by
  exact cert_rawRoot (cert89088 i)

@[simp] theorem prime89088_absNorm (i : Fin 256) :
    (prime89088 i).asIdeal.absNorm = (cert89088 i).p := by
  simp [prime89088]

@[simp] theorem prime89088_inertiaDeg (i : Fin 256) :
    (prime89088 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime89088]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert89088_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert89088_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime89088_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime89088_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
