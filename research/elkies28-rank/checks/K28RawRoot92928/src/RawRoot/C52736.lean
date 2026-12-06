import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block52736
theorem hp650861 : Nat.Prime 650861 := by norm_num
theorem hc1650861 : (K28Cubic.c1 : ZMod 650861) ≠ 0 := by decide
theorem hpExp650861 : ¬ 650861 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 650861 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp650863 : Nat.Prime 650863 := by norm_num
theorem hc1650863 : (K28Cubic.c1 : ZMod 650863) ≠ 0 := by decide
theorem hpExp650863 : ¬ 650863 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 650863 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp650869 : Nat.Prime 650869 := by norm_num
theorem hc1650869 : (K28Cubic.c1 : ZMod 650869) ≠ 0 := by decide
theorem hpExp650869 : ¬ 650869 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 650869 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp650911 : Nat.Prime 650911 := by norm_num
theorem hc1650911 : (K28Cubic.c1 : ZMod 650911) ≠ 0 := by decide
theorem hpExp650911 : ¬ 650911 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 650911 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp650927 : Nat.Prime 650927 := by norm_num
theorem hc1650927 : (K28Cubic.c1 : ZMod 650927) ≠ 0 := by decide
theorem hpExp650927 : ¬ 650927 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 650927 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp650953 : Nat.Prime 650953 := by norm_num
theorem hc1650953 : (K28Cubic.c1 : ZMod 650953) ≠ 0 := by decide
theorem hpExp650953 : ¬ 650953 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 650953 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp650971 : Nat.Prime 650971 := by norm_num
theorem hc1650971 : (K28Cubic.c1 : ZMod 650971) ≠ 0 := by decide
theorem hpExp650971 : ¬ 650971 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 650971 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp651019 : Nat.Prime 651019 := by norm_num
theorem hc1651019 : (K28Cubic.c1 : ZMod 651019) ≠ 0 := by decide
theorem hpExp651019 : ¬ 651019 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 651019 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp651029 : Nat.Prime 651029 := by norm_num
theorem hc1651029 : (K28Cubic.c1 : ZMod 651029) ≠ 0 := by decide
theorem hpExp651029 : ¬ 651029 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 651029 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp651067 : Nat.Prime 651067 := by norm_num
theorem hc1651067 : (K28Cubic.c1 : ZMod 651067) ≠ 0 := by decide
theorem hpExp651067 : ¬ 651067 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 651067 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp651071 : Nat.Prime 651071 := by norm_num
theorem hc1651071 : (K28Cubic.c1 : ZMod 651071) ≠ 0 := by decide
theorem hpExp651071 : ¬ 651071 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 651071 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp651097 : Nat.Prime 651097 := by norm_num
theorem hc1651097 : (K28Cubic.c1 : ZMod 651097) ≠ 0 := by decide
theorem hpExp651097 : ¬ 651097 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 651097 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp651103 : Nat.Prime 651103 := by norm_num
theorem hc1651103 : (K28Cubic.c1 : ZMod 651103) ≠ 0 := by decide
theorem hpExp651103 : ¬ 651103 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 651103 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp651127 : Nat.Prime 651127 := by norm_num
theorem hc1651127 : (K28Cubic.c1 : ZMod 651127) ≠ 0 := by decide
theorem hpExp651127 : ¬ 651127 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 651127 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp651139 : Nat.Prime 651139 := by norm_num
theorem hc1651139 : (K28Cubic.c1 : ZMod 651139) ≠ 0 := by decide
theorem hpExp651139 : ¬ 651139 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 651139 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp651143 : Nat.Prime 651143 := by norm_num
theorem hc1651143 : (K28Cubic.c1 : ZMod 651143) ≠ 0 := by decide
theorem hpExp651143 : ¬ 651143 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 651143 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp651179 : Nat.Prime 651179 := by norm_num
theorem hc1651179 : (K28Cubic.c1 : ZMod 651179) ≠ 0 := by decide
theorem hpExp651179 : ¬ 651179 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 651179 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp651191 : Nat.Prime 651191 := by norm_num
theorem hc1651191 : (K28Cubic.c1 : ZMod 651191) ≠ 0 := by decide
theorem hpExp651191 : ¬ 651191 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 651191 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp651193 : Nat.Prime 651193 := by norm_num
theorem hc1651193 : (K28Cubic.c1 : ZMod 651193) ≠ 0 := by decide
theorem hpExp651193 : ¬ 651193 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 651193 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp651221 : Nat.Prime 651221 := by norm_num
theorem hc1651221 : (K28Cubic.c1 : ZMod 651221) ≠ 0 := by decide
theorem hpExp651221 : ¬ 651221 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 651221 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp651239 : Nat.Prime 651239 := by norm_num
theorem hc1651239 : (K28Cubic.c1 : ZMod 651239) ≠ 0 := by decide
theorem hpExp651239 : ¬ 651239 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 651239 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp651251 : Nat.Prime 651251 := by norm_num
theorem hc1651251 : (K28Cubic.c1 : ZMod 651251) ≠ 0 := by decide
theorem hpExp651251 : ¬ 651251 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 651251 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp651257 : Nat.Prime 651257 := by norm_num
theorem hc1651257 : (K28Cubic.c1 : ZMod 651257) ≠ 0 := by decide
theorem hpExp651257 : ¬ 651257 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 651257 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp651271 : Nat.Prime 651271 := by norm_num
theorem hc1651271 : (K28Cubic.c1 : ZMod 651271) ≠ 0 := by decide
theorem hpExp651271 : ¬ 651271 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 651271 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp651281 : Nat.Prime 651281 := by norm_num
theorem hc1651281 : (K28Cubic.c1 : ZMod 651281) ≠ 0 := by decide
theorem hpExp651281 : ¬ 651281 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 651281 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp651293 : Nat.Prime 651293 := by norm_num
theorem hc1651293 : (K28Cubic.c1 : ZMod 651293) ≠ 0 := by decide
theorem hpExp651293 : ¬ 651293 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 651293 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp651323 : Nat.Prime 651323 := by norm_num
theorem hc1651323 : (K28Cubic.c1 : ZMod 651323) ≠ 0 := by decide
theorem hpExp651323 : ¬ 651323 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 651323 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp651347 : Nat.Prime 651347 := by norm_num
theorem hc1651347 : (K28Cubic.c1 : ZMod 651347) ≠ 0 := by decide
theorem hpExp651347 : ¬ 651347 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 651347 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp651361 : Nat.Prime 651361 := by norm_num
theorem hc1651361 : (K28Cubic.c1 : ZMod 651361) ≠ 0 := by decide
theorem hpExp651361 : ¬ 651361 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 651361 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp651437 : Nat.Prime 651437 := by norm_num
theorem hc1651437 : (K28Cubic.c1 : ZMod 651437) ≠ 0 := by decide
theorem hpExp651437 : ¬ 651437 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 651437 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp651473 : Nat.Prime 651473 := by norm_num
theorem hc1651473 : (K28Cubic.c1 : ZMod 651473) ≠ 0 := by decide
theorem hpExp651473 : ¬ 651473 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 651473 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp651481 : Nat.Prime 651481 := by norm_num
theorem hc1651481 : (K28Cubic.c1 : ZMod 651481) ≠ 0 := by decide
theorem hpExp651481 : ¬ 651481 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 651481 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp651487 : Nat.Prime 651487 := by norm_num
theorem hc1651487 : (K28Cubic.c1 : ZMod 651487) ≠ 0 := by decide
theorem hpExp651487 : ¬ 651487 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 651487 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp651509 : Nat.Prime 651509 := by norm_num
theorem hc1651509 : (K28Cubic.c1 : ZMod 651509) ≠ 0 := by decide
theorem hpExp651509 : ¬ 651509 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 651509 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp651587 : Nat.Prime 651587 := by norm_num
theorem hc1651587 : (K28Cubic.c1 : ZMod 651587) ≠ 0 := by decide
theorem hpExp651587 : ¬ 651587 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 651587 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp651617 : Nat.Prime 651617 := by norm_num
theorem hc1651617 : (K28Cubic.c1 : ZMod 651617) ≠ 0 := by decide
theorem hpExp651617 : ¬ 651617 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 651617 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp651647 : Nat.Prime 651647 := by norm_num
theorem hc1651647 : (K28Cubic.c1 : ZMod 651647) ≠ 0 := by decide
theorem hpExp651647 : ¬ 651647 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 651647 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp651649 : Nat.Prime 651649 := by norm_num
theorem hc1651649 : (K28Cubic.c1 : ZMod 651649) ≠ 0 := by decide
theorem hpExp651649 : ¬ 651649 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 651649 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp651689 : Nat.Prime 651689 := by norm_num
theorem hc1651689 : (K28Cubic.c1 : ZMod 651689) ≠ 0 := by decide
theorem hpExp651689 : ¬ 651689 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 651689 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp651697 : Nat.Prime 651697 := by norm_num
theorem hc1651697 : (K28Cubic.c1 : ZMod 651697) ≠ 0 := by decide
theorem hpExp651697 : ¬ 651697 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 651697 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp651731 : Nat.Prime 651731 := by norm_num
theorem hc1651731 : (K28Cubic.c1 : ZMod 651731) ≠ 0 := by decide
theorem hpExp651731 : ¬ 651731 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 651731 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp651733 : Nat.Prime 651733 := by norm_num
theorem hc1651733 : (K28Cubic.c1 : ZMod 651733) ≠ 0 := by decide
theorem hpExp651733 : ¬ 651733 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 651733 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp651767 : Nat.Prime 651767 := by norm_num
theorem hc1651767 : (K28Cubic.c1 : ZMod 651767) ≠ 0 := by decide
theorem hpExp651767 : ¬ 651767 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 651767 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp651793 : Nat.Prime 651793 := by norm_num
theorem hc1651793 : (K28Cubic.c1 : ZMod 651793) ≠ 0 := by decide
theorem hpExp651793 : ¬ 651793 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 651793 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp651811 : Nat.Prime 651811 := by norm_num
theorem hc1651811 : (K28Cubic.c1 : ZMod 651811) ≠ 0 := by decide
theorem hpExp651811 : ¬ 651811 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 651811 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp651821 : Nat.Prime 651821 := by norm_num
theorem hc1651821 : (K28Cubic.c1 : ZMod 651821) ≠ 0 := by decide
theorem hpExp651821 : ¬ 651821 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 651821 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp651839 : Nat.Prime 651839 := by norm_num
theorem hc1651839 : (K28Cubic.c1 : ZMod 651839) ≠ 0 := by decide
theorem hpExp651839 : ¬ 651839 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 651839 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp651841 : Nat.Prime 651841 := by norm_num
theorem hc1651841 : (K28Cubic.c1 : ZMod 651841) ≠ 0 := by decide
theorem hpExp651841 : ¬ 651841 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 651841 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp651853 : Nat.Prime 651853 := by norm_num
theorem hc1651853 : (K28Cubic.c1 : ZMod 651853) ≠ 0 := by decide
theorem hpExp651853 : ¬ 651853 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 651853 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp651857 : Nat.Prime 651857 := by norm_num
theorem hc1651857 : (K28Cubic.c1 : ZMod 651857) ≠ 0 := by decide
theorem hpExp651857 : ¬ 651857 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 651857 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp651863 : Nat.Prime 651863 := by norm_num
theorem hc1651863 : (K28Cubic.c1 : ZMod 651863) ≠ 0 := by decide
theorem hpExp651863 : ¬ 651863 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 651863 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp651869 : Nat.Prime 651869 := by norm_num
theorem hc1651869 : (K28Cubic.c1 : ZMod 651869) ≠ 0 := by decide
theorem hpExp651869 : ¬ 651869 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 651869 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp651877 : Nat.Prime 651877 := by norm_num
theorem hc1651877 : (K28Cubic.c1 : ZMod 651877) ≠ 0 := by decide
theorem hpExp651877 : ¬ 651877 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 651877 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp651913 : Nat.Prime 651913 := by norm_num
theorem hc1651913 : (K28Cubic.c1 : ZMod 651913) ≠ 0 := by decide
theorem hpExp651913 : ¬ 651913 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 651913 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp652033 : Nat.Prime 652033 := by norm_num
theorem hc1652033 : (K28Cubic.c1 : ZMod 652033) ≠ 0 := by decide
theorem hpExp652033 : ¬ 652033 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 652033 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp652039 : Nat.Prime 652039 := by norm_num
theorem hc1652039 : (K28Cubic.c1 : ZMod 652039) ≠ 0 := by decide
theorem hpExp652039 : ¬ 652039 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 652039 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp652063 : Nat.Prime 652063 := by norm_num
theorem hc1652063 : (K28Cubic.c1 : ZMod 652063) ≠ 0 := by decide
theorem hpExp652063 : ¬ 652063 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 652063 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp652079 : Nat.Prime 652079 := by norm_num
theorem hc1652079 : (K28Cubic.c1 : ZMod 652079) ≠ 0 := by decide
theorem hpExp652079 : ¬ 652079 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 652079 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp652081 : Nat.Prime 652081 := by norm_num
theorem hc1652081 : (K28Cubic.c1 : ZMod 652081) ≠ 0 := by decide
theorem hpExp652081 : ¬ 652081 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 652081 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp652117 : Nat.Prime 652117 := by norm_num
theorem hc1652117 : (K28Cubic.c1 : ZMod 652117) ≠ 0 := by decide
theorem hpExp652117 : ¬ 652117 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 652117 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp652121 : Nat.Prime 652121 := by norm_num
theorem hc1652121 : (K28Cubic.c1 : ZMod 652121) ≠ 0 := by decide
theorem hpExp652121 : ¬ 652121 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 652121 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp652189 : Nat.Prime 652189 := by norm_num
theorem hc1652189 : (K28Cubic.c1 : ZMod 652189) ≠ 0 := by decide
theorem hpExp652189 : ¬ 652189 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 652189 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp652207 : Nat.Prime 652207 := by norm_num
theorem hc1652207 : (K28Cubic.c1 : ZMod 652207) ≠ 0 := by decide
theorem hpExp652207 : ¬ 652207 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 652207 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp652217 : Nat.Prime 652217 := by norm_num
theorem hc1652217 : (K28Cubic.c1 : ZMod 652217) ≠ 0 := by decide
theorem hpExp652217 : ¬ 652217 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 652217 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp652241 : Nat.Prime 652241 := by norm_num
theorem hc1652241 : (K28Cubic.c1 : ZMod 652241) ≠ 0 := by decide
theorem hpExp652241 : ¬ 652241 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 652241 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp652261 : Nat.Prime 652261 := by norm_num
theorem hc1652261 : (K28Cubic.c1 : ZMod 652261) ≠ 0 := by decide
theorem hpExp652261 : ¬ 652261 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 652261 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp652291 : Nat.Prime 652291 := by norm_num
theorem hc1652291 : (K28Cubic.c1 : ZMod 652291) ≠ 0 := by decide
theorem hpExp652291 : ¬ 652291 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 652291 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp652321 : Nat.Prime 652321 := by norm_num
theorem hc1652321 : (K28Cubic.c1 : ZMod 652321) ≠ 0 := by decide
theorem hpExp652321 : ¬ 652321 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 652321 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp652331 : Nat.Prime 652331 := by norm_num
theorem hc1652331 : (K28Cubic.c1 : ZMod 652331) ≠ 0 := by decide
theorem hpExp652331 : ¬ 652331 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 652331 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp652339 : Nat.Prime 652339 := by norm_num
theorem hc1652339 : (K28Cubic.c1 : ZMod 652339) ≠ 0 := by decide
theorem hpExp652339 : ¬ 652339 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 652339 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp652357 : Nat.Prime 652357 := by norm_num
theorem hc1652357 : (K28Cubic.c1 : ZMod 652357) ≠ 0 := by decide
theorem hpExp652357 : ¬ 652357 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 652357 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp652361 : Nat.Prime 652361 := by norm_num
theorem hc1652361 : (K28Cubic.c1 : ZMod 652361) ≠ 0 := by decide
theorem hpExp652361 : ¬ 652361 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 652361 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp652369 : Nat.Prime 652369 := by norm_num
theorem hc1652369 : (K28Cubic.c1 : ZMod 652369) ≠ 0 := by decide
theorem hpExp652369 : ¬ 652369 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 652369 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp652411 : Nat.Prime 652411 := by norm_num
theorem hc1652411 : (K28Cubic.c1 : ZMod 652411) ≠ 0 := by decide
theorem hpExp652411 : ¬ 652411 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 652411 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp652429 : Nat.Prime 652429 := by norm_num
theorem hc1652429 : (K28Cubic.c1 : ZMod 652429) ≠ 0 := by decide
theorem hpExp652429 : ¬ 652429 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 652429 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp652447 : Nat.Prime 652447 := by norm_num
theorem hc1652447 : (K28Cubic.c1 : ZMod 652447) ≠ 0 := by decide
theorem hpExp652447 : ¬ 652447 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 652447 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp652451 : Nat.Prime 652451 := by norm_num
theorem hc1652451 : (K28Cubic.c1 : ZMod 652451) ≠ 0 := by decide
theorem hpExp652451 : ¬ 652451 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 652451 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp652453 : Nat.Prime 652453 := by norm_num
theorem hc1652453 : (K28Cubic.c1 : ZMod 652453) ≠ 0 := by decide
theorem hpExp652453 : ¬ 652453 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 652453 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp652493 : Nat.Prime 652493 := by norm_num
theorem hc1652493 : (K28Cubic.c1 : ZMod 652493) ≠ 0 := by decide
theorem hpExp652493 : ¬ 652493 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 652493 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp652541 : Nat.Prime 652541 := by norm_num
theorem hc1652541 : (K28Cubic.c1 : ZMod 652541) ≠ 0 := by decide
theorem hpExp652541 : ¬ 652541 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 652541 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp652543 : Nat.Prime 652543 := by norm_num
theorem hc1652543 : (K28Cubic.c1 : ZMod 652543) ≠ 0 := by decide
theorem hpExp652543 : ¬ 652543 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 652543 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp652549 : Nat.Prime 652549 := by norm_num
theorem hc1652549 : (K28Cubic.c1 : ZMod 652549) ≠ 0 := by decide
theorem hpExp652549 : ¬ 652549 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 652549 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp652559 : Nat.Prime 652559 := by norm_num
theorem hc1652559 : (K28Cubic.c1 : ZMod 652559) ≠ 0 := by decide
theorem hpExp652559 : ¬ 652559 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 652559 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp652573 : Nat.Prime 652573 := by norm_num
theorem hc1652573 : (K28Cubic.c1 : ZMod 652573) ≠ 0 := by decide
theorem hpExp652573 : ¬ 652573 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 652573 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp652577 : Nat.Prime 652577 := by norm_num
theorem hc1652577 : (K28Cubic.c1 : ZMod 652577) ≠ 0 := by decide
theorem hpExp652577 : ¬ 652577 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 652577 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp652591 : Nat.Prime 652591 := by norm_num
theorem hc1652591 : (K28Cubic.c1 : ZMod 652591) ≠ 0 := by decide
theorem hpExp652591 : ¬ 652591 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 652591 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp652607 : Nat.Prime 652607 := by norm_num
theorem hc1652607 : (K28Cubic.c1 : ZMod 652607) ≠ 0 := by decide
theorem hpExp652607 : ¬ 652607 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 652607 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp652609 : Nat.Prime 652609 := by norm_num
theorem hc1652609 : (K28Cubic.c1 : ZMod 652609) ≠ 0 := by decide
theorem hpExp652609 : ¬ 652609 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 652609 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp652621 : Nat.Prime 652621 := by norm_num
theorem hc1652621 : (K28Cubic.c1 : ZMod 652621) ≠ 0 := by decide
theorem hpExp652621 : ¬ 652621 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 652621 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp652627 : Nat.Prime 652627 := by norm_num
theorem hc1652627 : (K28Cubic.c1 : ZMod 652627) ≠ 0 := by decide
theorem hpExp652627 : ¬ 652627 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 652627 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp652651 : Nat.Prime 652651 := by norm_num
theorem hc1652651 : (K28Cubic.c1 : ZMod 652651) ≠ 0 := by decide
theorem hpExp652651 : ¬ 652651 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 652651 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp652657 : Nat.Prime 652657 := by norm_num
theorem hc1652657 : (K28Cubic.c1 : ZMod 652657) ≠ 0 := by decide
theorem hpExp652657 : ¬ 652657 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 652657 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp652699 : Nat.Prime 652699 := by norm_num
theorem hc1652699 : (K28Cubic.c1 : ZMod 652699) ≠ 0 := by decide
theorem hpExp652699 : ¬ 652699 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 652699 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp652723 : Nat.Prime 652723 := by norm_num
theorem hc1652723 : (K28Cubic.c1 : ZMod 652723) ≠ 0 := by decide
theorem hpExp652723 : ¬ 652723 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 652723 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp652727 : Nat.Prime 652727 := by norm_num
theorem hc1652727 : (K28Cubic.c1 : ZMod 652727) ≠ 0 := by decide
theorem hpExp652727 : ¬ 652727 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 652727 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp652733 : Nat.Prime 652733 := by norm_num
theorem hc1652733 : (K28Cubic.c1 : ZMod 652733) ≠ 0 := by decide
theorem hpExp652733 : ¬ 652733 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 652733 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp652739 : Nat.Prime 652739 := by norm_num
theorem hc1652739 : (K28Cubic.c1 : ZMod 652739) ≠ 0 := by decide
theorem hpExp652739 : ¬ 652739 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 652739 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp652741 : Nat.Prime 652741 := by norm_num
theorem hc1652741 : (K28Cubic.c1 : ZMod 652741) ≠ 0 := by decide
theorem hpExp652741 : ¬ 652741 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 652741 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp652747 : Nat.Prime 652747 := by norm_num
theorem hc1652747 : (K28Cubic.c1 : ZMod 652747) ≠ 0 := by decide
theorem hpExp652747 : ¬ 652747 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 652747 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp652753 : Nat.Prime 652753 := by norm_num
theorem hc1652753 : (K28Cubic.c1 : ZMod 652753) ≠ 0 := by decide
theorem hpExp652753 : ¬ 652753 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 652753 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp652787 : Nat.Prime 652787 := by norm_num
theorem hc1652787 : (K28Cubic.c1 : ZMod 652787) ≠ 0 := by decide
theorem hpExp652787 : ¬ 652787 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 652787 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp652811 : Nat.Prime 652811 := by norm_num
theorem hc1652811 : (K28Cubic.c1 : ZMod 652811) ≠ 0 := by decide
theorem hpExp652811 : ¬ 652811 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 652811 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp652831 : Nat.Prime 652831 := by norm_num
theorem hc1652831 : (K28Cubic.c1 : ZMod 652831) ≠ 0 := by decide
theorem hpExp652831 : ¬ 652831 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 652831 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp652837 : Nat.Prime 652837 := by norm_num
theorem hc1652837 : (K28Cubic.c1 : ZMod 652837) ≠ 0 := by decide
theorem hpExp652837 : ¬ 652837 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 652837 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp652849 : Nat.Prime 652849 := by norm_num
theorem hc1652849 : (K28Cubic.c1 : ZMod 652849) ≠ 0 := by decide
theorem hpExp652849 : ¬ 652849 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 652849 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp652853 : Nat.Prime 652853 := by norm_num
theorem hc1652853 : (K28Cubic.c1 : ZMod 652853) ≠ 0 := by decide
theorem hpExp652853 : ¬ 652853 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 652853 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp652871 : Nat.Prime 652871 := by norm_num
theorem hc1652871 : (K28Cubic.c1 : ZMod 652871) ≠ 0 := by decide
theorem hpExp652871 : ¬ 652871 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 652871 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp652903 : Nat.Prime 652903 := by norm_num
theorem hc1652903 : (K28Cubic.c1 : ZMod 652903) ≠ 0 := by decide
theorem hpExp652903 : ¬ 652903 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 652903 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp652909 : Nat.Prime 652909 := by norm_num
theorem hc1652909 : (K28Cubic.c1 : ZMod 652909) ≠ 0 := by decide
theorem hpExp652909 : ¬ 652909 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 652909 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp652913 : Nat.Prime 652913 := by norm_num
theorem hc1652913 : (K28Cubic.c1 : ZMod 652913) ≠ 0 := by decide
theorem hpExp652913 : ¬ 652913 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 652913 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp652931 : Nat.Prime 652931 := by norm_num
theorem hc1652931 : (K28Cubic.c1 : ZMod 652931) ≠ 0 := by decide
theorem hpExp652931 : ¬ 652931 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 652931 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp652937 : Nat.Prime 652937 := by norm_num
theorem hc1652937 : (K28Cubic.c1 : ZMod 652937) ≠ 0 := by decide
theorem hpExp652937 : ¬ 652937 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 652937 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp652943 : Nat.Prime 652943 := by norm_num
theorem hc1652943 : (K28Cubic.c1 : ZMod 652943) ≠ 0 := by decide
theorem hpExp652943 : ¬ 652943 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 652943 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp652957 : Nat.Prime 652957 := by norm_num
theorem hc1652957 : (K28Cubic.c1 : ZMod 652957) ≠ 0 := by decide
theorem hpExp652957 : ¬ 652957 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 652957 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp652969 : Nat.Prime 652969 := by norm_num
theorem hc1652969 : (K28Cubic.c1 : ZMod 652969) ≠ 0 := by decide
theorem hpExp652969 : ¬ 652969 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 652969 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp652999 : Nat.Prime 652999 := by norm_num
theorem hc1652999 : (K28Cubic.c1 : ZMod 652999) ≠ 0 := by decide
theorem hpExp652999 : ¬ 652999 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 652999 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp653033 : Nat.Prime 653033 := by norm_num
theorem hc1653033 : (K28Cubic.c1 : ZMod 653033) ≠ 0 := by decide
theorem hpExp653033 : ¬ 653033 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 653033 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp653057 : Nat.Prime 653057 := by norm_num
theorem hc1653057 : (K28Cubic.c1 : ZMod 653057) ≠ 0 := by decide
theorem hpExp653057 : ¬ 653057 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 653057 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp653143 : Nat.Prime 653143 := by norm_num
theorem hc1653143 : (K28Cubic.c1 : ZMod 653143) ≠ 0 := by decide
theorem hpExp653143 : ¬ 653143 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 653143 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp653153 : Nat.Prime 653153 := by norm_num
theorem hc1653153 : (K28Cubic.c1 : ZMod 653153) ≠ 0 := by decide
theorem hpExp653153 : ¬ 653153 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 653153 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp653197 : Nat.Prime 653197 := by norm_num
theorem hc1653197 : (K28Cubic.c1 : ZMod 653197) ≠ 0 := by decide
theorem hpExp653197 : ¬ 653197 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 653197 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp653209 : Nat.Prime 653209 := by norm_num
theorem hc1653209 : (K28Cubic.c1 : ZMod 653209) ≠ 0 := by decide
theorem hpExp653209 : ¬ 653209 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 653209 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp653243 : Nat.Prime 653243 := by norm_num
theorem hc1653243 : (K28Cubic.c1 : ZMod 653243) ≠ 0 := by decide
theorem hpExp653243 : ¬ 653243 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 653243 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp653267 : Nat.Prime 653267 := by norm_num
theorem hc1653267 : (K28Cubic.c1 : ZMod 653267) ≠ 0 := by decide
theorem hpExp653267 : ¬ 653267 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 653267 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp653273 : Nat.Prime 653273 := by norm_num
theorem hc1653273 : (K28Cubic.c1 : ZMod 653273) ≠ 0 := by decide
theorem hpExp653273 : ¬ 653273 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 653273 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp653281 : Nat.Prime 653281 := by norm_num
theorem hc1653281 : (K28Cubic.c1 : ZMod 653281) ≠ 0 := by decide
theorem hpExp653281 : ¬ 653281 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 653281 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp653311 : Nat.Prime 653311 := by norm_num
theorem hc1653311 : (K28Cubic.c1 : ZMod 653311) ≠ 0 := by decide
theorem hpExp653311 : ¬ 653311 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 653311 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp653357 : Nat.Prime 653357 := by norm_num
theorem hc1653357 : (K28Cubic.c1 : ZMod 653357) ≠ 0 := by decide
theorem hpExp653357 : ¬ 653357 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 653357 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp653363 : Nat.Prime 653363 := by norm_num
theorem hc1653363 : (K28Cubic.c1 : ZMod 653363) ≠ 0 := by decide
theorem hpExp653363 : ¬ 653363 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 653363 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp653431 : Nat.Prime 653431 := by norm_num
theorem hc1653431 : (K28Cubic.c1 : ZMod 653431) ≠ 0 := by decide
theorem hpExp653431 : ¬ 653431 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 653431 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp653473 : Nat.Prime 653473 := by norm_num
theorem hc1653473 : (K28Cubic.c1 : ZMod 653473) ≠ 0 := by decide
theorem hpExp653473 : ¬ 653473 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 653473 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp653491 : Nat.Prime 653491 := by norm_num
theorem hc1653491 : (K28Cubic.c1 : ZMod 653491) ≠ 0 := by decide
theorem hpExp653491 : ¬ 653491 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 653491 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp653503 : Nat.Prime 653503 := by norm_num
theorem hc1653503 : (K28Cubic.c1 : ZMod 653503) ≠ 0 := by decide
theorem hpExp653503 : ¬ 653503 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 653503 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp653507 : Nat.Prime 653507 := by norm_num
theorem hc1653507 : (K28Cubic.c1 : ZMod 653507) ≠ 0 := by decide
theorem hpExp653507 : ¬ 653507 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 653507 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp653519 : Nat.Prime 653519 := by norm_num
theorem hc1653519 : (K28Cubic.c1 : ZMod 653519) ≠ 0 := by decide
theorem hpExp653519 : ¬ 653519 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 653519 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp653537 : Nat.Prime 653537 := by norm_num
theorem hc1653537 : (K28Cubic.c1 : ZMod 653537) ≠ 0 := by decide
theorem hpExp653537 : ¬ 653537 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 653537 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp653539 : Nat.Prime 653539 := by norm_num
theorem hc1653539 : (K28Cubic.c1 : ZMod 653539) ≠ 0 := by decide
theorem hpExp653539 : ¬ 653539 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 653539 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp653561 : Nat.Prime 653561 := by norm_num
theorem hc1653561 : (K28Cubic.c1 : ZMod 653561) ≠ 0 := by decide
theorem hpExp653561 : ¬ 653561 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 653561 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp653593 : Nat.Prime 653593 := by norm_num
theorem hc1653593 : (K28Cubic.c1 : ZMod 653593) ≠ 0 := by decide
theorem hpExp653593 : ¬ 653593 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 653593 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp653617 : Nat.Prime 653617 := by norm_num
theorem hc1653617 : (K28Cubic.c1 : ZMod 653617) ≠ 0 := by decide
theorem hpExp653617 : ¬ 653617 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 653617 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp653621 : Nat.Prime 653621 := by norm_num
theorem hc1653621 : (K28Cubic.c1 : ZMod 653621) ≠ 0 := by decide
theorem hpExp653621 : ¬ 653621 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 653621 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp653641 : Nat.Prime 653641 := by norm_num
theorem hc1653641 : (K28Cubic.c1 : ZMod 653641) ≠ 0 := by decide
theorem hpExp653641 : ¬ 653641 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 653641 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp653651 : Nat.Prime 653651 := by norm_num
theorem hc1653651 : (K28Cubic.c1 : ZMod 653651) ≠ 0 := by decide
theorem hpExp653651 : ¬ 653651 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 653651 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp653687 : Nat.Prime 653687 := by norm_num
theorem hc1653687 : (K28Cubic.c1 : ZMod 653687) ≠ 0 := by decide
theorem hpExp653687 : ¬ 653687 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 653687 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp653711 : Nat.Prime 653711 := by norm_num
theorem hc1653711 : (K28Cubic.c1 : ZMod 653711) ≠ 0 := by decide
theorem hpExp653711 : ¬ 653711 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 653711 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp653749 : Nat.Prime 653749 := by norm_num
theorem hc1653749 : (K28Cubic.c1 : ZMod 653749) ≠ 0 := by decide
theorem hpExp653749 : ¬ 653749 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 653749 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp653761 : Nat.Prime 653761 := by norm_num
theorem hc1653761 : (K28Cubic.c1 : ZMod 653761) ≠ 0 := by decide
theorem hpExp653761 : ¬ 653761 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 653761 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp653777 : Nat.Prime 653777 := by norm_num
theorem hc1653777 : (K28Cubic.c1 : ZMod 653777) ≠ 0 := by decide
theorem hpExp653777 : ¬ 653777 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 653777 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp653789 : Nat.Prime 653789 := by norm_num
theorem hc1653789 : (K28Cubic.c1 : ZMod 653789) ≠ 0 := by decide
theorem hpExp653789 : ¬ 653789 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 653789 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp653797 : Nat.Prime 653797 := by norm_num
theorem hc1653797 : (K28Cubic.c1 : ZMod 653797) ≠ 0 := by decide
theorem hpExp653797 : ¬ 653797 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 653797 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp653801 : Nat.Prime 653801 := by norm_num
theorem hc1653801 : (K28Cubic.c1 : ZMod 653801) ≠ 0 := by decide
theorem hpExp653801 : ¬ 653801 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 653801 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp653819 : Nat.Prime 653819 := by norm_num
theorem hc1653819 : (K28Cubic.c1 : ZMod 653819) ≠ 0 := by decide
theorem hpExp653819 : ¬ 653819 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 653819 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp653831 : Nat.Prime 653831 := by norm_num
theorem hc1653831 : (K28Cubic.c1 : ZMod 653831) ≠ 0 := by decide
theorem hpExp653831 : ¬ 653831 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 653831 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp653881 : Nat.Prime 653881 := by norm_num
theorem hc1653881 : (K28Cubic.c1 : ZMod 653881) ≠ 0 := by decide
theorem hpExp653881 : ¬ 653881 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 653881 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp653893 : Nat.Prime 653893 := by norm_num
theorem hc1653893 : (K28Cubic.c1 : ZMod 653893) ≠ 0 := by decide
theorem hpExp653893 : ¬ 653893 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 653893 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp653903 : Nat.Prime 653903 := by norm_num
theorem hc1653903 : (K28Cubic.c1 : ZMod 653903) ≠ 0 := by decide
theorem hpExp653903 : ¬ 653903 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 653903 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp653927 : Nat.Prime 653927 := by norm_num
theorem hc1653927 : (K28Cubic.c1 : ZMod 653927) ≠ 0 := by decide
theorem hpExp653927 : ¬ 653927 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 653927 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp653929 : Nat.Prime 653929 := by norm_num
theorem hc1653929 : (K28Cubic.c1 : ZMod 653929) ≠ 0 := by decide
theorem hpExp653929 : ¬ 653929 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 653929 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp653941 : Nat.Prime 653941 := by norm_num
theorem hc1653941 : (K28Cubic.c1 : ZMod 653941) ≠ 0 := by decide
theorem hpExp653941 : ¬ 653941 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 653941 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp653951 : Nat.Prime 653951 := by norm_num
theorem hc1653951 : (K28Cubic.c1 : ZMod 653951) ≠ 0 := by decide
theorem hpExp653951 : ¬ 653951 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 653951 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp653963 : Nat.Prime 653963 := by norm_num
theorem hc1653963 : (K28Cubic.c1 : ZMod 653963) ≠ 0 := by decide
theorem hpExp653963 : ¬ 653963 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 653963 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp653969 : Nat.Prime 653969 := by norm_num
theorem hc1653969 : (K28Cubic.c1 : ZMod 653969) ≠ 0 := by decide
theorem hpExp653969 : ¬ 653969 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 653969 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp653977 : Nat.Prime 653977 := by norm_num
theorem hc1653977 : (K28Cubic.c1 : ZMod 653977) ≠ 0 := by decide
theorem hpExp653977 : ¬ 653977 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 653977 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp653993 : Nat.Prime 653993 := by norm_num
theorem hc1653993 : (K28Cubic.c1 : ZMod 653993) ≠ 0 := by decide
theorem hpExp653993 : ¬ 653993 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 653993 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp654019 : Nat.Prime 654019 := by norm_num
theorem hc1654019 : (K28Cubic.c1 : ZMod 654019) ≠ 0 := by decide
theorem hpExp654019 : ¬ 654019 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 654019 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp654023 : Nat.Prime 654023 := by norm_num
theorem hc1654023 : (K28Cubic.c1 : ZMod 654023) ≠ 0 := by decide
theorem hpExp654023 : ¬ 654023 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 654023 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp654029 : Nat.Prime 654029 := by norm_num
theorem hc1654029 : (K28Cubic.c1 : ZMod 654029) ≠ 0 := by decide
theorem hpExp654029 : ¬ 654029 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 654029 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp654047 : Nat.Prime 654047 := by norm_num
theorem hc1654047 : (K28Cubic.c1 : ZMod 654047) ≠ 0 := by decide
theorem hpExp654047 : ¬ 654047 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 654047 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp654067 : Nat.Prime 654067 := by norm_num
theorem hc1654067 : (K28Cubic.c1 : ZMod 654067) ≠ 0 := by decide
theorem hpExp654067 : ¬ 654067 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 654067 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp654107 : Nat.Prime 654107 := by norm_num
theorem hc1654107 : (K28Cubic.c1 : ZMod 654107) ≠ 0 := by decide
theorem hpExp654107 : ¬ 654107 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 654107 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp654127 : Nat.Prime 654127 := by norm_num
theorem hc1654127 : (K28Cubic.c1 : ZMod 654127) ≠ 0 := by decide
theorem hpExp654127 : ¬ 654127 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 654127 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp654149 : Nat.Prime 654149 := by norm_num
theorem hc1654149 : (K28Cubic.c1 : ZMod 654149) ≠ 0 := by decide
theorem hpExp654149 : ¬ 654149 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 654149 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp654161 : Nat.Prime 654161 := by norm_num
theorem hc1654161 : (K28Cubic.c1 : ZMod 654161) ≠ 0 := by decide
theorem hpExp654161 : ¬ 654161 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 654161 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp654163 : Nat.Prime 654163 := by norm_num
theorem hc1654163 : (K28Cubic.c1 : ZMod 654163) ≠ 0 := by decide
theorem hpExp654163 : ¬ 654163 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 654163 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block52736

/-- Raw-root certificates 52736 through 52991; original columns are stored explicitly. -/
def cert52736 : Fin 256 → RootCert := ![
  { original := ⟨52753, by norm_num⟩, p := 650861, hp := Block52736.hp650861, r := 128293, t := 228588, hrt := by decide, hc1 := Block52736.hc1650861, hpExp := Block52736.hpExp650861, ht := by decide },
  { original := ⟨52754, by norm_num⟩, p := 650863, hp := Block52736.hp650863, r := 334237, t := 60114, hrt := by decide, hc1 := Block52736.hc1650863, hpExp := Block52736.hpExp650863, ht := by decide },
  { original := ⟨52755, by norm_num⟩, p := 650869, hp := Block52736.hp650869, r := 96887, t := 631262, hrt := by decide, hc1 := Block52736.hc1650869, hpExp := Block52736.hpExp650869, ht := by decide },
  { original := ⟨52756, by norm_num⟩, p := 650911, hp := Block52736.hp650911, r := 269325, t := 403054, hrt := by decide, hc1 := Block52736.hc1650911, hpExp := Block52736.hpExp650911, ht := by decide },
  { original := ⟨52757, by norm_num⟩, p := 650927, hp := Block52736.hp650927, r := 37118, t := 266742, hrt := by decide, hc1 := Block52736.hc1650927, hpExp := Block52736.hpExp650927, ht := by decide },
  { original := ⟨52758, by norm_num⟩, p := 650953, hp := Block52736.hp650953, r := 336172, t := 641735, hrt := by decide, hc1 := Block52736.hc1650953, hpExp := Block52736.hpExp650953, ht := by decide },
  { original := ⟨52759, by norm_num⟩, p := 650971, hp := Block52736.hp650971, r := 545254, t := 604509, hrt := by decide, hc1 := Block52736.hc1650971, hpExp := Block52736.hpExp650971, ht := by decide },
  { original := ⟨52760, by norm_num⟩, p := 651019, hp := Block52736.hp651019, r := 84612, t := 156311, hrt := by decide, hc1 := Block52736.hc1651019, hpExp := Block52736.hpExp651019, ht := by decide },
  { original := ⟨52761, by norm_num⟩, p := 651029, hp := Block52736.hp651029, r := 69025, t := 60412, hrt := by decide, hc1 := Block52736.hc1651029, hpExp := Block52736.hpExp651029, ht := by decide },
  { original := ⟨52762, by norm_num⟩, p := 651067, hp := Block52736.hp651067, r := 92050, t := 2250, hrt := by decide, hc1 := Block52736.hc1651067, hpExp := Block52736.hpExp651067, ht := by decide },
  { original := ⟨52763, by norm_num⟩, p := 651071, hp := Block52736.hp651071, r := 90383, t := 200349, hrt := by decide, hc1 := Block52736.hc1651071, hpExp := Block52736.hpExp651071, ht := by decide },
  { original := ⟨52764, by norm_num⟩, p := 651071, hp := Block52736.hp651071, r := 222543, t := 533751, hrt := by decide, hc1 := Block52736.hc1651071, hpExp := Block52736.hpExp651071, ht := by decide },
  { original := ⟨52765, by norm_num⟩, p := 651071, hp := Block52736.hp651071, r := 310827, t := 568042, hrt := by decide, hc1 := Block52736.hc1651071, hpExp := Block52736.hpExp651071, ht := by decide },
  { original := ⟨52766, by norm_num⟩, p := 651097, hp := Block52736.hp651097, r := 503733, t := 461336, hrt := by decide, hc1 := Block52736.hc1651097, hpExp := Block52736.hpExp651097, ht := by decide },
  { original := ⟨52767, by norm_num⟩, p := 651103, hp := Block52736.hp651103, r := 368554, t := 601282, hrt := by decide, hc1 := Block52736.hc1651103, hpExp := Block52736.hpExp651103, ht := by decide },
  { original := ⟨52768, by norm_num⟩, p := 651127, hp := Block52736.hp651127, r := 488606, t := 499607, hrt := by decide, hc1 := Block52736.hc1651127, hpExp := Block52736.hpExp651127, ht := by decide },
  { original := ⟨52769, by norm_num⟩, p := 651139, hp := Block52736.hp651139, r := 204928, t := 202456, hrt := by decide, hc1 := Block52736.hc1651139, hpExp := Block52736.hpExp651139, ht := by decide },
  { original := ⟨52770, by norm_num⟩, p := 651143, hp := Block52736.hp651143, r := 647361, t := 444560, hrt := by decide, hc1 := Block52736.hc1651143, hpExp := Block52736.hpExp651143, ht := by decide },
  { original := ⟨52771, by norm_num⟩, p := 651179, hp := Block52736.hp651179, r := 328531, t := 551387, hrt := by decide, hc1 := Block52736.hc1651179, hpExp := Block52736.hpExp651179, ht := by decide },
  { original := ⟨52772, by norm_num⟩, p := 651191, hp := Block52736.hp651191, r := 329844, t := 145105, hrt := by decide, hc1 := Block52736.hc1651191, hpExp := Block52736.hpExp651191, ht := by decide },
  { original := ⟨52773, by norm_num⟩, p := 651193, hp := Block52736.hp651193, r := 130570, t := 266531, hrt := by decide, hc1 := Block52736.hc1651193, hpExp := Block52736.hpExp651193, ht := by decide },
  { original := ⟨52774, by norm_num⟩, p := 651221, hp := Block52736.hp651221, r := 101010, t := 492361, hrt := by decide, hc1 := Block52736.hc1651221, hpExp := Block52736.hpExp651221, ht := by decide },
  { original := ⟨52775, by norm_num⟩, p := 651239, hp := Block52736.hp651239, r := 197332, t := 464380, hrt := by decide, hc1 := Block52736.hc1651239, hpExp := Block52736.hpExp651239, ht := by decide },
  { original := ⟨52776, by norm_num⟩, p := 651239, hp := Block52736.hp651239, r := 226547, t := 391496, hrt := by decide, hc1 := Block52736.hc1651239, hpExp := Block52736.hpExp651239, ht := by decide },
  { original := ⟨52777, by norm_num⟩, p := 651239, hp := Block52736.hp651239, r := 549914, t := 446602, hrt := by decide, hc1 := Block52736.hc1651239, hpExp := Block52736.hpExp651239, ht := by decide },
  { original := ⟨52778, by norm_num⟩, p := 651251, hp := Block52736.hp651251, r := 321853, t := 279555, hrt := by decide, hc1 := Block52736.hc1651251, hpExp := Block52736.hpExp651251, ht := by decide },
  { original := ⟨52779, by norm_num⟩, p := 651251, hp := Block52736.hp651251, r := 553679, t := 571634, hrt := by decide, hc1 := Block52736.hc1651251, hpExp := Block52736.hpExp651251, ht := by decide },
  { original := ⟨52780, by norm_num⟩, p := 651251, hp := Block52736.hp651251, r := 644819, t := 451313, hrt := by decide, hc1 := Block52736.hc1651251, hpExp := Block52736.hpExp651251, ht := by decide },
  { original := ⟨52781, by norm_num⟩, p := 651257, hp := Block52736.hp651257, r := 47498, t := 593818, hrt := by decide, hc1 := Block52736.hc1651257, hpExp := Block52736.hpExp651257, ht := by decide },
  { original := ⟨52782, by norm_num⟩, p := 651271, hp := Block52736.hp651271, r := 20646, t := 319220, hrt := by decide, hc1 := Block52736.hc1651271, hpExp := Block52736.hpExp651271, ht := by decide },
  { original := ⟨52783, by norm_num⟩, p := 651281, hp := Block52736.hp651281, r := 46165, t := 497167, hrt := by decide, hc1 := Block52736.hc1651281, hpExp := Block52736.hpExp651281, ht := by decide },
  { original := ⟨52784, by norm_num⟩, p := 651293, hp := Block52736.hp651293, r := 514578, t := 509720, hrt := by decide, hc1 := Block52736.hc1651293, hpExp := Block52736.hpExp651293, ht := by decide },
  { original := ⟨52785, by norm_num⟩, p := 651323, hp := Block52736.hp651323, r := 549566, t := 93249, hrt := by decide, hc1 := Block52736.hc1651323, hpExp := Block52736.hpExp651323, ht := by decide },
  { original := ⟨52786, by norm_num⟩, p := 651347, hp := Block52736.hp651347, r := 54298, t := 39830, hrt := by decide, hc1 := Block52736.hc1651347, hpExp := Block52736.hpExp651347, ht := by decide },
  { original := ⟨52787, by norm_num⟩, p := 651361, hp := Block52736.hp651361, r := 428185, t := 163773, hrt := by decide, hc1 := Block52736.hc1651361, hpExp := Block52736.hpExp651361, ht := by decide },
  { original := ⟨52788, by norm_num⟩, p := 651437, hp := Block52736.hp651437, r := 516912, t := 362283, hrt := by decide, hc1 := Block52736.hc1651437, hpExp := Block52736.hpExp651437, ht := by decide },
  { original := ⟨52789, by norm_num⟩, p := 651473, hp := Block52736.hp651473, r := 471470, t := 228358, hrt := by decide, hc1 := Block52736.hc1651473, hpExp := Block52736.hpExp651473, ht := by decide },
  { original := ⟨52790, by norm_num⟩, p := 651481, hp := Block52736.hp651481, r := 276929, t := 283185, hrt := by decide, hc1 := Block52736.hc1651481, hpExp := Block52736.hpExp651481, ht := by decide },
  { original := ⟨52791, by norm_num⟩, p := 651487, hp := Block52736.hp651487, r := 388700, t := 627923, hrt := by decide, hc1 := Block52736.hc1651487, hpExp := Block52736.hpExp651487, ht := by decide },
  { original := ⟨52792, by norm_num⟩, p := 651509, hp := Block52736.hp651509, r := 417019, t := 218104, hrt := by decide, hc1 := Block52736.hc1651509, hpExp := Block52736.hpExp651509, ht := by decide },
  { original := ⟨52793, by norm_num⟩, p := 651587, hp := Block52736.hp651587, r := 34792, t := 299450, hrt := by decide, hc1 := Block52736.hc1651587, hpExp := Block52736.hpExp651587, ht := by decide },
  { original := ⟨52794, by norm_num⟩, p := 651587, hp := Block52736.hp651587, r := 441365, t := 491668, hrt := by decide, hc1 := Block52736.hc1651587, hpExp := Block52736.hpExp651587, ht := by decide },
  { original := ⟨52795, by norm_num⟩, p := 651587, hp := Block52736.hp651587, r := 575384, t := 512056, hrt := by decide, hc1 := Block52736.hc1651587, hpExp := Block52736.hpExp651587, ht := by decide },
  { original := ⟨52796, by norm_num⟩, p := 651617, hp := Block52736.hp651617, r := 535092, t := 168814, hrt := by decide, hc1 := Block52736.hc1651617, hpExp := Block52736.hpExp651617, ht := by decide },
  { original := ⟨52797, by norm_num⟩, p := 651647, hp := Block52736.hp651647, r := 226974, t := 46047, hrt := by decide, hc1 := Block52736.hc1651647, hpExp := Block52736.hpExp651647, ht := by decide },
  { original := ⟨52798, by norm_num⟩, p := 651649, hp := Block52736.hp651649, r := 224617, t := 598001, hrt := by decide, hc1 := Block52736.hc1651649, hpExp := Block52736.hpExp651649, ht := by decide },
  { original := ⟨52799, by norm_num⟩, p := 651689, hp := Block52736.hp651689, r := 6061, t := 425970, hrt := by decide, hc1 := Block52736.hc1651689, hpExp := Block52736.hpExp651689, ht := by decide },
  { original := ⟨52800, by norm_num⟩, p := 651689, hp := Block52736.hp651689, r := 33398, t := 26087, hrt := by decide, hc1 := Block52736.hc1651689, hpExp := Block52736.hpExp651689, ht := by decide },
  { original := ⟨52801, by norm_num⟩, p := 651689, hp := Block52736.hp651689, r := 637795, t := 199632, hrt := by decide, hc1 := Block52736.hc1651689, hpExp := Block52736.hpExp651689, ht := by decide },
  { original := ⟨52802, by norm_num⟩, p := 651697, hp := Block52736.hp651697, r := 578704, t := 338551, hrt := by decide, hc1 := Block52736.hc1651697, hpExp := Block52736.hpExp651697, ht := by decide },
  { original := ⟨52803, by norm_num⟩, p := 651731, hp := Block52736.hp651731, r := 239749, t := 266961, hrt := by decide, hc1 := Block52736.hc1651731, hpExp := Block52736.hpExp651731, ht := by decide },
  { original := ⟨52804, by norm_num⟩, p := 651731, hp := Block52736.hp651731, r := 360976, t := 44416, hrt := by decide, hc1 := Block52736.hc1651731, hpExp := Block52736.hpExp651731, ht := by decide },
  { original := ⟨52805, by norm_num⟩, p := 651731, hp := Block52736.hp651731, r := 455463, t := 340354, hrt := by decide, hc1 := Block52736.hc1651731, hpExp := Block52736.hpExp651731, ht := by decide },
  { original := ⟨52806, by norm_num⟩, p := 651733, hp := Block52736.hp651733, r := 97164, t := 639468, hrt := by decide, hc1 := Block52736.hc1651733, hpExp := Block52736.hpExp651733, ht := by decide },
  { original := ⟨52807, by norm_num⟩, p := 651767, hp := Block52736.hp651767, r := 132201, t := 376834, hrt := by decide, hc1 := Block52736.hc1651767, hpExp := Block52736.hpExp651767, ht := by decide },
  { original := ⟨52808, by norm_num⟩, p := 651793, hp := Block52736.hp651793, r := 22900, t := 222739, hrt := by decide, hc1 := Block52736.hc1651793, hpExp := Block52736.hpExp651793, ht := by decide },
  { original := ⟨52809, by norm_num⟩, p := 651793, hp := Block52736.hp651793, r := 67815, t := 35964, hrt := by decide, hc1 := Block52736.hc1651793, hpExp := Block52736.hpExp651793, ht := by decide },
  { original := ⟨52810, by norm_num⟩, p := 651793, hp := Block52736.hp651793, r := 221696, t := 393090, hrt := by decide, hc1 := Block52736.hc1651793, hpExp := Block52736.hpExp651793, ht := by decide },
  { original := ⟨52811, by norm_num⟩, p := 651811, hp := Block52736.hp651811, r := 169071, t := 500339, hrt := by decide, hc1 := Block52736.hc1651811, hpExp := Block52736.hpExp651811, ht := by decide },
  { original := ⟨52812, by norm_num⟩, p := 651811, hp := Block52736.hp651811, r := 373703, t := 351072, hrt := by decide, hc1 := Block52736.hc1651811, hpExp := Block52736.hpExp651811, ht := by decide },
  { original := ⟨52813, by norm_num⟩, p := 651811, hp := Block52736.hp651811, r := 505854, t := 452211, hrt := by decide, hc1 := Block52736.hc1651811, hpExp := Block52736.hpExp651811, ht := by decide },
  { original := ⟨52814, by norm_num⟩, p := 651821, hp := Block52736.hp651821, r := 381606, t := 433715, hrt := by decide, hc1 := Block52736.hc1651821, hpExp := Block52736.hpExp651821, ht := by decide },
  { original := ⟨52815, by norm_num⟩, p := 651839, hp := Block52736.hp651839, r := 243104, t := 296505, hrt := by decide, hc1 := Block52736.hc1651839, hpExp := Block52736.hpExp651839, ht := by decide },
  { original := ⟨52816, by norm_num⟩, p := 651841, hp := Block52736.hp651841, r := 309237, t := 260875, hrt := by decide, hc1 := Block52736.hc1651841, hpExp := Block52736.hpExp651841, ht := by decide },
  { original := ⟨52817, by norm_num⟩, p := 651853, hp := Block52736.hp651853, r := 321891, t := 230730, hrt := by decide, hc1 := Block52736.hc1651853, hpExp := Block52736.hpExp651853, ht := by decide },
  { original := ⟨52818, by norm_num⟩, p := 651857, hp := Block52736.hp651857, r := 220344, t := 243475, hrt := by decide, hc1 := Block52736.hc1651857, hpExp := Block52736.hpExp651857, ht := by decide },
  { original := ⟨52819, by norm_num⟩, p := 651863, hp := Block52736.hp651863, r := 41394, t := 335611, hrt := by decide, hc1 := Block52736.hc1651863, hpExp := Block52736.hpExp651863, ht := by decide },
  { original := ⟨52820, by norm_num⟩, p := 651863, hp := Block52736.hp651863, r := 55648, t := 256488, hrt := by decide, hc1 := Block52736.hc1651863, hpExp := Block52736.hpExp651863, ht := by decide },
  { original := ⟨52821, by norm_num⟩, p := 651863, hp := Block52736.hp651863, r := 353718, t := 59764, hrt := by decide, hc1 := Block52736.hc1651863, hpExp := Block52736.hpExp651863, ht := by decide },
  { original := ⟨52822, by norm_num⟩, p := 651869, hp := Block52736.hp651869, r := 329357, t := 28024, hrt := by decide, hc1 := Block52736.hc1651869, hpExp := Block52736.hpExp651869, ht := by decide },
  { original := ⟨52823, by norm_num⟩, p := 651877, hp := Block52736.hp651877, r := 295657, t := 586766, hrt := by decide, hc1 := Block52736.hc1651877, hpExp := Block52736.hpExp651877, ht := by decide },
  { original := ⟨52824, by norm_num⟩, p := 651877, hp := Block52736.hp651877, r := 319346, t := 626056, hrt := by decide, hc1 := Block52736.hc1651877, hpExp := Block52736.hpExp651877, ht := by decide },
  { original := ⟨52825, by norm_num⟩, p := 651877, hp := Block52736.hp651877, r := 623662, t := 90932, hrt := by decide, hc1 := Block52736.hc1651877, hpExp := Block52736.hpExp651877, ht := by decide },
  { original := ⟨52826, by norm_num⟩, p := 651913, hp := Block52736.hp651913, r := 266411, t := 339398, hrt := by decide, hc1 := Block52736.hc1651913, hpExp := Block52736.hpExp651913, ht := by decide },
  { original := ⟨52827, by norm_num⟩, p := 652033, hp := Block52736.hp652033, r := 279638, t := 414055, hrt := by decide, hc1 := Block52736.hc1652033, hpExp := Block52736.hpExp652033, ht := by decide },
  { original := ⟨52828, by norm_num⟩, p := 652039, hp := Block52736.hp652039, r := 126543, t := 411479, hrt := by decide, hc1 := Block52736.hc1652039, hpExp := Block52736.hpExp652039, ht := by decide },
  { original := ⟨52829, by norm_num⟩, p := 652063, hp := Block52736.hp652063, r := 14990, t := 358007, hrt := by decide, hc1 := Block52736.hc1652063, hpExp := Block52736.hpExp652063, ht := by decide },
  { original := ⟨52830, by norm_num⟩, p := 652079, hp := Block52736.hp652079, r := 365278, t := 99881, hrt := by decide, hc1 := Block52736.hc1652079, hpExp := Block52736.hpExp652079, ht := by decide },
  { original := ⟨52831, by norm_num⟩, p := 652081, hp := Block52736.hp652081, r := 259964, t := 291485, hrt := by decide, hc1 := Block52736.hc1652081, hpExp := Block52736.hpExp652081, ht := by decide },
  { original := ⟨52832, by norm_num⟩, p := 652081, hp := Block52736.hp652081, r := 361086, t := 420939, hrt := by decide, hc1 := Block52736.hc1652081, hpExp := Block52736.hpExp652081, ht := by decide },
  { original := ⟨52833, by norm_num⟩, p := 652081, hp := Block52736.hp652081, r := 540272, t := 591738, hrt := by decide, hc1 := Block52736.hc1652081, hpExp := Block52736.hpExp652081, ht := by decide },
  { original := ⟨52834, by norm_num⟩, p := 652117, hp := Block52736.hp652117, r := 87340, t := 190247, hrt := by decide, hc1 := Block52736.hc1652117, hpExp := Block52736.hpExp652117, ht := by decide },
  { original := ⟨52835, by norm_num⟩, p := 652121, hp := Block52736.hp652121, r := 596404, t := 483343, hrt := by decide, hc1 := Block52736.hc1652121, hpExp := Block52736.hpExp652121, ht := by decide },
  { original := ⟨52836, by norm_num⟩, p := 652189, hp := Block52736.hp652189, r := 172937, t := 286232, hrt := by decide, hc1 := Block52736.hc1652189, hpExp := Block52736.hpExp652189, ht := by decide },
  { original := ⟨52837, by norm_num⟩, p := 652207, hp := Block52736.hp652207, r := 495941, t := 211266, hrt := by decide, hc1 := Block52736.hc1652207, hpExp := Block52736.hpExp652207, ht := by decide },
  { original := ⟨52838, by norm_num⟩, p := 652217, hp := Block52736.hp652217, r := 604107, t := 454481, hrt := by decide, hc1 := Block52736.hc1652217, hpExp := Block52736.hpExp652217, ht := by decide },
  { original := ⟨52839, by norm_num⟩, p := 652241, hp := Block52736.hp652241, r := 64210, t := 476677, hrt := by decide, hc1 := Block52736.hc1652241, hpExp := Block52736.hpExp652241, ht := by decide },
  { original := ⟨52840, by norm_num⟩, p := 652241, hp := Block52736.hp652241, r := 196793, t := 358997, hrt := by decide, hc1 := Block52736.hc1652241, hpExp := Block52736.hpExp652241, ht := by decide },
  { original := ⟨52841, by norm_num⟩, p := 652241, hp := Block52736.hp652241, r := 534505, t := 468808, hrt := by decide, hc1 := Block52736.hc1652241, hpExp := Block52736.hpExp652241, ht := by decide },
  { original := ⟨52842, by norm_num⟩, p := 652261, hp := Block52736.hp652261, r := 143100, t := 630119, hrt := by decide, hc1 := Block52736.hc1652261, hpExp := Block52736.hpExp652261, ht := by decide },
  { original := ⟨52843, by norm_num⟩, p := 652291, hp := Block52736.hp652291, r := 594350, t := 584959, hrt := by decide, hc1 := Block52736.hc1652291, hpExp := Block52736.hpExp652291, ht := by decide },
  { original := ⟨52844, by norm_num⟩, p := 652321, hp := Block52736.hp652321, r := 499471, t := 642604, hrt := by decide, hc1 := Block52736.hc1652321, hpExp := Block52736.hpExp652321, ht := by decide },
  { original := ⟨52845, by norm_num⟩, p := 652331, hp := Block52736.hp652331, r := 418805, t := 213484, hrt := by decide, hc1 := Block52736.hc1652331, hpExp := Block52736.hpExp652331, ht := by decide },
  { original := ⟨52846, by norm_num⟩, p := 652339, hp := Block52736.hp652339, r := 148577, t := 571572, hrt := by decide, hc1 := Block52736.hc1652339, hpExp := Block52736.hpExp652339, ht := by decide },
  { original := ⟨52847, by norm_num⟩, p := 652357, hp := Block52736.hp652357, r := 19723, t := 5748, hrt := by decide, hc1 := Block52736.hc1652357, hpExp := Block52736.hpExp652357, ht := by decide },
  { original := ⟨52848, by norm_num⟩, p := 652357, hp := Block52736.hp652357, r := 391277, t := 565864, hrt := by decide, hc1 := Block52736.hc1652357, hpExp := Block52736.hpExp652357, ht := by decide },
  { original := ⟨52849, by norm_num⟩, p := 652357, hp := Block52736.hp652357, r := 483030, t := 80745, hrt := by decide, hc1 := Block52736.hc1652357, hpExp := Block52736.hpExp652357, ht := by decide },
  { original := ⟨52850, by norm_num⟩, p := 652361, hp := Block52736.hp652361, r := 188937, t := 345815, hrt := by decide, hc1 := Block52736.hc1652361, hpExp := Block52736.hpExp652361, ht := by decide },
  { original := ⟨52851, by norm_num⟩, p := 652369, hp := Block52736.hp652369, r := 502559, t := 130509, hrt := by decide, hc1 := Block52736.hc1652369, hpExp := Block52736.hpExp652369, ht := by decide },
  { original := ⟨52852, by norm_num⟩, p := 652411, hp := Block52736.hp652411, r := 472698, t := 172346, hrt := by decide, hc1 := Block52736.hc1652411, hpExp := Block52736.hpExp652411, ht := by decide },
  { original := ⟨52853, by norm_num⟩, p := 652429, hp := Block52736.hp652429, r := 140935, t := 457925, hrt := by decide, hc1 := Block52736.hc1652429, hpExp := Block52736.hpExp652429, ht := by decide },
  { original := ⟨52854, by norm_num⟩, p := 652447, hp := Block52736.hp652447, r := 553417, t := 262769, hrt := by decide, hc1 := Block52736.hc1652447, hpExp := Block52736.hpExp652447, ht := by decide },
  { original := ⟨52855, by norm_num⟩, p := 652451, hp := Block52736.hp652451, r := 604930, t := 68685, hrt := by decide, hc1 := Block52736.hc1652451, hpExp := Block52736.hpExp652451, ht := by decide },
  { original := ⟨52856, by norm_num⟩, p := 652453, hp := Block52736.hp652453, r := 605311, t := 28704, hrt := by decide, hc1 := Block52736.hc1652453, hpExp := Block52736.hpExp652453, ht := by decide },
  { original := ⟨52857, by norm_num⟩, p := 652493, hp := Block52736.hp652493, r := 157426, t := 452994, hrt := by decide, hc1 := Block52736.hc1652493, hpExp := Block52736.hpExp652493, ht := by decide },
  { original := ⟨52858, by norm_num⟩, p := 652541, hp := Block52736.hp652541, r := 16006, t := 392175, hrt := by decide, hc1 := Block52736.hc1652541, hpExp := Block52736.hpExp652541, ht := by decide },
  { original := ⟨52859, by norm_num⟩, p := 652541, hp := Block52736.hp652541, r := 79311, t := 234589, hrt := by decide, hc1 := Block52736.hc1652541, hpExp := Block52736.hpExp652541, ht := by decide },
  { original := ⟨52860, by norm_num⟩, p := 652541, hp := Block52736.hp652541, r := 364705, t := 25777, hrt := by decide, hc1 := Block52736.hc1652541, hpExp := Block52736.hpExp652541, ht := by decide },
  { original := ⟨52861, by norm_num⟩, p := 652543, hp := Block52736.hp652543, r := 141218, t := 85324, hrt := by decide, hc1 := Block52736.hc1652543, hpExp := Block52736.hpExp652543, ht := by decide },
  { original := ⟨52862, by norm_num⟩, p := 652543, hp := Block52736.hp652543, r := 271500, t := 2031, hrt := by decide, hc1 := Block52736.hc1652543, hpExp := Block52736.hpExp652543, ht := by decide },
  { original := ⟨52863, by norm_num⟩, p := 652543, hp := Block52736.hp652543, r := 390050, t := 565188, hrt := by decide, hc1 := Block52736.hc1652543, hpExp := Block52736.hpExp652543, ht := by decide },
  { original := ⟨52864, by norm_num⟩, p := 652549, hp := Block52736.hp652549, r := 643298, t := 208316, hrt := by decide, hc1 := Block52736.hc1652549, hpExp := Block52736.hpExp652549, ht := by decide },
  { original := ⟨52865, by norm_num⟩, p := 652559, hp := Block52736.hp652559, r := 156792, t := 103047, hrt := by decide, hc1 := Block52736.hc1652559, hpExp := Block52736.hpExp652559, ht := by decide },
  { original := ⟨52866, by norm_num⟩, p := 652573, hp := Block52736.hp652573, r := 415853, t := 415765, hrt := by decide, hc1 := Block52736.hc1652573, hpExp := Block52736.hpExp652573, ht := by decide },
  { original := ⟨52867, by norm_num⟩, p := 652573, hp := Block52736.hp652573, r := 460801, t := 597555, hrt := by decide, hc1 := Block52736.hc1652573, hpExp := Block52736.hpExp652573, ht := by decide },
  { original := ⟨52868, by norm_num⟩, p := 652573, hp := Block52736.hp652573, r := 609544, t := 291826, hrt := by decide, hc1 := Block52736.hc1652573, hpExp := Block52736.hpExp652573, ht := by decide },
  { original := ⟨52869, by norm_num⟩, p := 652577, hp := Block52736.hp652577, r := 181564, t := 135033, hrt := by decide, hc1 := Block52736.hc1652577, hpExp := Block52736.hpExp652577, ht := by decide },
  { original := ⟨52870, by norm_num⟩, p := 652591, hp := Block52736.hp652591, r := 156001, t := 109847, hrt := by decide, hc1 := Block52736.hc1652591, hpExp := Block52736.hpExp652591, ht := by decide },
  { original := ⟨52871, by norm_num⟩, p := 652591, hp := Block52736.hp652591, r := 238717, t := 566226, hrt := by decide, hc1 := Block52736.hc1652591, hpExp := Block52736.hpExp652591, ht := by decide },
  { original := ⟨52872, by norm_num⟩, p := 652591, hp := Block52736.hp652591, r := 368381, t := 629109, hrt := by decide, hc1 := Block52736.hc1652591, hpExp := Block52736.hpExp652591, ht := by decide },
  { original := ⟨52873, by norm_num⟩, p := 652607, hp := Block52736.hp652607, r := 486941, t := 185886, hrt := by decide, hc1 := Block52736.hc1652607, hpExp := Block52736.hpExp652607, ht := by decide },
  { original := ⟨52874, by norm_num⟩, p := 652609, hp := Block52736.hp652609, r := 85164, t := 304071, hrt := by decide, hc1 := Block52736.hc1652609, hpExp := Block52736.hpExp652609, ht := by decide },
  { original := ⟨52875, by norm_num⟩, p := 652621, hp := Block52736.hp652621, r := 344337, t := 441274, hrt := by decide, hc1 := Block52736.hc1652621, hpExp := Block52736.hpExp652621, ht := by decide },
  { original := ⟨52876, by norm_num⟩, p := 652621, hp := Block52736.hp652621, r := 356134, t := 454479, hrt := by decide, hc1 := Block52736.hc1652621, hpExp := Block52736.hpExp652621, ht := by decide },
  { original := ⟨52877, by norm_num⟩, p := 652621, hp := Block52736.hp652621, r := 570960, t := 409489, hrt := by decide, hc1 := Block52736.hc1652621, hpExp := Block52736.hpExp652621, ht := by decide },
  { original := ⟨52878, by norm_num⟩, p := 652627, hp := Block52736.hp652627, r := 154559, t := 185618, hrt := by decide, hc1 := Block52736.hc1652627, hpExp := Block52736.hpExp652627, ht := by decide },
  { original := ⟨52879, by norm_num⟩, p := 652651, hp := Block52736.hp652651, r := 577258, t := 60897, hrt := by decide, hc1 := Block52736.hc1652651, hpExp := Block52736.hpExp652651, ht := by decide },
  { original := ⟨52880, by norm_num⟩, p := 652657, hp := Block52736.hp652657, r := 289053, t := 212954, hrt := by decide, hc1 := Block52736.hc1652657, hpExp := Block52736.hpExp652657, ht := by decide },
  { original := ⟨52881, by norm_num⟩, p := 652657, hp := Block52736.hp652657, r := 294393, t := 48778, hrt := by decide, hc1 := Block52736.hc1652657, hpExp := Block52736.hpExp652657, ht := by decide },
  { original := ⟨52882, by norm_num⟩, p := 652657, hp := Block52736.hp652657, r := 294602, t := 390925, hrt := by decide, hc1 := Block52736.hc1652657, hpExp := Block52736.hpExp652657, ht := by decide },
  { original := ⟨52883, by norm_num⟩, p := 652699, hp := Block52736.hp652699, r := 533254, t := 652225, hrt := by decide, hc1 := Block52736.hc1652699, hpExp := Block52736.hpExp652699, ht := by decide },
  { original := ⟨52884, by norm_num⟩, p := 652723, hp := Block52736.hp652723, r := 23217, t := 166338, hrt := by decide, hc1 := Block52736.hc1652723, hpExp := Block52736.hpExp652723, ht := by decide },
  { original := ⟨52885, by norm_num⟩, p := 652723, hp := Block52736.hp652723, r := 246443, t := 385195, hrt := by decide, hc1 := Block52736.hc1652723, hpExp := Block52736.hpExp652723, ht := by decide },
  { original := ⟨52886, by norm_num⟩, p := 652723, hp := Block52736.hp652723, r := 458772, t := 101190, hrt := by decide, hc1 := Block52736.hc1652723, hpExp := Block52736.hpExp652723, ht := by decide },
  { original := ⟨52887, by norm_num⟩, p := 652727, hp := Block52736.hp652727, r := 105867, t := 60561, hrt := by decide, hc1 := Block52736.hc1652727, hpExp := Block52736.hpExp652727, ht := by decide },
  { original := ⟨52888, by norm_num⟩, p := 652733, hp := Block52736.hp652733, r := 373295, t := 423787, hrt := by decide, hc1 := Block52736.hc1652733, hpExp := Block52736.hpExp652733, ht := by decide },
  { original := ⟨52889, by norm_num⟩, p := 652739, hp := Block52736.hp652739, r := 372569, t := 627562, hrt := by decide, hc1 := Block52736.hc1652739, hpExp := Block52736.hpExp652739, ht := by decide },
  { original := ⟨52890, by norm_num⟩, p := 652741, hp := Block52736.hp652741, r := 233245, t := 507571, hrt := by decide, hc1 := Block52736.hc1652741, hpExp := Block52736.hpExp652741, ht := by decide },
  { original := ⟨52891, by norm_num⟩, p := 652741, hp := Block52736.hp652741, r := 240115, t := 632055, hrt := by decide, hc1 := Block52736.hc1652741, hpExp := Block52736.hpExp652741, ht := by decide },
  { original := ⟨52892, by norm_num⟩, p := 652741, hp := Block52736.hp652741, r := 258443, t := 165856, hrt := by decide, hc1 := Block52736.hc1652741, hpExp := Block52736.hpExp652741, ht := by decide },
  { original := ⟨52893, by norm_num⟩, p := 652747, hp := Block52736.hp652747, r := 595478, t := 197127, hrt := by decide, hc1 := Block52736.hc1652747, hpExp := Block52736.hpExp652747, ht := by decide },
  { original := ⟨52894, by norm_num⟩, p := 652753, hp := Block52736.hp652753, r := 625652, t := 309935, hrt := by decide, hc1 := Block52736.hc1652753, hpExp := Block52736.hpExp652753, ht := by decide },
  { original := ⟨52895, by norm_num⟩, p := 652787, hp := Block52736.hp652787, r := 108149, t := 99968, hrt := by decide, hc1 := Block52736.hc1652787, hpExp := Block52736.hpExp652787, ht := by decide },
  { original := ⟨52896, by norm_num⟩, p := 652787, hp := Block52736.hp652787, r := 359845, t := 416948, hrt := by decide, hc1 := Block52736.hc1652787, hpExp := Block52736.hpExp652787, ht := by decide },
  { original := ⟨52897, by norm_num⟩, p := 652787, hp := Block52736.hp652787, r := 530488, t := 135871, hrt := by decide, hc1 := Block52736.hc1652787, hpExp := Block52736.hpExp652787, ht := by decide },
  { original := ⟨52898, by norm_num⟩, p := 652811, hp := Block52736.hp652811, r := 196756, t := 228111, hrt := by decide, hc1 := Block52736.hc1652811, hpExp := Block52736.hpExp652811, ht := by decide },
  { original := ⟨52899, by norm_num⟩, p := 652811, hp := Block52736.hp652811, r := 414086, t := 44004, hrt := by decide, hc1 := Block52736.hc1652811, hpExp := Block52736.hpExp652811, ht := by decide },
  { original := ⟨52900, by norm_num⟩, p := 652811, hp := Block52736.hp652811, r := 427459, t := 380696, hrt := by decide, hc1 := Block52736.hc1652811, hpExp := Block52736.hpExp652811, ht := by decide },
  { original := ⟨52901, by norm_num⟩, p := 652831, hp := Block52736.hp652831, r := 12921, t := 180974, hrt := by decide, hc1 := Block52736.hc1652831, hpExp := Block52736.hpExp652831, ht := by decide },
  { original := ⟨52902, by norm_num⟩, p := 652831, hp := Block52736.hp652831, r := 90705, t := 233487, hrt := by decide, hc1 := Block52736.hc1652831, hpExp := Block52736.hpExp652831, ht := by decide },
  { original := ⟨52903, by norm_num⟩, p := 652831, hp := Block52736.hp652831, r := 96819, t := 238370, hrt := by decide, hc1 := Block52736.hc1652831, hpExp := Block52736.hpExp652831, ht := by decide },
  { original := ⟨52904, by norm_num⟩, p := 652837, hp := Block52736.hp652837, r := 170522, t := 171249, hrt := by decide, hc1 := Block52736.hc1652837, hpExp := Block52736.hpExp652837, ht := by decide },
  { original := ⟨52905, by norm_num⟩, p := 652837, hp := Block52736.hp652837, r := 418578, t := 515285, hrt := by decide, hc1 := Block52736.hc1652837, hpExp := Block52736.hpExp652837, ht := by decide },
  { original := ⟨52906, by norm_num⟩, p := 652837, hp := Block52736.hp652837, r := 487554, t := 619140, hrt := by decide, hc1 := Block52736.hc1652837, hpExp := Block52736.hpExp652837, ht := by decide },
  { original := ⟨52907, by norm_num⟩, p := 652849, hp := Block52736.hp652849, r := 71208, t := 190025, hrt := by decide, hc1 := Block52736.hc1652849, hpExp := Block52736.hpExp652849, ht := by decide },
  { original := ⟨52908, by norm_num⟩, p := 652849, hp := Block52736.hp652849, r := 221974, t := 368179, hrt := by decide, hc1 := Block52736.hc1652849, hpExp := Block52736.hpExp652849, ht := by decide },
  { original := ⟨52909, by norm_num⟩, p := 652849, hp := Block52736.hp652849, r := 601176, t := 94645, hrt := by decide, hc1 := Block52736.hc1652849, hpExp := Block52736.hpExp652849, ht := by decide },
  { original := ⟨52910, by norm_num⟩, p := 652853, hp := Block52736.hp652853, r := 81872, t := 383179, hrt := by decide, hc1 := Block52736.hc1652853, hpExp := Block52736.hpExp652853, ht := by decide },
  { original := ⟨52911, by norm_num⟩, p := 652853, hp := Block52736.hp652853, r := 119307, t := 63951, hrt := by decide, hc1 := Block52736.hc1652853, hpExp := Block52736.hpExp652853, ht := by decide },
  { original := ⟨52912, by norm_num⟩, p := 652853, hp := Block52736.hp652853, r := 185721, t := 205723, hrt := by decide, hc1 := Block52736.hc1652853, hpExp := Block52736.hpExp652853, ht := by decide },
  { original := ⟨52913, by norm_num⟩, p := 652871, hp := Block52736.hp652871, r := 64783, t := 137581, hrt := by decide, hc1 := Block52736.hc1652871, hpExp := Block52736.hpExp652871, ht := by decide },
  { original := ⟨52914, by norm_num⟩, p := 652903, hp := Block52736.hp652903, r := 616419, t := 636561, hrt := by decide, hc1 := Block52736.hc1652903, hpExp := Block52736.hpExp652903, ht := by decide },
  { original := ⟨52915, by norm_num⟩, p := 652909, hp := Block52736.hp652909, r := 252700, t := 113387, hrt := by decide, hc1 := Block52736.hc1652909, hpExp := Block52736.hpExp652909, ht := by decide },
  { original := ⟨52916, by norm_num⟩, p := 652913, hp := Block52736.hp652913, r := 56792, t := 538412, hrt := by decide, hc1 := Block52736.hc1652913, hpExp := Block52736.hpExp652913, ht := by decide },
  { original := ⟨52917, by norm_num⟩, p := 652913, hp := Block52736.hp652913, r := 191179, t := 553740, hrt := by decide, hc1 := Block52736.hc1652913, hpExp := Block52736.hpExp652913, ht := by decide },
  { original := ⟨52918, by norm_num⟩, p := 652913, hp := Block52736.hp652913, r := 629889, t := 213674, hrt := by decide, hc1 := Block52736.hc1652913, hpExp := Block52736.hpExp652913, ht := by decide },
  { original := ⟨52919, by norm_num⟩, p := 652931, hp := Block52736.hp652931, r := 444555, t := 93749, hrt := by decide, hc1 := Block52736.hc1652931, hpExp := Block52736.hpExp652931, ht := by decide },
  { original := ⟨52920, by norm_num⟩, p := 652937, hp := Block52736.hp652937, r := 452234, t := 616499, hrt := by decide, hc1 := Block52736.hc1652937, hpExp := Block52736.hpExp652937, ht := by decide },
  { original := ⟨52921, by norm_num⟩, p := 652943, hp := Block52736.hp652943, r := 580076, t := 550491, hrt := by decide, hc1 := Block52736.hc1652943, hpExp := Block52736.hpExp652943, ht := by decide },
  { original := ⟨52922, by norm_num⟩, p := 652957, hp := Block52736.hp652957, r := 260711, t := 494778, hrt := by decide, hc1 := Block52736.hc1652957, hpExp := Block52736.hpExp652957, ht := by decide },
  { original := ⟨52923, by norm_num⟩, p := 652957, hp := Block52736.hp652957, r := 289281, t := 298337, hrt := by decide, hc1 := Block52736.hc1652957, hpExp := Block52736.hpExp652957, ht := by decide },
  { original := ⟨52924, by norm_num⟩, p := 652957, hp := Block52736.hp652957, r := 472188, t := 512799, hrt := by decide, hc1 := Block52736.hc1652957, hpExp := Block52736.hpExp652957, ht := by decide },
  { original := ⟨52925, by norm_num⟩, p := 652969, hp := Block52736.hp652969, r := 202426, t := 433978, hrt := by decide, hc1 := Block52736.hc1652969, hpExp := Block52736.hpExp652969, ht := by decide },
  { original := ⟨52926, by norm_num⟩, p := 652999, hp := Block52736.hp652999, r := 282139, t := 53581, hrt := by decide, hc1 := Block52736.hc1652999, hpExp := Block52736.hpExp652999, ht := by decide },
  { original := ⟨52927, by norm_num⟩, p := 653033, hp := Block52736.hp653033, r := 189405, t := 593312, hrt := by decide, hc1 := Block52736.hc1653033, hpExp := Block52736.hpExp653033, ht := by decide },
  { original := ⟨52928, by norm_num⟩, p := 653057, hp := Block52736.hp653057, r := 484311, t := 46208, hrt := by decide, hc1 := Block52736.hc1653057, hpExp := Block52736.hpExp653057, ht := by decide },
  { original := ⟨52929, by norm_num⟩, p := 653143, hp := Block52736.hp653143, r := 281309, t := 11857, hrt := by decide, hc1 := Block52736.hc1653143, hpExp := Block52736.hpExp653143, ht := by decide },
  { original := ⟨52930, by norm_num⟩, p := 653153, hp := Block52736.hp653153, r := 510194, t := 425729, hrt := by decide, hc1 := Block52736.hc1653153, hpExp := Block52736.hpExp653153, ht := by decide },
  { original := ⟨52931, by norm_num⟩, p := 653197, hp := Block52736.hp653197, r := 473409, t := 279977, hrt := by decide, hc1 := Block52736.hc1653197, hpExp := Block52736.hpExp653197, ht := by decide },
  { original := ⟨52932, by norm_num⟩, p := 653209, hp := Block52736.hp653209, r := 631340, t := 373348, hrt := by decide, hc1 := Block52736.hc1653209, hpExp := Block52736.hpExp653209, ht := by decide },
  { original := ⟨52933, by norm_num⟩, p := 653243, hp := Block52736.hp653243, r := 415620, t := 28556, hrt := by decide, hc1 := Block52736.hc1653243, hpExp := Block52736.hpExp653243, ht := by decide },
  { original := ⟨52934, by norm_num⟩, p := 653267, hp := Block52736.hp653267, r := 406932, t := 39444, hrt := by decide, hc1 := Block52736.hc1653267, hpExp := Block52736.hpExp653267, ht := by decide },
  { original := ⟨52935, by norm_num⟩, p := 653273, hp := Block52736.hp653273, r := 554391, t := 461071, hrt := by decide, hc1 := Block52736.hc1653273, hpExp := Block52736.hpExp653273, ht := by decide },
  { original := ⟨52936, by norm_num⟩, p := 653281, hp := Block52736.hp653281, r := 247007, t := 515297, hrt := by decide, hc1 := Block52736.hc1653281, hpExp := Block52736.hpExp653281, ht := by decide },
  { original := ⟨52937, by norm_num⟩, p := 653281, hp := Block52736.hp653281, r := 298574, t := 561236, hrt := by decide, hc1 := Block52736.hc1653281, hpExp := Block52736.hpExp653281, ht := by decide },
  { original := ⟨52938, by norm_num⟩, p := 653281, hp := Block52736.hp653281, r := 607290, t := 230029, hrt := by decide, hc1 := Block52736.hc1653281, hpExp := Block52736.hpExp653281, ht := by decide },
  { original := ⟨52939, by norm_num⟩, p := 653311, hp := Block52736.hp653311, r := 296788, t := 596366, hrt := by decide, hc1 := Block52736.hc1653311, hpExp := Block52736.hpExp653311, ht := by decide },
  { original := ⟨52940, by norm_num⟩, p := 653357, hp := Block52736.hp653357, r := 42115, t := 44926, hrt := by decide, hc1 := Block52736.hc1653357, hpExp := Block52736.hpExp653357, ht := by decide },
  { original := ⟨52941, by norm_num⟩, p := 653357, hp := Block52736.hp653357, r := 632171, t := 553428, hrt := by decide, hc1 := Block52736.hc1653357, hpExp := Block52736.hpExp653357, ht := by decide },
  { original := ⟨52942, by norm_num⟩, p := 653357, hp := Block52736.hp653357, r := 653301, t := 55003, hrt := by decide, hc1 := Block52736.hc1653357, hpExp := Block52736.hpExp653357, ht := by decide },
  { original := ⟨52943, by norm_num⟩, p := 653363, hp := Block52736.hp653363, r := 354854, t := 464678, hrt := by decide, hc1 := Block52736.hc1653363, hpExp := Block52736.hpExp653363, ht := by decide },
  { original := ⟨52944, by norm_num⟩, p := 653431, hp := Block52736.hp653431, r := 39376, t := 175295, hrt := by decide, hc1 := Block52736.hc1653431, hpExp := Block52736.hpExp653431, ht := by decide },
  { original := ⟨52945, by norm_num⟩, p := 653473, hp := Block52736.hp653473, r := 551902, t := 4516, hrt := by decide, hc1 := Block52736.hc1653473, hpExp := Block52736.hpExp653473, ht := by decide },
  { original := ⟨52946, by norm_num⟩, p := 653491, hp := Block52736.hp653491, r := 64160, t := 199546, hrt := by decide, hc1 := Block52736.hc1653491, hpExp := Block52736.hpExp653491, ht := by decide },
  { original := ⟨52947, by norm_num⟩, p := 653503, hp := Block52736.hp653503, r := 265346, t := 608334, hrt := by decide, hc1 := Block52736.hc1653503, hpExp := Block52736.hpExp653503, ht := by decide },
  { original := ⟨52948, by norm_num⟩, p := 653507, hp := Block52736.hp653507, r := 159848, t := 321922, hrt := by decide, hc1 := Block52736.hc1653507, hpExp := Block52736.hpExp653507, ht := by decide },
  { original := ⟨52949, by norm_num⟩, p := 653507, hp := Block52736.hp653507, r := 405728, t := 489500, hrt := by decide, hc1 := Block52736.hc1653507, hpExp := Block52736.hpExp653507, ht := by decide },
  { original := ⟨52950, by norm_num⟩, p := 653507, hp := Block52736.hp653507, r := 593687, t := 495592, hrt := by decide, hc1 := Block52736.hc1653507, hpExp := Block52736.hpExp653507, ht := by decide },
  { original := ⟨52951, by norm_num⟩, p := 653519, hp := Block52736.hp653519, r := 507784, t := 274402, hrt := by decide, hc1 := Block52736.hc1653519, hpExp := Block52736.hpExp653519, ht := by decide },
  { original := ⟨52952, by norm_num⟩, p := 653537, hp := Block52736.hp653537, r := 358149, t := 376095, hrt := by decide, hc1 := Block52736.hc1653537, hpExp := Block52736.hpExp653537, ht := by decide },
  { original := ⟨52953, by norm_num⟩, p := 653539, hp := Block52736.hp653539, r := 2680, t := 275988, hrt := by decide, hc1 := Block52736.hc1653539, hpExp := Block52736.hpExp653539, ht := by decide },
  { original := ⟨52954, by norm_num⟩, p := 653539, hp := Block52736.hp653539, r := 118478, t := 625115, hrt := by decide, hc1 := Block52736.hc1653539, hpExp := Block52736.hpExp653539, ht := by decide },
  { original := ⟨52955, by norm_num⟩, p := 653539, hp := Block52736.hp653539, r := 564517, t := 405975, hrt := by decide, hc1 := Block52736.hc1653539, hpExp := Block52736.hpExp653539, ht := by decide },
  { original := ⟨52956, by norm_num⟩, p := 653561, hp := Block52736.hp653561, r := 91014, t := 7287, hrt := by decide, hc1 := Block52736.hc1653561, hpExp := Block52736.hpExp653561, ht := by decide },
  { original := ⟨52957, by norm_num⟩, p := 653593, hp := Block52736.hp653593, r := 382558, t := 190455, hrt := by decide, hc1 := Block52736.hc1653593, hpExp := Block52736.hpExp653593, ht := by decide },
  { original := ⟨52958, by norm_num⟩, p := 653617, hp := Block52736.hp653617, r := 596657, t := 422169, hrt := by decide, hc1 := Block52736.hc1653617, hpExp := Block52736.hpExp653617, ht := by decide },
  { original := ⟨52959, by norm_num⟩, p := 653621, hp := Block52736.hp653621, r := 325661, t := 189378, hrt := by decide, hc1 := Block52736.hc1653621, hpExp := Block52736.hpExp653621, ht := by decide },
  { original := ⟨52960, by norm_num⟩, p := 653641, hp := Block52736.hp653641, r := 628144, t := 183018, hrt := by decide, hc1 := Block52736.hc1653641, hpExp := Block52736.hpExp653641, ht := by decide },
  { original := ⟨52961, by norm_num⟩, p := 653651, hp := Block52736.hp653651, r := 106200, t := 199747, hrt := by decide, hc1 := Block52736.hc1653651, hpExp := Block52736.hpExp653651, ht := by decide },
  { original := ⟨52962, by norm_num⟩, p := 653687, hp := Block52736.hp653687, r := 378450, t := 433455, hrt := by decide, hc1 := Block52736.hc1653687, hpExp := Block52736.hpExp653687, ht := by decide },
  { original := ⟨52963, by norm_num⟩, p := 653687, hp := Block52736.hp653687, r := 557853, t := 164542, hrt := by decide, hc1 := Block52736.hc1653687, hpExp := Block52736.hpExp653687, ht := by decide },
  { original := ⟨52964, by norm_num⟩, p := 653687, hp := Block52736.hp653687, r := 579595, t := 55690, hrt := by decide, hc1 := Block52736.hc1653687, hpExp := Block52736.hpExp653687, ht := by decide },
  { original := ⟨52965, by norm_num⟩, p := 653711, hp := Block52736.hp653711, r := 593871, t := 38012, hrt := by decide, hc1 := Block52736.hc1653711, hpExp := Block52736.hpExp653711, ht := by decide },
  { original := ⟨52966, by norm_num⟩, p := 653749, hp := Block52736.hp653749, r := 492573, t := 80435, hrt := by decide, hc1 := Block52736.hc1653749, hpExp := Block52736.hpExp653749, ht := by decide },
  { original := ⟨52967, by norm_num⟩, p := 653761, hp := Block52736.hp653761, r := 302798, t := 557435, hrt := by decide, hc1 := Block52736.hc1653761, hpExp := Block52736.hpExp653761, ht := by decide },
  { original := ⟨52968, by norm_num⟩, p := 653761, hp := Block52736.hp653761, r := 354001, t := 91068, hrt := by decide, hc1 := Block52736.hc1653761, hpExp := Block52736.hpExp653761, ht := by decide },
  { original := ⟨52969, by norm_num⟩, p := 653761, hp := Block52736.hp653761, r := 492458, t := 5258, hrt := by decide, hc1 := Block52736.hc1653761, hpExp := Block52736.hpExp653761, ht := by decide },
  { original := ⟨52970, by norm_num⟩, p := 653777, hp := Block52736.hp653777, r := 194654, t := 551023, hrt := by decide, hc1 := Block52736.hc1653777, hpExp := Block52736.hpExp653777, ht := by decide },
  { original := ⟨52971, by norm_num⟩, p := 653789, hp := Block52736.hp653789, r := 77622, t := 543978, hrt := by decide, hc1 := Block52736.hc1653789, hpExp := Block52736.hpExp653789, ht := by decide },
  { original := ⟨52972, by norm_num⟩, p := 653789, hp := Block52736.hp653789, r := 102610, t := 399592, hrt := by decide, hc1 := Block52736.hc1653789, hpExp := Block52736.hpExp653789, ht := by decide },
  { original := ⟨52973, by norm_num⟩, p := 653789, hp := Block52736.hp653789, r := 452394, t := 364008, hrt := by decide, hc1 := Block52736.hc1653789, hpExp := Block52736.hpExp653789, ht := by decide },
  { original := ⟨52974, by norm_num⟩, p := 653797, hp := Block52736.hp653797, r := 555068, t := 614173, hrt := by decide, hc1 := Block52736.hc1653797, hpExp := Block52736.hpExp653797, ht := by decide },
  { original := ⟨52975, by norm_num⟩, p := 653801, hp := Block52736.hp653801, r := 599491, t := 395533, hrt := by decide, hc1 := Block52736.hc1653801, hpExp := Block52736.hpExp653801, ht := by decide },
  { original := ⟨52976, by norm_num⟩, p := 653819, hp := Block52736.hp653819, r := 525576, t := 335122, hrt := by decide, hc1 := Block52736.hc1653819, hpExp := Block52736.hpExp653819, ht := by decide },
  { original := ⟨52977, by norm_num⟩, p := 653831, hp := Block52736.hp653831, r := 51934, t := 30995, hrt := by decide, hc1 := Block52736.hc1653831, hpExp := Block52736.hpExp653831, ht := by decide },
  { original := ⟨52978, by norm_num⟩, p := 653881, hp := Block52736.hp653881, r := 46334, t := 184767, hrt := by decide, hc1 := Block52736.hc1653881, hpExp := Block52736.hpExp653881, ht := by decide },
  { original := ⟨52979, by norm_num⟩, p := 653893, hp := Block52736.hp653893, r := 58645, t := 299009, hrt := by decide, hc1 := Block52736.hc1653893, hpExp := Block52736.hpExp653893, ht := by decide },
  { original := ⟨52980, by norm_num⟩, p := 653903, hp := Block52736.hp653903, r := 13117, t := 21493, hrt := by decide, hc1 := Block52736.hc1653903, hpExp := Block52736.hpExp653903, ht := by decide },
  { original := ⟨52981, by norm_num⟩, p := 653903, hp := Block52736.hp653903, r := 49019, t := 368187, hrt := by decide, hc1 := Block52736.hc1653903, hpExp := Block52736.hpExp653903, ht := by decide },
  { original := ⟨52982, by norm_num⟩, p := 653903, hp := Block52736.hp653903, r := 64104, t := 264223, hrt := by decide, hc1 := Block52736.hc1653903, hpExp := Block52736.hpExp653903, ht := by decide },
  { original := ⟨52983, by norm_num⟩, p := 653927, hp := Block52736.hp653927, r := 275978, t := 49676, hrt := by decide, hc1 := Block52736.hc1653927, hpExp := Block52736.hpExp653927, ht := by decide },
  { original := ⟨52984, by norm_num⟩, p := 653929, hp := Block52736.hp653929, r := 88243, t := 355153, hrt := by decide, hc1 := Block52736.hc1653929, hpExp := Block52736.hpExp653929, ht := by decide },
  { original := ⟨52985, by norm_num⟩, p := 653941, hp := Block52736.hp653941, r := 193615, t := 219637, hrt := by decide, hc1 := Block52736.hc1653941, hpExp := Block52736.hpExp653941, ht := by decide },
  { original := ⟨52986, by norm_num⟩, p := 653951, hp := Block52736.hp653951, r := 325932, t := 29428, hrt := by decide, hc1 := Block52736.hc1653951, hpExp := Block52736.hpExp653951, ht := by decide },
  { original := ⟨52987, by norm_num⟩, p := 653951, hp := Block52736.hp653951, r := 345267, t := 499063, hrt := by decide, hc1 := Block52736.hc1653951, hpExp := Block52736.hpExp653951, ht := by decide },
  { original := ⟨52988, by norm_num⟩, p := 653951, hp := Block52736.hp653951, r := 506527, t := 125460, hrt := by decide, hc1 := Block52736.hc1653951, hpExp := Block52736.hpExp653951, ht := by decide },
  { original := ⟨52989, by norm_num⟩, p := 653963, hp := Block52736.hp653963, r := 250090, t := 161764, hrt := by decide, hc1 := Block52736.hc1653963, hpExp := Block52736.hpExp653963, ht := by decide },
  { original := ⟨52990, by norm_num⟩, p := 653969, hp := Block52736.hp653969, r := 374128, t := 351499, hrt := by decide, hc1 := Block52736.hc1653969, hpExp := Block52736.hpExp653969, ht := by decide },
  { original := ⟨52991, by norm_num⟩, p := 653977, hp := Block52736.hp653977, r := 57962, t := 393366, hrt := by decide, hc1 := Block52736.hc1653977, hpExp := Block52736.hpExp653977, ht := by decide },
  { original := ⟨52992, by norm_num⟩, p := 653993, hp := Block52736.hp653993, r := 76270, t := 66887, hrt := by decide, hc1 := Block52736.hc1653993, hpExp := Block52736.hpExp653993, ht := by decide },
  { original := ⟨52993, by norm_num⟩, p := 653993, hp := Block52736.hp653993, r := 250898, t := 432318, hrt := by decide, hc1 := Block52736.hc1653993, hpExp := Block52736.hpExp653993, ht := by decide },
  { original := ⟨52994, by norm_num⟩, p := 653993, hp := Block52736.hp653993, r := 363899, t := 154788, hrt := by decide, hc1 := Block52736.hc1653993, hpExp := Block52736.hpExp653993, ht := by decide },
  { original := ⟨52995, by norm_num⟩, p := 654019, hp := Block52736.hp654019, r := 460212, t := 585566, hrt := by decide, hc1 := Block52736.hc1654019, hpExp := Block52736.hpExp654019, ht := by decide },
  { original := ⟨52996, by norm_num⟩, p := 654023, hp := Block52736.hp654023, r := 265513, t := 638957, hrt := by decide, hc1 := Block52736.hc1654023, hpExp := Block52736.hpExp654023, ht := by decide },
  { original := ⟨52997, by norm_num⟩, p := 654029, hp := Block52736.hp654029, r := 13740, t := 491101, hrt := by decide, hc1 := Block52736.hc1654029, hpExp := Block52736.hpExp654029, ht := by decide },
  { original := ⟨52998, by norm_num⟩, p := 654047, hp := Block52736.hp654047, r := 6014, t := 113892, hrt := by decide, hc1 := Block52736.hc1654047, hpExp := Block52736.hpExp654047, ht := by decide },
  { original := ⟨52999, by norm_num⟩, p := 654047, hp := Block52736.hp654047, r := 341575, t := 462340, hrt := by decide, hc1 := Block52736.hc1654047, hpExp := Block52736.hpExp654047, ht := by decide },
  { original := ⟨53000, by norm_num⟩, p := 654047, hp := Block52736.hp654047, r := 599511, t := 77815, hrt := by decide, hc1 := Block52736.hc1654047, hpExp := Block52736.hpExp654047, ht := by decide },
  { original := ⟨53001, by norm_num⟩, p := 654067, hp := Block52736.hp654067, r := 632898, t := 44181, hrt := by decide, hc1 := Block52736.hc1654067, hpExp := Block52736.hpExp654067, ht := by decide },
  { original := ⟨53002, by norm_num⟩, p := 654107, hp := Block52736.hp654107, r := 102764, t := 79057, hrt := by decide, hc1 := Block52736.hc1654107, hpExp := Block52736.hpExp654107, ht := by decide },
  { original := ⟨53003, by norm_num⟩, p := 654127, hp := Block52736.hp654127, r := 299716, t := 283282, hrt := by decide, hc1 := Block52736.hc1654127, hpExp := Block52736.hpExp654127, ht := by decide },
  { original := ⟨53004, by norm_num⟩, p := 654149, hp := Block52736.hp654149, r := 13240, t := 368463, hrt := by decide, hc1 := Block52736.hc1654149, hpExp := Block52736.hpExp654149, ht := by decide },
  { original := ⟨53005, by norm_num⟩, p := 654161, hp := Block52736.hp654161, r := 353879, t := 20071, hrt := by decide, hc1 := Block52736.hc1654161, hpExp := Block52736.hpExp654161, ht := by decide },
  { original := ⟨53006, by norm_num⟩, p := 654163, hp := Block52736.hp654163, r := 176508, t := 581009, hrt := by decide, hc1 := Block52736.hc1654163, hpExp := Block52736.hpExp654163, ht := by decide },
  { original := ⟨53007, by norm_num⟩, p := 654163, hp := Block52736.hp654163, r := 361822, t := 562703, hrt := by decide, hc1 := Block52736.hc1654163, hpExp := Block52736.hpExp654163, ht := by decide },
  { original := ⟨53008, by norm_num⟩, p := 654163, hp := Block52736.hp654163, r := 563306, t := 164614, hrt := by decide, hc1 := Block52736.hc1654163, hpExp := Block52736.hpExp654163, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime52736 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert52736 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert52736_original : CertSeq 52736 cert52736 := by intro i; fin_cases i <;> rfl

theorem cert52736_rawRoot (i : Fin 256) : rawEval (cert52736 i).p (cert52736 i).r = 0 := by
  exact cert_rawRoot (cert52736 i)

@[simp] theorem prime52736_absNorm (i : Fin 256) :
    (prime52736 i).asIdeal.absNorm = (cert52736 i).p := by
  simp [prime52736]

@[simp] theorem prime52736_inertiaDeg (i : Fin 256) :
    (prime52736 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime52736]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert52736_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert52736_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime52736_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime52736_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
