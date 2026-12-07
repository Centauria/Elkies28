import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block84736
theorem hp1086817 : Nat.Prime 1086817 := by norm_num
theorem hc11086817 : (K28Cubic.c1 : ZMod 1086817) ≠ 0 := by decide
theorem hpExp1086817 : ¬ 1086817 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1086817 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1086859 : Nat.Prime 1086859 := by norm_num
theorem hc11086859 : (K28Cubic.c1 : ZMod 1086859) ≠ 0 := by decide
theorem hpExp1086859 : ¬ 1086859 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1086859 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1086863 : Nat.Prime 1086863 := by norm_num
theorem hc11086863 : (K28Cubic.c1 : ZMod 1086863) ≠ 0 := by decide
theorem hpExp1086863 : ¬ 1086863 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1086863 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1086901 : Nat.Prime 1086901 := by norm_num
theorem hc11086901 : (K28Cubic.c1 : ZMod 1086901) ≠ 0 := by decide
theorem hpExp1086901 : ¬ 1086901 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1086901 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1086919 : Nat.Prime 1086919 := by norm_num
theorem hc11086919 : (K28Cubic.c1 : ZMod 1086919) ≠ 0 := by decide
theorem hpExp1086919 : ¬ 1086919 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1086919 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1086923 : Nat.Prime 1086923 := by norm_num
theorem hc11086923 : (K28Cubic.c1 : ZMod 1086923) ≠ 0 := by decide
theorem hpExp1086923 : ¬ 1086923 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1086923 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1086931 : Nat.Prime 1086931 := by norm_num
theorem hc11086931 : (K28Cubic.c1 : ZMod 1086931) ≠ 0 := by decide
theorem hpExp1086931 : ¬ 1086931 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1086931 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1086937 : Nat.Prime 1086937 := by norm_num
theorem hc11086937 : (K28Cubic.c1 : ZMod 1086937) ≠ 0 := by decide
theorem hpExp1086937 : ¬ 1086937 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1086937 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1086989 : Nat.Prime 1086989 := by norm_num
theorem hc11086989 : (K28Cubic.c1 : ZMod 1086989) ≠ 0 := by decide
theorem hpExp1086989 : ¬ 1086989 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1086989 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1087027 : Nat.Prime 1087027 := by norm_num
theorem hc11087027 : (K28Cubic.c1 : ZMod 1087027) ≠ 0 := by decide
theorem hpExp1087027 : ¬ 1087027 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1087027 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1087061 : Nat.Prime 1087061 := by norm_num
theorem hc11087061 : (K28Cubic.c1 : ZMod 1087061) ≠ 0 := by decide
theorem hpExp1087061 : ¬ 1087061 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1087061 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1087091 : Nat.Prime 1087091 := by norm_num
theorem hc11087091 : (K28Cubic.c1 : ZMod 1087091) ≠ 0 := by decide
theorem hpExp1087091 : ¬ 1087091 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1087091 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1087109 : Nat.Prime 1087109 := by norm_num
theorem hc11087109 : (K28Cubic.c1 : ZMod 1087109) ≠ 0 := by decide
theorem hpExp1087109 : ¬ 1087109 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1087109 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1087159 : Nat.Prime 1087159 := by norm_num
theorem hc11087159 : (K28Cubic.c1 : ZMod 1087159) ≠ 0 := by decide
theorem hpExp1087159 : ¬ 1087159 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1087159 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1087241 : Nat.Prime 1087241 := by norm_num
theorem hc11087241 : (K28Cubic.c1 : ZMod 1087241) ≠ 0 := by decide
theorem hpExp1087241 : ¬ 1087241 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1087241 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1087249 : Nat.Prime 1087249 := by norm_num
theorem hc11087249 : (K28Cubic.c1 : ZMod 1087249) ≠ 0 := by decide
theorem hpExp1087249 : ¬ 1087249 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1087249 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1087259 : Nat.Prime 1087259 := by norm_num
theorem hc11087259 : (K28Cubic.c1 : ZMod 1087259) ≠ 0 := by decide
theorem hpExp1087259 : ¬ 1087259 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1087259 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1087271 : Nat.Prime 1087271 := by norm_num
theorem hc11087271 : (K28Cubic.c1 : ZMod 1087271) ≠ 0 := by decide
theorem hpExp1087271 : ¬ 1087271 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1087271 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1087301 : Nat.Prime 1087301 := by norm_num
theorem hc11087301 : (K28Cubic.c1 : ZMod 1087301) ≠ 0 := by decide
theorem hpExp1087301 : ¬ 1087301 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1087301 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1087309 : Nat.Prime 1087309 := by norm_num
theorem hc11087309 : (K28Cubic.c1 : ZMod 1087309) ≠ 0 := by decide
theorem hpExp1087309 : ¬ 1087309 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1087309 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1087379 : Nat.Prime 1087379 := by norm_num
theorem hc11087379 : (K28Cubic.c1 : ZMod 1087379) ≠ 0 := by decide
theorem hpExp1087379 : ¬ 1087379 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1087379 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1087381 : Nat.Prime 1087381 := by norm_num
theorem hc11087381 : (K28Cubic.c1 : ZMod 1087381) ≠ 0 := by decide
theorem hpExp1087381 : ¬ 1087381 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1087381 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1087391 : Nat.Prime 1087391 := by norm_num
theorem hc11087391 : (K28Cubic.c1 : ZMod 1087391) ≠ 0 := by decide
theorem hpExp1087391 : ¬ 1087391 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1087391 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1087423 : Nat.Prime 1087423 := by norm_num
theorem hc11087423 : (K28Cubic.c1 : ZMod 1087423) ≠ 0 := by decide
theorem hpExp1087423 : ¬ 1087423 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1087423 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1087451 : Nat.Prime 1087451 := by norm_num
theorem hc11087451 : (K28Cubic.c1 : ZMod 1087451) ≠ 0 := by decide
theorem hpExp1087451 : ¬ 1087451 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1087451 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1087453 : Nat.Prime 1087453 := by norm_num
theorem hc11087453 : (K28Cubic.c1 : ZMod 1087453) ≠ 0 := by decide
theorem hpExp1087453 : ¬ 1087453 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1087453 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1087459 : Nat.Prime 1087459 := by norm_num
theorem hc11087459 : (K28Cubic.c1 : ZMod 1087459) ≠ 0 := by decide
theorem hpExp1087459 : ¬ 1087459 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1087459 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1087483 : Nat.Prime 1087483 := by norm_num
theorem hc11087483 : (K28Cubic.c1 : ZMod 1087483) ≠ 0 := by decide
theorem hpExp1087483 : ¬ 1087483 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1087483 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1087519 : Nat.Prime 1087519 := by norm_num
theorem hc11087519 : (K28Cubic.c1 : ZMod 1087519) ≠ 0 := by decide
theorem hpExp1087519 : ¬ 1087519 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1087519 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1087543 : Nat.Prime 1087543 := by norm_num
theorem hc11087543 : (K28Cubic.c1 : ZMod 1087543) ≠ 0 := by decide
theorem hpExp1087543 : ¬ 1087543 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1087543 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1087553 : Nat.Prime 1087553 := by norm_num
theorem hc11087553 : (K28Cubic.c1 : ZMod 1087553) ≠ 0 := by decide
theorem hpExp1087553 : ¬ 1087553 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1087553 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1087591 : Nat.Prime 1087591 := by norm_num
theorem hc11087591 : (K28Cubic.c1 : ZMod 1087591) ≠ 0 := by decide
theorem hpExp1087591 : ¬ 1087591 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1087591 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1087631 : Nat.Prime 1087631 := by norm_num
theorem hc11087631 : (K28Cubic.c1 : ZMod 1087631) ≠ 0 := by decide
theorem hpExp1087631 : ¬ 1087631 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1087631 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1087657 : Nat.Prime 1087657 := by norm_num
theorem hc11087657 : (K28Cubic.c1 : ZMod 1087657) ≠ 0 := by decide
theorem hpExp1087657 : ¬ 1087657 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1087657 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1087687 : Nat.Prime 1087687 := by norm_num
theorem hc11087687 : (K28Cubic.c1 : ZMod 1087687) ≠ 0 := by decide
theorem hpExp1087687 : ¬ 1087687 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1087687 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1087717 : Nat.Prime 1087717 := by norm_num
theorem hc11087717 : (K28Cubic.c1 : ZMod 1087717) ≠ 0 := by decide
theorem hpExp1087717 : ¬ 1087717 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1087717 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1087729 : Nat.Prime 1087729 := by norm_num
theorem hc11087729 : (K28Cubic.c1 : ZMod 1087729) ≠ 0 := by decide
theorem hpExp1087729 : ¬ 1087729 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1087729 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1087747 : Nat.Prime 1087747 := by norm_num
theorem hc11087747 : (K28Cubic.c1 : ZMod 1087747) ≠ 0 := by decide
theorem hpExp1087747 : ¬ 1087747 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1087747 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1087753 : Nat.Prime 1087753 := by norm_num
theorem hc11087753 : (K28Cubic.c1 : ZMod 1087753) ≠ 0 := by decide
theorem hpExp1087753 : ¬ 1087753 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1087753 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1087787 : Nat.Prime 1087787 := by norm_num
theorem hc11087787 : (K28Cubic.c1 : ZMod 1087787) ≠ 0 := by decide
theorem hpExp1087787 : ¬ 1087787 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1087787 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1087789 : Nat.Prime 1087789 := by norm_num
theorem hc11087789 : (K28Cubic.c1 : ZMod 1087789) ≠ 0 := by decide
theorem hpExp1087789 : ¬ 1087789 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1087789 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1087811 : Nat.Prime 1087811 := by norm_num
theorem hc11087811 : (K28Cubic.c1 : ZMod 1087811) ≠ 0 := by decide
theorem hpExp1087811 : ¬ 1087811 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1087811 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1087817 : Nat.Prime 1087817 := by norm_num
theorem hc11087817 : (K28Cubic.c1 : ZMod 1087817) ≠ 0 := by decide
theorem hpExp1087817 : ¬ 1087817 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1087817 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1087841 : Nat.Prime 1087841 := by norm_num
theorem hc11087841 : (K28Cubic.c1 : ZMod 1087841) ≠ 0 := by decide
theorem hpExp1087841 : ¬ 1087841 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1087841 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1087843 : Nat.Prime 1087843 := by norm_num
theorem hc11087843 : (K28Cubic.c1 : ZMod 1087843) ≠ 0 := by decide
theorem hpExp1087843 : ¬ 1087843 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1087843 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1087861 : Nat.Prime 1087861 := by norm_num
theorem hc11087861 : (K28Cubic.c1 : ZMod 1087861) ≠ 0 := by decide
theorem hpExp1087861 : ¬ 1087861 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1087861 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1087873 : Nat.Prime 1087873 := by norm_num
theorem hc11087873 : (K28Cubic.c1 : ZMod 1087873) ≠ 0 := by decide
theorem hpExp1087873 : ¬ 1087873 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1087873 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1087903 : Nat.Prime 1087903 := by norm_num
theorem hc11087903 : (K28Cubic.c1 : ZMod 1087903) ≠ 0 := by decide
theorem hpExp1087903 : ¬ 1087903 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1087903 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1087963 : Nat.Prime 1087963 := by norm_num
theorem hc11087963 : (K28Cubic.c1 : ZMod 1087963) ≠ 0 := by decide
theorem hpExp1087963 : ¬ 1087963 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1087963 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1087973 : Nat.Prime 1087973 := by norm_num
theorem hc11087973 : (K28Cubic.c1 : ZMod 1087973) ≠ 0 := by decide
theorem hpExp1087973 : ¬ 1087973 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1087973 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1087981 : Nat.Prime 1087981 := by norm_num
theorem hc11087981 : (K28Cubic.c1 : ZMod 1087981) ≠ 0 := by decide
theorem hpExp1087981 : ¬ 1087981 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1087981 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1088023 : Nat.Prime 1088023 := by norm_num
theorem hc11088023 : (K28Cubic.c1 : ZMod 1088023) ≠ 0 := by decide
theorem hpExp1088023 : ¬ 1088023 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1088023 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1088027 : Nat.Prime 1088027 := by norm_num
theorem hc11088027 : (K28Cubic.c1 : ZMod 1088027) ≠ 0 := by decide
theorem hpExp1088027 : ¬ 1088027 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1088027 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1088039 : Nat.Prime 1088039 := by norm_num
theorem hc11088039 : (K28Cubic.c1 : ZMod 1088039) ≠ 0 := by decide
theorem hpExp1088039 : ¬ 1088039 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1088039 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1088053 : Nat.Prime 1088053 := by norm_num
theorem hc11088053 : (K28Cubic.c1 : ZMod 1088053) ≠ 0 := by decide
theorem hpExp1088053 : ¬ 1088053 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1088053 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1088071 : Nat.Prime 1088071 := by norm_num
theorem hc11088071 : (K28Cubic.c1 : ZMod 1088071) ≠ 0 := by decide
theorem hpExp1088071 : ¬ 1088071 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1088071 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1088081 : Nat.Prime 1088081 := by norm_num
theorem hc11088081 : (K28Cubic.c1 : ZMod 1088081) ≠ 0 := by decide
theorem hpExp1088081 : ¬ 1088081 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1088081 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1088089 : Nat.Prime 1088089 := by norm_num
theorem hc11088089 : (K28Cubic.c1 : ZMod 1088089) ≠ 0 := by decide
theorem hpExp1088089 : ¬ 1088089 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1088089 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1088093 : Nat.Prime 1088093 := by norm_num
theorem hc11088093 : (K28Cubic.c1 : ZMod 1088093) ≠ 0 := by decide
theorem hpExp1088093 : ¬ 1088093 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1088093 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1088159 : Nat.Prime 1088159 := by norm_num
theorem hc11088159 : (K28Cubic.c1 : ZMod 1088159) ≠ 0 := by decide
theorem hpExp1088159 : ¬ 1088159 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1088159 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1088209 : Nat.Prime 1088209 := by norm_num
theorem hc11088209 : (K28Cubic.c1 : ZMod 1088209) ≠ 0 := by decide
theorem hpExp1088209 : ¬ 1088209 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1088209 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1088239 : Nat.Prime 1088239 := by norm_num
theorem hc11088239 : (K28Cubic.c1 : ZMod 1088239) ≠ 0 := by decide
theorem hpExp1088239 : ¬ 1088239 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1088239 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1088251 : Nat.Prime 1088251 := by norm_num
theorem hc11088251 : (K28Cubic.c1 : ZMod 1088251) ≠ 0 := by decide
theorem hpExp1088251 : ¬ 1088251 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1088251 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1088267 : Nat.Prime 1088267 := by norm_num
theorem hc11088267 : (K28Cubic.c1 : ZMod 1088267) ≠ 0 := by decide
theorem hpExp1088267 : ¬ 1088267 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1088267 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1088293 : Nat.Prime 1088293 := by norm_num
theorem hc11088293 : (K28Cubic.c1 : ZMod 1088293) ≠ 0 := by decide
theorem hpExp1088293 : ¬ 1088293 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1088293 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1088371 : Nat.Prime 1088371 := by norm_num
theorem hc11088371 : (K28Cubic.c1 : ZMod 1088371) ≠ 0 := by decide
theorem hpExp1088371 : ¬ 1088371 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1088371 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1088393 : Nat.Prime 1088393 := by norm_num
theorem hc11088393 : (K28Cubic.c1 : ZMod 1088393) ≠ 0 := by decide
theorem hpExp1088393 : ¬ 1088393 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1088393 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1088407 : Nat.Prime 1088407 := by norm_num
theorem hc11088407 : (K28Cubic.c1 : ZMod 1088407) ≠ 0 := by decide
theorem hpExp1088407 : ¬ 1088407 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1088407 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1088431 : Nat.Prime 1088431 := by norm_num
theorem hc11088431 : (K28Cubic.c1 : ZMod 1088431) ≠ 0 := by decide
theorem hpExp1088431 : ¬ 1088431 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1088431 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1088443 : Nat.Prime 1088443 := by norm_num
theorem hc11088443 : (K28Cubic.c1 : ZMod 1088443) ≠ 0 := by decide
theorem hpExp1088443 : ¬ 1088443 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1088443 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1088447 : Nat.Prime 1088447 := by norm_num
theorem hc11088447 : (K28Cubic.c1 : ZMod 1088447) ≠ 0 := by decide
theorem hpExp1088447 : ¬ 1088447 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1088447 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1088449 : Nat.Prime 1088449 := by norm_num
theorem hc11088449 : (K28Cubic.c1 : ZMod 1088449) ≠ 0 := by decide
theorem hpExp1088449 : ¬ 1088449 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1088449 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1088489 : Nat.Prime 1088489 := by norm_num
theorem hc11088489 : (K28Cubic.c1 : ZMod 1088489) ≠ 0 := by decide
theorem hpExp1088489 : ¬ 1088489 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1088489 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1088519 : Nat.Prime 1088519 := by norm_num
theorem hc11088519 : (K28Cubic.c1 : ZMod 1088519) ≠ 0 := by decide
theorem hpExp1088519 : ¬ 1088519 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1088519 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1088533 : Nat.Prime 1088533 := by norm_num
theorem hc11088533 : (K28Cubic.c1 : ZMod 1088533) ≠ 0 := by decide
theorem hpExp1088533 : ¬ 1088533 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1088533 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1088537 : Nat.Prime 1088537 := by norm_num
theorem hc11088537 : (K28Cubic.c1 : ZMod 1088537) ≠ 0 := by decide
theorem hpExp1088537 : ¬ 1088537 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1088537 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1088543 : Nat.Prime 1088543 := by norm_num
theorem hc11088543 : (K28Cubic.c1 : ZMod 1088543) ≠ 0 := by decide
theorem hpExp1088543 : ¬ 1088543 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1088543 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1088569 : Nat.Prime 1088569 := by norm_num
theorem hc11088569 : (K28Cubic.c1 : ZMod 1088569) ≠ 0 := by decide
theorem hpExp1088569 : ¬ 1088569 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1088569 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1088603 : Nat.Prime 1088603 := by norm_num
theorem hc11088603 : (K28Cubic.c1 : ZMod 1088603) ≠ 0 := by decide
theorem hpExp1088603 : ¬ 1088603 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1088603 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1088611 : Nat.Prime 1088611 := by norm_num
theorem hc11088611 : (K28Cubic.c1 : ZMod 1088611) ≠ 0 := by decide
theorem hpExp1088611 : ¬ 1088611 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1088611 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1088621 : Nat.Prime 1088621 := by norm_num
theorem hc11088621 : (K28Cubic.c1 : ZMod 1088621) ≠ 0 := by decide
theorem hpExp1088621 : ¬ 1088621 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1088621 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1088623 : Nat.Prime 1088623 := by norm_num
theorem hc11088623 : (K28Cubic.c1 : ZMod 1088623) ≠ 0 := by decide
theorem hpExp1088623 : ¬ 1088623 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1088623 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1088639 : Nat.Prime 1088639 := by norm_num
theorem hc11088639 : (K28Cubic.c1 : ZMod 1088639) ≠ 0 := by decide
theorem hpExp1088639 : ¬ 1088639 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1088639 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1088657 : Nat.Prime 1088657 := by norm_num
theorem hc11088657 : (K28Cubic.c1 : ZMod 1088657) ≠ 0 := by decide
theorem hpExp1088657 : ¬ 1088657 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1088657 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1088669 : Nat.Prime 1088669 := by norm_num
theorem hc11088669 : (K28Cubic.c1 : ZMod 1088669) ≠ 0 := by decide
theorem hpExp1088669 : ¬ 1088669 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1088669 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1088671 : Nat.Prime 1088671 := by norm_num
theorem hc11088671 : (K28Cubic.c1 : ZMod 1088671) ≠ 0 := by decide
theorem hpExp1088671 : ¬ 1088671 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1088671 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1088687 : Nat.Prime 1088687 := by norm_num
theorem hc11088687 : (K28Cubic.c1 : ZMod 1088687) ≠ 0 := by decide
theorem hpExp1088687 : ¬ 1088687 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1088687 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1088723 : Nat.Prime 1088723 := by norm_num
theorem hc11088723 : (K28Cubic.c1 : ZMod 1088723) ≠ 0 := by decide
theorem hpExp1088723 : ¬ 1088723 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1088723 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1088753 : Nat.Prime 1088753 := by norm_num
theorem hc11088753 : (K28Cubic.c1 : ZMod 1088753) ≠ 0 := by decide
theorem hpExp1088753 : ¬ 1088753 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1088753 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1088839 : Nat.Prime 1088839 := by norm_num
theorem hc11088839 : (K28Cubic.c1 : ZMod 1088839) ≠ 0 := by decide
theorem hpExp1088839 : ¬ 1088839 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1088839 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1088851 : Nat.Prime 1088851 := by norm_num
theorem hc11088851 : (K28Cubic.c1 : ZMod 1088851) ≠ 0 := by decide
theorem hpExp1088851 : ¬ 1088851 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1088851 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1088917 : Nat.Prime 1088917 := by norm_num
theorem hc11088917 : (K28Cubic.c1 : ZMod 1088917) ≠ 0 := by decide
theorem hpExp1088917 : ¬ 1088917 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1088917 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1088957 : Nat.Prime 1088957 := by norm_num
theorem hc11088957 : (K28Cubic.c1 : ZMod 1088957) ≠ 0 := by decide
theorem hpExp1088957 : ¬ 1088957 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1088957 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1088977 : Nat.Prime 1088977 := by norm_num
theorem hc11088977 : (K28Cubic.c1 : ZMod 1088977) ≠ 0 := by decide
theorem hpExp1088977 : ¬ 1088977 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1088977 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1088987 : Nat.Prime 1088987 := by norm_num
theorem hc11088987 : (K28Cubic.c1 : ZMod 1088987) ≠ 0 := by decide
theorem hpExp1088987 : ¬ 1088987 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1088987 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1089029 : Nat.Prime 1089029 := by norm_num
theorem hc11089029 : (K28Cubic.c1 : ZMod 1089029) ≠ 0 := by decide
theorem hpExp1089029 : ¬ 1089029 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1089029 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1089047 : Nat.Prime 1089047 := by norm_num
theorem hc11089047 : (K28Cubic.c1 : ZMod 1089047) ≠ 0 := by decide
theorem hpExp1089047 : ¬ 1089047 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1089047 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1089107 : Nat.Prime 1089107 := by norm_num
theorem hc11089107 : (K28Cubic.c1 : ZMod 1089107) ≠ 0 := by decide
theorem hpExp1089107 : ¬ 1089107 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1089107 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1089113 : Nat.Prime 1089113 := by norm_num
theorem hc11089113 : (K28Cubic.c1 : ZMod 1089113) ≠ 0 := by decide
theorem hpExp1089113 : ¬ 1089113 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1089113 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1089191 : Nat.Prime 1089191 := by norm_num
theorem hc11089191 : (K28Cubic.c1 : ZMod 1089191) ≠ 0 := by decide
theorem hpExp1089191 : ¬ 1089191 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1089191 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1089197 : Nat.Prime 1089197 := by norm_num
theorem hc11089197 : (K28Cubic.c1 : ZMod 1089197) ≠ 0 := by decide
theorem hpExp1089197 : ¬ 1089197 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1089197 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1089239 : Nat.Prime 1089239 := by norm_num
theorem hc11089239 : (K28Cubic.c1 : ZMod 1089239) ≠ 0 := by decide
theorem hpExp1089239 : ¬ 1089239 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1089239 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1089259 : Nat.Prime 1089259 := by norm_num
theorem hc11089259 : (K28Cubic.c1 : ZMod 1089259) ≠ 0 := by decide
theorem hpExp1089259 : ¬ 1089259 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1089259 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1089359 : Nat.Prime 1089359 := by norm_num
theorem hc11089359 : (K28Cubic.c1 : ZMod 1089359) ≠ 0 := by decide
theorem hpExp1089359 : ¬ 1089359 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1089359 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1089383 : Nat.Prime 1089383 := by norm_num
theorem hc11089383 : (K28Cubic.c1 : ZMod 1089383) ≠ 0 := by decide
theorem hpExp1089383 : ¬ 1089383 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1089383 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1089397 : Nat.Prime 1089397 := by norm_num
theorem hc11089397 : (K28Cubic.c1 : ZMod 1089397) ≠ 0 := by decide
theorem hpExp1089397 : ¬ 1089397 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1089397 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1089401 : Nat.Prime 1089401 := by norm_num
theorem hc11089401 : (K28Cubic.c1 : ZMod 1089401) ≠ 0 := by decide
theorem hpExp1089401 : ¬ 1089401 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1089401 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1089421 : Nat.Prime 1089421 := by norm_num
theorem hc11089421 : (K28Cubic.c1 : ZMod 1089421) ≠ 0 := by decide
theorem hpExp1089421 : ¬ 1089421 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1089421 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1089427 : Nat.Prime 1089427 := by norm_num
theorem hc11089427 : (K28Cubic.c1 : ZMod 1089427) ≠ 0 := by decide
theorem hpExp1089427 : ¬ 1089427 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1089427 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1089457 : Nat.Prime 1089457 := by norm_num
theorem hc11089457 : (K28Cubic.c1 : ZMod 1089457) ≠ 0 := by decide
theorem hpExp1089457 : ¬ 1089457 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1089457 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1089461 : Nat.Prime 1089461 := by norm_num
theorem hc11089461 : (K28Cubic.c1 : ZMod 1089461) ≠ 0 := by decide
theorem hpExp1089461 : ¬ 1089461 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1089461 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1089469 : Nat.Prime 1089469 := by norm_num
theorem hc11089469 : (K28Cubic.c1 : ZMod 1089469) ≠ 0 := by decide
theorem hpExp1089469 : ¬ 1089469 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1089469 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1089481 : Nat.Prime 1089481 := by norm_num
theorem hc11089481 : (K28Cubic.c1 : ZMod 1089481) ≠ 0 := by decide
theorem hpExp1089481 : ¬ 1089481 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1089481 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1089497 : Nat.Prime 1089497 := by norm_num
theorem hc11089497 : (K28Cubic.c1 : ZMod 1089497) ≠ 0 := by decide
theorem hpExp1089497 : ¬ 1089497 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1089497 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1089503 : Nat.Prime 1089503 := by norm_num
theorem hc11089503 : (K28Cubic.c1 : ZMod 1089503) ≠ 0 := by decide
theorem hpExp1089503 : ¬ 1089503 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1089503 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1089509 : Nat.Prime 1089509 := by norm_num
theorem hc11089509 : (K28Cubic.c1 : ZMod 1089509) ≠ 0 := by decide
theorem hpExp1089509 : ¬ 1089509 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1089509 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1089523 : Nat.Prime 1089523 := by norm_num
theorem hc11089523 : (K28Cubic.c1 : ZMod 1089523) ≠ 0 := by decide
theorem hpExp1089523 : ¬ 1089523 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1089523 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1089551 : Nat.Prime 1089551 := by norm_num
theorem hc11089551 : (K28Cubic.c1 : ZMod 1089551) ≠ 0 := by decide
theorem hpExp1089551 : ¬ 1089551 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1089551 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1089563 : Nat.Prime 1089563 := by norm_num
theorem hc11089563 : (K28Cubic.c1 : ZMod 1089563) ≠ 0 := by decide
theorem hpExp1089563 : ¬ 1089563 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1089563 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1089611 : Nat.Prime 1089611 := by norm_num
theorem hc11089611 : (K28Cubic.c1 : ZMod 1089611) ≠ 0 := by decide
theorem hpExp1089611 : ¬ 1089611 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1089611 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1089653 : Nat.Prime 1089653 := by norm_num
theorem hc11089653 : (K28Cubic.c1 : ZMod 1089653) ≠ 0 := by decide
theorem hpExp1089653 : ¬ 1089653 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1089653 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1089661 : Nat.Prime 1089661 := by norm_num
theorem hc11089661 : (K28Cubic.c1 : ZMod 1089661) ≠ 0 := by decide
theorem hpExp1089661 : ¬ 1089661 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1089661 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1089677 : Nat.Prime 1089677 := by norm_num
theorem hc11089677 : (K28Cubic.c1 : ZMod 1089677) ≠ 0 := by decide
theorem hpExp1089677 : ¬ 1089677 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1089677 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1089679 : Nat.Prime 1089679 := by norm_num
theorem hc11089679 : (K28Cubic.c1 : ZMod 1089679) ≠ 0 := by decide
theorem hpExp1089679 : ¬ 1089679 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1089679 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1089703 : Nat.Prime 1089703 := by norm_num
theorem hc11089703 : (K28Cubic.c1 : ZMod 1089703) ≠ 0 := by decide
theorem hpExp1089703 : ¬ 1089703 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1089703 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1089709 : Nat.Prime 1089709 := by norm_num
theorem hc11089709 : (K28Cubic.c1 : ZMod 1089709) ≠ 0 := by decide
theorem hpExp1089709 : ¬ 1089709 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1089709 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1089713 : Nat.Prime 1089713 := by norm_num
theorem hc11089713 : (K28Cubic.c1 : ZMod 1089713) ≠ 0 := by decide
theorem hpExp1089713 : ¬ 1089713 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1089713 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1089757 : Nat.Prime 1089757 := by norm_num
theorem hc11089757 : (K28Cubic.c1 : ZMod 1089757) ≠ 0 := by decide
theorem hpExp1089757 : ¬ 1089757 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1089757 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1089799 : Nat.Prime 1089799 := by norm_num
theorem hc11089799 : (K28Cubic.c1 : ZMod 1089799) ≠ 0 := by decide
theorem hpExp1089799 : ¬ 1089799 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1089799 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1089841 : Nat.Prime 1089841 := by norm_num
theorem hc11089841 : (K28Cubic.c1 : ZMod 1089841) ≠ 0 := by decide
theorem hpExp1089841 : ¬ 1089841 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1089841 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1089863 : Nat.Prime 1089863 := by norm_num
theorem hc11089863 : (K28Cubic.c1 : ZMod 1089863) ≠ 0 := by decide
theorem hpExp1089863 : ¬ 1089863 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1089863 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1089943 : Nat.Prime 1089943 := by norm_num
theorem hc11089943 : (K28Cubic.c1 : ZMod 1089943) ≠ 0 := by decide
theorem hpExp1089943 : ¬ 1089943 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1089943 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1089961 : Nat.Prime 1089961 := by norm_num
theorem hc11089961 : (K28Cubic.c1 : ZMod 1089961) ≠ 0 := by decide
theorem hpExp1089961 : ¬ 1089961 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1089961 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1089967 : Nat.Prime 1089967 := by norm_num
theorem hc11089967 : (K28Cubic.c1 : ZMod 1089967) ≠ 0 := by decide
theorem hpExp1089967 : ¬ 1089967 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1089967 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1090003 : Nat.Prime 1090003 := by norm_num
theorem hc11090003 : (K28Cubic.c1 : ZMod 1090003) ≠ 0 := by decide
theorem hpExp1090003 : ¬ 1090003 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1090003 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1090013 : Nat.Prime 1090013 := by norm_num
theorem hc11090013 : (K28Cubic.c1 : ZMod 1090013) ≠ 0 := by decide
theorem hpExp1090013 : ¬ 1090013 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1090013 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1090027 : Nat.Prime 1090027 := by norm_num
theorem hc11090027 : (K28Cubic.c1 : ZMod 1090027) ≠ 0 := by decide
theorem hpExp1090027 : ¬ 1090027 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1090027 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1090031 : Nat.Prime 1090031 := by norm_num
theorem hc11090031 : (K28Cubic.c1 : ZMod 1090031) ≠ 0 := by decide
theorem hpExp1090031 : ¬ 1090031 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1090031 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1090097 : Nat.Prime 1090097 := by norm_num
theorem hc11090097 : (K28Cubic.c1 : ZMod 1090097) ≠ 0 := by decide
theorem hpExp1090097 : ¬ 1090097 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1090097 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1090127 : Nat.Prime 1090127 := by norm_num
theorem hc11090127 : (K28Cubic.c1 : ZMod 1090127) ≠ 0 := by decide
theorem hpExp1090127 : ¬ 1090127 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1090127 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1090129 : Nat.Prime 1090129 := by norm_num
theorem hc11090129 : (K28Cubic.c1 : ZMod 1090129) ≠ 0 := by decide
theorem hpExp1090129 : ¬ 1090129 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1090129 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1090169 : Nat.Prime 1090169 := by norm_num
theorem hc11090169 : (K28Cubic.c1 : ZMod 1090169) ≠ 0 := by decide
theorem hpExp1090169 : ¬ 1090169 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1090169 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1090181 : Nat.Prime 1090181 := by norm_num
theorem hc11090181 : (K28Cubic.c1 : ZMod 1090181) ≠ 0 := by decide
theorem hpExp1090181 : ¬ 1090181 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1090181 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1090211 : Nat.Prime 1090211 := by norm_num
theorem hc11090211 : (K28Cubic.c1 : ZMod 1090211) ≠ 0 := by decide
theorem hpExp1090211 : ¬ 1090211 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1090211 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1090213 : Nat.Prime 1090213 := by norm_num
theorem hc11090213 : (K28Cubic.c1 : ZMod 1090213) ≠ 0 := by decide
theorem hpExp1090213 : ¬ 1090213 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1090213 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1090217 : Nat.Prime 1090217 := by norm_num
theorem hc11090217 : (K28Cubic.c1 : ZMod 1090217) ≠ 0 := by decide
theorem hpExp1090217 : ¬ 1090217 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1090217 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1090241 : Nat.Prime 1090241 := by norm_num
theorem hc11090241 : (K28Cubic.c1 : ZMod 1090241) ≠ 0 := by decide
theorem hpExp1090241 : ¬ 1090241 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1090241 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1090249 : Nat.Prime 1090249 := by norm_num
theorem hc11090249 : (K28Cubic.c1 : ZMod 1090249) ≠ 0 := by decide
theorem hpExp1090249 : ¬ 1090249 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1090249 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1090267 : Nat.Prime 1090267 := by norm_num
theorem hc11090267 : (K28Cubic.c1 : ZMod 1090267) ≠ 0 := by decide
theorem hpExp1090267 : ¬ 1090267 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1090267 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1090303 : Nat.Prime 1090303 := by norm_num
theorem hc11090303 : (K28Cubic.c1 : ZMod 1090303) ≠ 0 := by decide
theorem hpExp1090303 : ¬ 1090303 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1090303 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1090333 : Nat.Prime 1090333 := by norm_num
theorem hc11090333 : (K28Cubic.c1 : ZMod 1090333) ≠ 0 := by decide
theorem hpExp1090333 : ¬ 1090333 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1090333 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1090373 : Nat.Prime 1090373 := by norm_num
theorem hc11090373 : (K28Cubic.c1 : ZMod 1090373) ≠ 0 := by decide
theorem hpExp1090373 : ¬ 1090373 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1090373 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1090381 : Nat.Prime 1090381 := by norm_num
theorem hc11090381 : (K28Cubic.c1 : ZMod 1090381) ≠ 0 := by decide
theorem hpExp1090381 : ¬ 1090381 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1090381 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1090409 : Nat.Prime 1090409 := by norm_num
theorem hc11090409 : (K28Cubic.c1 : ZMod 1090409) ≠ 0 := by decide
theorem hpExp1090409 : ¬ 1090409 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1090409 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1090421 : Nat.Prime 1090421 := by norm_num
theorem hc11090421 : (K28Cubic.c1 : ZMod 1090421) ≠ 0 := by decide
theorem hpExp1090421 : ¬ 1090421 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1090421 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1090423 : Nat.Prime 1090423 := by norm_num
theorem hc11090423 : (K28Cubic.c1 : ZMod 1090423) ≠ 0 := by decide
theorem hpExp1090423 : ¬ 1090423 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1090423 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1090457 : Nat.Prime 1090457 := by norm_num
theorem hc11090457 : (K28Cubic.c1 : ZMod 1090457) ≠ 0 := by decide
theorem hpExp1090457 : ¬ 1090457 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1090457 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1090459 : Nat.Prime 1090459 := by norm_num
theorem hc11090459 : (K28Cubic.c1 : ZMod 1090459) ≠ 0 := by decide
theorem hpExp1090459 : ¬ 1090459 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1090459 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1090471 : Nat.Prime 1090471 := by norm_num
theorem hc11090471 : (K28Cubic.c1 : ZMod 1090471) ≠ 0 := by decide
theorem hpExp1090471 : ¬ 1090471 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1090471 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1090483 : Nat.Prime 1090483 := by norm_num
theorem hc11090483 : (K28Cubic.c1 : ZMod 1090483) ≠ 0 := by decide
theorem hpExp1090483 : ¬ 1090483 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1090483 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1090493 : Nat.Prime 1090493 := by norm_num
theorem hc11090493 : (K28Cubic.c1 : ZMod 1090493) ≠ 0 := by decide
theorem hpExp1090493 : ¬ 1090493 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1090493 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1090519 : Nat.Prime 1090519 := by norm_num
theorem hc11090519 : (K28Cubic.c1 : ZMod 1090519) ≠ 0 := by decide
theorem hpExp1090519 : ¬ 1090519 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1090519 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1090577 : Nat.Prime 1090577 := by norm_num
theorem hc11090577 : (K28Cubic.c1 : ZMod 1090577) ≠ 0 := by decide
theorem hpExp1090577 : ¬ 1090577 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1090577 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1090589 : Nat.Prime 1090589 := by norm_num
theorem hc11090589 : (K28Cubic.c1 : ZMod 1090589) ≠ 0 := by decide
theorem hpExp1090589 : ¬ 1090589 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1090589 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1090597 : Nat.Prime 1090597 := by norm_num
theorem hc11090597 : (K28Cubic.c1 : ZMod 1090597) ≠ 0 := by decide
theorem hpExp1090597 : ¬ 1090597 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1090597 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1090613 : Nat.Prime 1090613 := by norm_num
theorem hc11090613 : (K28Cubic.c1 : ZMod 1090613) ≠ 0 := by decide
theorem hpExp1090613 : ¬ 1090613 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1090613 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1090697 : Nat.Prime 1090697 := by norm_num
theorem hc11090697 : (K28Cubic.c1 : ZMod 1090697) ≠ 0 := by decide
theorem hpExp1090697 : ¬ 1090697 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1090697 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1090709 : Nat.Prime 1090709 := by norm_num
theorem hc11090709 : (K28Cubic.c1 : ZMod 1090709) ≠ 0 := by decide
theorem hpExp1090709 : ¬ 1090709 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1090709 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1090711 : Nat.Prime 1090711 := by norm_num
theorem hc11090711 : (K28Cubic.c1 : ZMod 1090711) ≠ 0 := by decide
theorem hpExp1090711 : ¬ 1090711 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1090711 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1090717 : Nat.Prime 1090717 := by norm_num
theorem hc11090717 : (K28Cubic.c1 : ZMod 1090717) ≠ 0 := by decide
theorem hpExp1090717 : ¬ 1090717 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1090717 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1090721 : Nat.Prime 1090721 := by norm_num
theorem hc11090721 : (K28Cubic.c1 : ZMod 1090721) ≠ 0 := by decide
theorem hpExp1090721 : ¬ 1090721 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1090721 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1090759 : Nat.Prime 1090759 := by norm_num
theorem hc11090759 : (K28Cubic.c1 : ZMod 1090759) ≠ 0 := by decide
theorem hpExp1090759 : ¬ 1090759 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1090759 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1090783 : Nat.Prime 1090783 := by norm_num
theorem hc11090783 : (K28Cubic.c1 : ZMod 1090783) ≠ 0 := by decide
theorem hpExp1090783 : ¬ 1090783 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1090783 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1090807 : Nat.Prime 1090807 := by norm_num
theorem hc11090807 : (K28Cubic.c1 : ZMod 1090807) ≠ 0 := by decide
theorem hpExp1090807 : ¬ 1090807 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1090807 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block84736

/-- Raw-root certificates 84736 through 84991; original columns are stored explicitly. -/
def cert84736 : Fin 256 → RootCert := ![
  { original := ⟨84753, by norm_num⟩, p := 1086817, hp := Block84736.hp1086817, r := 406664, t := 727640, hrt := by decide, hc1 := Block84736.hc11086817, hpExp := Block84736.hpExp1086817, ht := by decide },
  { original := ⟨84754, by norm_num⟩, p := 1086817, hp := Block84736.hp1086817, r := 409869, t := 181506, hrt := by decide, hc1 := Block84736.hc11086817, hpExp := Block84736.hpExp1086817, ht := by decide },
  { original := ⟨84755, by norm_num⟩, p := 1086817, hp := Block84736.hp1086817, r := 496523, t := 177671, hrt := by decide, hc1 := Block84736.hc11086817, hpExp := Block84736.hpExp1086817, ht := by decide },
  { original := ⟨84756, by norm_num⟩, p := 1086859, hp := Block84736.hp1086859, r := 102321, t := 691890, hrt := by decide, hc1 := Block84736.hc11086859, hpExp := Block84736.hpExp1086859, ht := by decide },
  { original := ⟨84757, by norm_num⟩, p := 1086863, hp := Block84736.hp1086863, r := 560652, t := 631944, hrt := by decide, hc1 := Block84736.hc11086863, hpExp := Block84736.hpExp1086863, ht := by decide },
  { original := ⟨84758, by norm_num⟩, p := 1086901, hp := Block84736.hp1086901, r := 846719, t := 730213, hrt := by decide, hc1 := Block84736.hc11086901, hpExp := Block84736.hpExp1086901, ht := by decide },
  { original := ⟨84759, by norm_num⟩, p := 1086919, hp := Block84736.hp1086919, r := 169611, t := 194968, hrt := by decide, hc1 := Block84736.hc11086919, hpExp := Block84736.hpExp1086919, ht := by decide },
  { original := ⟨84760, by norm_num⟩, p := 1086923, hp := Block84736.hp1086923, r := 678587, t := 202385, hrt := by decide, hc1 := Block84736.hc11086923, hpExp := Block84736.hpExp1086923, ht := by decide },
  { original := ⟨84761, by norm_num⟩, p := 1086931, hp := Block84736.hp1086931, r := 88868, t := 580348, hrt := by decide, hc1 := Block84736.hc11086931, hpExp := Block84736.hpExp1086931, ht := by decide },
  { original := ⟨84762, by norm_num⟩, p := 1086937, hp := Block84736.hp1086937, r := 669830, t := 828640, hrt := by decide, hc1 := Block84736.hc11086937, hpExp := Block84736.hpExp1086937, ht := by decide },
  { original := ⟨84763, by norm_num⟩, p := 1086937, hp := Block84736.hp1086937, r := 777113, t := 734648, hrt := by decide, hc1 := Block84736.hc11086937, hpExp := Block84736.hpExp1086937, ht := by decide },
  { original := ⟨84764, by norm_num⟩, p := 1086937, hp := Block84736.hp1086937, r := 827662, t := 610586, hrt := by decide, hc1 := Block84736.hc11086937, hpExp := Block84736.hpExp1086937, ht := by decide },
  { original := ⟨84765, by norm_num⟩, p := 1086989, hp := Block84736.hp1086989, r := 614886, t := 322204, hrt := by decide, hc1 := Block84736.hc11086989, hpExp := Block84736.hpExp1086989, ht := by decide },
  { original := ⟨84766, by norm_num⟩, p := 1086989, hp := Block84736.hp1086989, r := 681078, t := 208244, hrt := by decide, hc1 := Block84736.hc11086989, hpExp := Block84736.hpExp1086989, ht := by decide },
  { original := ⟨84767, by norm_num⟩, p := 1086989, hp := Block84736.hp1086989, r := 901285, t := 556541, hrt := by decide, hc1 := Block84736.hc11086989, hpExp := Block84736.hpExp1086989, ht := by decide },
  { original := ⟨84768, by norm_num⟩, p := 1087027, hp := Block84736.hp1087027, r := 563195, t := 729085, hrt := by decide, hc1 := Block84736.hc11087027, hpExp := Block84736.hpExp1087027, ht := by decide },
  { original := ⟨84769, by norm_num⟩, p := 1087061, hp := Block84736.hp1087061, r := 550677, t := 46600, hrt := by decide, hc1 := Block84736.hc11087061, hpExp := Block84736.hpExp1087061, ht := by decide },
  { original := ⟨84770, by norm_num⟩, p := 1087091, hp := Block84736.hp1087091, r := 714986, t := 144824, hrt := by decide, hc1 := Block84736.hc11087091, hpExp := Block84736.hpExp1087091, ht := by decide },
  { original := ⟨84771, by norm_num⟩, p := 1087109, hp := Block84736.hp1087109, r := 1007421, t := 238929, hrt := by decide, hc1 := Block84736.hc11087109, hpExp := Block84736.hpExp1087109, ht := by decide },
  { original := ⟨84772, by norm_num⟩, p := 1087159, hp := Block84736.hp1087159, r := 210680, t := 462575, hrt := by decide, hc1 := Block84736.hc11087159, hpExp := Block84736.hpExp1087159, ht := by decide },
  { original := ⟨84773, by norm_num⟩, p := 1087241, hp := Block84736.hp1087241, r := 22493, t := 660700, hrt := by decide, hc1 := Block84736.hc11087241, hpExp := Block84736.hpExp1087241, ht := by decide },
  { original := ⟨84774, by norm_num⟩, p := 1087241, hp := Block84736.hp1087241, r := 190380, t := 921858, hrt := by decide, hc1 := Block84736.hc11087241, hpExp := Block84736.hpExp1087241, ht := by decide },
  { original := ⟨84775, by norm_num⟩, p := 1087241, hp := Block84736.hp1087241, r := 817730, t := 591924, hrt := by decide, hc1 := Block84736.hc11087241, hpExp := Block84736.hpExp1087241, ht := by decide },
  { original := ⟨84776, by norm_num⟩, p := 1087249, hp := Block84736.hp1087249, r := 924780, t := 905928, hrt := by decide, hc1 := Block84736.hc11087249, hpExp := Block84736.hpExp1087249, ht := by decide },
  { original := ⟨84777, by norm_num⟩, p := 1087259, hp := Block84736.hp1087259, r := 623377, t := 179605, hrt := by decide, hc1 := Block84736.hc11087259, hpExp := Block84736.hpExp1087259, ht := by decide },
  { original := ⟨84778, by norm_num⟩, p := 1087271, hp := Block84736.hp1087271, r := 1081913, t := 835738, hrt := by decide, hc1 := Block84736.hc11087271, hpExp := Block84736.hpExp1087271, ht := by decide },
  { original := ⟨84779, by norm_num⟩, p := 1087301, hp := Block84736.hp1087301, r := 418047, t := 1056903, hrt := by decide, hc1 := Block84736.hc11087301, hpExp := Block84736.hpExp1087301, ht := by decide },
  { original := ⟨84780, by norm_num⟩, p := 1087309, hp := Block84736.hp1087309, r := 255395, t := 808673, hrt := by decide, hc1 := Block84736.hc11087309, hpExp := Block84736.hpExp1087309, ht := by decide },
  { original := ⟨84781, by norm_num⟩, p := 1087309, hp := Block84736.hp1087309, r := 273027, t := 683853, hrt := by decide, hc1 := Block84736.hc11087309, hpExp := Block84736.hpExp1087309, ht := by decide },
  { original := ⟨84782, by norm_num⟩, p := 1087309, hp := Block84736.hp1087309, r := 696213, t := 682092, hrt := by decide, hc1 := Block84736.hc11087309, hpExp := Block84736.hpExp1087309, ht := by decide },
  { original := ⟨84783, by norm_num⟩, p := 1087379, hp := Block84736.hp1087379, r := 335795, t := 327654, hrt := by decide, hc1 := Block84736.hc11087379, hpExp := Block84736.hpExp1087379, ht := by decide },
  { original := ⟨84784, by norm_num⟩, p := 1087381, hp := Block84736.hp1087381, r := 59864, t := 831382, hrt := by decide, hc1 := Block84736.hc11087381, hpExp := Block84736.hpExp1087381, ht := by decide },
  { original := ⟨84785, by norm_num⟩, p := 1087391, hp := Block84736.hp1087391, r := 484562, t := 757547, hrt := by decide, hc1 := Block84736.hc11087391, hpExp := Block84736.hpExp1087391, ht := by decide },
  { original := ⟨84786, by norm_num⟩, p := 1087423, hp := Block84736.hp1087423, r := 210895, t := 1085494, hrt := by decide, hc1 := Block84736.hc11087423, hpExp := Block84736.hpExp1087423, ht := by decide },
  { original := ⟨84787, by norm_num⟩, p := 1087451, hp := Block84736.hp1087451, r := 321505, t := 1083904, hrt := by decide, hc1 := Block84736.hc11087451, hpExp := Block84736.hpExp1087451, ht := by decide },
  { original := ⟨84788, by norm_num⟩, p := 1087453, hp := Block84736.hp1087453, r := 404277, t := 749731, hrt := by decide, hc1 := Block84736.hc11087453, hpExp := Block84736.hpExp1087453, ht := by decide },
  { original := ⟨84789, by norm_num⟩, p := 1087459, hp := Block84736.hp1087459, r := 549348, t := 94721, hrt := by decide, hc1 := Block84736.hc11087459, hpExp := Block84736.hpExp1087459, ht := by decide },
  { original := ⟨84790, by norm_num⟩, p := 1087483, hp := Block84736.hp1087483, r := 972096, t := 581574, hrt := by decide, hc1 := Block84736.hc11087483, hpExp := Block84736.hpExp1087483, ht := by decide },
  { original := ⟨84791, by norm_num⟩, p := 1087519, hp := Block84736.hp1087519, r := 96970, t := 420018, hrt := by decide, hc1 := Block84736.hc11087519, hpExp := Block84736.hpExp1087519, ht := by decide },
  { original := ⟨84792, by norm_num⟩, p := 1087519, hp := Block84736.hp1087519, r := 295258, t := 1071844, hrt := by decide, hc1 := Block84736.hc11087519, hpExp := Block84736.hpExp1087519, ht := by decide },
  { original := ⟨84793, by norm_num⟩, p := 1087519, hp := Block84736.hp1087519, r := 778045, t := 683176, hrt := by decide, hc1 := Block84736.hc11087519, hpExp := Block84736.hpExp1087519, ht := by decide },
  { original := ⟨84794, by norm_num⟩, p := 1087543, hp := Block84736.hp1087543, r := 1031212, t := 262937, hrt := by decide, hc1 := Block84736.hc11087543, hpExp := Block84736.hpExp1087543, ht := by decide },
  { original := ⟨84795, by norm_num⟩, p := 1087553, hp := Block84736.hp1087553, r := 758149, t := 1079574, hrt := by decide, hc1 := Block84736.hc11087553, hpExp := Block84736.hpExp1087553, ht := by decide },
  { original := ⟨84796, by norm_num⟩, p := 1087591, hp := Block84736.hp1087591, r := 268043, t := 611231, hrt := by decide, hc1 := Block84736.hc11087591, hpExp := Block84736.hpExp1087591, ht := by decide },
  { original := ⟨84797, by norm_num⟩, p := 1087631, hp := Block84736.hp1087631, r := 723674, t := 1056112, hrt := by decide, hc1 := Block84736.hc11087631, hpExp := Block84736.hpExp1087631, ht := by decide },
  { original := ⟨84798, by norm_num⟩, p := 1087657, hp := Block84736.hp1087657, r := 210014, t := 197947, hrt := by decide, hc1 := Block84736.hc11087657, hpExp := Block84736.hpExp1087657, ht := by decide },
  { original := ⟨84799, by norm_num⟩, p := 1087687, hp := Block84736.hp1087687, r := 919655, t := 35020, hrt := by decide, hc1 := Block84736.hc11087687, hpExp := Block84736.hpExp1087687, ht := by decide },
  { original := ⟨84800, by norm_num⟩, p := 1087717, hp := Block84736.hp1087717, r := 97665, t := 316776, hrt := by decide, hc1 := Block84736.hc11087717, hpExp := Block84736.hpExp1087717, ht := by decide },
  { original := ⟨84801, by norm_num⟩, p := 1087729, hp := Block84736.hp1087729, r := 121063, t := 306768, hrt := by decide, hc1 := Block84736.hc11087729, hpExp := Block84736.hpExp1087729, ht := by decide },
  { original := ⟨84802, by norm_num⟩, p := 1087729, hp := Block84736.hp1087729, r := 210680, t := 412634, hrt := by decide, hc1 := Block84736.hc11087729, hpExp := Block84736.hpExp1087729, ht := by decide },
  { original := ⟨84803, by norm_num⟩, p := 1087729, hp := Block84736.hp1087729, r := 1057661, t := 368327, hrt := by decide, hc1 := Block84736.hc11087729, hpExp := Block84736.hpExp1087729, ht := by decide },
  { original := ⟨84804, by norm_num⟩, p := 1087747, hp := Block84736.hp1087747, r := 425704, t := 666526, hrt := by decide, hc1 := Block84736.hc11087747, hpExp := Block84736.hpExp1087747, ht := by decide },
  { original := ⟨84805, by norm_num⟩, p := 1087753, hp := Block84736.hp1087753, r := 650413, t := 547983, hrt := by decide, hc1 := Block84736.hc11087753, hpExp := Block84736.hpExp1087753, ht := by decide },
  { original := ⟨84806, by norm_num⟩, p := 1087787, hp := Block84736.hp1087787, r := 172622, t := 676541, hrt := by decide, hc1 := Block84736.hc11087787, hpExp := Block84736.hpExp1087787, ht := by decide },
  { original := ⟨84807, by norm_num⟩, p := 1087789, hp := Block84736.hp1087789, r := 124814, t := 39740, hrt := by decide, hc1 := Block84736.hc11087789, hpExp := Block84736.hpExp1087789, ht := by decide },
  { original := ⟨84808, by norm_num⟩, p := 1087811, hp := Block84736.hp1087811, r := 905706, t := 92766, hrt := by decide, hc1 := Block84736.hc11087811, hpExp := Block84736.hpExp1087811, ht := by decide },
  { original := ⟨84809, by norm_num⟩, p := 1087817, hp := Block84736.hp1087817, r := 787634, t := 337067, hrt := by decide, hc1 := Block84736.hc11087817, hpExp := Block84736.hpExp1087817, ht := by decide },
  { original := ⟨84810, by norm_num⟩, p := 1087841, hp := Block84736.hp1087841, r := 353653, t := 381185, hrt := by decide, hc1 := Block84736.hc11087841, hpExp := Block84736.hpExp1087841, ht := by decide },
  { original := ⟨84811, by norm_num⟩, p := 1087843, hp := Block84736.hp1087843, r := 16767, t := 177399, hrt := by decide, hc1 := Block84736.hc11087843, hpExp := Block84736.hpExp1087843, ht := by decide },
  { original := ⟨84812, by norm_num⟩, p := 1087861, hp := Block84736.hp1087861, r := 396849, t := 190878, hrt := by decide, hc1 := Block84736.hc11087861, hpExp := Block84736.hpExp1087861, ht := by decide },
  { original := ⟨84813, by norm_num⟩, p := 1087873, hp := Block84736.hp1087873, r := 100447, t := 323911, hrt := by decide, hc1 := Block84736.hc11087873, hpExp := Block84736.hpExp1087873, ht := by decide },
  { original := ⟨84814, by norm_num⟩, p := 1087903, hp := Block84736.hp1087903, r := 674229, t := 132779, hrt := by decide, hc1 := Block84736.hc11087903, hpExp := Block84736.hpExp1087903, ht := by decide },
  { original := ⟨84815, by norm_num⟩, p := 1087963, hp := Block84736.hp1087963, r := 637185, t := 500632, hrt := by decide, hc1 := Block84736.hc11087963, hpExp := Block84736.hpExp1087963, ht := by decide },
  { original := ⟨84816, by norm_num⟩, p := 1087973, hp := Block84736.hp1087973, r := 486000, t := 793200, hrt := by decide, hc1 := Block84736.hc11087973, hpExp := Block84736.hpExp1087973, ht := by decide },
  { original := ⟨84817, by norm_num⟩, p := 1087981, hp := Block84736.hp1087981, r := 638867, t := 505351, hrt := by decide, hc1 := Block84736.hc11087981, hpExp := Block84736.hpExp1087981, ht := by decide },
  { original := ⟨84818, by norm_num⟩, p := 1088023, hp := Block84736.hp1088023, r := 574926, t := 551317, hrt := by decide, hc1 := Block84736.hc11088023, hpExp := Block84736.hpExp1088023, ht := by decide },
  { original := ⟨84819, by norm_num⟩, p := 1088027, hp := Block84736.hp1088027, r := 393841, t := 1022043, hrt := by decide, hc1 := Block84736.hc11088027, hpExp := Block84736.hpExp1088027, ht := by decide },
  { original := ⟨84820, by norm_num⟩, p := 1088027, hp := Block84736.hp1088027, r := 1014991, t := 731274, hrt := by decide, hc1 := Block84736.hc11088027, hpExp := Block84736.hpExp1088027, ht := by decide },
  { original := ⟨84821, by norm_num⟩, p := 1088027, hp := Block84736.hp1088027, r := 1079967, t := 422737, hrt := by decide, hc1 := Block84736.hc11088027, hpExp := Block84736.hpExp1088027, ht := by decide },
  { original := ⟨84822, by norm_num⟩, p := 1088039, hp := Block84736.hp1088039, r := 18292, t := 826628, hrt := by decide, hc1 := Block84736.hc11088039, hpExp := Block84736.hpExp1088039, ht := by decide },
  { original := ⟨84823, by norm_num⟩, p := 1088039, hp := Block84736.hp1088039, r := 737450, t := 201352, hrt := by decide, hc1 := Block84736.hc11088039, hpExp := Block84736.hpExp1088039, ht := by decide },
  { original := ⟨84824, by norm_num⟩, p := 1088039, hp := Block84736.hp1088039, r := 1058038, t := 60059, hrt := by decide, hc1 := Block84736.hc11088039, hpExp := Block84736.hpExp1088039, ht := by decide },
  { original := ⟨84825, by norm_num⟩, p := 1088053, hp := Block84736.hp1088053, r := 677862, t := 856766, hrt := by decide, hc1 := Block84736.hc11088053, hpExp := Block84736.hpExp1088053, ht := by decide },
  { original := ⟨84826, by norm_num⟩, p := 1088071, hp := Block84736.hp1088071, r := 116623, t := 164697, hrt := by decide, hc1 := Block84736.hc11088071, hpExp := Block84736.hpExp1088071, ht := by decide },
  { original := ⟨84827, by norm_num⟩, p := 1088081, hp := Block84736.hp1088081, r := 136843, t := 870111, hrt := by decide, hc1 := Block84736.hc11088081, hpExp := Block84736.hpExp1088081, ht := by decide },
  { original := ⟨84828, by norm_num⟩, p := 1088081, hp := Block84736.hp1088081, r := 319912, t := 548122, hrt := by decide, hc1 := Block84736.hc11088081, hpExp := Block84736.hpExp1088081, ht := by decide },
  { original := ⟨84829, by norm_num⟩, p := 1088081, hp := Block84736.hp1088081, r := 893675, t := 757929, hrt := by decide, hc1 := Block84736.hc11088081, hpExp := Block84736.hpExp1088081, ht := by decide },
  { original := ⟨84830, by norm_num⟩, p := 1088089, hp := Block84736.hp1088089, r := 220307, t := 238643, hrt := by decide, hc1 := Block84736.hc11088089, hpExp := Block84736.hpExp1088089, ht := by decide },
  { original := ⟨84831, by norm_num⟩, p := 1088093, hp := Block84736.hp1088093, r := 290833, t := 690441, hrt := by decide, hc1 := Block84736.hc11088093, hpExp := Block84736.hpExp1088093, ht := by decide },
  { original := ⟨84832, by norm_num⟩, p := 1088159, hp := Block84736.hp1088159, r := 86987, t := 845343, hrt := by decide, hc1 := Block84736.hc11088159, hpExp := Block84736.hpExp1088159, ht := by decide },
  { original := ⟨84833, by norm_num⟩, p := 1088209, hp := Block84736.hp1088209, r := 411747, t := 162394, hrt := by decide, hc1 := Block84736.hc11088209, hpExp := Block84736.hpExp1088209, ht := by decide },
  { original := ⟨84834, by norm_num⟩, p := 1088239, hp := Block84736.hp1088239, r := 126806, t := 1009050, hrt := by decide, hc1 := Block84736.hc11088239, hpExp := Block84736.hpExp1088239, ht := by decide },
  { original := ⟨84835, by norm_num⟩, p := 1088239, hp := Block84736.hp1088239, r := 333017, t := 585195, hrt := by decide, hc1 := Block84736.hc11088239, hpExp := Block84736.hpExp1088239, ht := by decide },
  { original := ⟨84836, by norm_num⟩, p := 1088239, hp := Block84736.hp1088239, r := 421796, t := 582233, hrt := by decide, hc1 := Block84736.hc11088239, hpExp := Block84736.hpExp1088239, ht := by decide },
  { original := ⟨84837, by norm_num⟩, p := 1088251, hp := Block84736.hp1088251, r := 30711, t := 925087, hrt := by decide, hc1 := Block84736.hc11088251, hpExp := Block84736.hpExp1088251, ht := by decide },
  { original := ⟨84838, by norm_num⟩, p := 1088267, hp := Block84736.hp1088267, r := 523744, t := 954408, hrt := by decide, hc1 := Block84736.hc11088267, hpExp := Block84736.hpExp1088267, ht := by decide },
  { original := ⟨84839, by norm_num⟩, p := 1088293, hp := Block84736.hp1088293, r := 36133, t := 723536, hrt := by decide, hc1 := Block84736.hc11088293, hpExp := Block84736.hpExp1088293, ht := by decide },
  { original := ⟨84840, by norm_num⟩, p := 1088371, hp := Block84736.hp1088371, r := 556829, t := 746138, hrt := by decide, hc1 := Block84736.hc11088371, hpExp := Block84736.hpExp1088371, ht := by decide },
  { original := ⟨84841, by norm_num⟩, p := 1088393, hp := Block84736.hp1088393, r := 234322, t := 812253, hrt := by decide, hc1 := Block84736.hc11088393, hpExp := Block84736.hpExp1088393, ht := by decide },
  { original := ⟨84842, by norm_num⟩, p := 1088407, hp := Block84736.hp1088407, r := 533943, t := 469221, hrt := by decide, hc1 := Block84736.hc11088407, hpExp := Block84736.hpExp1088407, ht := by decide },
  { original := ⟨84843, by norm_num⟩, p := 1088407, hp := Block84736.hp1088407, r := 766322, t := 971507, hrt := by decide, hc1 := Block84736.hc11088407, hpExp := Block84736.hpExp1088407, ht := by decide },
  { original := ⟨84844, by norm_num⟩, p := 1088407, hp := Block84736.hp1088407, r := 816728, t := 736086, hrt := by decide, hc1 := Block84736.hc11088407, hpExp := Block84736.hpExp1088407, ht := by decide },
  { original := ⟨84845, by norm_num⟩, p := 1088431, hp := Block84736.hp1088431, r := 229715, t := 693685, hrt := by decide, hc1 := Block84736.hc11088431, hpExp := Block84736.hpExp1088431, ht := by decide },
  { original := ⟨84846, by norm_num⟩, p := 1088431, hp := Block84736.hp1088431, r := 385694, t := 921294, hrt := by decide, hc1 := Block84736.hc11088431, hpExp := Block84736.hpExp1088431, ht := by decide },
  { original := ⟨84847, by norm_num⟩, p := 1088431, hp := Block84736.hp1088431, r := 457162, t := 561883, hrt := by decide, hc1 := Block84736.hc11088431, hpExp := Block84736.hpExp1088431, ht := by decide },
  { original := ⟨84848, by norm_num⟩, p := 1088443, hp := Block84736.hp1088443, r := 675768, t := 40949, hrt := by decide, hc1 := Block84736.hc11088443, hpExp := Block84736.hpExp1088443, ht := by decide },
  { original := ⟨84849, by norm_num⟩, p := 1088447, hp := Block84736.hp1088447, r := 150434, t := 286513, hrt := by decide, hc1 := Block84736.hc11088447, hpExp := Block84736.hpExp1088447, ht := by decide },
  { original := ⟨84850, by norm_num⟩, p := 1088447, hp := Block84736.hp1088447, r := 268366, t := 375973, hrt := by decide, hc1 := Block84736.hc11088447, hpExp := Block84736.hpExp1088447, ht := by decide },
  { original := ⟨84851, by norm_num⟩, p := 1088447, hp := Block84736.hp1088447, r := 967816, t := 425961, hrt := by decide, hc1 := Block84736.hc11088447, hpExp := Block84736.hpExp1088447, ht := by decide },
  { original := ⟨84852, by norm_num⟩, p := 1088449, hp := Block84736.hp1088449, r := 688789, t := 301649, hrt := by decide, hc1 := Block84736.hc11088449, hpExp := Block84736.hpExp1088449, ht := by decide },
  { original := ⟨84853, by norm_num⟩, p := 1088489, hp := Block84736.hp1088489, r := 340645, t := 746687, hrt := by decide, hc1 := Block84736.hc11088489, hpExp := Block84736.hpExp1088489, ht := by decide },
  { original := ⟨84854, by norm_num⟩, p := 1088519, hp := Block84736.hp1088519, r := 914416, t := 753628, hrt := by decide, hc1 := Block84736.hc11088519, hpExp := Block84736.hpExp1088519, ht := by decide },
  { original := ⟨84855, by norm_num⟩, p := 1088533, hp := Block84736.hp1088533, r := 13610, t := 379184, hrt := by decide, hc1 := Block84736.hc11088533, hpExp := Block84736.hpExp1088533, ht := by decide },
  { original := ⟨84856, by norm_num⟩, p := 1088537, hp := Block84736.hp1088537, r := 128635, t := 574474, hrt := by decide, hc1 := Block84736.hc11088537, hpExp := Block84736.hpExp1088537, ht := by decide },
  { original := ⟨84857, by norm_num⟩, p := 1088543, hp := Block84736.hp1088543, r := 44815, t := 792450, hrt := by decide, hc1 := Block84736.hc11088543, hpExp := Block84736.hpExp1088543, ht := by decide },
  { original := ⟨84858, by norm_num⟩, p := 1088569, hp := Block84736.hp1088569, r := 269149, t := 464110, hrt := by decide, hc1 := Block84736.hc11088569, hpExp := Block84736.hpExp1088569, ht := by decide },
  { original := ⟨84859, by norm_num⟩, p := 1088569, hp := Block84736.hp1088569, r := 659575, t := 488007, hrt := by decide, hc1 := Block84736.hc11088569, hpExp := Block84736.hpExp1088569, ht := by decide },
  { original := ⟨84860, by norm_num⟩, p := 1088569, hp := Block84736.hp1088569, r := 661549, t := 136452, hrt := by decide, hc1 := Block84736.hc11088569, hpExp := Block84736.hpExp1088569, ht := by decide },
  { original := ⟨84861, by norm_num⟩, p := 1088603, hp := Block84736.hp1088603, r := 399119, t := 372261, hrt := by decide, hc1 := Block84736.hc11088603, hpExp := Block84736.hpExp1088603, ht := by decide },
  { original := ⟨84862, by norm_num⟩, p := 1088603, hp := Block84736.hp1088603, r := 718185, t := 954126, hrt := by decide, hc1 := Block84736.hc11088603, hpExp := Block84736.hpExp1088603, ht := by decide },
  { original := ⟨84863, by norm_num⟩, p := 1088603, hp := Block84736.hp1088603, r := 1045534, t := 850819, hrt := by decide, hc1 := Block84736.hc11088603, hpExp := Block84736.hpExp1088603, ht := by decide },
  { original := ⟨84864, by norm_num⟩, p := 1088611, hp := Block84736.hp1088611, r := 158704, t := 517741, hrt := by decide, hc1 := Block84736.hc11088611, hpExp := Block84736.hpExp1088611, ht := by decide },
  { original := ⟨84865, by norm_num⟩, p := 1088621, hp := Block84736.hp1088621, r := 481946, t := 114031, hrt := by decide, hc1 := Block84736.hc11088621, hpExp := Block84736.hpExp1088621, ht := by decide },
  { original := ⟨84866, by norm_num⟩, p := 1088623, hp := Block84736.hp1088623, r := 56663, t := 587543, hrt := by decide, hc1 := Block84736.hc11088623, hpExp := Block84736.hpExp1088623, ht := by decide },
  { original := ⟨84867, by norm_num⟩, p := 1088623, hp := Block84736.hp1088623, r := 814832, t := 967487, hrt := by decide, hc1 := Block84736.hc11088623, hpExp := Block84736.hpExp1088623, ht := by decide },
  { original := ⟨84868, by norm_num⟩, p := 1088623, hp := Block84736.hp1088623, r := 988607, t := 622216, hrt := by decide, hc1 := Block84736.hc11088623, hpExp := Block84736.hpExp1088623, ht := by decide },
  { original := ⟨84869, by norm_num⟩, p := 1088639, hp := Block84736.hp1088639, r := 296450, t := 692471, hrt := by decide, hc1 := Block84736.hc11088639, hpExp := Block84736.hpExp1088639, ht := by decide },
  { original := ⟨84870, by norm_num⟩, p := 1088657, hp := Block84736.hp1088657, r := 680490, t := 485160, hrt := by decide, hc1 := Block84736.hc11088657, hpExp := Block84736.hpExp1088657, ht := by decide },
  { original := ⟨84871, by norm_num⟩, p := 1088669, hp := Block84736.hp1088669, r := 229715, t := 238336, hrt := by decide, hc1 := Block84736.hc11088669, hpExp := Block84736.hpExp1088669, ht := by decide },
  { original := ⟨84872, by norm_num⟩, p := 1088669, hp := Block84736.hp1088669, r := 720224, t := 1054656, hrt := by decide, hc1 := Block84736.hc11088669, hpExp := Block84736.hpExp1088669, ht := by decide },
  { original := ⟨84873, by norm_num⟩, p := 1088669, hp := Block84736.hp1088669, r := 1042823, t := 884346, hrt := by decide, hc1 := Block84736.hc11088669, hpExp := Block84736.hpExp1088669, ht := by decide },
  { original := ⟨84874, by norm_num⟩, p := 1088671, hp := Block84736.hp1088671, r := 336302, t := 603116, hrt := by decide, hc1 := Block84736.hc11088671, hpExp := Block84736.hpExp1088671, ht := by decide },
  { original := ⟨84875, by norm_num⟩, p := 1088687, hp := Block84736.hp1088687, r := 422800, t := 88068, hrt := by decide, hc1 := Block84736.hc11088687, hpExp := Block84736.hpExp1088687, ht := by decide },
  { original := ⟨84876, by norm_num⟩, p := 1088723, hp := Block84736.hp1088723, r := 815278, t := 616850, hrt := by decide, hc1 := Block84736.hc11088723, hpExp := Block84736.hpExp1088723, ht := by decide },
  { original := ⟨84877, by norm_num⟩, p := 1088753, hp := Block84736.hp1088753, r := 1017010, t := 315632, hrt := by decide, hc1 := Block84736.hc11088753, hpExp := Block84736.hpExp1088753, ht := by decide },
  { original := ⟨84878, by norm_num⟩, p := 1088839, hp := Block84736.hp1088839, r := 37611, t := 955210, hrt := by decide, hc1 := Block84736.hc11088839, hpExp := Block84736.hpExp1088839, ht := by decide },
  { original := ⟨84879, by norm_num⟩, p := 1088839, hp := Block84736.hp1088839, r := 63515, t := 748561, hrt := by decide, hc1 := Block84736.hc11088839, hpExp := Block84736.hpExp1088839, ht := by decide },
  { original := ⟨84880, by norm_num⟩, p := 1088839, hp := Block84736.hp1088839, r := 297861, t := 473907, hrt := by decide, hc1 := Block84736.hc11088839, hpExp := Block84736.hpExp1088839, ht := by decide },
  { original := ⟨84881, by norm_num⟩, p := 1088851, hp := Block84736.hp1088851, r := 700808, t := 987163, hrt := by decide, hc1 := Block84736.hc11088851, hpExp := Block84736.hpExp1088851, ht := by decide },
  { original := ⟨84882, by norm_num⟩, p := 1088917, hp := Block84736.hp1088917, r := 507970, t := 369609, hrt := by decide, hc1 := Block84736.hc11088917, hpExp := Block84736.hpExp1088917, ht := by decide },
  { original := ⟨84883, by norm_num⟩, p := 1088917, hp := Block84736.hp1088917, r := 789405, t := 325763, hrt := by decide, hc1 := Block84736.hc11088917, hpExp := Block84736.hpExp1088917, ht := by decide },
  { original := ⟨84884, by norm_num⟩, p := 1088917, hp := Block84736.hp1088917, r := 1069531, t := 393545, hrt := by decide, hc1 := Block84736.hc11088917, hpExp := Block84736.hpExp1088917, ht := by decide },
  { original := ⟨84885, by norm_num⟩, p := 1088957, hp := Block84736.hp1088957, r := 563920, t := 426781, hrt := by decide, hc1 := Block84736.hc11088957, hpExp := Block84736.hpExp1088957, ht := by decide },
  { original := ⟨84886, by norm_num⟩, p := 1088977, hp := Block84736.hp1088977, r := 925038, t := 977593, hrt := by decide, hc1 := Block84736.hc11088977, hpExp := Block84736.hpExp1088977, ht := by decide },
  { original := ⟨84887, by norm_num⟩, p := 1088987, hp := Block84736.hp1088987, r := 451634, t := 133986, hrt := by decide, hc1 := Block84736.hc11088987, hpExp := Block84736.hpExp1088987, ht := by decide },
  { original := ⟨84888, by norm_num⟩, p := 1089029, hp := Block84736.hp1089029, r := 728388, t := 159361, hrt := by decide, hc1 := Block84736.hc11089029, hpExp := Block84736.hpExp1089029, ht := by decide },
  { original := ⟨84889, by norm_num⟩, p := 1089047, hp := Block84736.hp1089047, r := 393574, t := 490066, hrt := by decide, hc1 := Block84736.hc11089047, hpExp := Block84736.hpExp1089047, ht := by decide },
  { original := ⟨84890, by norm_num⟩, p := 1089047, hp := Block84736.hp1089047, r := 466515, t := 1085814, hrt := by decide, hc1 := Block84736.hc11089047, hpExp := Block84736.hpExp1089047, ht := by decide },
  { original := ⟨84891, by norm_num⟩, p := 1089047, hp := Block84736.hp1089047, r := 818627, t := 602214, hrt := by decide, hc1 := Block84736.hc11089047, hpExp := Block84736.hpExp1089047, ht := by decide },
  { original := ⟨84892, by norm_num⟩, p := 1089107, hp := Block84736.hp1089107, r := 632776, t := 202325, hrt := by decide, hc1 := Block84736.hc11089107, hpExp := Block84736.hpExp1089107, ht := by decide },
  { original := ⟨84893, by norm_num⟩, p := 1089113, hp := Block84736.hp1089113, r := 555007, t := 556926, hrt := by decide, hc1 := Block84736.hc11089113, hpExp := Block84736.hpExp1089113, ht := by decide },
  { original := ⟨84894, by norm_num⟩, p := 1089191, hp := Block84736.hp1089191, r := 282508, t := 737804, hrt := by decide, hc1 := Block84736.hc11089191, hpExp := Block84736.hpExp1089191, ht := by decide },
  { original := ⟨84895, by norm_num⟩, p := 1089191, hp := Block84736.hp1089191, r := 438549, t := 1020329, hrt := by decide, hc1 := Block84736.hc11089191, hpExp := Block84736.hpExp1089191, ht := by decide },
  { original := ⟨84896, by norm_num⟩, p := 1089191, hp := Block84736.hp1089191, r := 802521, t := 420249, hrt := by decide, hc1 := Block84736.hc11089191, hpExp := Block84736.hpExp1089191, ht := by decide },
  { original := ⟨84897, by norm_num⟩, p := 1089197, hp := Block84736.hp1089197, r := 943481, t := 78975, hrt := by decide, hc1 := Block84736.hc11089197, hpExp := Block84736.hpExp1089197, ht := by decide },
  { original := ⟨84898, by norm_num⟩, p := 1089197, hp := Block84736.hp1089197, r := 996220, t := 217534, hrt := by decide, hc1 := Block84736.hc11089197, hpExp := Block84736.hpExp1089197, ht := by decide },
  { original := ⟨84899, by norm_num⟩, p := 1089197, hp := Block84736.hp1089197, r := 1082847, t := 792688, hrt := by decide, hc1 := Block84736.hc11089197, hpExp := Block84736.hpExp1089197, ht := by decide },
  { original := ⟨84900, by norm_num⟩, p := 1089239, hp := Block84736.hp1089239, r := 187096, t := 451932, hrt := by decide, hc1 := Block84736.hc11089239, hpExp := Block84736.hpExp1089239, ht := by decide },
  { original := ⟨84901, by norm_num⟩, p := 1089259, hp := Block84736.hp1089259, r := 855572, t := 413083, hrt := by decide, hc1 := Block84736.hc11089259, hpExp := Block84736.hpExp1089259, ht := by decide },
  { original := ⟨84902, by norm_num⟩, p := 1089359, hp := Block84736.hp1089359, r := 1008517, t := 350158, hrt := by decide, hc1 := Block84736.hc11089359, hpExp := Block84736.hpExp1089359, ht := by decide },
  { original := ⟨84903, by norm_num⟩, p := 1089383, hp := Block84736.hp1089383, r := 507280, t := 646239, hrt := by decide, hc1 := Block84736.hc11089383, hpExp := Block84736.hpExp1089383, ht := by decide },
  { original := ⟨84904, by norm_num⟩, p := 1089383, hp := Block84736.hp1089383, r := 892196, t := 772123, hrt := by decide, hc1 := Block84736.hc11089383, hpExp := Block84736.hpExp1089383, ht := by decide },
  { original := ⟨84905, by norm_num⟩, p := 1089383, hp := Block84736.hp1089383, r := 969763, t := 760404, hrt := by decide, hc1 := Block84736.hc11089383, hpExp := Block84736.hpExp1089383, ht := by decide },
  { original := ⟨84906, by norm_num⟩, p := 1089397, hp := Block84736.hp1089397, r := 301418, t := 303665, hrt := by decide, hc1 := Block84736.hc11089397, hpExp := Block84736.hpExp1089397, ht := by decide },
  { original := ⟨84907, by norm_num⟩, p := 1089401, hp := Block84736.hp1089401, r := 1057575, t := 354001, hrt := by decide, hc1 := Block84736.hc11089401, hpExp := Block84736.hpExp1089401, ht := by decide },
  { original := ⟨84908, by norm_num⟩, p := 1089421, hp := Block84736.hp1089421, r := 203203, t := 1064802, hrt := by decide, hc1 := Block84736.hc11089421, hpExp := Block84736.hpExp1089421, ht := by decide },
  { original := ⟨84909, by norm_num⟩, p := 1089421, hp := Block84736.hp1089421, r := 391838, t := 543252, hrt := by decide, hc1 := Block84736.hc11089421, hpExp := Block84736.hpExp1089421, ht := by decide },
  { original := ⟨84910, by norm_num⟩, p := 1089421, hp := Block84736.hp1089421, r := 964261, t := 570788, hrt := by decide, hc1 := Block84736.hc11089421, hpExp := Block84736.hpExp1089421, ht := by decide },
  { original := ⟨84911, by norm_num⟩, p := 1089427, hp := Block84736.hp1089427, r := 335919, t := 717760, hrt := by decide, hc1 := Block84736.hc11089427, hpExp := Block84736.hpExp1089427, ht := by decide },
  { original := ⟨84912, by norm_num⟩, p := 1089457, hp := Block84736.hp1089457, r := 421191, t := 74519, hrt := by decide, hc1 := Block84736.hc11089457, hpExp := Block84736.hpExp1089457, ht := by decide },
  { original := ⟨84913, by norm_num⟩, p := 1089461, hp := Block84736.hp1089461, r := 501444, t := 1032429, hrt := by decide, hc1 := Block84736.hc11089461, hpExp := Block84736.hpExp1089461, ht := by decide },
  { original := ⟨84914, by norm_num⟩, p := 1089469, hp := Block84736.hp1089469, r := 981097, t := 1088536, hrt := by decide, hc1 := Block84736.hc11089469, hpExp := Block84736.hpExp1089469, ht := by decide },
  { original := ⟨84915, by norm_num⟩, p := 1089481, hp := Block84736.hp1089481, r := 72360, t := 752473, hrt := by decide, hc1 := Block84736.hc11089481, hpExp := Block84736.hpExp1089481, ht := by decide },
  { original := ⟨84916, by norm_num⟩, p := 1089481, hp := Block84736.hp1089481, r := 176451, t := 953460, hrt := by decide, hc1 := Block84736.hc11089481, hpExp := Block84736.hpExp1089481, ht := by decide },
  { original := ⟨84917, by norm_num⟩, p := 1089481, hp := Block84736.hp1089481, r := 373962, t := 473029, hrt := by decide, hc1 := Block84736.hc11089481, hpExp := Block84736.hpExp1089481, ht := by decide },
  { original := ⟨84918, by norm_num⟩, p := 1089497, hp := Block84736.hp1089497, r := 925322, t := 650391, hrt := by decide, hc1 := Block84736.hc11089497, hpExp := Block84736.hpExp1089497, ht := by decide },
  { original := ⟨84919, by norm_num⟩, p := 1089503, hp := Block84736.hp1089503, r := 611516, t := 424833, hrt := by decide, hc1 := Block84736.hc11089503, hpExp := Block84736.hpExp1089503, ht := by decide },
  { original := ⟨84920, by norm_num⟩, p := 1089509, hp := Block84736.hp1089509, r := 832043, t := 215294, hrt := by decide, hc1 := Block84736.hc11089509, hpExp := Block84736.hpExp1089509, ht := by decide },
  { original := ⟨84921, by norm_num⟩, p := 1089523, hp := Block84736.hp1089523, r := 199578, t := 810440, hrt := by decide, hc1 := Block84736.hc11089523, hpExp := Block84736.hpExp1089523, ht := by decide },
  { original := ⟨84922, by norm_num⟩, p := 1089523, hp := Block84736.hp1089523, r := 720273, t := 961383, hrt := by decide, hc1 := Block84736.hc11089523, hpExp := Block84736.hpExp1089523, ht := by decide },
  { original := ⟨84923, by norm_num⟩, p := 1089523, hp := Block84736.hp1089523, r := 844178, t := 407223, hrt := by decide, hc1 := Block84736.hc11089523, hpExp := Block84736.hpExp1089523, ht := by decide },
  { original := ⟨84924, by norm_num⟩, p := 1089551, hp := Block84736.hp1089551, r := 102403, t := 15158, hrt := by decide, hc1 := Block84736.hc11089551, hpExp := Block84736.hpExp1089551, ht := by decide },
  { original := ⟨84925, by norm_num⟩, p := 1089551, hp := Block84736.hp1089551, r := 429809, t := 577659, hrt := by decide, hc1 := Block84736.hc11089551, hpExp := Block84736.hpExp1089551, ht := by decide },
  { original := ⟨84926, by norm_num⟩, p := 1089551, hp := Block84736.hp1089551, r := 480080, t := 496734, hrt := by decide, hc1 := Block84736.hc11089551, hpExp := Block84736.hpExp1089551, ht := by decide },
  { original := ⟨84927, by norm_num⟩, p := 1089563, hp := Block84736.hp1089563, r := 315078, t := 873325, hrt := by decide, hc1 := Block84736.hc11089563, hpExp := Block84736.hpExp1089563, ht := by decide },
  { original := ⟨84928, by norm_num⟩, p := 1089563, hp := Block84736.hp1089563, r := 393111, t := 1053909, hrt := by decide, hc1 := Block84736.hc11089563, hpExp := Block84736.hpExp1089563, ht := by decide },
  { original := ⟨84929, by norm_num⟩, p := 1089563, hp := Block84736.hp1089563, r := 820936, t := 251892, hrt := by decide, hc1 := Block84736.hc11089563, hpExp := Block84736.hpExp1089563, ht := by decide },
  { original := ⟨84930, by norm_num⟩, p := 1089611, hp := Block84736.hp1089611, r := 1050407, t := 397271, hrt := by decide, hc1 := Block84736.hc11089611, hpExp := Block84736.hpExp1089611, ht := by decide },
  { original := ⟨84931, by norm_num⟩, p := 1089653, hp := Block84736.hp1089653, r := 382394, t := 870199, hrt := by decide, hc1 := Block84736.hc11089653, hpExp := Block84736.hpExp1089653, ht := by decide },
  { original := ⟨84932, by norm_num⟩, p := 1089653, hp := Block84736.hp1089653, r := 443518, t := 400288, hrt := by decide, hc1 := Block84736.hc11089653, hpExp := Block84736.hpExp1089653, ht := by decide },
  { original := ⟨84933, by norm_num⟩, p := 1089653, hp := Block84736.hp1089653, r := 671287, t := 908819, hrt := by decide, hc1 := Block84736.hc11089653, hpExp := Block84736.hpExp1089653, ht := by decide },
  { original := ⟨84934, by norm_num⟩, p := 1089661, hp := Block84736.hp1089661, r := 351896, t := 277733, hrt := by decide, hc1 := Block84736.hc11089661, hpExp := Block84736.hpExp1089661, ht := by decide },
  { original := ⟨84935, by norm_num⟩, p := 1089661, hp := Block84736.hp1089661, r := 549722, t := 775028, hrt := by decide, hc1 := Block84736.hc11089661, hpExp := Block84736.hpExp1089661, ht := by decide },
  { original := ⟨84936, by norm_num⟩, p := 1089661, hp := Block84736.hp1089661, r := 807190, t := 36900, hrt := by decide, hc1 := Block84736.hc11089661, hpExp := Block84736.hpExp1089661, ht := by decide },
  { original := ⟨84937, by norm_num⟩, p := 1089677, hp := Block84736.hp1089677, r := 23748, t := 1082438, hrt := by decide, hc1 := Block84736.hc11089677, hpExp := Block84736.hpExp1089677, ht := by decide },
  { original := ⟨84938, by norm_num⟩, p := 1089679, hp := Block84736.hp1089679, r := 147855, t := 347504, hrt := by decide, hc1 := Block84736.hc11089679, hpExp := Block84736.hpExp1089679, ht := by decide },
  { original := ⟨84939, by norm_num⟩, p := 1089703, hp := Block84736.hp1089703, r := 507012, t := 400005, hrt := by decide, hc1 := Block84736.hc11089703, hpExp := Block84736.hpExp1089703, ht := by decide },
  { original := ⟨84940, by norm_num⟩, p := 1089709, hp := Block84736.hp1089709, r := 820026, t := 981669, hrt := by decide, hc1 := Block84736.hc11089709, hpExp := Block84736.hpExp1089709, ht := by decide },
  { original := ⟨84941, by norm_num⟩, p := 1089713, hp := Block84736.hp1089713, r := 327377, t := 106297, hrt := by decide, hc1 := Block84736.hc11089713, hpExp := Block84736.hpExp1089713, ht := by decide },
  { original := ⟨84942, by norm_num⟩, p := 1089757, hp := Block84736.hp1089757, r := 376716, t := 696668, hrt := by decide, hc1 := Block84736.hc11089757, hpExp := Block84736.hpExp1089757, ht := by decide },
  { original := ⟨84943, by norm_num⟩, p := 1089799, hp := Block84736.hp1089799, r := 982453, t := 598376, hrt := by decide, hc1 := Block84736.hc11089799, hpExp := Block84736.hpExp1089799, ht := by decide },
  { original := ⟨84944, by norm_num⟩, p := 1089841, hp := Block84736.hp1089841, r := 127319, t := 240140, hrt := by decide, hc1 := Block84736.hc11089841, hpExp := Block84736.hpExp1089841, ht := by decide },
  { original := ⟨84945, by norm_num⟩, p := 1089863, hp := Block84736.hp1089863, r := 78437, t := 296486, hrt := by decide, hc1 := Block84736.hc11089863, hpExp := Block84736.hpExp1089863, ht := by decide },
  { original := ⟨84946, by norm_num⟩, p := 1089943, hp := Block84736.hp1089943, r := 805050, t := 196834, hrt := by decide, hc1 := Block84736.hc11089943, hpExp := Block84736.hpExp1089943, ht := by decide },
  { original := ⟨84947, by norm_num⟩, p := 1089961, hp := Block84736.hp1089961, r := 378990, t := 1070201, hrt := by decide, hc1 := Block84736.hc11089961, hpExp := Block84736.hpExp1089961, ht := by decide },
  { original := ⟨84948, by norm_num⟩, p := 1089967, hp := Block84736.hp1089967, r := 697966, t := 230869, hrt := by decide, hc1 := Block84736.hc11089967, hpExp := Block84736.hpExp1089967, ht := by decide },
  { original := ⟨84949, by norm_num⟩, p := 1090003, hp := Block84736.hp1090003, r := 714113, t := 2906, hrt := by decide, hc1 := Block84736.hc11090003, hpExp := Block84736.hpExp1090003, ht := by decide },
  { original := ⟨84950, by norm_num⟩, p := 1090013, hp := Block84736.hp1090013, r := 495309, t := 854917, hrt := by decide, hc1 := Block84736.hc11090013, hpExp := Block84736.hpExp1090013, ht := by decide },
  { original := ⟨84951, by norm_num⟩, p := 1090027, hp := Block84736.hp1090027, r := 445548, t := 497746, hrt := by decide, hc1 := Block84736.hc11090027, hpExp := Block84736.hpExp1090027, ht := by decide },
  { original := ⟨84952, by norm_num⟩, p := 1090031, hp := Block84736.hp1090031, r := 603132, t := 1071712, hrt := by decide, hc1 := Block84736.hc11090031, hpExp := Block84736.hpExp1090031, ht := by decide },
  { original := ⟨84953, by norm_num⟩, p := 1090097, hp := Block84736.hp1090097, r := 385330, t := 25900, hrt := by decide, hc1 := Block84736.hc11090097, hpExp := Block84736.hpExp1090097, ht := by decide },
  { original := ⟨84954, by norm_num⟩, p := 1090097, hp := Block84736.hp1090097, r := 666406, t := 311914, hrt := by decide, hc1 := Block84736.hc11090097, hpExp := Block84736.hpExp1090097, ht := by decide },
  { original := ⟨84955, by norm_num⟩, p := 1090097, hp := Block84736.hp1090097, r := 837493, t := 752283, hrt := by decide, hc1 := Block84736.hc11090097, hpExp := Block84736.hpExp1090097, ht := by decide },
  { original := ⟨84956, by norm_num⟩, p := 1090127, hp := Block84736.hp1090127, r := 819401, t := 214339, hrt := by decide, hc1 := Block84736.hc11090127, hpExp := Block84736.hpExp1090127, ht := by decide },
  { original := ⟨84957, by norm_num⟩, p := 1090129, hp := Block84736.hp1090129, r := 161047, t := 997003, hrt := by decide, hc1 := Block84736.hc11090129, hpExp := Block84736.hpExp1090129, ht := by decide },
  { original := ⟨84958, by norm_num⟩, p := 1090169, hp := Block84736.hp1090169, r := 565326, t := 268575, hrt := by decide, hc1 := Block84736.hc11090169, hpExp := Block84736.hpExp1090169, ht := by decide },
  { original := ⟨84959, by norm_num⟩, p := 1090181, hp := Block84736.hp1090181, r := 230199, t := 841945, hrt := by decide, hc1 := Block84736.hc11090181, hpExp := Block84736.hpExp1090181, ht := by decide },
  { original := ⟨84960, by norm_num⟩, p := 1090181, hp := Block84736.hp1090181, r := 476248, t := 907256, hrt := by decide, hc1 := Block84736.hc11090181, hpExp := Block84736.hpExp1090181, ht := by decide },
  { original := ⟨84961, by norm_num⟩, p := 1090181, hp := Block84736.hp1090181, r := 505317, t := 431161, hrt := by decide, hc1 := Block84736.hc11090181, hpExp := Block84736.hpExp1090181, ht := by decide },
  { original := ⟨84962, by norm_num⟩, p := 1090211, hp := Block84736.hp1090211, r := 475961, t := 351741, hrt := by decide, hc1 := Block84736.hc11090211, hpExp := Block84736.hpExp1090211, ht := by decide },
  { original := ⟨84963, by norm_num⟩, p := 1090213, hp := Block84736.hp1090213, r := 1064320, t := 914399, hrt := by decide, hc1 := Block84736.hc11090213, hpExp := Block84736.hpExp1090213, ht := by decide },
  { original := ⟨84964, by norm_num⟩, p := 1090217, hp := Block84736.hp1090217, r := 70805, t := 149666, hrt := by decide, hc1 := Block84736.hc11090217, hpExp := Block84736.hpExp1090217, ht := by decide },
  { original := ⟨84965, by norm_num⟩, p := 1090241, hp := Block84736.hp1090241, r := 117207, t := 668120, hrt := by decide, hc1 := Block84736.hc11090241, hpExp := Block84736.hpExp1090241, ht := by decide },
  { original := ⟨84966, by norm_num⟩, p := 1090241, hp := Block84736.hp1090241, r := 428880, t := 333568, hrt := by decide, hc1 := Block84736.hc11090241, hpExp := Block84736.hpExp1090241, ht := by decide },
  { original := ⟨84967, by norm_num⟩, p := 1090241, hp := Block84736.hp1090241, r := 932968, t := 88553, hrt := by decide, hc1 := Block84736.hc11090241, hpExp := Block84736.hpExp1090241, ht := by decide },
  { original := ⟨84968, by norm_num⟩, p := 1090249, hp := Block84736.hp1090249, r := 294515, t := 544039, hrt := by decide, hc1 := Block84736.hc11090249, hpExp := Block84736.hpExp1090249, ht := by decide },
  { original := ⟨84969, by norm_num⟩, p := 1090249, hp := Block84736.hp1090249, r := 488770, t := 1038337, hrt := by decide, hc1 := Block84736.hc11090249, hpExp := Block84736.hpExp1090249, ht := by decide },
  { original := ⟨84970, by norm_num⟩, p := 1090249, hp := Block84736.hp1090249, r := 706154, t := 598122, hrt := by decide, hc1 := Block84736.hc11090249, hpExp := Block84736.hpExp1090249, ht := by decide },
  { original := ⟨84971, by norm_num⟩, p := 1090267, hp := Block84736.hp1090267, r := 365770, t := 482615, hrt := by decide, hc1 := Block84736.hc11090267, hpExp := Block84736.hpExp1090267, ht := by decide },
  { original := ⟨84972, by norm_num⟩, p := 1090303, hp := Block84736.hp1090303, r := 985650, t := 975491, hrt := by decide, hc1 := Block84736.hc11090303, hpExp := Block84736.hpExp1090303, ht := by decide },
  { original := ⟨84973, by norm_num⟩, p := 1090333, hp := Block84736.hp1090333, r := 139221, t := 545094, hrt := by decide, hc1 := Block84736.hc11090333, hpExp := Block84736.hpExp1090333, ht := by decide },
  { original := ⟨84974, by norm_num⟩, p := 1090373, hp := Block84736.hp1090373, r := 1059123, t := 1007593, hrt := by decide, hc1 := Block84736.hc11090373, hpExp := Block84736.hpExp1090373, ht := by decide },
  { original := ⟨84975, by norm_num⟩, p := 1090381, hp := Block84736.hp1090381, r := 1024360, t := 142920, hrt := by decide, hc1 := Block84736.hc11090381, hpExp := Block84736.hpExp1090381, ht := by decide },
  { original := ⟨84976, by norm_num⟩, p := 1090409, hp := Block84736.hp1090409, r := 873493, t := 232317, hrt := by decide, hc1 := Block84736.hc11090409, hpExp := Block84736.hpExp1090409, ht := by decide },
  { original := ⟨84977, by norm_num⟩, p := 1090421, hp := Block84736.hp1090421, r := 896010, t := 557071, hrt := by decide, hc1 := Block84736.hc11090421, hpExp := Block84736.hpExp1090421, ht := by decide },
  { original := ⟨84978, by norm_num⟩, p := 1090423, hp := Block84736.hp1090423, r := 198068, t := 188078, hrt := by decide, hc1 := Block84736.hc11090423, hpExp := Block84736.hpExp1090423, ht := by decide },
  { original := ⟨84979, by norm_num⟩, p := 1090423, hp := Block84736.hp1090423, r := 353234, t := 485844, hrt := by decide, hc1 := Block84736.hc11090423, hpExp := Block84736.hpExp1090423, ht := by decide },
  { original := ⟨84980, by norm_num⟩, p := 1090423, hp := Block84736.hp1090423, r := 744925, t := 416501, hrt := by decide, hc1 := Block84736.hc11090423, hpExp := Block84736.hpExp1090423, ht := by decide },
  { original := ⟨84981, by norm_num⟩, p := 1090457, hp := Block84736.hp1090457, r := 365499, t := 592165, hrt := by decide, hc1 := Block84736.hc11090457, hpExp := Block84736.hpExp1090457, ht := by decide },
  { original := ⟨84982, by norm_num⟩, p := 1090459, hp := Block84736.hp1090459, r := 781270, t := 569544, hrt := by decide, hc1 := Block84736.hc11090459, hpExp := Block84736.hpExp1090459, ht := by decide },
  { original := ⟨84983, by norm_num⟩, p := 1090471, hp := Block84736.hp1090471, r := 1011240, t := 652721, hrt := by decide, hc1 := Block84736.hc11090471, hpExp := Block84736.hpExp1090471, ht := by decide },
  { original := ⟨84984, by norm_num⟩, p := 1090483, hp := Block84736.hp1090483, r := 284215, t := 243058, hrt := by decide, hc1 := Block84736.hc11090483, hpExp := Block84736.hpExp1090483, ht := by decide },
  { original := ⟨84985, by norm_num⟩, p := 1090493, hp := Block84736.hp1090493, r := 544066, t := 1068542, hrt := by decide, hc1 := Block84736.hc11090493, hpExp := Block84736.hpExp1090493, ht := by decide },
  { original := ⟨84986, by norm_num⟩, p := 1090519, hp := Block84736.hp1090519, r := 169870, t := 873799, hrt := by decide, hc1 := Block84736.hc11090519, hpExp := Block84736.hpExp1090519, ht := by decide },
  { original := ⟨84987, by norm_num⟩, p := 1090577, hp := Block84736.hp1090577, r := 494075, t := 127260, hrt := by decide, hc1 := Block84736.hc11090577, hpExp := Block84736.hpExp1090577, ht := by decide },
  { original := ⟨84988, by norm_num⟩, p := 1090577, hp := Block84736.hp1090577, r := 777049, t := 459854, hrt := by decide, hc1 := Block84736.hc11090577, hpExp := Block84736.hpExp1090577, ht := by decide },
  { original := ⟨84989, by norm_num⟩, p := 1090577, hp := Block84736.hp1090577, r := 857120, t := 503463, hrt := by decide, hc1 := Block84736.hc11090577, hpExp := Block84736.hpExp1090577, ht := by decide },
  { original := ⟨84990, by norm_num⟩, p := 1090589, hp := Block84736.hp1090589, r := 106777, t := 43149, hrt := by decide, hc1 := Block84736.hc11090589, hpExp := Block84736.hpExp1090589, ht := by decide },
  { original := ⟨84991, by norm_num⟩, p := 1090589, hp := Block84736.hp1090589, r := 559661, t := 256413, hrt := by decide, hc1 := Block84736.hc11090589, hpExp := Block84736.hpExp1090589, ht := by decide },
  { original := ⟨84992, by norm_num⟩, p := 1090589, hp := Block84736.hp1090589, r := 1005496, t := 791027, hrt := by decide, hc1 := Block84736.hc11090589, hpExp := Block84736.hpExp1090589, ht := by decide },
  { original := ⟨84993, by norm_num⟩, p := 1090597, hp := Block84736.hp1090597, r := 645496, t := 185889, hrt := by decide, hc1 := Block84736.hc11090597, hpExp := Block84736.hpExp1090597, ht := by decide },
  { original := ⟨84994, by norm_num⟩, p := 1090597, hp := Block84736.hp1090597, r := 933112, t := 852412, hrt := by decide, hc1 := Block84736.hc11090597, hpExp := Block84736.hpExp1090597, ht := by decide },
  { original := ⟨84995, by norm_num⟩, p := 1090597, hp := Block84736.hp1090597, r := 1055061, t := 52296, hrt := by decide, hc1 := Block84736.hc11090597, hpExp := Block84736.hpExp1090597, ht := by decide },
  { original := ⟨84996, by norm_num⟩, p := 1090613, hp := Block84736.hp1090613, r := 352784, t := 887345, hrt := by decide, hc1 := Block84736.hc11090613, hpExp := Block84736.hpExp1090613, ht := by decide },
  { original := ⟨84997, by norm_num⟩, p := 1090697, hp := Block84736.hp1090697, r := 1070316, t := 1072895, hrt := by decide, hc1 := Block84736.hc11090697, hpExp := Block84736.hpExp1090697, ht := by decide },
  { original := ⟨84998, by norm_num⟩, p := 1090709, hp := Block84736.hp1090709, r := 925859, t := 521445, hrt := by decide, hc1 := Block84736.hc11090709, hpExp := Block84736.hpExp1090709, ht := by decide },
  { original := ⟨84999, by norm_num⟩, p := 1090711, hp := Block84736.hp1090711, r := 195140, t := 902135, hrt := by decide, hc1 := Block84736.hc11090711, hpExp := Block84736.hpExp1090711, ht := by decide },
  { original := ⟨85000, by norm_num⟩, p := 1090711, hp := Block84736.hp1090711, r := 721163, t := 1026945, hrt := by decide, hc1 := Block84736.hc11090711, hpExp := Block84736.hpExp1090711, ht := by decide },
  { original := ⟨85001, by norm_num⟩, p := 1090711, hp := Block84736.hp1090711, r := 927989, t := 252342, hrt := by decide, hc1 := Block84736.hc11090711, hpExp := Block84736.hpExp1090711, ht := by decide },
  { original := ⟨85002, by norm_num⟩, p := 1090717, hp := Block84736.hp1090717, r := 557308, t := 428733, hrt := by decide, hc1 := Block84736.hc11090717, hpExp := Block84736.hpExp1090717, ht := by decide },
  { original := ⟨85003, by norm_num⟩, p := 1090721, hp := Block84736.hp1090721, r := 12716, t := 827752, hrt := by decide, hc1 := Block84736.hc11090721, hpExp := Block84736.hpExp1090721, ht := by decide },
  { original := ⟨85004, by norm_num⟩, p := 1090759, hp := Block84736.hp1090759, r := 918766, t := 327274, hrt := by decide, hc1 := Block84736.hc11090759, hpExp := Block84736.hpExp1090759, ht := by decide },
  { original := ⟨85005, by norm_num⟩, p := 1090759, hp := Block84736.hp1090759, r := 936214, t := 639610, hrt := by decide, hc1 := Block84736.hc11090759, hpExp := Block84736.hpExp1090759, ht := by decide },
  { original := ⟨85006, by norm_num⟩, p := 1090759, hp := Block84736.hp1090759, r := 1002868, t := 123875, hrt := by decide, hc1 := Block84736.hc11090759, hpExp := Block84736.hpExp1090759, ht := by decide },
  { original := ⟨85007, by norm_num⟩, p := 1090783, hp := Block84736.hp1090783, r := 206493, t := 186240, hrt := by decide, hc1 := Block84736.hc11090783, hpExp := Block84736.hpExp1090783, ht := by decide },
  { original := ⟨85008, by norm_num⟩, p := 1090807, hp := Block84736.hp1090807, r := 731353, t := 968395, hrt := by decide, hc1 := Block84736.hc11090807, hpExp := Block84736.hpExp1090807, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime84736 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert84736 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert84736_original : CertSeq 84736 cert84736 := by intro i; fin_cases i <;> rfl

theorem cert84736_rawRoot (i : Fin 256) : rawEval (cert84736 i).p (cert84736 i).r = 0 := by
  exact cert_rawRoot (cert84736 i)

@[simp] theorem prime84736_absNorm (i : Fin 256) :
    (prime84736 i).asIdeal.absNorm = (cert84736 i).p := by
  simp [prime84736]

@[simp] theorem prime84736_inertiaDeg (i : Fin 256) :
    (prime84736 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime84736]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert84736_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert84736_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime84736_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime84736_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
