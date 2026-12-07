import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block75008
theorem hp952753 : Nat.Prime 952753 := by norm_num
theorem hc1952753 : (K28Cubic.c1 : ZMod 952753) ≠ 0 := by decide
theorem hpExp952753 : ¬ 952753 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 952753 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp952811 : Nat.Prime 952811 := by norm_num
theorem hc1952811 : (K28Cubic.c1 : ZMod 952811) ≠ 0 := by decide
theorem hpExp952811 : ¬ 952811 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 952811 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp952813 : Nat.Prime 952813 := by norm_num
theorem hc1952813 : (K28Cubic.c1 : ZMod 952813) ≠ 0 := by decide
theorem hpExp952813 : ¬ 952813 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 952813 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp952823 : Nat.Prime 952823 := by norm_num
theorem hc1952823 : (K28Cubic.c1 : ZMod 952823) ≠ 0 := by decide
theorem hpExp952823 : ¬ 952823 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 952823 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp952829 : Nat.Prime 952829 := by norm_num
theorem hc1952829 : (K28Cubic.c1 : ZMod 952829) ≠ 0 := by decide
theorem hpExp952829 : ¬ 952829 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 952829 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp952859 : Nat.Prime 952859 := by norm_num
theorem hc1952859 : (K28Cubic.c1 : ZMod 952859) ≠ 0 := by decide
theorem hpExp952859 : ¬ 952859 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 952859 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp952873 : Nat.Prime 952873 := by norm_num
theorem hc1952873 : (K28Cubic.c1 : ZMod 952873) ≠ 0 := by decide
theorem hpExp952873 : ¬ 952873 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 952873 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp952883 : Nat.Prime 952883 := by norm_num
theorem hc1952883 : (K28Cubic.c1 : ZMod 952883) ≠ 0 := by decide
theorem hpExp952883 : ¬ 952883 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 952883 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp952927 : Nat.Prime 952927 := by norm_num
theorem hc1952927 : (K28Cubic.c1 : ZMod 952927) ≠ 0 := by decide
theorem hpExp952927 : ¬ 952927 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 952927 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp952933 : Nat.Prime 952933 := by norm_num
theorem hc1952933 : (K28Cubic.c1 : ZMod 952933) ≠ 0 := by decide
theorem hpExp952933 : ¬ 952933 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 952933 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp952943 : Nat.Prime 952943 := by norm_num
theorem hc1952943 : (K28Cubic.c1 : ZMod 952943) ≠ 0 := by decide
theorem hpExp952943 : ¬ 952943 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 952943 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp952957 : Nat.Prime 952957 := by norm_num
theorem hc1952957 : (K28Cubic.c1 : ZMod 952957) ≠ 0 := by decide
theorem hpExp952957 : ¬ 952957 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 952957 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp952967 : Nat.Prime 952967 := by norm_num
theorem hc1952967 : (K28Cubic.c1 : ZMod 952967) ≠ 0 := by decide
theorem hpExp952967 : ¬ 952967 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 952967 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp952981 : Nat.Prime 952981 := by norm_num
theorem hc1952981 : (K28Cubic.c1 : ZMod 952981) ≠ 0 := by decide
theorem hpExp952981 : ¬ 952981 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 952981 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp952997 : Nat.Prime 952997 := by norm_num
theorem hc1952997 : (K28Cubic.c1 : ZMod 952997) ≠ 0 := by decide
theorem hpExp952997 : ¬ 952997 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 952997 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp953023 : Nat.Prime 953023 := by norm_num
theorem hc1953023 : (K28Cubic.c1 : ZMod 953023) ≠ 0 := by decide
theorem hpExp953023 : ¬ 953023 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 953023 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp953039 : Nat.Prime 953039 := by norm_num
theorem hc1953039 : (K28Cubic.c1 : ZMod 953039) ≠ 0 := by decide
theorem hpExp953039 : ¬ 953039 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 953039 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp953053 : Nat.Prime 953053 := by norm_num
theorem hc1953053 : (K28Cubic.c1 : ZMod 953053) ≠ 0 := by decide
theorem hpExp953053 : ¬ 953053 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 953053 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp953081 : Nat.Prime 953081 := by norm_num
theorem hc1953081 : (K28Cubic.c1 : ZMod 953081) ≠ 0 := by decide
theorem hpExp953081 : ¬ 953081 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 953081 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp953149 : Nat.Prime 953149 := by norm_num
theorem hc1953149 : (K28Cubic.c1 : ZMod 953149) ≠ 0 := by decide
theorem hpExp953149 : ¬ 953149 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 953149 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp953171 : Nat.Prime 953171 := by norm_num
theorem hc1953171 : (K28Cubic.c1 : ZMod 953171) ≠ 0 := by decide
theorem hpExp953171 : ¬ 953171 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 953171 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp953191 : Nat.Prime 953191 := by norm_num
theorem hc1953191 : (K28Cubic.c1 : ZMod 953191) ≠ 0 := by decide
theorem hpExp953191 : ¬ 953191 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 953191 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp953221 : Nat.Prime 953221 := by norm_num
theorem hc1953221 : (K28Cubic.c1 : ZMod 953221) ≠ 0 := by decide
theorem hpExp953221 : ¬ 953221 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 953221 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp953237 : Nat.Prime 953237 := by norm_num
theorem hc1953237 : (K28Cubic.c1 : ZMod 953237) ≠ 0 := by decide
theorem hpExp953237 : ¬ 953237 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 953237 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp953243 : Nat.Prime 953243 := by norm_num
theorem hc1953243 : (K28Cubic.c1 : ZMod 953243) ≠ 0 := by decide
theorem hpExp953243 : ¬ 953243 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 953243 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp953261 : Nat.Prime 953261 := by norm_num
theorem hc1953261 : (K28Cubic.c1 : ZMod 953261) ≠ 0 := by decide
theorem hpExp953261 : ¬ 953261 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 953261 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp953273 : Nat.Prime 953273 := by norm_num
theorem hc1953273 : (K28Cubic.c1 : ZMod 953273) ≠ 0 := by decide
theorem hpExp953273 : ¬ 953273 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 953273 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp953297 : Nat.Prime 953297 := by norm_num
theorem hc1953297 : (K28Cubic.c1 : ZMod 953297) ≠ 0 := by decide
theorem hpExp953297 : ¬ 953297 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 953297 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp953333 : Nat.Prime 953333 := by norm_num
theorem hc1953333 : (K28Cubic.c1 : ZMod 953333) ≠ 0 := by decide
theorem hpExp953333 : ¬ 953333 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 953333 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp953347 : Nat.Prime 953347 := by norm_num
theorem hc1953347 : (K28Cubic.c1 : ZMod 953347) ≠ 0 := by decide
theorem hpExp953347 : ¬ 953347 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 953347 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp953399 : Nat.Prime 953399 := by norm_num
theorem hc1953399 : (K28Cubic.c1 : ZMod 953399) ≠ 0 := by decide
theorem hpExp953399 : ¬ 953399 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 953399 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp953437 : Nat.Prime 953437 := by norm_num
theorem hc1953437 : (K28Cubic.c1 : ZMod 953437) ≠ 0 := by decide
theorem hpExp953437 : ¬ 953437 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 953437 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp953443 : Nat.Prime 953443 := by norm_num
theorem hc1953443 : (K28Cubic.c1 : ZMod 953443) ≠ 0 := by decide
theorem hpExp953443 : ¬ 953443 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 953443 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp953473 : Nat.Prime 953473 := by norm_num
theorem hc1953473 : (K28Cubic.c1 : ZMod 953473) ≠ 0 := by decide
theorem hpExp953473 : ¬ 953473 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 953473 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp953483 : Nat.Prime 953483 := by norm_num
theorem hc1953483 : (K28Cubic.c1 : ZMod 953483) ≠ 0 := by decide
theorem hpExp953483 : ¬ 953483 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 953483 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp953497 : Nat.Prime 953497 := by norm_num
theorem hc1953497 : (K28Cubic.c1 : ZMod 953497) ≠ 0 := by decide
theorem hpExp953497 : ¬ 953497 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 953497 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp953501 : Nat.Prime 953501 := by norm_num
theorem hc1953501 : (K28Cubic.c1 : ZMod 953501) ≠ 0 := by decide
theorem hpExp953501 : ¬ 953501 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 953501 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp953503 : Nat.Prime 953503 := by norm_num
theorem hc1953503 : (K28Cubic.c1 : ZMod 953503) ≠ 0 := by decide
theorem hpExp953503 : ¬ 953503 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 953503 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp953507 : Nat.Prime 953507 := by norm_num
theorem hc1953507 : (K28Cubic.c1 : ZMod 953507) ≠ 0 := by decide
theorem hpExp953507 : ¬ 953507 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 953507 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp953539 : Nat.Prime 953539 := by norm_num
theorem hc1953539 : (K28Cubic.c1 : ZMod 953539) ≠ 0 := by decide
theorem hpExp953539 : ¬ 953539 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 953539 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp953543 : Nat.Prime 953543 := by norm_num
theorem hc1953543 : (K28Cubic.c1 : ZMod 953543) ≠ 0 := by decide
theorem hpExp953543 : ¬ 953543 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 953543 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp953551 : Nat.Prime 953551 := by norm_num
theorem hc1953551 : (K28Cubic.c1 : ZMod 953551) ≠ 0 := by decide
theorem hpExp953551 : ¬ 953551 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 953551 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp953593 : Nat.Prime 953593 := by norm_num
theorem hc1953593 : (K28Cubic.c1 : ZMod 953593) ≠ 0 := by decide
theorem hpExp953593 : ¬ 953593 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 953593 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp953621 : Nat.Prime 953621 := by norm_num
theorem hc1953621 : (K28Cubic.c1 : ZMod 953621) ≠ 0 := by decide
theorem hpExp953621 : ¬ 953621 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 953621 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp953639 : Nat.Prime 953639 := by norm_num
theorem hc1953639 : (K28Cubic.c1 : ZMod 953639) ≠ 0 := by decide
theorem hpExp953639 : ¬ 953639 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 953639 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp953651 : Nat.Prime 953651 := by norm_num
theorem hc1953651 : (K28Cubic.c1 : ZMod 953651) ≠ 0 := by decide
theorem hpExp953651 : ¬ 953651 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 953651 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp953671 : Nat.Prime 953671 := by norm_num
theorem hc1953671 : (K28Cubic.c1 : ZMod 953671) ≠ 0 := by decide
theorem hpExp953671 : ¬ 953671 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 953671 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp953681 : Nat.Prime 953681 := by norm_num
theorem hc1953681 : (K28Cubic.c1 : ZMod 953681) ≠ 0 := by decide
theorem hpExp953681 : ¬ 953681 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 953681 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp953699 : Nat.Prime 953699 := by norm_num
theorem hc1953699 : (K28Cubic.c1 : ZMod 953699) ≠ 0 := by decide
theorem hpExp953699 : ¬ 953699 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 953699 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp953707 : Nat.Prime 953707 := by norm_num
theorem hc1953707 : (K28Cubic.c1 : ZMod 953707) ≠ 0 := by decide
theorem hpExp953707 : ¬ 953707 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 953707 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp953747 : Nat.Prime 953747 := by norm_num
theorem hc1953747 : (K28Cubic.c1 : ZMod 953747) ≠ 0 := by decide
theorem hpExp953747 : ¬ 953747 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 953747 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp953789 : Nat.Prime 953789 := by norm_num
theorem hc1953789 : (K28Cubic.c1 : ZMod 953789) ≠ 0 := by decide
theorem hpExp953789 : ¬ 953789 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 953789 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp953791 : Nat.Prime 953791 := by norm_num
theorem hc1953791 : (K28Cubic.c1 : ZMod 953791) ≠ 0 := by decide
theorem hpExp953791 : ¬ 953791 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 953791 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp953831 : Nat.Prime 953831 := by norm_num
theorem hc1953831 : (K28Cubic.c1 : ZMod 953831) ≠ 0 := by decide
theorem hpExp953831 : ¬ 953831 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 953831 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp953873 : Nat.Prime 953873 := by norm_num
theorem hc1953873 : (K28Cubic.c1 : ZMod 953873) ≠ 0 := by decide
theorem hpExp953873 : ¬ 953873 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 953873 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp953881 : Nat.Prime 953881 := by norm_num
theorem hc1953881 : (K28Cubic.c1 : ZMod 953881) ≠ 0 := by decide
theorem hpExp953881 : ¬ 953881 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 953881 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp953917 : Nat.Prime 953917 := by norm_num
theorem hc1953917 : (K28Cubic.c1 : ZMod 953917) ≠ 0 := by decide
theorem hpExp953917 : ¬ 953917 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 953917 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp953923 : Nat.Prime 953923 := by norm_num
theorem hc1953923 : (K28Cubic.c1 : ZMod 953923) ≠ 0 := by decide
theorem hpExp953923 : ¬ 953923 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 953923 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp953929 : Nat.Prime 953929 := by norm_num
theorem hc1953929 : (K28Cubic.c1 : ZMod 953929) ≠ 0 := by decide
theorem hpExp953929 : ¬ 953929 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 953929 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp953941 : Nat.Prime 953941 := by norm_num
theorem hc1953941 : (K28Cubic.c1 : ZMod 953941) ≠ 0 := by decide
theorem hpExp953941 : ¬ 953941 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 953941 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp953969 : Nat.Prime 953969 := by norm_num
theorem hc1953969 : (K28Cubic.c1 : ZMod 953969) ≠ 0 := by decide
theorem hpExp953969 : ¬ 953969 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 953969 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp953987 : Nat.Prime 953987 := by norm_num
theorem hc1953987 : (K28Cubic.c1 : ZMod 953987) ≠ 0 := by decide
theorem hpExp953987 : ¬ 953987 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 953987 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp954001 : Nat.Prime 954001 := by norm_num
theorem hc1954001 : (K28Cubic.c1 : ZMod 954001) ≠ 0 := by decide
theorem hpExp954001 : ¬ 954001 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 954001 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp954007 : Nat.Prime 954007 := by norm_num
theorem hc1954007 : (K28Cubic.c1 : ZMod 954007) ≠ 0 := by decide
theorem hpExp954007 : ¬ 954007 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 954007 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp954011 : Nat.Prime 954011 := by norm_num
theorem hc1954011 : (K28Cubic.c1 : ZMod 954011) ≠ 0 := by decide
theorem hpExp954011 : ¬ 954011 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 954011 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp954043 : Nat.Prime 954043 := by norm_num
theorem hc1954043 : (K28Cubic.c1 : ZMod 954043) ≠ 0 := by decide
theorem hpExp954043 : ¬ 954043 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 954043 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp954067 : Nat.Prime 954067 := by norm_num
theorem hc1954067 : (K28Cubic.c1 : ZMod 954067) ≠ 0 := by decide
theorem hpExp954067 : ¬ 954067 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 954067 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp954103 : Nat.Prime 954103 := by norm_num
theorem hc1954103 : (K28Cubic.c1 : ZMod 954103) ≠ 0 := by decide
theorem hpExp954103 : ¬ 954103 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 954103 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp954131 : Nat.Prime 954131 := by norm_num
theorem hc1954131 : (K28Cubic.c1 : ZMod 954131) ≠ 0 := by decide
theorem hpExp954131 : ¬ 954131 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 954131 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp954133 : Nat.Prime 954133 := by norm_num
theorem hc1954133 : (K28Cubic.c1 : ZMod 954133) ≠ 0 := by decide
theorem hpExp954133 : ¬ 954133 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 954133 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp954157 : Nat.Prime 954157 := by norm_num
theorem hc1954157 : (K28Cubic.c1 : ZMod 954157) ≠ 0 := by decide
theorem hpExp954157 : ¬ 954157 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 954157 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp954181 : Nat.Prime 954181 := by norm_num
theorem hc1954181 : (K28Cubic.c1 : ZMod 954181) ≠ 0 := by decide
theorem hpExp954181 : ¬ 954181 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 954181 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp954203 : Nat.Prime 954203 := by norm_num
theorem hc1954203 : (K28Cubic.c1 : ZMod 954203) ≠ 0 := by decide
theorem hpExp954203 : ¬ 954203 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 954203 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp954221 : Nat.Prime 954221 := by norm_num
theorem hc1954221 : (K28Cubic.c1 : ZMod 954221) ≠ 0 := by decide
theorem hpExp954221 : ¬ 954221 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 954221 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp954259 : Nat.Prime 954259 := by norm_num
theorem hc1954259 : (K28Cubic.c1 : ZMod 954259) ≠ 0 := by decide
theorem hpExp954259 : ¬ 954259 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 954259 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp954269 : Nat.Prime 954269 := by norm_num
theorem hc1954269 : (K28Cubic.c1 : ZMod 954269) ≠ 0 := by decide
theorem hpExp954269 : ¬ 954269 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 954269 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp954277 : Nat.Prime 954277 := by norm_num
theorem hc1954277 : (K28Cubic.c1 : ZMod 954277) ≠ 0 := by decide
theorem hpExp954277 : ¬ 954277 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 954277 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp954287 : Nat.Prime 954287 := by norm_num
theorem hc1954287 : (K28Cubic.c1 : ZMod 954287) ≠ 0 := by decide
theorem hpExp954287 : ¬ 954287 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 954287 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp954307 : Nat.Prime 954307 := by norm_num
theorem hc1954307 : (K28Cubic.c1 : ZMod 954307) ≠ 0 := by decide
theorem hpExp954307 : ¬ 954307 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 954307 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp954319 : Nat.Prime 954319 := by norm_num
theorem hc1954319 : (K28Cubic.c1 : ZMod 954319) ≠ 0 := by decide
theorem hpExp954319 : ¬ 954319 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 954319 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp954323 : Nat.Prime 954323 := by norm_num
theorem hc1954323 : (K28Cubic.c1 : ZMod 954323) ≠ 0 := by decide
theorem hpExp954323 : ¬ 954323 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 954323 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp954379 : Nat.Prime 954379 := by norm_num
theorem hc1954379 : (K28Cubic.c1 : ZMod 954379) ≠ 0 := by decide
theorem hpExp954379 : ¬ 954379 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 954379 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp954391 : Nat.Prime 954391 := by norm_num
theorem hc1954391 : (K28Cubic.c1 : ZMod 954391) ≠ 0 := by decide
theorem hpExp954391 : ¬ 954391 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 954391 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp954409 : Nat.Prime 954409 := by norm_num
theorem hc1954409 : (K28Cubic.c1 : ZMod 954409) ≠ 0 := by decide
theorem hpExp954409 : ¬ 954409 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 954409 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp954433 : Nat.Prime 954433 := by norm_num
theorem hc1954433 : (K28Cubic.c1 : ZMod 954433) ≠ 0 := by decide
theorem hpExp954433 : ¬ 954433 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 954433 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp954451 : Nat.Prime 954451 := by norm_num
theorem hc1954451 : (K28Cubic.c1 : ZMod 954451) ≠ 0 := by decide
theorem hpExp954451 : ¬ 954451 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 954451 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp954491 : Nat.Prime 954491 := by norm_num
theorem hc1954491 : (K28Cubic.c1 : ZMod 954491) ≠ 0 := by decide
theorem hpExp954491 : ¬ 954491 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 954491 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp954497 : Nat.Prime 954497 := by norm_num
theorem hc1954497 : (K28Cubic.c1 : ZMod 954497) ≠ 0 := by decide
theorem hpExp954497 : ¬ 954497 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 954497 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp954517 : Nat.Prime 954517 := by norm_num
theorem hc1954517 : (K28Cubic.c1 : ZMod 954517) ≠ 0 := by decide
theorem hpExp954517 : ¬ 954517 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 954517 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp954539 : Nat.Prime 954539 := by norm_num
theorem hc1954539 : (K28Cubic.c1 : ZMod 954539) ≠ 0 := by decide
theorem hpExp954539 : ¬ 954539 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 954539 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp954571 : Nat.Prime 954571 := by norm_num
theorem hc1954571 : (K28Cubic.c1 : ZMod 954571) ≠ 0 := by decide
theorem hpExp954571 : ¬ 954571 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 954571 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp954599 : Nat.Prime 954599 := by norm_num
theorem hc1954599 : (K28Cubic.c1 : ZMod 954599) ≠ 0 := by decide
theorem hpExp954599 : ¬ 954599 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 954599 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp954619 : Nat.Prime 954619 := by norm_num
theorem hc1954619 : (K28Cubic.c1 : ZMod 954619) ≠ 0 := by decide
theorem hpExp954619 : ¬ 954619 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 954619 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp954623 : Nat.Prime 954623 := by norm_num
theorem hc1954623 : (K28Cubic.c1 : ZMod 954623) ≠ 0 := by decide
theorem hpExp954623 : ¬ 954623 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 954623 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp954649 : Nat.Prime 954649 := by norm_num
theorem hc1954649 : (K28Cubic.c1 : ZMod 954649) ≠ 0 := by decide
theorem hpExp954649 : ¬ 954649 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 954649 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp954671 : Nat.Prime 954671 := by norm_num
theorem hc1954671 : (K28Cubic.c1 : ZMod 954671) ≠ 0 := by decide
theorem hpExp954671 : ¬ 954671 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 954671 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp954677 : Nat.Prime 954677 := by norm_num
theorem hc1954677 : (K28Cubic.c1 : ZMod 954677) ≠ 0 := by decide
theorem hpExp954677 : ¬ 954677 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 954677 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp954697 : Nat.Prime 954697 := by norm_num
theorem hc1954697 : (K28Cubic.c1 : ZMod 954697) ≠ 0 := by decide
theorem hpExp954697 : ¬ 954697 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 954697 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp954713 : Nat.Prime 954713 := by norm_num
theorem hc1954713 : (K28Cubic.c1 : ZMod 954713) ≠ 0 := by decide
theorem hpExp954713 : ¬ 954713 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 954713 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp954727 : Nat.Prime 954727 := by norm_num
theorem hc1954727 : (K28Cubic.c1 : ZMod 954727) ≠ 0 := by decide
theorem hpExp954727 : ¬ 954727 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 954727 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp954757 : Nat.Prime 954757 := by norm_num
theorem hc1954757 : (K28Cubic.c1 : ZMod 954757) ≠ 0 := by decide
theorem hpExp954757 : ¬ 954757 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 954757 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp954763 : Nat.Prime 954763 := by norm_num
theorem hc1954763 : (K28Cubic.c1 : ZMod 954763) ≠ 0 := by decide
theorem hpExp954763 : ¬ 954763 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 954763 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp954827 : Nat.Prime 954827 := by norm_num
theorem hc1954827 : (K28Cubic.c1 : ZMod 954827) ≠ 0 := by decide
theorem hpExp954827 : ¬ 954827 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 954827 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp954853 : Nat.Prime 954853 := by norm_num
theorem hc1954853 : (K28Cubic.c1 : ZMod 954853) ≠ 0 := by decide
theorem hpExp954853 : ¬ 954853 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 954853 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp954857 : Nat.Prime 954857 := by norm_num
theorem hc1954857 : (K28Cubic.c1 : ZMod 954857) ≠ 0 := by decide
theorem hpExp954857 : ¬ 954857 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 954857 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp954869 : Nat.Prime 954869 := by norm_num
theorem hc1954869 : (K28Cubic.c1 : ZMod 954869) ≠ 0 := by decide
theorem hpExp954869 : ¬ 954869 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 954869 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp954911 : Nat.Prime 954911 := by norm_num
theorem hc1954911 : (K28Cubic.c1 : ZMod 954911) ≠ 0 := by decide
theorem hpExp954911 : ¬ 954911 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 954911 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp954917 : Nat.Prime 954917 := by norm_num
theorem hc1954917 : (K28Cubic.c1 : ZMod 954917) ≠ 0 := by decide
theorem hpExp954917 : ¬ 954917 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 954917 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp954923 : Nat.Prime 954923 := by norm_num
theorem hc1954923 : (K28Cubic.c1 : ZMod 954923) ≠ 0 := by decide
theorem hpExp954923 : ¬ 954923 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 954923 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp954971 : Nat.Prime 954971 := by norm_num
theorem hc1954971 : (K28Cubic.c1 : ZMod 954971) ≠ 0 := by decide
theorem hpExp954971 : ¬ 954971 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 954971 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp954977 : Nat.Prime 954977 := by norm_num
theorem hc1954977 : (K28Cubic.c1 : ZMod 954977) ≠ 0 := by decide
theorem hpExp954977 : ¬ 954977 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 954977 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp954979 : Nat.Prime 954979 := by norm_num
theorem hc1954979 : (K28Cubic.c1 : ZMod 954979) ≠ 0 := by decide
theorem hpExp954979 : ¬ 954979 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 954979 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp955037 : Nat.Prime 955037 := by norm_num
theorem hc1955037 : (K28Cubic.c1 : ZMod 955037) ≠ 0 := by decide
theorem hpExp955037 : ¬ 955037 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 955037 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp955039 : Nat.Prime 955039 := by norm_num
theorem hc1955039 : (K28Cubic.c1 : ZMod 955039) ≠ 0 := by decide
theorem hpExp955039 : ¬ 955039 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 955039 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp955051 : Nat.Prime 955051 := by norm_num
theorem hc1955051 : (K28Cubic.c1 : ZMod 955051) ≠ 0 := by decide
theorem hpExp955051 : ¬ 955051 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 955051 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp955063 : Nat.Prime 955063 := by norm_num
theorem hc1955063 : (K28Cubic.c1 : ZMod 955063) ≠ 0 := by decide
theorem hpExp955063 : ¬ 955063 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 955063 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp955093 : Nat.Prime 955093 := by norm_num
theorem hc1955093 : (K28Cubic.c1 : ZMod 955093) ≠ 0 := by decide
theorem hpExp955093 : ¬ 955093 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 955093 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp955103 : Nat.Prime 955103 := by norm_num
theorem hc1955103 : (K28Cubic.c1 : ZMod 955103) ≠ 0 := by decide
theorem hpExp955103 : ¬ 955103 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 955103 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp955127 : Nat.Prime 955127 := by norm_num
theorem hc1955127 : (K28Cubic.c1 : ZMod 955127) ≠ 0 := by decide
theorem hpExp955127 : ¬ 955127 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 955127 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp955139 : Nat.Prime 955139 := by norm_num
theorem hc1955139 : (K28Cubic.c1 : ZMod 955139) ≠ 0 := by decide
theorem hpExp955139 : ¬ 955139 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 955139 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp955211 : Nat.Prime 955211 := by norm_num
theorem hc1955211 : (K28Cubic.c1 : ZMod 955211) ≠ 0 := by decide
theorem hpExp955211 : ¬ 955211 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 955211 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp955217 : Nat.Prime 955217 := by norm_num
theorem hc1955217 : (K28Cubic.c1 : ZMod 955217) ≠ 0 := by decide
theorem hpExp955217 : ¬ 955217 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 955217 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp955223 : Nat.Prime 955223 := by norm_num
theorem hc1955223 : (K28Cubic.c1 : ZMod 955223) ≠ 0 := by decide
theorem hpExp955223 : ¬ 955223 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 955223 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp955267 : Nat.Prime 955267 := by norm_num
theorem hc1955267 : (K28Cubic.c1 : ZMod 955267) ≠ 0 := by decide
theorem hpExp955267 : ¬ 955267 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 955267 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp955271 : Nat.Prime 955271 := by norm_num
theorem hc1955271 : (K28Cubic.c1 : ZMod 955271) ≠ 0 := by decide
theorem hpExp955271 : ¬ 955271 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 955271 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp955309 : Nat.Prime 955309 := by norm_num
theorem hc1955309 : (K28Cubic.c1 : ZMod 955309) ≠ 0 := by decide
theorem hpExp955309 : ¬ 955309 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 955309 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp955333 : Nat.Prime 955333 := by norm_num
theorem hc1955333 : (K28Cubic.c1 : ZMod 955333) ≠ 0 := by decide
theorem hpExp955333 : ¬ 955333 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 955333 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp955337 : Nat.Prime 955337 := by norm_num
theorem hc1955337 : (K28Cubic.c1 : ZMod 955337) ≠ 0 := by decide
theorem hpExp955337 : ¬ 955337 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 955337 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp955363 : Nat.Prime 955363 := by norm_num
theorem hc1955363 : (K28Cubic.c1 : ZMod 955363) ≠ 0 := by decide
theorem hpExp955363 : ¬ 955363 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 955363 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp955391 : Nat.Prime 955391 := by norm_num
theorem hc1955391 : (K28Cubic.c1 : ZMod 955391) ≠ 0 := by decide
theorem hpExp955391 : ¬ 955391 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 955391 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp955439 : Nat.Prime 955439 := by norm_num
theorem hc1955439 : (K28Cubic.c1 : ZMod 955439) ≠ 0 := by decide
theorem hpExp955439 : ¬ 955439 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 955439 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp955441 : Nat.Prime 955441 := by norm_num
theorem hc1955441 : (K28Cubic.c1 : ZMod 955441) ≠ 0 := by decide
theorem hpExp955441 : ¬ 955441 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 955441 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp955477 : Nat.Prime 955477 := by norm_num
theorem hc1955477 : (K28Cubic.c1 : ZMod 955477) ≠ 0 := by decide
theorem hpExp955477 : ¬ 955477 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 955477 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp955481 : Nat.Prime 955481 := by norm_num
theorem hc1955481 : (K28Cubic.c1 : ZMod 955481) ≠ 0 := by decide
theorem hpExp955481 : ¬ 955481 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 955481 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp955483 : Nat.Prime 955483 := by norm_num
theorem hc1955483 : (K28Cubic.c1 : ZMod 955483) ≠ 0 := by decide
theorem hpExp955483 : ¬ 955483 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 955483 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp955501 : Nat.Prime 955501 := by norm_num
theorem hc1955501 : (K28Cubic.c1 : ZMod 955501) ≠ 0 := by decide
theorem hpExp955501 : ¬ 955501 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 955501 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp955601 : Nat.Prime 955601 := by norm_num
theorem hc1955601 : (K28Cubic.c1 : ZMod 955601) ≠ 0 := by decide
theorem hpExp955601 : ¬ 955601 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 955601 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp955607 : Nat.Prime 955607 := by norm_num
theorem hc1955607 : (K28Cubic.c1 : ZMod 955607) ≠ 0 := by decide
theorem hpExp955607 : ¬ 955607 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 955607 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp955649 : Nat.Prime 955649 := by norm_num
theorem hc1955649 : (K28Cubic.c1 : ZMod 955649) ≠ 0 := by decide
theorem hpExp955649 : ¬ 955649 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 955649 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp955693 : Nat.Prime 955693 := by norm_num
theorem hc1955693 : (K28Cubic.c1 : ZMod 955693) ≠ 0 := by decide
theorem hpExp955693 : ¬ 955693 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 955693 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp955697 : Nat.Prime 955697 := by norm_num
theorem hc1955697 : (K28Cubic.c1 : ZMod 955697) ≠ 0 := by decide
theorem hpExp955697 : ¬ 955697 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 955697 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp955727 : Nat.Prime 955727 := by norm_num
theorem hc1955727 : (K28Cubic.c1 : ZMod 955727) ≠ 0 := by decide
theorem hpExp955727 : ¬ 955727 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 955727 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp955729 : Nat.Prime 955729 := by norm_num
theorem hc1955729 : (K28Cubic.c1 : ZMod 955729) ≠ 0 := by decide
theorem hpExp955729 : ¬ 955729 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 955729 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp955769 : Nat.Prime 955769 := by norm_num
theorem hc1955769 : (K28Cubic.c1 : ZMod 955769) ≠ 0 := by decide
theorem hpExp955769 : ¬ 955769 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 955769 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp955777 : Nat.Prime 955777 := by norm_num
theorem hc1955777 : (K28Cubic.c1 : ZMod 955777) ≠ 0 := by decide
theorem hpExp955777 : ¬ 955777 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 955777 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp955807 : Nat.Prime 955807 := by norm_num
theorem hc1955807 : (K28Cubic.c1 : ZMod 955807) ≠ 0 := by decide
theorem hpExp955807 : ¬ 955807 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 955807 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp955813 : Nat.Prime 955813 := by norm_num
theorem hc1955813 : (K28Cubic.c1 : ZMod 955813) ≠ 0 := by decide
theorem hpExp955813 : ¬ 955813 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 955813 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp955819 : Nat.Prime 955819 := by norm_num
theorem hc1955819 : (K28Cubic.c1 : ZMod 955819) ≠ 0 := by decide
theorem hpExp955819 : ¬ 955819 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 955819 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp955841 : Nat.Prime 955841 := by norm_num
theorem hc1955841 : (K28Cubic.c1 : ZMod 955841) ≠ 0 := by decide
theorem hpExp955841 : ¬ 955841 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 955841 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp955879 : Nat.Prime 955879 := by norm_num
theorem hc1955879 : (K28Cubic.c1 : ZMod 955879) ≠ 0 := by decide
theorem hpExp955879 : ¬ 955879 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 955879 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp955901 : Nat.Prime 955901 := by norm_num
theorem hc1955901 : (K28Cubic.c1 : ZMod 955901) ≠ 0 := by decide
theorem hpExp955901 : ¬ 955901 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 955901 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp955919 : Nat.Prime 955919 := by norm_num
theorem hc1955919 : (K28Cubic.c1 : ZMod 955919) ≠ 0 := by decide
theorem hpExp955919 : ¬ 955919 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 955919 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp955939 : Nat.Prime 955939 := by norm_num
theorem hc1955939 : (K28Cubic.c1 : ZMod 955939) ≠ 0 := by decide
theorem hpExp955939 : ¬ 955939 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 955939 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp955957 : Nat.Prime 955957 := by norm_num
theorem hc1955957 : (K28Cubic.c1 : ZMod 955957) ≠ 0 := by decide
theorem hpExp955957 : ¬ 955957 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 955957 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp955963 : Nat.Prime 955963 := by norm_num
theorem hc1955963 : (K28Cubic.c1 : ZMod 955963) ≠ 0 := by decide
theorem hpExp955963 : ¬ 955963 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 955963 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp955987 : Nat.Prime 955987 := by norm_num
theorem hc1955987 : (K28Cubic.c1 : ZMod 955987) ≠ 0 := by decide
theorem hpExp955987 : ¬ 955987 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 955987 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp955991 : Nat.Prime 955991 := by norm_num
theorem hc1955991 : (K28Cubic.c1 : ZMod 955991) ≠ 0 := by decide
theorem hpExp955991 : ¬ 955991 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 955991 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp955993 : Nat.Prime 955993 := by norm_num
theorem hc1955993 : (K28Cubic.c1 : ZMod 955993) ≠ 0 := by decide
theorem hpExp955993 : ¬ 955993 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 955993 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp956051 : Nat.Prime 956051 := by norm_num
theorem hc1956051 : (K28Cubic.c1 : ZMod 956051) ≠ 0 := by decide
theorem hpExp956051 : ¬ 956051 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 956051 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp956119 : Nat.Prime 956119 := by norm_num
theorem hc1956119 : (K28Cubic.c1 : ZMod 956119) ≠ 0 := by decide
theorem hpExp956119 : ¬ 956119 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 956119 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp956143 : Nat.Prime 956143 := by norm_num
theorem hc1956143 : (K28Cubic.c1 : ZMod 956143) ≠ 0 := by decide
theorem hpExp956143 : ¬ 956143 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 956143 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp956147 : Nat.Prime 956147 := by norm_num
theorem hc1956147 : (K28Cubic.c1 : ZMod 956147) ≠ 0 := by decide
theorem hpExp956147 : ¬ 956147 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 956147 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp956177 : Nat.Prime 956177 := by norm_num
theorem hc1956177 : (K28Cubic.c1 : ZMod 956177) ≠ 0 := by decide
theorem hpExp956177 : ¬ 956177 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 956177 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp956231 : Nat.Prime 956231 := by norm_num
theorem hc1956231 : (K28Cubic.c1 : ZMod 956231) ≠ 0 := by decide
theorem hpExp956231 : ¬ 956231 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 956231 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp956237 : Nat.Prime 956237 := by norm_num
theorem hc1956237 : (K28Cubic.c1 : ZMod 956237) ≠ 0 := by decide
theorem hpExp956237 : ¬ 956237 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 956237 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp956261 : Nat.Prime 956261 := by norm_num
theorem hc1956261 : (K28Cubic.c1 : ZMod 956261) ≠ 0 := by decide
theorem hpExp956261 : ¬ 956261 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 956261 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp956273 : Nat.Prime 956273 := by norm_num
theorem hc1956273 : (K28Cubic.c1 : ZMod 956273) ≠ 0 := by decide
theorem hpExp956273 : ¬ 956273 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 956273 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp956281 : Nat.Prime 956281 := by norm_num
theorem hc1956281 : (K28Cubic.c1 : ZMod 956281) ≠ 0 := by decide
theorem hpExp956281 : ¬ 956281 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 956281 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp956303 : Nat.Prime 956303 := by norm_num
theorem hc1956303 : (K28Cubic.c1 : ZMod 956303) ≠ 0 := by decide
theorem hpExp956303 : ¬ 956303 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 956303 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp956311 : Nat.Prime 956311 := by norm_num
theorem hc1956311 : (K28Cubic.c1 : ZMod 956311) ≠ 0 := by decide
theorem hpExp956311 : ¬ 956311 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 956311 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block75008

/-- Raw-root certificates 75008 through 75263; original columns are stored explicitly. -/
def cert75008 : Fin 256 → RootCert := ![
  { original := ⟨75025, by norm_num⟩, p := 952753, hp := Block75008.hp952753, r := 422449, t := 763485, hrt := by decide, hc1 := Block75008.hc1952753, hpExp := Block75008.hpExp952753, ht := by decide },
  { original := ⟨75026, by norm_num⟩, p := 952753, hp := Block75008.hp952753, r := 585702, t := 862455, hrt := by decide, hc1 := Block75008.hc1952753, hpExp := Block75008.hpExp952753, ht := by decide },
  { original := ⟨75027, by norm_num⟩, p := 952811, hp := Block75008.hp952811, r := 95300, t := 539829, hrt := by decide, hc1 := Block75008.hc1952811, hpExp := Block75008.hpExp952811, ht := by decide },
  { original := ⟨75028, by norm_num⟩, p := 952811, hp := Block75008.hp952811, r := 442637, t := 388337, hrt := by decide, hc1 := Block75008.hc1952811, hpExp := Block75008.hpExp952811, ht := by decide },
  { original := ⟨75029, by norm_num⟩, p := 952811, hp := Block75008.hp952811, r := 751427, t := 24645, hrt := by decide, hc1 := Block75008.hc1952811, hpExp := Block75008.hpExp952811, ht := by decide },
  { original := ⟨75030, by norm_num⟩, p := 952813, hp := Block75008.hp952813, r := 147726, t := 153805, hrt := by decide, hc1 := Block75008.hc1952813, hpExp := Block75008.hpExp952813, ht := by decide },
  { original := ⟨75031, by norm_num⟩, p := 952823, hp := Block75008.hp952823, r := 697967, t := 775444, hrt := by decide, hc1 := Block75008.hc1952823, hpExp := Block75008.hpExp952823, ht := by decide },
  { original := ⟨75032, by norm_num⟩, p := 952829, hp := Block75008.hp952829, r := 633204, t := 25210, hrt := by decide, hc1 := Block75008.hc1952829, hpExp := Block75008.hpExp952829, ht := by decide },
  { original := ⟨75033, by norm_num⟩, p := 952859, hp := Block75008.hp952859, r := 260785, t := 740028, hrt := by decide, hc1 := Block75008.hc1952859, hpExp := Block75008.hpExp952859, ht := by decide },
  { original := ⟨75034, by norm_num⟩, p := 952859, hp := Block75008.hp952859, r := 915627, t := 299249, hrt := by decide, hc1 := Block75008.hc1952859, hpExp := Block75008.hpExp952859, ht := by decide },
  { original := ⟨75035, by norm_num⟩, p := 952859, hp := Block75008.hp952859, r := 918047, t := 866441, hrt := by decide, hc1 := Block75008.hc1952859, hpExp := Block75008.hpExp952859, ht := by decide },
  { original := ⟨75036, by norm_num⟩, p := 952873, hp := Block75008.hp952873, r := 706978, t := 157805, hrt := by decide, hc1 := Block75008.hc1952873, hpExp := Block75008.hpExp952873, ht := by decide },
  { original := ⟨75037, by norm_num⟩, p := 952873, hp := Block75008.hp952873, r := 750409, t := 269421, hrt := by decide, hc1 := Block75008.hc1952873, hpExp := Block75008.hpExp952873, ht := by decide },
  { original := ⟨75038, by norm_num⟩, p := 952873, hp := Block75008.hp952873, r := 806963, t := 525647, hrt := by decide, hc1 := Block75008.hc1952873, hpExp := Block75008.hpExp952873, ht := by decide },
  { original := ⟨75039, by norm_num⟩, p := 952883, hp := Block75008.hp952883, r := 517012, t := 5289, hrt := by decide, hc1 := Block75008.hc1952883, hpExp := Block75008.hpExp952883, ht := by decide },
  { original := ⟨75040, by norm_num⟩, p := 952927, hp := Block75008.hp952927, r := 75067, t := 692057, hrt := by decide, hc1 := Block75008.hc1952927, hpExp := Block75008.hpExp952927, ht := by decide },
  { original := ⟨75041, by norm_num⟩, p := 952933, hp := Block75008.hp952933, r := 60107, t := 570210, hrt := by decide, hc1 := Block75008.hc1952933, hpExp := Block75008.hpExp952933, ht := by decide },
  { original := ⟨75042, by norm_num⟩, p := 952943, hp := Block75008.hp952943, r := 287613, t := 634771, hrt := by decide, hc1 := Block75008.hc1952943, hpExp := Block75008.hpExp952943, ht := by decide },
  { original := ⟨75043, by norm_num⟩, p := 952943, hp := Block75008.hp952943, r := 343030, t := 391554, hrt := by decide, hc1 := Block75008.hc1952943, hpExp := Block75008.hpExp952943, ht := by decide },
  { original := ⟨75044, by norm_num⟩, p := 952943, hp := Block75008.hp952943, r := 939172, t := 879561, hrt := by decide, hc1 := Block75008.hc1952943, hpExp := Block75008.hpExp952943, ht := by decide },
  { original := ⟨75045, by norm_num⟩, p := 952957, hp := Block75008.hp952957, r := 279930, t := 774000, hrt := by decide, hc1 := Block75008.hc1952957, hpExp := Block75008.hpExp952957, ht := by decide },
  { original := ⟨75046, by norm_num⟩, p := 952967, hp := Block75008.hp952967, r := 717103, t := 475005, hrt := by decide, hc1 := Block75008.hc1952967, hpExp := Block75008.hpExp952967, ht := by decide },
  { original := ⟨75047, by norm_num⟩, p := 952967, hp := Block75008.hp952967, r := 810701, t := 845762, hrt := by decide, hc1 := Block75008.hc1952967, hpExp := Block75008.hpExp952967, ht := by decide },
  { original := ⟨75048, by norm_num⟩, p := 952967, hp := Block75008.hp952967, r := 882205, t := 585167, hrt := by decide, hc1 := Block75008.hc1952967, hpExp := Block75008.hpExp952967, ht := by decide },
  { original := ⟨75049, by norm_num⟩, p := 952981, hp := Block75008.hp952981, r := 489304, t := 932002, hrt := by decide, hc1 := Block75008.hc1952981, hpExp := Block75008.hpExp952981, ht := by decide },
  { original := ⟨75050, by norm_num⟩, p := 952997, hp := Block75008.hp952997, r := 113060, t := 275894, hrt := by decide, hc1 := Block75008.hc1952997, hpExp := Block75008.hpExp952997, ht := by decide },
  { original := ⟨75051, by norm_num⟩, p := 953023, hp := Block75008.hp953023, r := 142126, t := 273158, hrt := by decide, hc1 := Block75008.hc1953023, hpExp := Block75008.hpExp953023, ht := by decide },
  { original := ⟨75052, by norm_num⟩, p := 953039, hp := Block75008.hp953039, r := 865444, t := 838452, hrt := by decide, hc1 := Block75008.hc1953039, hpExp := Block75008.hpExp953039, ht := by decide },
  { original := ⟨75053, by norm_num⟩, p := 953053, hp := Block75008.hp953053, r := 238531, t := 473826, hrt := by decide, hc1 := Block75008.hc1953053, hpExp := Block75008.hpExp953053, ht := by decide },
  { original := ⟨75054, by norm_num⟩, p := 953081, hp := Block75008.hp953081, r := 49760, t := 647269, hrt := by decide, hc1 := Block75008.hc1953081, hpExp := Block75008.hpExp953081, ht := by decide },
  { original := ⟨75055, by norm_num⟩, p := 953081, hp := Block75008.hp953081, r := 270525, t := 54671, hrt := by decide, hc1 := Block75008.hc1953081, hpExp := Block75008.hpExp953081, ht := by decide },
  { original := ⟨75056, by norm_num⟩, p := 953081, hp := Block75008.hp953081, r := 927608, t := 251141, hrt := by decide, hc1 := Block75008.hc1953081, hpExp := Block75008.hpExp953081, ht := by decide },
  { original := ⟨75057, by norm_num⟩, p := 953149, hp := Block75008.hp953149, r := 74412, t := 12193, hrt := by decide, hc1 := Block75008.hc1953149, hpExp := Block75008.hpExp953149, ht := by decide },
  { original := ⟨75058, by norm_num⟩, p := 953171, hp := Block75008.hp953171, r := 470515, t := 367576, hrt := by decide, hc1 := Block75008.hc1953171, hpExp := Block75008.hpExp953171, ht := by decide },
  { original := ⟨75059, by norm_num⟩, p := 953191, hp := Block75008.hp953191, r := 820444, t := 394151, hrt := by decide, hc1 := Block75008.hc1953191, hpExp := Block75008.hpExp953191, ht := by decide },
  { original := ⟨75060, by norm_num⟩, p := 953221, hp := Block75008.hp953221, r := 188047, t := 177026, hrt := by decide, hc1 := Block75008.hc1953221, hpExp := Block75008.hpExp953221, ht := by decide },
  { original := ⟨75061, by norm_num⟩, p := 953237, hp := Block75008.hp953237, r := 25676, t := 731226, hrt := by decide, hc1 := Block75008.hc1953237, hpExp := Block75008.hpExp953237, ht := by decide },
  { original := ⟨75062, by norm_num⟩, p := 953237, hp := Block75008.hp953237, r := 48445, t := 305299, hrt := by decide, hc1 := Block75008.hc1953237, hpExp := Block75008.hpExp953237, ht := by decide },
  { original := ⟨75063, by norm_num⟩, p := 953237, hp := Block75008.hp953237, r := 78593, t := 869949, hrt := by decide, hc1 := Block75008.hc1953237, hpExp := Block75008.hpExp953237, ht := by decide },
  { original := ⟨75064, by norm_num⟩, p := 953243, hp := Block75008.hp953243, r := 311833, t := 27570, hrt := by decide, hc1 := Block75008.hc1953243, hpExp := Block75008.hpExp953243, ht := by decide },
  { original := ⟨75065, by norm_num⟩, p := 953261, hp := Block75008.hp953261, r := 410708, t := 632851, hrt := by decide, hc1 := Block75008.hc1953261, hpExp := Block75008.hpExp953261, ht := by decide },
  { original := ⟨75066, by norm_num⟩, p := 953273, hp := Block75008.hp953273, r := 522053, t := 701082, hrt := by decide, hc1 := Block75008.hc1953273, hpExp := Block75008.hpExp953273, ht := by decide },
  { original := ⟨75067, by norm_num⟩, p := 953297, hp := Block75008.hp953297, r := 311757, t := 311657, hrt := by decide, hc1 := Block75008.hc1953297, hpExp := Block75008.hpExp953297, ht := by decide },
  { original := ⟨75068, by norm_num⟩, p := 953297, hp := Block75008.hp953297, r := 724072, t := 465810, hrt := by decide, hc1 := Block75008.hc1953297, hpExp := Block75008.hpExp953297, ht := by decide },
  { original := ⟨75069, by norm_num⟩, p := 953297, hp := Block75008.hp953297, r := 901595, t := 175830, hrt := by decide, hc1 := Block75008.hc1953297, hpExp := Block75008.hpExp953297, ht := by decide },
  { original := ⟨75070, by norm_num⟩, p := 953333, hp := Block75008.hp953333, r := 681476, t := 701908, hrt := by decide, hc1 := Block75008.hc1953333, hpExp := Block75008.hpExp953333, ht := by decide },
  { original := ⟨75071, by norm_num⟩, p := 953347, hp := Block75008.hp953347, r := 867312, t := 927131, hrt := by decide, hc1 := Block75008.hc1953347, hpExp := Block75008.hpExp953347, ht := by decide },
  { original := ⟨75072, by norm_num⟩, p := 953399, hp := Block75008.hp953399, r := 473819, t := 479361, hrt := by decide, hc1 := Block75008.hc1953399, hpExp := Block75008.hpExp953399, ht := by decide },
  { original := ⟨75073, by norm_num⟩, p := 953437, hp := Block75008.hp953437, r := 179911, t := 231369, hrt := by decide, hc1 := Block75008.hc1953437, hpExp := Block75008.hpExp953437, ht := by decide },
  { original := ⟨75074, by norm_num⟩, p := 953437, hp := Block75008.hp953437, r := 234943, t := 888792, hrt := by decide, hc1 := Block75008.hc1953437, hpExp := Block75008.hpExp953437, ht := by decide },
  { original := ⟨75075, by norm_num⟩, p := 953437, hp := Block75008.hp953437, r := 829518, t := 786713, hrt := by decide, hc1 := Block75008.hc1953437, hpExp := Block75008.hpExp953437, ht := by decide },
  { original := ⟨75076, by norm_num⟩, p := 953443, hp := Block75008.hp953443, r := 584100, t := 318486, hrt := by decide, hc1 := Block75008.hc1953443, hpExp := Block75008.hpExp953443, ht := by decide },
  { original := ⟨75077, by norm_num⟩, p := 953473, hp := Block75008.hp953473, r := 675292, t := 407693, hrt := by decide, hc1 := Block75008.hc1953473, hpExp := Block75008.hpExp953473, ht := by decide },
  { original := ⟨75078, by norm_num⟩, p := 953483, hp := Block75008.hp953483, r := 574500, t := 741566, hrt := by decide, hc1 := Block75008.hc1953483, hpExp := Block75008.hpExp953483, ht := by decide },
  { original := ⟨75079, by norm_num⟩, p := 953497, hp := Block75008.hp953497, r := 236506, t := 873973, hrt := by decide, hc1 := Block75008.hc1953497, hpExp := Block75008.hpExp953497, ht := by decide },
  { original := ⟨75080, by norm_num⟩, p := 953501, hp := Block75008.hp953501, r := 460305, t := 949351, hrt := by decide, hc1 := Block75008.hc1953501, hpExp := Block75008.hpExp953501, ht := by decide },
  { original := ⟨75081, by norm_num⟩, p := 953503, hp := Block75008.hp953503, r := 301800, t := 686957, hrt := by decide, hc1 := Block75008.hc1953503, hpExp := Block75008.hpExp953503, ht := by decide },
  { original := ⟨75082, by norm_num⟩, p := 953507, hp := Block75008.hp953507, r := 667457, t := 547701, hrt := by decide, hc1 := Block75008.hc1953507, hpExp := Block75008.hpExp953507, ht := by decide },
  { original := ⟨75083, by norm_num⟩, p := 953539, hp := Block75008.hp953539, r := 450264, t := 392416, hrt := by decide, hc1 := Block75008.hc1953539, hpExp := Block75008.hpExp953539, ht := by decide },
  { original := ⟨75084, by norm_num⟩, p := 953539, hp := Block75008.hp953539, r := 721170, t := 547000, hrt := by decide, hc1 := Block75008.hc1953539, hpExp := Block75008.hpExp953539, ht := by decide },
  { original := ⟨75085, by norm_num⟩, p := 953539, hp := Block75008.hp953539, r := 844517, t := 14123, hrt := by decide, hc1 := Block75008.hc1953539, hpExp := Block75008.hpExp953539, ht := by decide },
  { original := ⟨75086, by norm_num⟩, p := 953543, hp := Block75008.hp953543, r := 264337, t := 621079, hrt := by decide, hc1 := Block75008.hc1953543, hpExp := Block75008.hpExp953543, ht := by decide },
  { original := ⟨75087, by norm_num⟩, p := 953551, hp := Block75008.hp953551, r := 326000, t := 365936, hrt := by decide, hc1 := Block75008.hc1953551, hpExp := Block75008.hpExp953551, ht := by decide },
  { original := ⟨75088, by norm_num⟩, p := 953551, hp := Block75008.hp953551, r := 689247, t := 837626, hrt := by decide, hc1 := Block75008.hc1953551, hpExp := Block75008.hpExp953551, ht := by decide },
  { original := ⟨75089, by norm_num⟩, p := 953551, hp := Block75008.hp953551, r := 823950, t := 703540, hrt := by decide, hc1 := Block75008.hc1953551, hpExp := Block75008.hpExp953551, ht := by decide },
  { original := ⟨75090, by norm_num⟩, p := 953593, hp := Block75008.hp953593, r := 833713, t := 303756, hrt := by decide, hc1 := Block75008.hc1953593, hpExp := Block75008.hpExp953593, ht := by decide },
  { original := ⟨75091, by norm_num⟩, p := 953621, hp := Block75008.hp953621, r := 654907, t := 284159, hrt := by decide, hc1 := Block75008.hc1953621, hpExp := Block75008.hpExp953621, ht := by decide },
  { original := ⟨75092, by norm_num⟩, p := 953639, hp := Block75008.hp953639, r := 750935, t := 408602, hrt := by decide, hc1 := Block75008.hc1953639, hpExp := Block75008.hpExp953639, ht := by decide },
  { original := ⟨75093, by norm_num⟩, p := 953651, hp := Block75008.hp953651, r := 486432, t := 376575, hrt := by decide, hc1 := Block75008.hc1953651, hpExp := Block75008.hpExp953651, ht := by decide },
  { original := ⟨75094, by norm_num⟩, p := 953671, hp := Block75008.hp953671, r := 175345, t := 195882, hrt := by decide, hc1 := Block75008.hc1953671, hpExp := Block75008.hpExp953671, ht := by decide },
  { original := ⟨75095, by norm_num⟩, p := 953671, hp := Block75008.hp953671, r := 392375, t := 283290, hrt := by decide, hc1 := Block75008.hc1953671, hpExp := Block75008.hpExp953671, ht := by decide },
  { original := ⟨75096, by norm_num⟩, p := 953671, hp := Block75008.hp953671, r := 863363, t := 474499, hrt := by decide, hc1 := Block75008.hc1953671, hpExp := Block75008.hpExp953671, ht := by decide },
  { original := ⟨75097, by norm_num⟩, p := 953681, hp := Block75008.hp953681, r := 117111, t := 808612, hrt := by decide, hc1 := Block75008.hc1953681, hpExp := Block75008.hpExp953681, ht := by decide },
  { original := ⟨75098, by norm_num⟩, p := 953699, hp := Block75008.hp953699, r := 553816, t := 169137, hrt := by decide, hc1 := Block75008.hc1953699, hpExp := Block75008.hpExp953699, ht := by decide },
  { original := ⟨75099, by norm_num⟩, p := 953707, hp := Block75008.hp953707, r := 67846, t := 922828, hrt := by decide, hc1 := Block75008.hc1953707, hpExp := Block75008.hpExp953707, ht := by decide },
  { original := ⟨75100, by norm_num⟩, p := 953747, hp := Block75008.hp953747, r := 260038, t := 600300, hrt := by decide, hc1 := Block75008.hc1953747, hpExp := Block75008.hpExp953747, ht := by decide },
  { original := ⟨75101, by norm_num⟩, p := 953789, hp := Block75008.hp953789, r := 639021, t := 670259, hrt := by decide, hc1 := Block75008.hc1953789, hpExp := Block75008.hpExp953789, ht := by decide },
  { original := ⟨75102, by norm_num⟩, p := 953791, hp := Block75008.hp953791, r := 557970, t := 35946, hrt := by decide, hc1 := Block75008.hc1953791, hpExp := Block75008.hpExp953791, ht := by decide },
  { original := ⟨75103, by norm_num⟩, p := 953831, hp := Block75008.hp953831, r := 311707, t := 819454, hrt := by decide, hc1 := Block75008.hc1953831, hpExp := Block75008.hpExp953831, ht := by decide },
  { original := ⟨75104, by norm_num⟩, p := 953873, hp := Block75008.hp953873, r := 37799, t := 706850, hrt := by decide, hc1 := Block75008.hc1953873, hpExp := Block75008.hpExp953873, ht := by decide },
  { original := ⟨75105, by norm_num⟩, p := 953881, hp := Block75008.hp953881, r := 900947, t := 748332, hrt := by decide, hc1 := Block75008.hc1953881, hpExp := Block75008.hpExp953881, ht := by decide },
  { original := ⟨75106, by norm_num⟩, p := 953917, hp := Block75008.hp953917, r := 794858, t := 221103, hrt := by decide, hc1 := Block75008.hc1953917, hpExp := Block75008.hpExp953917, ht := by decide },
  { original := ⟨75107, by norm_num⟩, p := 953923, hp := Block75008.hp953923, r := 856536, t := 247676, hrt := by decide, hc1 := Block75008.hc1953923, hpExp := Block75008.hpExp953923, ht := by decide },
  { original := ⟨75108, by norm_num⟩, p := 953929, hp := Block75008.hp953929, r := 230764, t := 427774, hrt := by decide, hc1 := Block75008.hc1953929, hpExp := Block75008.hpExp953929, ht := by decide },
  { original := ⟨75109, by norm_num⟩, p := 953941, hp := Block75008.hp953941, r := 379566, t := 515200, hrt := by decide, hc1 := Block75008.hc1953941, hpExp := Block75008.hpExp953941, ht := by decide },
  { original := ⟨75110, by norm_num⟩, p := 953941, hp := Block75008.hp953941, r := 866660, t := 901104, hrt := by decide, hc1 := Block75008.hc1953941, hpExp := Block75008.hpExp953941, ht := by decide },
  { original := ⟨75111, by norm_num⟩, p := 953941, hp := Block75008.hp953941, r := 902412, t := 491578, hrt := by decide, hc1 := Block75008.hc1953941, hpExp := Block75008.hpExp953941, ht := by decide },
  { original := ⟨75112, by norm_num⟩, p := 953969, hp := Block75008.hp953969, r := 469221, t := 597550, hrt := by decide, hc1 := Block75008.hc1953969, hpExp := Block75008.hpExp953969, ht := by decide },
  { original := ⟨75113, by norm_num⟩, p := 953987, hp := Block75008.hp953987, r := 551211, t := 829448, hrt := by decide, hc1 := Block75008.hc1953987, hpExp := Block75008.hpExp953987, ht := by decide },
  { original := ⟨75114, by norm_num⟩, p := 954001, hp := Block75008.hp954001, r := 226709, t := 400673, hrt := by decide, hc1 := Block75008.hc1954001, hpExp := Block75008.hpExp954001, ht := by decide },
  { original := ⟨75115, by norm_num⟩, p := 954001, hp := Block75008.hp954001, r := 299941, t := 470688, hrt := by decide, hc1 := Block75008.hc1954001, hpExp := Block75008.hpExp954001, ht := by decide },
  { original := ⟨75116, by norm_num⟩, p := 954001, hp := Block75008.hp954001, r := 428748, t := 82640, hrt := by decide, hc1 := Block75008.hc1954001, hpExp := Block75008.hpExp954001, ht := by decide },
  { original := ⟨75117, by norm_num⟩, p := 954007, hp := Block75008.hp954007, r := 855137, t := 815775, hrt := by decide, hc1 := Block75008.hc1954007, hpExp := Block75008.hpExp954007, ht := by decide },
  { original := ⟨75118, by norm_num⟩, p := 954011, hp := Block75008.hp954011, r := 742824, t := 712952, hrt := by decide, hc1 := Block75008.hc1954011, hpExp := Block75008.hpExp954011, ht := by decide },
  { original := ⟨75119, by norm_num⟩, p := 954043, hp := Block75008.hp954043, r := 425923, t := 905006, hrt := by decide, hc1 := Block75008.hc1954043, hpExp := Block75008.hpExp954043, ht := by decide },
  { original := ⟨75120, by norm_num⟩, p := 954043, hp := Block75008.hp954043, r := 598154, t := 914712, hrt := by decide, hc1 := Block75008.hc1954043, hpExp := Block75008.hpExp954043, ht := by decide },
  { original := ⟨75121, by norm_num⟩, p := 954043, hp := Block75008.hp954043, r := 914679, t := 88368, hrt := by decide, hc1 := Block75008.hc1954043, hpExp := Block75008.hpExp954043, ht := by decide },
  { original := ⟨75122, by norm_num⟩, p := 954067, hp := Block75008.hp954067, r := 446696, t := 25271, hrt := by decide, hc1 := Block75008.hc1954067, hpExp := Block75008.hpExp954067, ht := by decide },
  { original := ⟨75123, by norm_num⟩, p := 954103, hp := Block75008.hp954103, r := 772725, t := 872149, hrt := by decide, hc1 := Block75008.hc1954103, hpExp := Block75008.hpExp954103, ht := by decide },
  { original := ⟨75124, by norm_num⟩, p := 954131, hp := Block75008.hp954131, r := 864035, t := 303014, hrt := by decide, hc1 := Block75008.hc1954131, hpExp := Block75008.hpExp954131, ht := by decide },
  { original := ⟨75125, by norm_num⟩, p := 954133, hp := Block75008.hp954133, r := 114405, t := 793191, hrt := by decide, hc1 := Block75008.hc1954133, hpExp := Block75008.hpExp954133, ht := by decide },
  { original := ⟨75126, by norm_num⟩, p := 954157, hp := Block75008.hp954157, r := 146002, t := 726981, hrt := by decide, hc1 := Block75008.hc1954157, hpExp := Block75008.hpExp954157, ht := by decide },
  { original := ⟨75127, by norm_num⟩, p := 954157, hp := Block75008.hp954157, r := 152254, t := 885632, hrt := by decide, hc1 := Block75008.hc1954157, hpExp := Block75008.hpExp954157, ht := by decide },
  { original := ⟨75128, by norm_num⟩, p := 954157, hp := Block75008.hp954157, r := 760827, t := 295701, hrt := by decide, hc1 := Block75008.hc1954157, hpExp := Block75008.hpExp954157, ht := by decide },
  { original := ⟨75129, by norm_num⟩, p := 954181, hp := Block75008.hp954181, r := 237297, t := 81683, hrt := by decide, hc1 := Block75008.hc1954181, hpExp := Block75008.hpExp954181, ht := by decide },
  { original := ⟨75130, by norm_num⟩, p := 954203, hp := Block75008.hp954203, r := 14026, t := 207189, hrt := by decide, hc1 := Block75008.hc1954203, hpExp := Block75008.hpExp954203, ht := by decide },
  { original := ⟨75131, by norm_num⟩, p := 954203, hp := Block75008.hp954203, r := 46867, t := 464175, hrt := by decide, hc1 := Block75008.hc1954203, hpExp := Block75008.hpExp954203, ht := by decide },
  { original := ⟨75132, by norm_num⟩, p := 954203, hp := Block75008.hp954203, r := 272587, t := 282839, hrt := by decide, hc1 := Block75008.hc1954203, hpExp := Block75008.hpExp954203, ht := by decide },
  { original := ⟨75133, by norm_num⟩, p := 954221, hp := Block75008.hp954221, r := 213292, t := 230427, hrt := by decide, hc1 := Block75008.hc1954221, hpExp := Block75008.hpExp954221, ht := by decide },
  { original := ⟨75134, by norm_num⟩, p := 954221, hp := Block75008.hp954221, r := 435714, t := 464331, hrt := by decide, hc1 := Block75008.hc1954221, hpExp := Block75008.hpExp954221, ht := by decide },
  { original := ⟨75135, by norm_num⟩, p := 954221, hp := Block75008.hp954221, r := 789552, t := 259463, hrt := by decide, hc1 := Block75008.hc1954221, hpExp := Block75008.hpExp954221, ht := by decide },
  { original := ⟨75136, by norm_num⟩, p := 954259, hp := Block75008.hp954259, r := 889636, t := 430233, hrt := by decide, hc1 := Block75008.hc1954259, hpExp := Block75008.hpExp954259, ht := by decide },
  { original := ⟨75137, by norm_num⟩, p := 954269, hp := Block75008.hp954269, r := 147760, t := 359633, hrt := by decide, hc1 := Block75008.hc1954269, hpExp := Block75008.hpExp954269, ht := by decide },
  { original := ⟨75138, by norm_num⟩, p := 954277, hp := Block75008.hp954277, r := 271293, t := 524356, hrt := by decide, hc1 := Block75008.hc1954277, hpExp := Block75008.hpExp954277, ht := by decide },
  { original := ⟨75139, by norm_num⟩, p := 954277, hp := Block75008.hp954277, r := 470455, t := 715534, hrt := by decide, hc1 := Block75008.hc1954277, hpExp := Block75008.hpExp954277, ht := by decide },
  { original := ⟨75140, by norm_num⟩, p := 954277, hp := Block75008.hp954277, r := 824287, t := 668664, hrt := by decide, hc1 := Block75008.hc1954277, hpExp := Block75008.hpExp954277, ht := by decide },
  { original := ⟨75141, by norm_num⟩, p := 954287, hp := Block75008.hp954287, r := 374502, t := 348949, hrt := by decide, hc1 := Block75008.hc1954287, hpExp := Block75008.hpExp954287, ht := by decide },
  { original := ⟨75142, by norm_num⟩, p := 954307, hp := Block75008.hp954307, r := 147324, t := 771853, hrt := by decide, hc1 := Block75008.hc1954307, hpExp := Block75008.hpExp954307, ht := by decide },
  { original := ⟨75143, by norm_num⟩, p := 954307, hp := Block75008.hp954307, r := 226197, t := 379728, hrt := by decide, hc1 := Block75008.hc1954307, hpExp := Block75008.hpExp954307, ht := by decide },
  { original := ⟨75144, by norm_num⟩, p := 954307, hp := Block75008.hp954307, r := 874982, t := 757033, hrt := by decide, hc1 := Block75008.hc1954307, hpExp := Block75008.hpExp954307, ht := by decide },
  { original := ⟨75145, by norm_num⟩, p := 954319, hp := Block75008.hp954319, r := 416903, t := 50994, hrt := by decide, hc1 := Block75008.hc1954319, hpExp := Block75008.hpExp954319, ht := by decide },
  { original := ⟨75146, by norm_num⟩, p := 954323, hp := Block75008.hp954323, r := 403761, t := 946737, hrt := by decide, hc1 := Block75008.hc1954323, hpExp := Block75008.hpExp954323, ht := by decide },
  { original := ⟨75147, by norm_num⟩, p := 954379, hp := Block75008.hp954379, r := 868665, t := 356924, hrt := by decide, hc1 := Block75008.hc1954379, hpExp := Block75008.hpExp954379, ht := by decide },
  { original := ⟨75148, by norm_num⟩, p := 954391, hp := Block75008.hp954391, r := 167636, t := 89163, hrt := by decide, hc1 := Block75008.hc1954391, hpExp := Block75008.hpExp954391, ht := by decide },
  { original := ⟨75149, by norm_num⟩, p := 954409, hp := Block75008.hp954409, r := 936588, t := 29525, hrt := by decide, hc1 := Block75008.hc1954409, hpExp := Block75008.hpExp954409, ht := by decide },
  { original := ⟨75150, by norm_num⟩, p := 954433, hp := Block75008.hp954433, r := 3647, t := 602823, hrt := by decide, hc1 := Block75008.hc1954433, hpExp := Block75008.hpExp954433, ht := by decide },
  { original := ⟨75151, by norm_num⟩, p := 954451, hp := Block75008.hp954451, r := 75019, t := 508685, hrt := by decide, hc1 := Block75008.hc1954451, hpExp := Block75008.hpExp954451, ht := by decide },
  { original := ⟨75152, by norm_num⟩, p := 954491, hp := Block75008.hp954491, r := 200592, t := 213337, hrt := by decide, hc1 := Block75008.hc1954491, hpExp := Block75008.hpExp954491, ht := by decide },
  { original := ⟨75153, by norm_num⟩, p := 954491, hp := Block75008.hp954491, r := 299369, t := 580588, hrt := by decide, hc1 := Block75008.hc1954491, hpExp := Block75008.hpExp954491, ht := by decide },
  { original := ⟨75154, by norm_num⟩, p := 954491, hp := Block75008.hp954491, r := 721567, t := 160566, hrt := by decide, hc1 := Block75008.hc1954491, hpExp := Block75008.hpExp954491, ht := by decide },
  { original := ⟨75155, by norm_num⟩, p := 954497, hp := Block75008.hp954497, r := 35713, t := 444772, hrt := by decide, hc1 := Block75008.hc1954497, hpExp := Block75008.hpExp954497, ht := by decide },
  { original := ⟨75156, by norm_num⟩, p := 954497, hp := Block75008.hp954497, r := 486832, t := 802718, hrt := by decide, hc1 := Block75008.hc1954497, hpExp := Block75008.hpExp954497, ht := by decide },
  { original := ⟨75157, by norm_num⟩, p := 954497, hp := Block75008.hp954497, r := 524481, t := 661504, hrt := by decide, hc1 := Block75008.hc1954497, hpExp := Block75008.hpExp954497, ht := by decide },
  { original := ⟨75158, by norm_num⟩, p := 954517, hp := Block75008.hp954517, r := 432836, t := 854240, hrt := by decide, hc1 := Block75008.hc1954517, hpExp := Block75008.hpExp954517, ht := by decide },
  { original := ⟨75159, by norm_num⟩, p := 954539, hp := Block75008.hp954539, r := 439452, t := 862815, hrt := by decide, hc1 := Block75008.hc1954539, hpExp := Block75008.hpExp954539, ht := by decide },
  { original := ⟨75160, by norm_num⟩, p := 954571, hp := Block75008.hp954571, r := 477215, t := 472115, hrt := by decide, hc1 := Block75008.hc1954571, hpExp := Block75008.hpExp954571, ht := by decide },
  { original := ⟨75161, by norm_num⟩, p := 954599, hp := Block75008.hp954599, r := 458259, t := 139549, hrt := by decide, hc1 := Block75008.hc1954599, hpExp := Block75008.hpExp954599, ht := by decide },
  { original := ⟨75162, by norm_num⟩, p := 954599, hp := Block75008.hp954599, r := 513392, t := 449001, hrt := by decide, hc1 := Block75008.hc1954599, hpExp := Block75008.hpExp954599, ht := by decide },
  { original := ⟨75163, by norm_num⟩, p := 954599, hp := Block75008.hp954599, r := 808204, t := 366049, hrt := by decide, hc1 := Block75008.hc1954599, hpExp := Block75008.hpExp954599, ht := by decide },
  { original := ⟨75164, by norm_num⟩, p := 954619, hp := Block75008.hp954619, r := 531490, t := 380039, hrt := by decide, hc1 := Block75008.hc1954619, hpExp := Block75008.hpExp954619, ht := by decide },
  { original := ⟨75165, by norm_num⟩, p := 954623, hp := Block75008.hp954623, r := 134844, t := 584977, hrt := by decide, hc1 := Block75008.hc1954623, hpExp := Block75008.hpExp954623, ht := by decide },
  { original := ⟨75166, by norm_num⟩, p := 954649, hp := Block75008.hp954649, r := 169775, t := 791886, hrt := by decide, hc1 := Block75008.hc1954649, hpExp := Block75008.hpExp954649, ht := by decide },
  { original := ⟨75167, by norm_num⟩, p := 954671, hp := Block75008.hp954671, r := 300389, t := 454952, hrt := by decide, hc1 := Block75008.hc1954671, hpExp := Block75008.hpExp954671, ht := by decide },
  { original := ⟨75168, by norm_num⟩, p := 954671, hp := Block75008.hp954671, r := 369560, t := 734953, hrt := by decide, hc1 := Block75008.hc1954671, hpExp := Block75008.hpExp954671, ht := by decide },
  { original := ⟨75169, by norm_num⟩, p := 954671, hp := Block75008.hp954671, r := 651401, t := 719437, hrt := by decide, hc1 := Block75008.hc1954671, hpExp := Block75008.hpExp954671, ht := by decide },
  { original := ⟨75170, by norm_num⟩, p := 954677, hp := Block75008.hp954677, r := 756258, t := 212138, hrt := by decide, hc1 := Block75008.hc1954677, hpExp := Block75008.hpExp954677, ht := by decide },
  { original := ⟨75171, by norm_num⟩, p := 954697, hp := Block75008.hp954697, r := 663328, t := 720434, hrt := by decide, hc1 := Block75008.hc1954697, hpExp := Block75008.hpExp954697, ht := by decide },
  { original := ⟨75172, by norm_num⟩, p := 954713, hp := Block75008.hp954713, r := 17708, t := 149456, hrt := by decide, hc1 := Block75008.hc1954713, hpExp := Block75008.hpExp954713, ht := by decide },
  { original := ⟨75173, by norm_num⟩, p := 954727, hp := Block75008.hp954727, r := 82071, t := 887886, hrt := by decide, hc1 := Block75008.hc1954727, hpExp := Block75008.hpExp954727, ht := by decide },
  { original := ⟨75174, by norm_num⟩, p := 954757, hp := Block75008.hp954757, r := 521412, t := 777174, hrt := by decide, hc1 := Block75008.hc1954757, hpExp := Block75008.hpExp954757, ht := by decide },
  { original := ⟨75175, by norm_num⟩, p := 954763, hp := Block75008.hp954763, r := 873470, t := 747733, hrt := by decide, hc1 := Block75008.hc1954763, hpExp := Block75008.hpExp954763, ht := by decide },
  { original := ⟨75176, by norm_num⟩, p := 954827, hp := Block75008.hp954827, r := 179279, t := 218030, hrt := by decide, hc1 := Block75008.hc1954827, hpExp := Block75008.hpExp954827, ht := by decide },
  { original := ⟨75177, by norm_num⟩, p := 954827, hp := Block75008.hp954827, r := 180490, t := 597198, hrt := by decide, hc1 := Block75008.hc1954827, hpExp := Block75008.hpExp954827, ht := by decide },
  { original := ⟨75178, by norm_num⟩, p := 954827, hp := Block75008.hp954827, r := 896496, t := 139599, hrt := by decide, hc1 := Block75008.hc1954827, hpExp := Block75008.hpExp954827, ht := by decide },
  { original := ⟨75179, by norm_num⟩, p := 954853, hp := Block75008.hp954853, r := 201943, t := 649538, hrt := by decide, hc1 := Block75008.hc1954853, hpExp := Block75008.hpExp954853, ht := by decide },
  { original := ⟨75180, by norm_num⟩, p := 954853, hp := Block75008.hp954853, r := 431065, t := 234354, hrt := by decide, hc1 := Block75008.hc1954853, hpExp := Block75008.hpExp954853, ht := by decide },
  { original := ⟨75181, by norm_num⟩, p := 954853, hp := Block75008.hp954853, r := 451775, t := 70961, hrt := by decide, hc1 := Block75008.hc1954853, hpExp := Block75008.hpExp954853, ht := by decide },
  { original := ⟨75182, by norm_num⟩, p := 954857, hp := Block75008.hp954857, r := 559957, t := 433534, hrt := by decide, hc1 := Block75008.hc1954857, hpExp := Block75008.hpExp954857, ht := by decide },
  { original := ⟨75183, by norm_num⟩, p := 954869, hp := Block75008.hp954869, r := 530877, t := 835089, hrt := by decide, hc1 := Block75008.hc1954869, hpExp := Block75008.hpExp954869, ht := by decide },
  { original := ⟨75184, by norm_num⟩, p := 954911, hp := Block75008.hp954911, r := 520367, t := 507003, hrt := by decide, hc1 := Block75008.hc1954911, hpExp := Block75008.hpExp954911, ht := by decide },
  { original := ⟨75185, by norm_num⟩, p := 954917, hp := Block75008.hp954917, r := 269153, t := 821633, hrt := by decide, hc1 := Block75008.hc1954917, hpExp := Block75008.hpExp954917, ht := by decide },
  { original := ⟨75186, by norm_num⟩, p := 954923, hp := Block75008.hp954923, r := 54813, t := 666756, hrt := by decide, hc1 := Block75008.hc1954923, hpExp := Block75008.hpExp954923, ht := by decide },
  { original := ⟨75187, by norm_num⟩, p := 954923, hp := Block75008.hp954923, r := 496609, t := 249891, hrt := by decide, hc1 := Block75008.hc1954923, hpExp := Block75008.hpExp954923, ht := by decide },
  { original := ⟨75188, by norm_num⟩, p := 954923, hp := Block75008.hp954923, r := 939163, t := 38276, hrt := by decide, hc1 := Block75008.hc1954923, hpExp := Block75008.hpExp954923, ht := by decide },
  { original := ⟨75189, by norm_num⟩, p := 954971, hp := Block75008.hp954971, r := 772042, t := 235308, hrt := by decide, hc1 := Block75008.hc1954971, hpExp := Block75008.hpExp954971, ht := by decide },
  { original := ⟨75190, by norm_num⟩, p := 954977, hp := Block75008.hp954977, r := 5153, t := 18757, hrt := by decide, hc1 := Block75008.hc1954977, hpExp := Block75008.hpExp954977, ht := by decide },
  { original := ⟨75191, by norm_num⟩, p := 954977, hp := Block75008.hp954977, r := 115493, t := 290660, hrt := by decide, hc1 := Block75008.hc1954977, hpExp := Block75008.hpExp954977, ht := by decide },
  { original := ⟨75192, by norm_num⟩, p := 954977, hp := Block75008.hp954977, r := 276871, t := 645560, hrt := by decide, hc1 := Block75008.hc1954977, hpExp := Block75008.hpExp954977, ht := by decide },
  { original := ⟨75193, by norm_num⟩, p := 954979, hp := Block75008.hp954979, r := 28737, t := 894990, hrt := by decide, hc1 := Block75008.hc1954979, hpExp := Block75008.hpExp954979, ht := by decide },
  { original := ⟨75194, by norm_num⟩, p := 954979, hp := Block75008.hp954979, r := 442839, t := 746841, hrt := by decide, hc1 := Block75008.hc1954979, hpExp := Block75008.hpExp954979, ht := by decide },
  { original := ⟨75195, by norm_num⟩, p := 954979, hp := Block75008.hp954979, r := 901870, t := 268127, hrt := by decide, hc1 := Block75008.hc1954979, hpExp := Block75008.hpExp954979, ht := by decide },
  { original := ⟨75196, by norm_num⟩, p := 955037, hp := Block75008.hp955037, r := 161401, t := 477067, hrt := by decide, hc1 := Block75008.hc1955037, hpExp := Block75008.hpExp955037, ht := by decide },
  { original := ⟨75197, by norm_num⟩, p := 955037, hp := Block75008.hp955037, r := 293602, t := 816853, hrt := by decide, hc1 := Block75008.hc1955037, hpExp := Block75008.hpExp955037, ht := by decide },
  { original := ⟨75198, by norm_num⟩, p := 955037, hp := Block75008.hp955037, r := 904815, t := 616154, hrt := by decide, hc1 := Block75008.hc1955037, hpExp := Block75008.hpExp955037, ht := by decide },
  { original := ⟨75199, by norm_num⟩, p := 955039, hp := Block75008.hp955039, r := 55826, t := 253531, hrt := by decide, hc1 := Block75008.hc1955039, hpExp := Block75008.hpExp955039, ht := by decide },
  { original := ⟨75200, by norm_num⟩, p := 955051, hp := Block75008.hp955051, r := 514421, t := 131138, hrt := by decide, hc1 := Block75008.hc1955051, hpExp := Block75008.hpExp955051, ht := by decide },
  { original := ⟨75201, by norm_num⟩, p := 955063, hp := Block75008.hp955063, r := 878479, t := 655756, hrt := by decide, hc1 := Block75008.hc1955063, hpExp := Block75008.hpExp955063, ht := by decide },
  { original := ⟨75202, by norm_num⟩, p := 955093, hp := Block75008.hp955093, r := 657500, t := 524678, hrt := by decide, hc1 := Block75008.hc1955093, hpExp := Block75008.hpExp955093, ht := by decide },
  { original := ⟨75203, by norm_num⟩, p := 955103, hp := Block75008.hp955103, r := 90422, t := 184736, hrt := by decide, hc1 := Block75008.hc1955103, hpExp := Block75008.hpExp955103, ht := by decide },
  { original := ⟨75204, by norm_num⟩, p := 955127, hp := Block75008.hp955127, r := 649427, t := 9582, hrt := by decide, hc1 := Block75008.hc1955127, hpExp := Block75008.hpExp955127, ht := by decide },
  { original := ⟨75205, by norm_num⟩, p := 955139, hp := Block75008.hp955139, r := 381587, t := 13525, hrt := by decide, hc1 := Block75008.hc1955139, hpExp := Block75008.hpExp955139, ht := by decide },
  { original := ⟨75206, by norm_num⟩, p := 955139, hp := Block75008.hp955139, r := 609022, t := 303333, hrt := by decide, hc1 := Block75008.hc1955139, hpExp := Block75008.hpExp955139, ht := by decide },
  { original := ⟨75207, by norm_num⟩, p := 955139, hp := Block75008.hp955139, r := 796778, t := 638281, hrt := by decide, hc1 := Block75008.hc1955139, hpExp := Block75008.hpExp955139, ht := by decide },
  { original := ⟨75208, by norm_num⟩, p := 955211, hp := Block75008.hp955211, r := 596811, t := 246614, hrt := by decide, hc1 := Block75008.hc1955211, hpExp := Block75008.hpExp955211, ht := by decide },
  { original := ⟨75209, by norm_num⟩, p := 955217, hp := Block75008.hp955217, r := 834032, t := 143350, hrt := by decide, hc1 := Block75008.hc1955217, hpExp := Block75008.hpExp955217, ht := by decide },
  { original := ⟨75210, by norm_num⟩, p := 955223, hp := Block75008.hp955223, r := 561978, t := 778005, hrt := by decide, hc1 := Block75008.hc1955223, hpExp := Block75008.hpExp955223, ht := by decide },
  { original := ⟨75211, by norm_num⟩, p := 955267, hp := Block75008.hp955267, r := 288483, t := 656411, hrt := by decide, hc1 := Block75008.hc1955267, hpExp := Block75008.hpExp955267, ht := by decide },
  { original := ⟨75212, by norm_num⟩, p := 955267, hp := Block75008.hp955267, r := 462131, t := 10930, hrt := by decide, hc1 := Block75008.hc1955267, hpExp := Block75008.hpExp955267, ht := by decide },
  { original := ⟨75213, by norm_num⟩, p := 955267, hp := Block75008.hp955267, r := 501596, t := 287926, hrt := by decide, hc1 := Block75008.hc1955267, hpExp := Block75008.hpExp955267, ht := by decide },
  { original := ⟨75214, by norm_num⟩, p := 955271, hp := Block75008.hp955271, r := 195064, t := 718807, hrt := by decide, hc1 := Block75008.hc1955271, hpExp := Block75008.hpExp955271, ht := by decide },
  { original := ⟨75215, by norm_num⟩, p := 955309, hp := Block75008.hp955309, r := 374182, t := 762557, hrt := by decide, hc1 := Block75008.hc1955309, hpExp := Block75008.hpExp955309, ht := by decide },
  { original := ⟨75216, by norm_num⟩, p := 955333, hp := Block75008.hp955333, r := 217504, t := 849374, hrt := by decide, hc1 := Block75008.hc1955333, hpExp := Block75008.hpExp955333, ht := by decide },
  { original := ⟨75217, by norm_num⟩, p := 955333, hp := Block75008.hp955333, r := 525804, t := 886084, hrt := by decide, hc1 := Block75008.hc1955333, hpExp := Block75008.hpExp955333, ht := by decide },
  { original := ⟨75218, by norm_num⟩, p := 955333, hp := Block75008.hp955333, r := 707967, t := 175208, hrt := by decide, hc1 := Block75008.hc1955333, hpExp := Block75008.hpExp955333, ht := by decide },
  { original := ⟨75219, by norm_num⟩, p := 955337, hp := Block75008.hp955337, r := 178996, t := 135645, hrt := by decide, hc1 := Block75008.hc1955337, hpExp := Block75008.hpExp955337, ht := by decide },
  { original := ⟨75220, by norm_num⟩, p := 955363, hp := Block75008.hp955363, r := 650686, t := 165217, hrt := by decide, hc1 := Block75008.hc1955363, hpExp := Block75008.hpExp955363, ht := by decide },
  { original := ⟨75221, by norm_num⟩, p := 955391, hp := Block75008.hp955391, r := 598157, t := 198354, hrt := by decide, hc1 := Block75008.hc1955391, hpExp := Block75008.hpExp955391, ht := by decide },
  { original := ⟨75222, by norm_num⟩, p := 955439, hp := Block75008.hp955439, r := 754437, t := 160806, hrt := by decide, hc1 := Block75008.hc1955439, hpExp := Block75008.hpExp955439, ht := by decide },
  { original := ⟨75223, by norm_num⟩, p := 955441, hp := Block75008.hp955441, r := 17505, t := 431155, hrt := by decide, hc1 := Block75008.hc1955441, hpExp := Block75008.hpExp955441, ht := by decide },
  { original := ⟨75224, by norm_num⟩, p := 955477, hp := Block75008.hp955477, r := 930633, t := 602597, hrt := by decide, hc1 := Block75008.hc1955477, hpExp := Block75008.hpExp955477, ht := by decide },
  { original := ⟨75225, by norm_num⟩, p := 955481, hp := Block75008.hp955481, r := 866622, t := 583875, hrt := by decide, hc1 := Block75008.hc1955481, hpExp := Block75008.hpExp955481, ht := by decide },
  { original := ⟨75226, by norm_num⟩, p := 955483, hp := Block75008.hp955483, r := 199673, t := 685724, hrt := by decide, hc1 := Block75008.hc1955483, hpExp := Block75008.hpExp955483, ht := by decide },
  { original := ⟨75227, by norm_num⟩, p := 955501, hp := Block75008.hp955501, r := 511890, t := 49914, hrt := by decide, hc1 := Block75008.hc1955501, hpExp := Block75008.hpExp955501, ht := by decide },
  { original := ⟨75228, by norm_num⟩, p := 955601, hp := Block75008.hp955601, r := 578386, t := 936022, hrt := by decide, hc1 := Block75008.hc1955601, hpExp := Block75008.hpExp955601, ht := by decide },
  { original := ⟨75229, by norm_num⟩, p := 955607, hp := Block75008.hp955607, r := 140428, t := 851209, hrt := by decide, hc1 := Block75008.hc1955607, hpExp := Block75008.hpExp955607, ht := by decide },
  { original := ⟨75230, by norm_num⟩, p := 955607, hp := Block75008.hp955607, r := 167174, t := 460073, hrt := by decide, hc1 := Block75008.hc1955607, hpExp := Block75008.hpExp955607, ht := by decide },
  { original := ⟨75231, by norm_num⟩, p := 955607, hp := Block75008.hp955607, r := 576353, t := 599932, hrt := by decide, hc1 := Block75008.hc1955607, hpExp := Block75008.hpExp955607, ht := by decide },
  { original := ⟨75232, by norm_num⟩, p := 955649, hp := Block75008.hp955649, r := 118786, t := 932427, hrt := by decide, hc1 := Block75008.hc1955649, hpExp := Block75008.hpExp955649, ht := by decide },
  { original := ⟨75233, by norm_num⟩, p := 955693, hp := Block75008.hp955693, r := 458418, t := 588620, hrt := by decide, hc1 := Block75008.hc1955693, hpExp := Block75008.hpExp955693, ht := by decide },
  { original := ⟨75234, by norm_num⟩, p := 955697, hp := Block75008.hp955697, r := 214847, t := 330251, hrt := by decide, hc1 := Block75008.hc1955697, hpExp := Block75008.hpExp955697, ht := by decide },
  { original := ⟨75235, by norm_num⟩, p := 955727, hp := Block75008.hp955727, r := 115490, t := 878647, hrt := by decide, hc1 := Block75008.hc1955727, hpExp := Block75008.hpExp955727, ht := by decide },
  { original := ⟨75236, by norm_num⟩, p := 955727, hp := Block75008.hp955727, r := 559648, t := 872712, hrt := by decide, hc1 := Block75008.hc1955727, hpExp := Block75008.hpExp955727, ht := by decide },
  { original := ⟨75237, by norm_num⟩, p := 955727, hp := Block75008.hp955727, r := 662504, t := 160095, hrt := by decide, hc1 := Block75008.hc1955727, hpExp := Block75008.hpExp955727, ht := by decide },
  { original := ⟨75238, by norm_num⟩, p := 955729, hp := Block75008.hp955729, r := 378397, t := 428778, hrt := by decide, hc1 := Block75008.hc1955729, hpExp := Block75008.hpExp955729, ht := by decide },
  { original := ⟨75239, by norm_num⟩, p := 955769, hp := Block75008.hp955769, r := 229444, t := 381308, hrt := by decide, hc1 := Block75008.hc1955769, hpExp := Block75008.hpExp955769, ht := by decide },
  { original := ⟨75240, by norm_num⟩, p := 955777, hp := Block75008.hp955777, r := 178837, t := 937706, hrt := by decide, hc1 := Block75008.hc1955777, hpExp := Block75008.hpExp955777, ht := by decide },
  { original := ⟨75241, by norm_num⟩, p := 955777, hp := Block75008.hp955777, r := 713084, t := 938872, hrt := by decide, hc1 := Block75008.hc1955777, hpExp := Block75008.hpExp955777, ht := by decide },
  { original := ⟨75242, by norm_num⟩, p := 955777, hp := Block75008.hp955777, r := 916964, t := 34976, hrt := by decide, hc1 := Block75008.hc1955777, hpExp := Block75008.hpExp955777, ht := by decide },
  { original := ⟨75243, by norm_num⟩, p := 955807, hp := Block75008.hp955807, r := 189914, t := 702045, hrt := by decide, hc1 := Block75008.hc1955807, hpExp := Block75008.hpExp955807, ht := by decide },
  { original := ⟨75244, by norm_num⟩, p := 955807, hp := Block75008.hp955807, r := 761681, t := 1574, hrt := by decide, hc1 := Block75008.hc1955807, hpExp := Block75008.hpExp955807, ht := by decide },
  { original := ⟨75245, by norm_num⟩, p := 955807, hp := Block75008.hp955807, r := 886589, t := 252188, hrt := by decide, hc1 := Block75008.hc1955807, hpExp := Block75008.hpExp955807, ht := by decide },
  { original := ⟨75246, by norm_num⟩, p := 955813, hp := Block75008.hp955813, r := 134245, t := 459621, hrt := by decide, hc1 := Block75008.hc1955813, hpExp := Block75008.hpExp955813, ht := by decide },
  { original := ⟨75247, by norm_num⟩, p := 955819, hp := Block75008.hp955819, r := 559507, t := 919142, hrt := by decide, hc1 := Block75008.hc1955819, hpExp := Block75008.hpExp955819, ht := by decide },
  { original := ⟨75248, by norm_num⟩, p := 955841, hp := Block75008.hp955841, r := 213307, t := 626695, hrt := by decide, hc1 := Block75008.hc1955841, hpExp := Block75008.hpExp955841, ht := by decide },
  { original := ⟨75249, by norm_num⟩, p := 955841, hp := Block75008.hp955841, r := 542597, t := 46465, hrt := by decide, hc1 := Block75008.hc1955841, hpExp := Block75008.hpExp955841, ht := by decide },
  { original := ⟨75250, by norm_num⟩, p := 955841, hp := Block75008.hp955841, r := 580985, t := 282681, hrt := by decide, hc1 := Block75008.hc1955841, hpExp := Block75008.hpExp955841, ht := by decide },
  { original := ⟨75251, by norm_num⟩, p := 955879, hp := Block75008.hp955879, r := 288740, t := 619928, hrt := by decide, hc1 := Block75008.hc1955879, hpExp := Block75008.hpExp955879, ht := by decide },
  { original := ⟨75252, by norm_num⟩, p := 955901, hp := Block75008.hp955901, r := 258942, t := 313619, hrt := by decide, hc1 := Block75008.hc1955901, hpExp := Block75008.hpExp955901, ht := by decide },
  { original := ⟨75253, by norm_num⟩, p := 955901, hp := Block75008.hp955901, r := 306609, t := 526209, hrt := by decide, hc1 := Block75008.hc1955901, hpExp := Block75008.hpExp955901, ht := by decide },
  { original := ⟨75254, by norm_num⟩, p := 955901, hp := Block75008.hp955901, r := 418976, t := 116073, hrt := by decide, hc1 := Block75008.hc1955901, hpExp := Block75008.hpExp955901, ht := by decide },
  { original := ⟨75255, by norm_num⟩, p := 955919, hp := Block75008.hp955919, r := 401119, t := 108606, hrt := by decide, hc1 := Block75008.hc1955919, hpExp := Block75008.hpExp955919, ht := by decide },
  { original := ⟨75256, by norm_num⟩, p := 955919, hp := Block75008.hp955919, r := 402501, t := 746769, hrt := by decide, hc1 := Block75008.hc1955919, hpExp := Block75008.hpExp955919, ht := by decide },
  { original := ⟨75257, by norm_num⟩, p := 955919, hp := Block75008.hp955919, r := 664721, t := 100544, hrt := by decide, hc1 := Block75008.hc1955919, hpExp := Block75008.hpExp955919, ht := by decide },
  { original := ⟨75258, by norm_num⟩, p := 955939, hp := Block75008.hp955939, r := 348498, t := 248420, hrt := by decide, hc1 := Block75008.hc1955939, hpExp := Block75008.hpExp955939, ht := by decide },
  { original := ⟨75259, by norm_num⟩, p := 955957, hp := Block75008.hp955957, r := 284484, t := 292956, hrt := by decide, hc1 := Block75008.hc1955957, hpExp := Block75008.hpExp955957, ht := by decide },
  { original := ⟨75260, by norm_num⟩, p := 955963, hp := Block75008.hp955963, r := 546471, t := 941173, hrt := by decide, hc1 := Block75008.hc1955963, hpExp := Block75008.hpExp955963, ht := by decide },
  { original := ⟨75261, by norm_num⟩, p := 955987, hp := Block75008.hp955987, r := 215965, t := 387915, hrt := by decide, hc1 := Block75008.hc1955987, hpExp := Block75008.hpExp955987, ht := by decide },
  { original := ⟨75262, by norm_num⟩, p := 955987, hp := Block75008.hp955987, r := 689412, t := 84972, hrt := by decide, hc1 := Block75008.hc1955987, hpExp := Block75008.hpExp955987, ht := by decide },
  { original := ⟨75263, by norm_num⟩, p := 955987, hp := Block75008.hp955987, r := 694961, t := 483100, hrt := by decide, hc1 := Block75008.hc1955987, hpExp := Block75008.hpExp955987, ht := by decide },
  { original := ⟨75264, by norm_num⟩, p := 955991, hp := Block75008.hp955991, r := 277275, t := 485449, hrt := by decide, hc1 := Block75008.hc1955991, hpExp := Block75008.hpExp955991, ht := by decide },
  { original := ⟨75265, by norm_num⟩, p := 955993, hp := Block75008.hp955993, r := 30618, t := 554437, hrt := by decide, hc1 := Block75008.hc1955993, hpExp := Block75008.hpExp955993, ht := by decide },
  { original := ⟨75266, by norm_num⟩, p := 956051, hp := Block75008.hp956051, r := 620549, t := 64508, hrt := by decide, hc1 := Block75008.hc1956051, hpExp := Block75008.hpExp956051, ht := by decide },
  { original := ⟨75267, by norm_num⟩, p := 956119, hp := Block75008.hp956119, r := 223737, t := 489488, hrt := by decide, hc1 := Block75008.hc1956119, hpExp := Block75008.hpExp956119, ht := by decide },
  { original := ⟨75268, by norm_num⟩, p := 956143, hp := Block75008.hp956143, r := 739868, t := 224797, hrt := by decide, hc1 := Block75008.hc1956143, hpExp := Block75008.hpExp956143, ht := by decide },
  { original := ⟨75269, by norm_num⟩, p := 956147, hp := Block75008.hp956147, r := 623431, t := 302990, hrt := by decide, hc1 := Block75008.hc1956147, hpExp := Block75008.hpExp956147, ht := by decide },
  { original := ⟨75270, by norm_num⟩, p := 956177, hp := Block75008.hp956177, r := 370324, t := 42304, hrt := by decide, hc1 := Block75008.hc1956177, hpExp := Block75008.hpExp956177, ht := by decide },
  { original := ⟨75271, by norm_num⟩, p := 956231, hp := Block75008.hp956231, r := 97179, t := 594372, hrt := by decide, hc1 := Block75008.hc1956231, hpExp := Block75008.hpExp956231, ht := by decide },
  { original := ⟨75272, by norm_num⟩, p := 956237, hp := Block75008.hp956237, r := 433169, t := 232605, hrt := by decide, hc1 := Block75008.hc1956237, hpExp := Block75008.hpExp956237, ht := by decide },
  { original := ⟨75273, by norm_num⟩, p := 956237, hp := Block75008.hp956237, r := 522041, t := 58148, hrt := by decide, hc1 := Block75008.hc1956237, hpExp := Block75008.hpExp956237, ht := by decide },
  { original := ⟨75274, by norm_num⟩, p := 956237, hp := Block75008.hp956237, r := 597888, t := 665484, hrt := by decide, hc1 := Block75008.hc1956237, hpExp := Block75008.hpExp956237, ht := by decide },
  { original := ⟨75275, by norm_num⟩, p := 956261, hp := Block75008.hp956261, r := 314868, t := 817202, hrt := by decide, hc1 := Block75008.hc1956261, hpExp := Block75008.hpExp956261, ht := by decide },
  { original := ⟨75276, by norm_num⟩, p := 956273, hp := Block75008.hp956273, r := 332718, t := 529785, hrt := by decide, hc1 := Block75008.hc1956273, hpExp := Block75008.hpExp956273, ht := by decide },
  { original := ⟨75277, by norm_num⟩, p := 956281, hp := Block75008.hp956281, r := 103533, t := 426903, hrt := by decide, hc1 := Block75008.hc1956281, hpExp := Block75008.hpExp956281, ht := by decide },
  { original := ⟨75278, by norm_num⟩, p := 956303, hp := Block75008.hp956303, r := 792107, t := 761953, hrt := by decide, hc1 := Block75008.hc1956303, hpExp := Block75008.hpExp956303, ht := by decide },
  { original := ⟨75279, by norm_num⟩, p := 956311, hp := Block75008.hp956311, r := 676640, t := 640962, hrt := by decide, hc1 := Block75008.hc1956311, hpExp := Block75008.hpExp956311, ht := by decide },
  { original := ⟨75280, by norm_num⟩, p := 956311, hp := Block75008.hp956311, r := 693995, t := 843714, hrt := by decide, hc1 := Block75008.hc1956311, hpExp := Block75008.hpExp956311, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime75008 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert75008 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert75008_original : CertSeq 75008 cert75008 := by intro i; fin_cases i <;> rfl

theorem cert75008_rawRoot (i : Fin 256) : rawEval (cert75008 i).p (cert75008 i).r = 0 := by
  exact cert_rawRoot (cert75008 i)

@[simp] theorem prime75008_absNorm (i : Fin 256) :
    (prime75008 i).asIdeal.absNorm = (cert75008 i).p := by
  simp [prime75008]

@[simp] theorem prime75008_inertiaDeg (i : Fin 256) :
    (prime75008 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime75008]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert75008_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert75008_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime75008_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime75008_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
