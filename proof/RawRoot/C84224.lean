import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block84224
theorem hp1079929 : Nat.Prime 1079929 := by norm_num
theorem hc11079929 : (K28Cubic.c1 : ZMod 1079929) ≠ 0 := by decide
theorem hpExp1079929 : ¬ 1079929 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1079929 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1079933 : Nat.Prime 1079933 := by norm_num
theorem hc11079933 : (K28Cubic.c1 : ZMod 1079933) ≠ 0 := by decide
theorem hpExp1079933 : ¬ 1079933 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1079933 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1079977 : Nat.Prime 1079977 := by norm_num
theorem hc11079977 : (K28Cubic.c1 : ZMod 1079977) ≠ 0 := by decide
theorem hpExp1079977 : ¬ 1079977 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1079977 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1079983 : Nat.Prime 1079983 := by norm_num
theorem hc11079983 : (K28Cubic.c1 : ZMod 1079983) ≠ 0 := by decide
theorem hpExp1079983 : ¬ 1079983 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1079983 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1079987 : Nat.Prime 1079987 := by norm_num
theorem hc11079987 : (K28Cubic.c1 : ZMod 1079987) ≠ 0 := by decide
theorem hpExp1079987 : ¬ 1079987 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1079987 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1079999 : Nat.Prime 1079999 := by norm_num
theorem hc11079999 : (K28Cubic.c1 : ZMod 1079999) ≠ 0 := by decide
theorem hpExp1079999 : ¬ 1079999 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1079999 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1080007 : Nat.Prime 1080007 := by norm_num
theorem hc11080007 : (K28Cubic.c1 : ZMod 1080007) ≠ 0 := by decide
theorem hpExp1080007 : ¬ 1080007 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1080007 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1080043 : Nat.Prime 1080043 := by norm_num
theorem hc11080043 : (K28Cubic.c1 : ZMod 1080043) ≠ 0 := by decide
theorem hpExp1080043 : ¬ 1080043 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1080043 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1080049 : Nat.Prime 1080049 := by norm_num
theorem hc11080049 : (K28Cubic.c1 : ZMod 1080049) ≠ 0 := by decide
theorem hpExp1080049 : ¬ 1080049 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1080049 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1080059 : Nat.Prime 1080059 := by norm_num
theorem hc11080059 : (K28Cubic.c1 : ZMod 1080059) ≠ 0 := by decide
theorem hpExp1080059 : ¬ 1080059 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1080059 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1080077 : Nat.Prime 1080077 := by norm_num
theorem hc11080077 : (K28Cubic.c1 : ZMod 1080077) ≠ 0 := by decide
theorem hpExp1080077 : ¬ 1080077 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1080077 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1080089 : Nat.Prime 1080089 := by norm_num
theorem hc11080089 : (K28Cubic.c1 : ZMod 1080089) ≠ 0 := by decide
theorem hpExp1080089 : ¬ 1080089 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1080089 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1080091 : Nat.Prime 1080091 := by norm_num
theorem hc11080091 : (K28Cubic.c1 : ZMod 1080091) ≠ 0 := by decide
theorem hpExp1080091 : ¬ 1080091 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1080091 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1080143 : Nat.Prime 1080143 := by norm_num
theorem hc11080143 : (K28Cubic.c1 : ZMod 1080143) ≠ 0 := by decide
theorem hpExp1080143 : ¬ 1080143 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1080143 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1080173 : Nat.Prime 1080173 := by norm_num
theorem hc11080173 : (K28Cubic.c1 : ZMod 1080173) ≠ 0 := by decide
theorem hpExp1080173 : ¬ 1080173 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1080173 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1080199 : Nat.Prime 1080199 := by norm_num
theorem hc11080199 : (K28Cubic.c1 : ZMod 1080199) ≠ 0 := by decide
theorem hpExp1080199 : ¬ 1080199 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1080199 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1080223 : Nat.Prime 1080223 := by norm_num
theorem hc11080223 : (K28Cubic.c1 : ZMod 1080223) ≠ 0 := by decide
theorem hpExp1080223 : ¬ 1080223 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1080223 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1080251 : Nat.Prime 1080251 := by norm_num
theorem hc11080251 : (K28Cubic.c1 : ZMod 1080251) ≠ 0 := by decide
theorem hpExp1080251 : ¬ 1080251 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1080251 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1080259 : Nat.Prime 1080259 := by norm_num
theorem hc11080259 : (K28Cubic.c1 : ZMod 1080259) ≠ 0 := by decide
theorem hpExp1080259 : ¬ 1080259 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1080259 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1080263 : Nat.Prime 1080263 := by norm_num
theorem hc11080263 : (K28Cubic.c1 : ZMod 1080263) ≠ 0 := by decide
theorem hpExp1080263 : ¬ 1080263 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1080263 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1080269 : Nat.Prime 1080269 := by norm_num
theorem hc11080269 : (K28Cubic.c1 : ZMod 1080269) ≠ 0 := by decide
theorem hpExp1080269 : ¬ 1080269 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1080269 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1080271 : Nat.Prime 1080271 := by norm_num
theorem hc11080271 : (K28Cubic.c1 : ZMod 1080271) ≠ 0 := by decide
theorem hpExp1080271 : ¬ 1080271 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1080271 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1080281 : Nat.Prime 1080281 := by norm_num
theorem hc11080281 : (K28Cubic.c1 : ZMod 1080281) ≠ 0 := by decide
theorem hpExp1080281 : ¬ 1080281 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1080281 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1080307 : Nat.Prime 1080307 := by norm_num
theorem hc11080307 : (K28Cubic.c1 : ZMod 1080307) ≠ 0 := by decide
theorem hpExp1080307 : ¬ 1080307 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1080307 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1080329 : Nat.Prime 1080329 := by norm_num
theorem hc11080329 : (K28Cubic.c1 : ZMod 1080329) ≠ 0 := by decide
theorem hpExp1080329 : ¬ 1080329 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1080329 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1080341 : Nat.Prime 1080341 := by norm_num
theorem hc11080341 : (K28Cubic.c1 : ZMod 1080341) ≠ 0 := by decide
theorem hpExp1080341 : ¬ 1080341 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1080341 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1080347 : Nat.Prime 1080347 := by norm_num
theorem hc11080347 : (K28Cubic.c1 : ZMod 1080347) ≠ 0 := by decide
theorem hpExp1080347 : ¬ 1080347 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1080347 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1080433 : Nat.Prime 1080433 := by norm_num
theorem hc11080433 : (K28Cubic.c1 : ZMod 1080433) ≠ 0 := by decide
theorem hpExp1080433 : ¬ 1080433 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1080433 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1080439 : Nat.Prime 1080439 := by norm_num
theorem hc11080439 : (K28Cubic.c1 : ZMod 1080439) ≠ 0 := by decide
theorem hpExp1080439 : ¬ 1080439 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1080439 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1080449 : Nat.Prime 1080449 := by norm_num
theorem hc11080449 : (K28Cubic.c1 : ZMod 1080449) ≠ 0 := by decide
theorem hpExp1080449 : ¬ 1080449 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1080449 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1080451 : Nat.Prime 1080451 := by norm_num
theorem hc11080451 : (K28Cubic.c1 : ZMod 1080451) ≠ 0 := by decide
theorem hpExp1080451 : ¬ 1080451 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1080451 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1080463 : Nat.Prime 1080463 := by norm_num
theorem hc11080463 : (K28Cubic.c1 : ZMod 1080463) ≠ 0 := by decide
theorem hpExp1080463 : ¬ 1080463 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1080463 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1080479 : Nat.Prime 1080479 := by norm_num
theorem hc11080479 : (K28Cubic.c1 : ZMod 1080479) ≠ 0 := by decide
theorem hpExp1080479 : ¬ 1080479 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1080479 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1080491 : Nat.Prime 1080491 := by norm_num
theorem hc11080491 : (K28Cubic.c1 : ZMod 1080491) ≠ 0 := by decide
theorem hpExp1080491 : ¬ 1080491 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1080491 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1080553 : Nat.Prime 1080553 := by norm_num
theorem hc11080553 : (K28Cubic.c1 : ZMod 1080553) ≠ 0 := by decide
theorem hpExp1080553 : ¬ 1080553 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1080553 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1080557 : Nat.Prime 1080557 := by norm_num
theorem hc11080557 : (K28Cubic.c1 : ZMod 1080557) ≠ 0 := by decide
theorem hpExp1080557 : ¬ 1080557 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1080557 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1080559 : Nat.Prime 1080559 := by norm_num
theorem hc11080559 : (K28Cubic.c1 : ZMod 1080559) ≠ 0 := by decide
theorem hpExp1080559 : ¬ 1080559 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1080559 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1080589 : Nat.Prime 1080589 := by norm_num
theorem hc11080589 : (K28Cubic.c1 : ZMod 1080589) ≠ 0 := by decide
theorem hpExp1080589 : ¬ 1080589 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1080589 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1080613 : Nat.Prime 1080613 := by norm_num
theorem hc11080613 : (K28Cubic.c1 : ZMod 1080613) ≠ 0 := by decide
theorem hpExp1080613 : ¬ 1080613 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1080613 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1080649 : Nat.Prime 1080649 := by norm_num
theorem hc11080649 : (K28Cubic.c1 : ZMod 1080649) ≠ 0 := by decide
theorem hpExp1080649 : ¬ 1080649 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1080649 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1080749 : Nat.Prime 1080749 := by norm_num
theorem hc11080749 : (K28Cubic.c1 : ZMod 1080749) ≠ 0 := by decide
theorem hpExp1080749 : ¬ 1080749 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1080749 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1080757 : Nat.Prime 1080757 := by norm_num
theorem hc11080757 : (K28Cubic.c1 : ZMod 1080757) ≠ 0 := by decide
theorem hpExp1080757 : ¬ 1080757 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1080757 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1080763 : Nat.Prime 1080763 := by norm_num
theorem hc11080763 : (K28Cubic.c1 : ZMod 1080763) ≠ 0 := by decide
theorem hpExp1080763 : ¬ 1080763 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1080763 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1080767 : Nat.Prime 1080767 := by norm_num
theorem hc11080767 : (K28Cubic.c1 : ZMod 1080767) ≠ 0 := by decide
theorem hpExp1080767 : ¬ 1080767 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1080767 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1080773 : Nat.Prime 1080773 := by norm_num
theorem hc11080773 : (K28Cubic.c1 : ZMod 1080773) ≠ 0 := by decide
theorem hpExp1080773 : ¬ 1080773 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1080773 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1080791 : Nat.Prime 1080791 := by norm_num
theorem hc11080791 : (K28Cubic.c1 : ZMod 1080791) ≠ 0 := by decide
theorem hpExp1080791 : ¬ 1080791 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1080791 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1080797 : Nat.Prime 1080797 := by norm_num
theorem hc11080797 : (K28Cubic.c1 : ZMod 1080797) ≠ 0 := by decide
theorem hpExp1080797 : ¬ 1080797 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1080797 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1080803 : Nat.Prime 1080803 := by norm_num
theorem hc11080803 : (K28Cubic.c1 : ZMod 1080803) ≠ 0 := by decide
theorem hpExp1080803 : ¬ 1080803 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1080803 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1080841 : Nat.Prime 1080841 := by norm_num
theorem hc11080841 : (K28Cubic.c1 : ZMod 1080841) ≠ 0 := by decide
theorem hpExp1080841 : ¬ 1080841 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1080841 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1080847 : Nat.Prime 1080847 := by norm_num
theorem hc11080847 : (K28Cubic.c1 : ZMod 1080847) ≠ 0 := by decide
theorem hpExp1080847 : ¬ 1080847 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1080847 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1080901 : Nat.Prime 1080901 := by norm_num
theorem hc11080901 : (K28Cubic.c1 : ZMod 1080901) ≠ 0 := by decide
theorem hpExp1080901 : ¬ 1080901 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1080901 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1080913 : Nat.Prime 1080913 := by norm_num
theorem hc11080913 : (K28Cubic.c1 : ZMod 1080913) ≠ 0 := by decide
theorem hpExp1080913 : ¬ 1080913 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1080913 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1080941 : Nat.Prime 1080941 := by norm_num
theorem hc11080941 : (K28Cubic.c1 : ZMod 1080941) ≠ 0 := by decide
theorem hpExp1080941 : ¬ 1080941 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1080941 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1080971 : Nat.Prime 1080971 := by norm_num
theorem hc11080971 : (K28Cubic.c1 : ZMod 1080971) ≠ 0 := by decide
theorem hpExp1080971 : ¬ 1080971 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1080971 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1080973 : Nat.Prime 1080973 := by norm_num
theorem hc11080973 : (K28Cubic.c1 : ZMod 1080973) ≠ 0 := by decide
theorem hpExp1080973 : ¬ 1080973 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1080973 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1081027 : Nat.Prime 1081027 := by norm_num
theorem hc11081027 : (K28Cubic.c1 : ZMod 1081027) ≠ 0 := by decide
theorem hpExp1081027 : ¬ 1081027 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1081027 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1081037 : Nat.Prime 1081037 := by norm_num
theorem hc11081037 : (K28Cubic.c1 : ZMod 1081037) ≠ 0 := by decide
theorem hpExp1081037 : ¬ 1081037 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1081037 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1081051 : Nat.Prime 1081051 := by norm_num
theorem hc11081051 : (K28Cubic.c1 : ZMod 1081051) ≠ 0 := by decide
theorem hpExp1081051 : ¬ 1081051 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1081051 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1081061 : Nat.Prime 1081061 := by norm_num
theorem hc11081061 : (K28Cubic.c1 : ZMod 1081061) ≠ 0 := by decide
theorem hpExp1081061 : ¬ 1081061 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1081061 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1081079 : Nat.Prime 1081079 := by norm_num
theorem hc11081079 : (K28Cubic.c1 : ZMod 1081079) ≠ 0 := by decide
theorem hpExp1081079 : ¬ 1081079 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1081079 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1081097 : Nat.Prime 1081097 := by norm_num
theorem hc11081097 : (K28Cubic.c1 : ZMod 1081097) ≠ 0 := by decide
theorem hpExp1081097 : ¬ 1081097 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1081097 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1081099 : Nat.Prime 1081099 := by norm_num
theorem hc11081099 : (K28Cubic.c1 : ZMod 1081099) ≠ 0 := by decide
theorem hpExp1081099 : ¬ 1081099 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1081099 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1081121 : Nat.Prime 1081121 := by norm_num
theorem hc11081121 : (K28Cubic.c1 : ZMod 1081121) ≠ 0 := by decide
theorem hpExp1081121 : ¬ 1081121 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1081121 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1081123 : Nat.Prime 1081123 := by norm_num
theorem hc11081123 : (K28Cubic.c1 : ZMod 1081123) ≠ 0 := by decide
theorem hpExp1081123 : ¬ 1081123 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1081123 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1081127 : Nat.Prime 1081127 := by norm_num
theorem hc11081127 : (K28Cubic.c1 : ZMod 1081127) ≠ 0 := by decide
theorem hpExp1081127 : ¬ 1081127 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1081127 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1081133 : Nat.Prime 1081133 := by norm_num
theorem hc11081133 : (K28Cubic.c1 : ZMod 1081133) ≠ 0 := by decide
theorem hpExp1081133 : ¬ 1081133 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1081133 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1081139 : Nat.Prime 1081139 := by norm_num
theorem hc11081139 : (K28Cubic.c1 : ZMod 1081139) ≠ 0 := by decide
theorem hpExp1081139 : ¬ 1081139 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1081139 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1081153 : Nat.Prime 1081153 := by norm_num
theorem hc11081153 : (K28Cubic.c1 : ZMod 1081153) ≠ 0 := by decide
theorem hpExp1081153 : ¬ 1081153 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1081153 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1081163 : Nat.Prime 1081163 := by norm_num
theorem hc11081163 : (K28Cubic.c1 : ZMod 1081163) ≠ 0 := by decide
theorem hpExp1081163 : ¬ 1081163 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1081163 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1081229 : Nat.Prime 1081229 := by norm_num
theorem hc11081229 : (K28Cubic.c1 : ZMod 1081229) ≠ 0 := by decide
theorem hpExp1081229 : ¬ 1081229 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1081229 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1081231 : Nat.Prime 1081231 := by norm_num
theorem hc11081231 : (K28Cubic.c1 : ZMod 1081231) ≠ 0 := by decide
theorem hpExp1081231 : ¬ 1081231 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1081231 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1081237 : Nat.Prime 1081237 := by norm_num
theorem hc11081237 : (K28Cubic.c1 : ZMod 1081237) ≠ 0 := by decide
theorem hpExp1081237 : ¬ 1081237 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1081237 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1081247 : Nat.Prime 1081247 := by norm_num
theorem hc11081247 : (K28Cubic.c1 : ZMod 1081247) ≠ 0 := by decide
theorem hpExp1081247 : ¬ 1081247 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1081247 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1081279 : Nat.Prime 1081279 := by norm_num
theorem hc11081279 : (K28Cubic.c1 : ZMod 1081279) ≠ 0 := by decide
theorem hpExp1081279 : ¬ 1081279 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1081279 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1081303 : Nat.Prime 1081303 := by norm_num
theorem hc11081303 : (K28Cubic.c1 : ZMod 1081303) ≠ 0 := by decide
theorem hpExp1081303 : ¬ 1081303 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1081303 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1081307 : Nat.Prime 1081307 := by norm_num
theorem hc11081307 : (K28Cubic.c1 : ZMod 1081307) ≠ 0 := by decide
theorem hpExp1081307 : ¬ 1081307 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1081307 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1081337 : Nat.Prime 1081337 := by norm_num
theorem hc11081337 : (K28Cubic.c1 : ZMod 1081337) ≠ 0 := by decide
theorem hpExp1081337 : ¬ 1081337 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1081337 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1081351 : Nat.Prime 1081351 := by norm_num
theorem hc11081351 : (K28Cubic.c1 : ZMod 1081351) ≠ 0 := by decide
theorem hpExp1081351 : ¬ 1081351 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1081351 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1081361 : Nat.Prime 1081361 := by norm_num
theorem hc11081361 : (K28Cubic.c1 : ZMod 1081361) ≠ 0 := by decide
theorem hpExp1081361 : ¬ 1081361 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1081361 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1081369 : Nat.Prime 1081369 := by norm_num
theorem hc11081369 : (K28Cubic.c1 : ZMod 1081369) ≠ 0 := by decide
theorem hpExp1081369 : ¬ 1081369 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1081369 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1081417 : Nat.Prime 1081417 := by norm_num
theorem hc11081417 : (K28Cubic.c1 : ZMod 1081417) ≠ 0 := by decide
theorem hpExp1081417 : ¬ 1081417 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1081417 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1081429 : Nat.Prime 1081429 := by norm_num
theorem hc11081429 : (K28Cubic.c1 : ZMod 1081429) ≠ 0 := by decide
theorem hpExp1081429 : ¬ 1081429 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1081429 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1081441 : Nat.Prime 1081441 := by norm_num
theorem hc11081441 : (K28Cubic.c1 : ZMod 1081441) ≠ 0 := by decide
theorem hpExp1081441 : ¬ 1081441 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1081441 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1081501 : Nat.Prime 1081501 := by norm_num
theorem hc11081501 : (K28Cubic.c1 : ZMod 1081501) ≠ 0 := by decide
theorem hpExp1081501 : ¬ 1081501 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1081501 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1081541 : Nat.Prime 1081541 := by norm_num
theorem hc11081541 : (K28Cubic.c1 : ZMod 1081541) ≠ 0 := by decide
theorem hpExp1081541 : ¬ 1081541 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1081541 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1081637 : Nat.Prime 1081637 := by norm_num
theorem hc11081637 : (K28Cubic.c1 : ZMod 1081637) ≠ 0 := by decide
theorem hpExp1081637 : ¬ 1081637 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1081637 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1081687 : Nat.Prime 1081687 := by norm_num
theorem hc11081687 : (K28Cubic.c1 : ZMod 1081687) ≠ 0 := by decide
theorem hpExp1081687 : ¬ 1081687 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1081687 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1081723 : Nat.Prime 1081723 := by norm_num
theorem hc11081723 : (K28Cubic.c1 : ZMod 1081723) ≠ 0 := by decide
theorem hpExp1081723 : ¬ 1081723 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1081723 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1081741 : Nat.Prime 1081741 := by norm_num
theorem hc11081741 : (K28Cubic.c1 : ZMod 1081741) ≠ 0 := by decide
theorem hpExp1081741 : ¬ 1081741 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1081741 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1081757 : Nat.Prime 1081757 := by norm_num
theorem hc11081757 : (K28Cubic.c1 : ZMod 1081757) ≠ 0 := by decide
theorem hpExp1081757 : ¬ 1081757 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1081757 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1081763 : Nat.Prime 1081763 := by norm_num
theorem hc11081763 : (K28Cubic.c1 : ZMod 1081763) ≠ 0 := by decide
theorem hpExp1081763 : ¬ 1081763 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1081763 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1081771 : Nat.Prime 1081771 := by norm_num
theorem hc11081771 : (K28Cubic.c1 : ZMod 1081771) ≠ 0 := by decide
theorem hpExp1081771 : ¬ 1081771 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1081771 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1081781 : Nat.Prime 1081781 := by norm_num
theorem hc11081781 : (K28Cubic.c1 : ZMod 1081781) ≠ 0 := by decide
theorem hpExp1081781 : ¬ 1081781 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1081781 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1081789 : Nat.Prime 1081789 := by norm_num
theorem hc11081789 : (K28Cubic.c1 : ZMod 1081789) ≠ 0 := by decide
theorem hpExp1081789 : ¬ 1081789 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1081789 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1081793 : Nat.Prime 1081793 := by norm_num
theorem hc11081793 : (K28Cubic.c1 : ZMod 1081793) ≠ 0 := by decide
theorem hpExp1081793 : ¬ 1081793 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1081793 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1081813 : Nat.Prime 1081813 := by norm_num
theorem hc11081813 : (K28Cubic.c1 : ZMod 1081813) ≠ 0 := by decide
theorem hpExp1081813 : ¬ 1081813 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1081813 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1081823 : Nat.Prime 1081823 := by norm_num
theorem hc11081823 : (K28Cubic.c1 : ZMod 1081823) ≠ 0 := by decide
theorem hpExp1081823 : ¬ 1081823 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1081823 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1081853 : Nat.Prime 1081853 := by norm_num
theorem hc11081853 : (K28Cubic.c1 : ZMod 1081853) ≠ 0 := by decide
theorem hpExp1081853 : ¬ 1081853 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1081853 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1081859 : Nat.Prime 1081859 := by norm_num
theorem hc11081859 : (K28Cubic.c1 : ZMod 1081859) ≠ 0 := by decide
theorem hpExp1081859 : ¬ 1081859 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1081859 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1081891 : Nat.Prime 1081891 := by norm_num
theorem hc11081891 : (K28Cubic.c1 : ZMod 1081891) ≠ 0 := by decide
theorem hpExp1081891 : ¬ 1081891 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1081891 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1081907 : Nat.Prime 1081907 := by norm_num
theorem hc11081907 : (K28Cubic.c1 : ZMod 1081907) ≠ 0 := by decide
theorem hpExp1081907 : ¬ 1081907 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1081907 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1081919 : Nat.Prime 1081919 := by norm_num
theorem hc11081919 : (K28Cubic.c1 : ZMod 1081919) ≠ 0 := by decide
theorem hpExp1081919 : ¬ 1081919 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1081919 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1082017 : Nat.Prime 1082017 := by norm_num
theorem hc11082017 : (K28Cubic.c1 : ZMod 1082017) ≠ 0 := by decide
theorem hpExp1082017 : ¬ 1082017 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1082017 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1082023 : Nat.Prime 1082023 := by norm_num
theorem hc11082023 : (K28Cubic.c1 : ZMod 1082023) ≠ 0 := by decide
theorem hpExp1082023 : ¬ 1082023 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1082023 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1082047 : Nat.Prime 1082047 := by norm_num
theorem hc11082047 : (K28Cubic.c1 : ZMod 1082047) ≠ 0 := by decide
theorem hpExp1082047 : ¬ 1082047 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1082047 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1082099 : Nat.Prime 1082099 := by norm_num
theorem hc11082099 : (K28Cubic.c1 : ZMod 1082099) ≠ 0 := by decide
theorem hpExp1082099 : ¬ 1082099 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1082099 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1082129 : Nat.Prime 1082129 := by norm_num
theorem hc11082129 : (K28Cubic.c1 : ZMod 1082129) ≠ 0 := by decide
theorem hpExp1082129 : ¬ 1082129 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1082129 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1082149 : Nat.Prime 1082149 := by norm_num
theorem hc11082149 : (K28Cubic.c1 : ZMod 1082149) ≠ 0 := by decide
theorem hpExp1082149 : ¬ 1082149 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1082149 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1082153 : Nat.Prime 1082153 := by norm_num
theorem hc11082153 : (K28Cubic.c1 : ZMod 1082153) ≠ 0 := by decide
theorem hpExp1082153 : ¬ 1082153 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1082153 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1082161 : Nat.Prime 1082161 := by norm_num
theorem hc11082161 : (K28Cubic.c1 : ZMod 1082161) ≠ 0 := by decide
theorem hpExp1082161 : ¬ 1082161 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1082161 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1082171 : Nat.Prime 1082171 := by norm_num
theorem hc11082171 : (K28Cubic.c1 : ZMod 1082171) ≠ 0 := by decide
theorem hpExp1082171 : ¬ 1082171 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1082171 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1082177 : Nat.Prime 1082177 := by norm_num
theorem hc11082177 : (K28Cubic.c1 : ZMod 1082177) ≠ 0 := by decide
theorem hpExp1082177 : ¬ 1082177 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1082177 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1082189 : Nat.Prime 1082189 := by norm_num
theorem hc11082189 : (K28Cubic.c1 : ZMod 1082189) ≠ 0 := by decide
theorem hpExp1082189 : ¬ 1082189 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1082189 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1082197 : Nat.Prime 1082197 := by norm_num
theorem hc11082197 : (K28Cubic.c1 : ZMod 1082197) ≠ 0 := by decide
theorem hpExp1082197 : ¬ 1082197 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1082197 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1082231 : Nat.Prime 1082231 := by norm_num
theorem hc11082231 : (K28Cubic.c1 : ZMod 1082231) ≠ 0 := by decide
theorem hpExp1082231 : ¬ 1082231 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1082231 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1082233 : Nat.Prime 1082233 := by norm_num
theorem hc11082233 : (K28Cubic.c1 : ZMod 1082233) ≠ 0 := by decide
theorem hpExp1082233 : ¬ 1082233 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1082233 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1082317 : Nat.Prime 1082317 := by norm_num
theorem hc11082317 : (K28Cubic.c1 : ZMod 1082317) ≠ 0 := by decide
theorem hpExp1082317 : ¬ 1082317 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1082317 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1082351 : Nat.Prime 1082351 := by norm_num
theorem hc11082351 : (K28Cubic.c1 : ZMod 1082351) ≠ 0 := by decide
theorem hpExp1082351 : ¬ 1082351 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1082351 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1082369 : Nat.Prime 1082369 := by norm_num
theorem hc11082369 : (K28Cubic.c1 : ZMod 1082369) ≠ 0 := by decide
theorem hpExp1082369 : ¬ 1082369 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1082369 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1082377 : Nat.Prime 1082377 := by norm_num
theorem hc11082377 : (K28Cubic.c1 : ZMod 1082377) ≠ 0 := by decide
theorem hpExp1082377 : ¬ 1082377 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1082377 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1082387 : Nat.Prime 1082387 := by norm_num
theorem hc11082387 : (K28Cubic.c1 : ZMod 1082387) ≠ 0 := by decide
theorem hpExp1082387 : ¬ 1082387 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1082387 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1082399 : Nat.Prime 1082399 := by norm_num
theorem hc11082399 : (K28Cubic.c1 : ZMod 1082399) ≠ 0 := by decide
theorem hpExp1082399 : ¬ 1082399 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1082399 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1082429 : Nat.Prime 1082429 := by norm_num
theorem hc11082429 : (K28Cubic.c1 : ZMod 1082429) ≠ 0 := by decide
theorem hpExp1082429 : ¬ 1082429 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1082429 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1082491 : Nat.Prime 1082491 := by norm_num
theorem hc11082491 : (K28Cubic.c1 : ZMod 1082491) ≠ 0 := by decide
theorem hpExp1082491 : ¬ 1082491 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1082491 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1082527 : Nat.Prime 1082527 := by norm_num
theorem hc11082527 : (K28Cubic.c1 : ZMod 1082527) ≠ 0 := by decide
theorem hpExp1082527 : ¬ 1082527 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1082527 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1082579 : Nat.Prime 1082579 := by norm_num
theorem hc11082579 : (K28Cubic.c1 : ZMod 1082579) ≠ 0 := by decide
theorem hpExp1082579 : ¬ 1082579 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1082579 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1082581 : Nat.Prime 1082581 := by norm_num
theorem hc11082581 : (K28Cubic.c1 : ZMod 1082581) ≠ 0 := by decide
theorem hpExp1082581 : ¬ 1082581 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1082581 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1082593 : Nat.Prime 1082593 := by norm_num
theorem hc11082593 : (K28Cubic.c1 : ZMod 1082593) ≠ 0 := by decide
theorem hpExp1082593 : ¬ 1082593 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1082593 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1082597 : Nat.Prime 1082597 := by norm_num
theorem hc11082597 : (K28Cubic.c1 : ZMod 1082597) ≠ 0 := by decide
theorem hpExp1082597 : ¬ 1082597 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1082597 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1082621 : Nat.Prime 1082621 := by norm_num
theorem hc11082621 : (K28Cubic.c1 : ZMod 1082621) ≠ 0 := by decide
theorem hpExp1082621 : ¬ 1082621 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1082621 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1082629 : Nat.Prime 1082629 := by norm_num
theorem hc11082629 : (K28Cubic.c1 : ZMod 1082629) ≠ 0 := by decide
theorem hpExp1082629 : ¬ 1082629 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1082629 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1082707 : Nat.Prime 1082707 := by norm_num
theorem hc11082707 : (K28Cubic.c1 : ZMod 1082707) ≠ 0 := by decide
theorem hpExp1082707 : ¬ 1082707 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1082707 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1082717 : Nat.Prime 1082717 := by norm_num
theorem hc11082717 : (K28Cubic.c1 : ZMod 1082717) ≠ 0 := by decide
theorem hpExp1082717 : ¬ 1082717 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1082717 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1082723 : Nat.Prime 1082723 := by norm_num
theorem hc11082723 : (K28Cubic.c1 : ZMod 1082723) ≠ 0 := by decide
theorem hpExp1082723 : ¬ 1082723 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1082723 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1082743 : Nat.Prime 1082743 := by norm_num
theorem hc11082743 : (K28Cubic.c1 : ZMod 1082743) ≠ 0 := by decide
theorem hpExp1082743 : ¬ 1082743 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1082743 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1082761 : Nat.Prime 1082761 := by norm_num
theorem hc11082761 : (K28Cubic.c1 : ZMod 1082761) ≠ 0 := by decide
theorem hpExp1082761 : ¬ 1082761 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1082761 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1082801 : Nat.Prime 1082801 := by norm_num
theorem hc11082801 : (K28Cubic.c1 : ZMod 1082801) ≠ 0 := by decide
theorem hpExp1082801 : ¬ 1082801 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1082801 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1082881 : Nat.Prime 1082881 := by norm_num
theorem hc11082881 : (K28Cubic.c1 : ZMod 1082881) ≠ 0 := by decide
theorem hpExp1082881 : ¬ 1082881 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1082881 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1082971 : Nat.Prime 1082971 := by norm_num
theorem hc11082971 : (K28Cubic.c1 : ZMod 1082971) ≠ 0 := by decide
theorem hpExp1082971 : ¬ 1082971 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1082971 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1082989 : Nat.Prime 1082989 := by norm_num
theorem hc11082989 : (K28Cubic.c1 : ZMod 1082989) ≠ 0 := by decide
theorem hpExp1082989 : ¬ 1082989 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1082989 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1083007 : Nat.Prime 1083007 := by norm_num
theorem hc11083007 : (K28Cubic.c1 : ZMod 1083007) ≠ 0 := by decide
theorem hpExp1083007 : ¬ 1083007 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1083007 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1083037 : Nat.Prime 1083037 := by norm_num
theorem hc11083037 : (K28Cubic.c1 : ZMod 1083037) ≠ 0 := by decide
theorem hpExp1083037 : ¬ 1083037 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1083037 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1083077 : Nat.Prime 1083077 := by norm_num
theorem hc11083077 : (K28Cubic.c1 : ZMod 1083077) ≠ 0 := by decide
theorem hpExp1083077 : ¬ 1083077 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1083077 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1083079 : Nat.Prime 1083079 := by norm_num
theorem hc11083079 : (K28Cubic.c1 : ZMod 1083079) ≠ 0 := by decide
theorem hpExp1083079 : ¬ 1083079 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1083079 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1083083 : Nat.Prime 1083083 := by norm_num
theorem hc11083083 : (K28Cubic.c1 : ZMod 1083083) ≠ 0 := by decide
theorem hpExp1083083 : ¬ 1083083 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1083083 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1083107 : Nat.Prime 1083107 := by norm_num
theorem hc11083107 : (K28Cubic.c1 : ZMod 1083107) ≠ 0 := by decide
theorem hpExp1083107 : ¬ 1083107 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1083107 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1083113 : Nat.Prime 1083113 := by norm_num
theorem hc11083113 : (K28Cubic.c1 : ZMod 1083113) ≠ 0 := by decide
theorem hpExp1083113 : ¬ 1083113 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1083113 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1083151 : Nat.Prime 1083151 := by norm_num
theorem hc11083151 : (K28Cubic.c1 : ZMod 1083151) ≠ 0 := by decide
theorem hpExp1083151 : ¬ 1083151 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1083151 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1083191 : Nat.Prime 1083191 := by norm_num
theorem hc11083191 : (K28Cubic.c1 : ZMod 1083191) ≠ 0 := by decide
theorem hpExp1083191 : ¬ 1083191 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1083191 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1083241 : Nat.Prime 1083241 := by norm_num
theorem hc11083241 : (K28Cubic.c1 : ZMod 1083241) ≠ 0 := by decide
theorem hpExp1083241 : ¬ 1083241 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1083241 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1083253 : Nat.Prime 1083253 := by norm_num
theorem hc11083253 : (K28Cubic.c1 : ZMod 1083253) ≠ 0 := by decide
theorem hpExp1083253 : ¬ 1083253 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1083253 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1083283 : Nat.Prime 1083283 := by norm_num
theorem hc11083283 : (K28Cubic.c1 : ZMod 1083283) ≠ 0 := by decide
theorem hpExp1083283 : ¬ 1083283 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1083283 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1083287 : Nat.Prime 1083287 := by norm_num
theorem hc11083287 : (K28Cubic.c1 : ZMod 1083287) ≠ 0 := by decide
theorem hpExp1083287 : ¬ 1083287 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1083287 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1083301 : Nat.Prime 1083301 := by norm_num
theorem hc11083301 : (K28Cubic.c1 : ZMod 1083301) ≠ 0 := by decide
theorem hpExp1083301 : ¬ 1083301 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1083301 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1083307 : Nat.Prime 1083307 := by norm_num
theorem hc11083307 : (K28Cubic.c1 : ZMod 1083307) ≠ 0 := by decide
theorem hpExp1083307 : ¬ 1083307 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1083307 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1083317 : Nat.Prime 1083317 := by norm_num
theorem hc11083317 : (K28Cubic.c1 : ZMod 1083317) ≠ 0 := by decide
theorem hpExp1083317 : ¬ 1083317 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1083317 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1083319 : Nat.Prime 1083319 := by norm_num
theorem hc11083319 : (K28Cubic.c1 : ZMod 1083319) ≠ 0 := by decide
theorem hpExp1083319 : ¬ 1083319 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1083319 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1083337 : Nat.Prime 1083337 := by norm_num
theorem hc11083337 : (K28Cubic.c1 : ZMod 1083337) ≠ 0 := by decide
theorem hpExp1083337 : ¬ 1083337 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1083337 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1083349 : Nat.Prime 1083349 := by norm_num
theorem hc11083349 : (K28Cubic.c1 : ZMod 1083349) ≠ 0 := by decide
theorem hpExp1083349 : ¬ 1083349 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1083349 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1083371 : Nat.Prime 1083371 := by norm_num
theorem hc11083371 : (K28Cubic.c1 : ZMod 1083371) ≠ 0 := by decide
theorem hpExp1083371 : ¬ 1083371 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1083371 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1083377 : Nat.Prime 1083377 := by norm_num
theorem hc11083377 : (K28Cubic.c1 : ZMod 1083377) ≠ 0 := by decide
theorem hpExp1083377 : ¬ 1083377 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1083377 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1083431 : Nat.Prime 1083431 := by norm_num
theorem hc11083431 : (K28Cubic.c1 : ZMod 1083431) ≠ 0 := by decide
theorem hpExp1083431 : ¬ 1083431 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1083431 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1083443 : Nat.Prime 1083443 := by norm_num
theorem hc11083443 : (K28Cubic.c1 : ZMod 1083443) ≠ 0 := by decide
theorem hpExp1083443 : ¬ 1083443 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1083443 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1083451 : Nat.Prime 1083451 := by norm_num
theorem hc11083451 : (K28Cubic.c1 : ZMod 1083451) ≠ 0 := by decide
theorem hpExp1083451 : ¬ 1083451 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1083451 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1083463 : Nat.Prime 1083463 := by norm_num
theorem hc11083463 : (K28Cubic.c1 : ZMod 1083463) ≠ 0 := by decide
theorem hpExp1083463 : ¬ 1083463 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1083463 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1083473 : Nat.Prime 1083473 := by norm_num
theorem hc11083473 : (K28Cubic.c1 : ZMod 1083473) ≠ 0 := by decide
theorem hpExp1083473 : ¬ 1083473 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1083473 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block84224

/-- Raw-root certificates 84224 through 84479; original columns are stored explicitly. -/
def cert84224 : Fin 256 → RootCert := ![
  { original := ⟨84241, by norm_num⟩, p := 1079929, hp := Block84224.hp1079929, r := 981937, t := 172507, hrt := by decide, hc1 := Block84224.hc11079929, hpExp := Block84224.hpExp1079929, ht := by decide },
  { original := ⟨84242, by norm_num⟩, p := 1079933, hp := Block84224.hp1079933, r := 206183, t := 237784, hrt := by decide, hc1 := Block84224.hc11079933, hpExp := Block84224.hpExp1079933, ht := by decide },
  { original := ⟨84243, by norm_num⟩, p := 1079977, hp := Block84224.hp1079977, r := 281889, t := 408517, hrt := by decide, hc1 := Block84224.hc11079977, hpExp := Block84224.hpExp1079977, ht := by decide },
  { original := ⟨84244, by norm_num⟩, p := 1079983, hp := Block84224.hp1079983, r := 389708, t := 903878, hrt := by decide, hc1 := Block84224.hc11079983, hpExp := Block84224.hpExp1079983, ht := by decide },
  { original := ⟨84245, by norm_num⟩, p := 1079983, hp := Block84224.hp1079983, r := 952438, t := 639232, hrt := by decide, hc1 := Block84224.hc11079983, hpExp := Block84224.hpExp1079983, ht := by decide },
  { original := ⟨84246, by norm_num⟩, p := 1079983, hp := Block84224.hp1079983, r := 1010252, t := 616856, hrt := by decide, hc1 := Block84224.hc11079983, hpExp := Block84224.hpExp1079983, ht := by decide },
  { original := ⟨84247, by norm_num⟩, p := 1079987, hp := Block84224.hp1079987, r := 481578, t := 865914, hrt := by decide, hc1 := Block84224.hc11079987, hpExp := Block84224.hpExp1079987, ht := by decide },
  { original := ⟨84248, by norm_num⟩, p := 1079999, hp := Block84224.hp1079999, r := 40351, t := 448832, hrt := by decide, hc1 := Block84224.hc11079999, hpExp := Block84224.hpExp1079999, ht := by decide },
  { original := ⟨84249, by norm_num⟩, p := 1079999, hp := Block84224.hp1079999, r := 373693, t := 495432, hrt := by decide, hc1 := Block84224.hc11079999, hpExp := Block84224.hpExp1079999, ht := by decide },
  { original := ⟨84250, by norm_num⟩, p := 1079999, hp := Block84224.hp1079999, r := 777080, t := 135735, hrt := by decide, hc1 := Block84224.hc11079999, hpExp := Block84224.hpExp1079999, ht := by decide },
  { original := ⟨84251, by norm_num⟩, p := 1080007, hp := Block84224.hp1080007, r := 157296, t := 202861, hrt := by decide, hc1 := Block84224.hc11080007, hpExp := Block84224.hpExp1080007, ht := by decide },
  { original := ⟨84252, by norm_num⟩, p := 1080043, hp := Block84224.hp1080043, r := 561221, t := 750621, hrt := by decide, hc1 := Block84224.hc11080043, hpExp := Block84224.hpExp1080043, ht := by decide },
  { original := ⟨84253, by norm_num⟩, p := 1080049, hp := Block84224.hp1080049, r := 118808, t := 908218, hrt := by decide, hc1 := Block84224.hc11080049, hpExp := Block84224.hpExp1080049, ht := by decide },
  { original := ⟨84254, by norm_num⟩, p := 1080049, hp := Block84224.hp1080049, r := 901699, t := 283283, hrt := by decide, hc1 := Block84224.hc11080049, hpExp := Block84224.hpExp1080049, ht := by decide },
  { original := ⟨84255, by norm_num⟩, p := 1080049, hp := Block84224.hp1080049, r := 974718, t := 968597, hrt := by decide, hc1 := Block84224.hc11080049, hpExp := Block84224.hpExp1080049, ht := by decide },
  { original := ⟨84256, by norm_num⟩, p := 1080059, hp := Block84224.hp1080059, r := 605815, t := 235503, hrt := by decide, hc1 := Block84224.hc11080059, hpExp := Block84224.hpExp1080059, ht := by decide },
  { original := ⟨84257, by norm_num⟩, p := 1080077, hp := Block84224.hp1080077, r := 1007872, t := 465547, hrt := by decide, hc1 := Block84224.hc11080077, hpExp := Block84224.hpExp1080077, ht := by decide },
  { original := ⟨84258, by norm_num⟩, p := 1080089, hp := Block84224.hp1080089, r := 592585, t := 100963, hrt := by decide, hc1 := Block84224.hc11080089, hpExp := Block84224.hpExp1080089, ht := by decide },
  { original := ⟨84259, by norm_num⟩, p := 1080091, hp := Block84224.hp1080091, r := 604283, t := 922016, hrt := by decide, hc1 := Block84224.hc11080091, hpExp := Block84224.hpExp1080091, ht := by decide },
  { original := ⟨84260, by norm_num⟩, p := 1080143, hp := Block84224.hp1080143, r := 509738, t := 746663, hrt := by decide, hc1 := Block84224.hc11080143, hpExp := Block84224.hpExp1080143, ht := by decide },
  { original := ⟨84261, by norm_num⟩, p := 1080173, hp := Block84224.hp1080173, r := 635068, t := 70269, hrt := by decide, hc1 := Block84224.hc11080173, hpExp := Block84224.hpExp1080173, ht := by decide },
  { original := ⟨84262, by norm_num⟩, p := 1080199, hp := Block84224.hp1080199, r := 745214, t := 590471, hrt := by decide, hc1 := Block84224.hc11080199, hpExp := Block84224.hpExp1080199, ht := by decide },
  { original := ⟨84263, by norm_num⟩, p := 1080223, hp := Block84224.hp1080223, r := 785433, t := 571736, hrt := by decide, hc1 := Block84224.hc11080223, hpExp := Block84224.hpExp1080223, ht := by decide },
  { original := ⟨84264, by norm_num⟩, p := 1080251, hp := Block84224.hp1080251, r := 759991, t := 538976, hrt := by decide, hc1 := Block84224.hc11080251, hpExp := Block84224.hpExp1080251, ht := by decide },
  { original := ⟨84265, by norm_num⟩, p := 1080251, hp := Block84224.hp1080251, r := 783164, t := 417502, hrt := by decide, hc1 := Block84224.hc11080251, hpExp := Block84224.hpExp1080251, ht := by decide },
  { original := ⟨84266, by norm_num⟩, p := 1080251, hp := Block84224.hp1080251, r := 950438, t := 123773, hrt := by decide, hc1 := Block84224.hc11080251, hpExp := Block84224.hpExp1080251, ht := by decide },
  { original := ⟨84267, by norm_num⟩, p := 1080259, hp := Block84224.hp1080259, r := 746399, t := 838722, hrt := by decide, hc1 := Block84224.hc11080259, hpExp := Block84224.hpExp1080259, ht := by decide },
  { original := ⟨84268, by norm_num⟩, p := 1080263, hp := Block84224.hp1080263, r := 591220, t := 539216, hrt := by decide, hc1 := Block84224.hc11080263, hpExp := Block84224.hpExp1080263, ht := by decide },
  { original := ⟨84269, by norm_num⟩, p := 1080269, hp := Block84224.hp1080269, r := 463641, t := 535524, hrt := by decide, hc1 := Block84224.hc11080269, hpExp := Block84224.hpExp1080269, ht := by decide },
  { original := ⟨84270, by norm_num⟩, p := 1080271, hp := Block84224.hp1080271, r := 871154, t := 301220, hrt := by decide, hc1 := Block84224.hc11080271, hpExp := Block84224.hpExp1080271, ht := by decide },
  { original := ⟨84271, by norm_num⟩, p := 1080281, hp := Block84224.hp1080281, r := 451322, t := 567140, hrt := by decide, hc1 := Block84224.hc11080281, hpExp := Block84224.hpExp1080281, ht := by decide },
  { original := ⟨84272, by norm_num⟩, p := 1080307, hp := Block84224.hp1080307, r := 508894, t := 97981, hrt := by decide, hc1 := Block84224.hc11080307, hpExp := Block84224.hpExp1080307, ht := by decide },
  { original := ⟨84273, by norm_num⟩, p := 1080329, hp := Block84224.hp1080329, r := 216769, t := 284450, hrt := by decide, hc1 := Block84224.hc11080329, hpExp := Block84224.hpExp1080329, ht := by decide },
  { original := ⟨84274, by norm_num⟩, p := 1080341, hp := Block84224.hp1080341, r := 90149, t := 1024485, hrt := by decide, hc1 := Block84224.hc11080341, hpExp := Block84224.hpExp1080341, ht := by decide },
  { original := ⟨84275, by norm_num⟩, p := 1080347, hp := Block84224.hp1080347, r := 101893, t := 958885, hrt := by decide, hc1 := Block84224.hc11080347, hpExp := Block84224.hpExp1080347, ht := by decide },
  { original := ⟨84276, by norm_num⟩, p := 1080347, hp := Block84224.hp1080347, r := 144648, t := 70151, hrt := by decide, hc1 := Block84224.hc11080347, hpExp := Block84224.hpExp1080347, ht := by decide },
  { original := ⟨84277, by norm_num⟩, p := 1080347, hp := Block84224.hp1080347, r := 381087, t := 51311, hrt := by decide, hc1 := Block84224.hc11080347, hpExp := Block84224.hpExp1080347, ht := by decide },
  { original := ⟨84278, by norm_num⟩, p := 1080433, hp := Block84224.hp1080433, r := 643563, t := 184010, hrt := by decide, hc1 := Block84224.hc11080433, hpExp := Block84224.hpExp1080433, ht := by decide },
  { original := ⟨84279, by norm_num⟩, p := 1080439, hp := Block84224.hp1080439, r := 556008, t := 601026, hrt := by decide, hc1 := Block84224.hc11080439, hpExp := Block84224.hpExp1080439, ht := by decide },
  { original := ⟨84280, by norm_num⟩, p := 1080439, hp := Block84224.hp1080439, r := 744327, t := 688205, hrt := by decide, hc1 := Block84224.hc11080439, hpExp := Block84224.hpExp1080439, ht := by decide },
  { original := ⟨84281, by norm_num⟩, p := 1080439, hp := Block84224.hp1080439, r := 798420, t := 871647, hrt := by decide, hc1 := Block84224.hc11080439, hpExp := Block84224.hpExp1080439, ht := by decide },
  { original := ⟨84282, by norm_num⟩, p := 1080449, hp := Block84224.hp1080449, r := 378636, t := 208393, hrt := by decide, hc1 := Block84224.hc11080449, hpExp := Block84224.hpExp1080449, ht := by decide },
  { original := ⟨84283, by norm_num⟩, p := 1080451, hp := Block84224.hp1080451, r := 100876, t := 57906, hrt := by decide, hc1 := Block84224.hc11080451, hpExp := Block84224.hpExp1080451, ht := by decide },
  { original := ⟨84284, by norm_num⟩, p := 1080463, hp := Block84224.hp1080463, r := 482723, t := 254736, hrt := by decide, hc1 := Block84224.hc11080463, hpExp := Block84224.hpExp1080463, ht := by decide },
  { original := ⟨84285, by norm_num⟩, p := 1080479, hp := Block84224.hp1080479, r := 184666, t := 1080284, hrt := by decide, hc1 := Block84224.hc11080479, hpExp := Block84224.hpExp1080479, ht := by decide },
  { original := ⟨84286, by norm_num⟩, p := 1080491, hp := Block84224.hp1080491, r := 147706, t := 508678, hrt := by decide, hc1 := Block84224.hc11080491, hpExp := Block84224.hpExp1080491, ht := by decide },
  { original := ⟨84287, by norm_num⟩, p := 1080553, hp := Block84224.hp1080553, r := 420743, t := 659499, hrt := by decide, hc1 := Block84224.hc11080553, hpExp := Block84224.hpExp1080553, ht := by decide },
  { original := ⟨84288, by norm_num⟩, p := 1080557, hp := Block84224.hp1080557, r := 836617, t := 791516, hrt := by decide, hc1 := Block84224.hc11080557, hpExp := Block84224.hpExp1080557, ht := by decide },
  { original := ⟨84289, by norm_num⟩, p := 1080559, hp := Block84224.hp1080559, r := 138275, t := 52228, hrt := by decide, hc1 := Block84224.hc11080559, hpExp := Block84224.hpExp1080559, ht := by decide },
  { original := ⟨84290, by norm_num⟩, p := 1080589, hp := Block84224.hp1080589, r := 199529, t := 726175, hrt := by decide, hc1 := Block84224.hc11080589, hpExp := Block84224.hpExp1080589, ht := by decide },
  { original := ⟨84291, by norm_num⟩, p := 1080589, hp := Block84224.hp1080589, r := 300746, t := 989792, hrt := by decide, hc1 := Block84224.hc11080589, hpExp := Block84224.hpExp1080589, ht := by decide },
  { original := ⟨84292, by norm_num⟩, p := 1080589, hp := Block84224.hp1080589, r := 521449, t := 445211, hrt := by decide, hc1 := Block84224.hc11080589, hpExp := Block84224.hpExp1080589, ht := by decide },
  { original := ⟨84293, by norm_num⟩, p := 1080613, hp := Block84224.hp1080613, r := 647791, t := 376297, hrt := by decide, hc1 := Block84224.hc11080613, hpExp := Block84224.hpExp1080613, ht := by decide },
  { original := ⟨84294, by norm_num⟩, p := 1080649, hp := Block84224.hp1080649, r := 925672, t := 367417, hrt := by decide, hc1 := Block84224.hc11080649, hpExp := Block84224.hpExp1080649, ht := by decide },
  { original := ⟨84295, by norm_num⟩, p := 1080749, hp := Block84224.hp1080749, r := 912501, t := 879033, hrt := by decide, hc1 := Block84224.hc11080749, hpExp := Block84224.hpExp1080749, ht := by decide },
  { original := ⟨84296, by norm_num⟩, p := 1080757, hp := Block84224.hp1080757, r := 9488, t := 415763, hrt := by decide, hc1 := Block84224.hc11080757, hpExp := Block84224.hpExp1080757, ht := by decide },
  { original := ⟨84297, by norm_num⟩, p := 1080757, hp := Block84224.hp1080757, r := 263523, t := 919920, hrt := by decide, hc1 := Block84224.hc11080757, hpExp := Block84224.hpExp1080757, ht := by decide },
  { original := ⟨84298, by norm_num⟩, p := 1080757, hp := Block84224.hp1080757, r := 266936, t := 825831, hrt := by decide, hc1 := Block84224.hc11080757, hpExp := Block84224.hpExp1080757, ht := by decide },
  { original := ⟨84299, by norm_num⟩, p := 1080763, hp := Block84224.hp1080763, r := 658761, t := 1010328, hrt := by decide, hc1 := Block84224.hc11080763, hpExp := Block84224.hpExp1080763, ht := by decide },
  { original := ⟨84300, by norm_num⟩, p := 1080767, hp := Block84224.hp1080767, r := 376166, t := 489543, hrt := by decide, hc1 := Block84224.hc11080767, hpExp := Block84224.hpExp1080767, ht := by decide },
  { original := ⟨84301, by norm_num⟩, p := 1080767, hp := Block84224.hp1080767, r := 396843, t := 627540, hrt := by decide, hc1 := Block84224.hc11080767, hpExp := Block84224.hpExp1080767, ht := by decide },
  { original := ⟨84302, by norm_num⟩, p := 1080767, hp := Block84224.hp1080767, r := 982187, t := 1044451, hrt := by decide, hc1 := Block84224.hc11080767, hpExp := Block84224.hpExp1080767, ht := by decide },
  { original := ⟨84303, by norm_num⟩, p := 1080773, hp := Block84224.hp1080773, r := 206024, t := 625402, hrt := by decide, hc1 := Block84224.hc11080773, hpExp := Block84224.hpExp1080773, ht := by decide },
  { original := ⟨84304, by norm_num⟩, p := 1080791, hp := Block84224.hp1080791, r := 990448, t := 987224, hrt := by decide, hc1 := Block84224.hc11080791, hpExp := Block84224.hpExp1080791, ht := by decide },
  { original := ⟨84305, by norm_num⟩, p := 1080797, hp := Block84224.hp1080797, r := 732026, t := 1045248, hrt := by decide, hc1 := Block84224.hc11080797, hpExp := Block84224.hpExp1080797, ht := by decide },
  { original := ⟨84306, by norm_num⟩, p := 1080803, hp := Block84224.hp1080803, r := 1070012, t := 1004405, hrt := by decide, hc1 := Block84224.hc11080803, hpExp := Block84224.hpExp1080803, ht := by decide },
  { original := ⟨84307, by norm_num⟩, p := 1080841, hp := Block84224.hp1080841, r := 1047407, t := 1393, hrt := by decide, hc1 := Block84224.hc11080841, hpExp := Block84224.hpExp1080841, ht := by decide },
  { original := ⟨84308, by norm_num⟩, p := 1080847, hp := Block84224.hp1080847, r := 398116, t := 6517, hrt := by decide, hc1 := Block84224.hc11080847, hpExp := Block84224.hpExp1080847, ht := by decide },
  { original := ⟨84309, by norm_num⟩, p := 1080901, hp := Block84224.hp1080901, r := 92364, t := 179773, hrt := by decide, hc1 := Block84224.hc11080901, hpExp := Block84224.hpExp1080901, ht := by decide },
  { original := ⟨84310, by norm_num⟩, p := 1080901, hp := Block84224.hp1080901, r := 790510, t := 64910, hrt := by decide, hc1 := Block84224.hc11080901, hpExp := Block84224.hpExp1080901, ht := by decide },
  { original := ⟨84311, by norm_num⟩, p := 1080901, hp := Block84224.hp1080901, r := 828611, t := 836218, hrt := by decide, hc1 := Block84224.hc11080901, hpExp := Block84224.hpExp1080901, ht := by decide },
  { original := ⟨84312, by norm_num⟩, p := 1080913, hp := Block84224.hp1080913, r := 413989, t := 770590, hrt := by decide, hc1 := Block84224.hc11080913, hpExp := Block84224.hpExp1080913, ht := by decide },
  { original := ⟨84313, by norm_num⟩, p := 1080941, hp := Block84224.hp1080941, r := 425580, t := 875238, hrt := by decide, hc1 := Block84224.hc11080941, hpExp := Block84224.hpExp1080941, ht := by decide },
  { original := ⟨84314, by norm_num⟩, p := 1080971, hp := Block84224.hp1080971, r := 447517, t := 661025, hrt := by decide, hc1 := Block84224.hc11080971, hpExp := Block84224.hpExp1080971, ht := by decide },
  { original := ⟨84315, by norm_num⟩, p := 1080973, hp := Block84224.hp1080973, r := 86450, t := 1059884, hrt := by decide, hc1 := Block84224.hc11080973, hpExp := Block84224.hpExp1080973, ht := by decide },
  { original := ⟨84316, by norm_num⟩, p := 1080973, hp := Block84224.hp1080973, r := 374802, t := 557296, hrt := by decide, hc1 := Block84224.hc11080973, hpExp := Block84224.hpExp1080973, ht := by decide },
  { original := ⟨84317, by norm_num⟩, p := 1080973, hp := Block84224.hp1080973, r := 874639, t := 544766, hrt := by decide, hc1 := Block84224.hc11080973, hpExp := Block84224.hpExp1080973, ht := by decide },
  { original := ⟨84318, by norm_num⟩, p := 1081027, hp := Block84224.hp1081027, r := 67686, t := 535788, hrt := by decide, hc1 := Block84224.hc11081027, hpExp := Block84224.hpExp1081027, ht := by decide },
  { original := ⟨84319, by norm_num⟩, p := 1081037, hp := Block84224.hp1081037, r := 925662, t := 453825, hrt := by decide, hc1 := Block84224.hc11081037, hpExp := Block84224.hpExp1081037, ht := by decide },
  { original := ⟨84320, by norm_num⟩, p := 1081051, hp := Block84224.hp1081051, r := 297061, t := 944075, hrt := by decide, hc1 := Block84224.hc11081051, hpExp := Block84224.hpExp1081051, ht := by decide },
  { original := ⟨84321, by norm_num⟩, p := 1081061, hp := Block84224.hp1081061, r := 310041, t := 1058477, hrt := by decide, hc1 := Block84224.hc11081061, hpExp := Block84224.hpExp1081061, ht := by decide },
  { original := ⟨84322, by norm_num⟩, p := 1081079, hp := Block84224.hp1081079, r := 283183, t := 1041138, hrt := by decide, hc1 := Block84224.hc11081079, hpExp := Block84224.hpExp1081079, ht := by decide },
  { original := ⟨84323, by norm_num⟩, p := 1081097, hp := Block84224.hp1081097, r := 382752, t := 662321, hrt := by decide, hc1 := Block84224.hc11081097, hpExp := Block84224.hpExp1081097, ht := by decide },
  { original := ⟨84324, by norm_num⟩, p := 1081099, hp := Block84224.hp1081099, r := 934430, t := 1025047, hrt := by decide, hc1 := Block84224.hc11081099, hpExp := Block84224.hpExp1081099, ht := by decide },
  { original := ⟨84325, by norm_num⟩, p := 1081121, hp := Block84224.hp1081121, r := 168483, t := 525191, hrt := by decide, hc1 := Block84224.hc11081121, hpExp := Block84224.hpExp1081121, ht := by decide },
  { original := ⟨84326, by norm_num⟩, p := 1081121, hp := Block84224.hp1081121, r := 973706, t := 139222, hrt := by decide, hc1 := Block84224.hc11081121, hpExp := Block84224.hpExp1081121, ht := by decide },
  { original := ⟨84327, by norm_num⟩, p := 1081121, hp := Block84224.hp1081121, r := 1019664, t := 416708, hrt := by decide, hc1 := Block84224.hc11081121, hpExp := Block84224.hpExp1081121, ht := by decide },
  { original := ⟨84328, by norm_num⟩, p := 1081123, hp := Block84224.hp1081123, r := 45799, t := 169937, hrt := by decide, hc1 := Block84224.hc11081123, hpExp := Block84224.hpExp1081123, ht := by decide },
  { original := ⟨84329, by norm_num⟩, p := 1081123, hp := Block84224.hp1081123, r := 401935, t := 1015087, hrt := by decide, hc1 := Block84224.hc11081123, hpExp := Block84224.hpExp1081123, ht := by decide },
  { original := ⟨84330, by norm_num⟩, p := 1081123, hp := Block84224.hp1081123, r := 944392, t := 977222, hrt := by decide, hc1 := Block84224.hc11081123, hpExp := Block84224.hpExp1081123, ht := by decide },
  { original := ⟨84331, by norm_num⟩, p := 1081127, hp := Block84224.hp1081127, r := 644260, t := 260272, hrt := by decide, hc1 := Block84224.hc11081127, hpExp := Block84224.hpExp1081127, ht := by decide },
  { original := ⟨84332, by norm_num⟩, p := 1081133, hp := Block84224.hp1081133, r := 862169, t := 226885, hrt := by decide, hc1 := Block84224.hc11081133, hpExp := Block84224.hpExp1081133, ht := by decide },
  { original := ⟨84333, by norm_num⟩, p := 1081133, hp := Block84224.hp1081133, r := 1048960, t := 810793, hrt := by decide, hc1 := Block84224.hc11081133, hpExp := Block84224.hpExp1081133, ht := by decide },
  { original := ⟨84334, by norm_num⟩, p := 1081133, hp := Block84224.hp1081133, r := 1058200, t := 43455, hrt := by decide, hc1 := Block84224.hc11081133, hpExp := Block84224.hpExp1081133, ht := by decide },
  { original := ⟨84335, by norm_num⟩, p := 1081139, hp := Block84224.hp1081139, r := 350415, t := 355838, hrt := by decide, hc1 := Block84224.hc11081139, hpExp := Block84224.hpExp1081139, ht := by decide },
  { original := ⟨84336, by norm_num⟩, p := 1081139, hp := Block84224.hp1081139, r := 400276, t := 189047, hrt := by decide, hc1 := Block84224.hc11081139, hpExp := Block84224.hpExp1081139, ht := by decide },
  { original := ⟨84337, by norm_num⟩, p := 1081139, hp := Block84224.hp1081139, r := 922804, t := 536254, hrt := by decide, hc1 := Block84224.hc11081139, hpExp := Block84224.hpExp1081139, ht := by decide },
  { original := ⟨84338, by norm_num⟩, p := 1081153, hp := Block84224.hp1081153, r := 133423, t := 131894, hrt := by decide, hc1 := Block84224.hc11081153, hpExp := Block84224.hpExp1081153, ht := by decide },
  { original := ⟨84339, by norm_num⟩, p := 1081153, hp := Block84224.hp1081153, r := 813100, t := 216280, hrt := by decide, hc1 := Block84224.hc11081153, hpExp := Block84224.hpExp1081153, ht := by decide },
  { original := ⟨84340, by norm_num⟩, p := 1081153, hp := Block84224.hp1081153, r := 1076959, t := 732979, hrt := by decide, hc1 := Block84224.hc11081153, hpExp := Block84224.hpExp1081153, ht := by decide },
  { original := ⟨84341, by norm_num⟩, p := 1081163, hp := Block84224.hp1081163, r := 884509, t := 718710, hrt := by decide, hc1 := Block84224.hc11081163, hpExp := Block84224.hpExp1081163, ht := by decide },
  { original := ⟨84342, by norm_num⟩, p := 1081229, hp := Block84224.hp1081229, r := 321981, t := 857153, hrt := by decide, hc1 := Block84224.hc11081229, hpExp := Block84224.hpExp1081229, ht := by decide },
  { original := ⟨84343, by norm_num⟩, p := 1081231, hp := Block84224.hp1081231, r := 236848, t := 799430, hrt := by decide, hc1 := Block84224.hc11081231, hpExp := Block84224.hpExp1081231, ht := by decide },
  { original := ⟨84344, by norm_num⟩, p := 1081231, hp := Block84224.hp1081231, r := 443873, t := 1080367, hrt := by decide, hc1 := Block84224.hc11081231, hpExp := Block84224.hpExp1081231, ht := by decide },
  { original := ⟨84345, by norm_num⟩, p := 1081231, hp := Block84224.hp1081231, r := 743190, t := 282665, hrt := by decide, hc1 := Block84224.hc11081231, hpExp := Block84224.hpExp1081231, ht := by decide },
  { original := ⟨84346, by norm_num⟩, p := 1081237, hp := Block84224.hp1081237, r := 161858, t := 70121, hrt := by decide, hc1 := Block84224.hc11081237, hpExp := Block84224.hpExp1081237, ht := by decide },
  { original := ⟨84347, by norm_num⟩, p := 1081247, hp := Block84224.hp1081247, r := 512743, t := 415213, hrt := by decide, hc1 := Block84224.hc11081247, hpExp := Block84224.hpExp1081247, ht := by decide },
  { original := ⟨84348, by norm_num⟩, p := 1081279, hp := Block84224.hp1081279, r := 33885, t := 566750, hrt := by decide, hc1 := Block84224.hc11081279, hpExp := Block84224.hpExp1081279, ht := by decide },
  { original := ⟨84349, by norm_num⟩, p := 1081303, hp := Block84224.hp1081303, r := 27639, t := 905657, hrt := by decide, hc1 := Block84224.hc11081303, hpExp := Block84224.hpExp1081303, ht := by decide },
  { original := ⟨84350, by norm_num⟩, p := 1081303, hp := Block84224.hp1081303, r := 501855, t := 1064030, hrt := by decide, hc1 := Block84224.hc11081303, hpExp := Block84224.hpExp1081303, ht := by decide },
  { original := ⟨84351, by norm_num⟩, p := 1081303, hp := Block84224.hp1081303, r := 836220, t := 192919, hrt := by decide, hc1 := Block84224.hc11081303, hpExp := Block84224.hpExp1081303, ht := by decide },
  { original := ⟨84352, by norm_num⟩, p := 1081307, hp := Block84224.hp1081307, r := 219553, t := 257911, hrt := by decide, hc1 := Block84224.hc11081307, hpExp := Block84224.hpExp1081307, ht := by decide },
  { original := ⟨84353, by norm_num⟩, p := 1081307, hp := Block84224.hp1081307, r := 439927, t := 711141, hrt := by decide, hc1 := Block84224.hc11081307, hpExp := Block84224.hpExp1081307, ht := by decide },
  { original := ⟨84354, by norm_num⟩, p := 1081307, hp := Block84224.hp1081307, r := 968895, t := 112255, hrt := by decide, hc1 := Block84224.hc11081307, hpExp := Block84224.hpExp1081307, ht := by decide },
  { original := ⟨84355, by norm_num⟩, p := 1081337, hp := Block84224.hp1081337, r := 727377, t := 40817, hrt := by decide, hc1 := Block84224.hc11081337, hpExp := Block84224.hpExp1081337, ht := by decide },
  { original := ⟨84356, by norm_num⟩, p := 1081351, hp := Block84224.hp1081351, r := 573766, t := 796374, hrt := by decide, hc1 := Block84224.hc11081351, hpExp := Block84224.hpExp1081351, ht := by decide },
  { original := ⟨84357, by norm_num⟩, p := 1081361, hp := Block84224.hp1081361, r := 1077135, t := 134630, hrt := by decide, hc1 := Block84224.hc11081361, hpExp := Block84224.hpExp1081361, ht := by decide },
  { original := ⟨84358, by norm_num⟩, p := 1081369, hp := Block84224.hp1081369, r := 194822, t := 703177, hrt := by decide, hc1 := Block84224.hc11081369, hpExp := Block84224.hpExp1081369, ht := by decide },
  { original := ⟨84359, by norm_num⟩, p := 1081369, hp := Block84224.hp1081369, r := 605292, t := 718356, hrt := by decide, hc1 := Block84224.hc11081369, hpExp := Block84224.hpExp1081369, ht := by decide },
  { original := ⟨84360, by norm_num⟩, p := 1081369, hp := Block84224.hp1081369, r := 758753, t := 741205, hrt := by decide, hc1 := Block84224.hc11081369, hpExp := Block84224.hpExp1081369, ht := by decide },
  { original := ⟨84361, by norm_num⟩, p := 1081417, hp := Block84224.hp1081417, r := 297971, t := 565336, hrt := by decide, hc1 := Block84224.hc11081417, hpExp := Block84224.hpExp1081417, ht := by decide },
  { original := ⟨84362, by norm_num⟩, p := 1081417, hp := Block84224.hp1081417, r := 399923, t := 969548, hrt := by decide, hc1 := Block84224.hc11081417, hpExp := Block84224.hpExp1081417, ht := by decide },
  { original := ⟨84363, by norm_num⟩, p := 1081417, hp := Block84224.hp1081417, r := 572333, t := 627950, hrt := by decide, hc1 := Block84224.hc11081417, hpExp := Block84224.hpExp1081417, ht := by decide },
  { original := ⟨84364, by norm_num⟩, p := 1081429, hp := Block84224.hp1081429, r := 67773, t := 238592, hrt := by decide, hc1 := Block84224.hc11081429, hpExp := Block84224.hpExp1081429, ht := by decide },
  { original := ⟨84365, by norm_num⟩, p := 1081429, hp := Block84224.hp1081429, r := 297315, t := 994429, hrt := by decide, hc1 := Block84224.hc11081429, hpExp := Block84224.hpExp1081429, ht := by decide },
  { original := ⟨84366, by norm_num⟩, p := 1081429, hp := Block84224.hp1081429, r := 639761, t := 929837, hrt := by decide, hc1 := Block84224.hc11081429, hpExp := Block84224.hpExp1081429, ht := by decide },
  { original := ⟨84367, by norm_num⟩, p := 1081441, hp := Block84224.hp1081441, r := 726739, t := 909781, hrt := by decide, hc1 := Block84224.hc11081441, hpExp := Block84224.hpExp1081441, ht := by decide },
  { original := ⟨84368, by norm_num⟩, p := 1081441, hp := Block84224.hp1081441, r := 885882, t := 73305, hrt := by decide, hc1 := Block84224.hc11081441, hpExp := Block84224.hpExp1081441, ht := by decide },
  { original := ⟨84369, by norm_num⟩, p := 1081441, hp := Block84224.hp1081441, r := 1028835, t := 98355, hrt := by decide, hc1 := Block84224.hc11081441, hpExp := Block84224.hpExp1081441, ht := by decide },
  { original := ⟨84370, by norm_num⟩, p := 1081501, hp := Block84224.hp1081501, r := 838487, t := 503360, hrt := by decide, hc1 := Block84224.hc11081501, hpExp := Block84224.hpExp1081501, ht := by decide },
  { original := ⟨84371, by norm_num⟩, p := 1081541, hp := Block84224.hp1081541, r := 987386, t := 654603, hrt := by decide, hc1 := Block84224.hc11081541, hpExp := Block84224.hpExp1081541, ht := by decide },
  { original := ⟨84372, by norm_num⟩, p := 1081637, hp := Block84224.hp1081637, r := 93680, t := 444331, hrt := by decide, hc1 := Block84224.hc11081637, hpExp := Block84224.hpExp1081637, ht := by decide },
  { original := ⟨84373, by norm_num⟩, p := 1081687, hp := Block84224.hp1081687, r := 511341, t := 606627, hrt := by decide, hc1 := Block84224.hc11081687, hpExp := Block84224.hpExp1081687, ht := by decide },
  { original := ⟨84374, by norm_num⟩, p := 1081723, hp := Block84224.hp1081723, r := 69722, t := 871838, hrt := by decide, hc1 := Block84224.hc11081723, hpExp := Block84224.hpExp1081723, ht := by decide },
  { original := ⟨84375, by norm_num⟩, p := 1081741, hp := Block84224.hp1081741, r := 362675, t := 426494, hrt := by decide, hc1 := Block84224.hc11081741, hpExp := Block84224.hpExp1081741, ht := by decide },
  { original := ⟨84376, by norm_num⟩, p := 1081757, hp := Block84224.hp1081757, r := 27097, t := 580821, hrt := by decide, hc1 := Block84224.hc11081757, hpExp := Block84224.hpExp1081757, ht := by decide },
  { original := ⟨84377, by norm_num⟩, p := 1081757, hp := Block84224.hp1081757, r := 260277, t := 678433, hrt := by decide, hc1 := Block84224.hc11081757, hpExp := Block84224.hpExp1081757, ht := by decide },
  { original := ⟨84378, by norm_num⟩, p := 1081757, hp := Block84224.hp1081757, r := 484875, t := 904260, hrt := by decide, hc1 := Block84224.hc11081757, hpExp := Block84224.hpExp1081757, ht := by decide },
  { original := ⟨84379, by norm_num⟩, p := 1081763, hp := Block84224.hp1081763, r := 67336, t := 467385, hrt := by decide, hc1 := Block84224.hc11081763, hpExp := Block84224.hpExp1081763, ht := by decide },
  { original := ⟨84380, by norm_num⟩, p := 1081763, hp := Block84224.hp1081763, r := 161848, t := 675635, hrt := by decide, hc1 := Block84224.hc11081763, hpExp := Block84224.hpExp1081763, ht := by decide },
  { original := ⟨84381, by norm_num⟩, p := 1081763, hp := Block84224.hp1081763, r := 405092, t := 1020506, hrt := by decide, hc1 := Block84224.hc11081763, hpExp := Block84224.hpExp1081763, ht := by decide },
  { original := ⟨84382, by norm_num⟩, p := 1081771, hp := Block84224.hp1081771, r := 263336, t := 29389, hrt := by decide, hc1 := Block84224.hc11081771, hpExp := Block84224.hpExp1081771, ht := by decide },
  { original := ⟨84383, by norm_num⟩, p := 1081781, hp := Block84224.hp1081781, r := 389371, t := 609919, hrt := by decide, hc1 := Block84224.hc11081781, hpExp := Block84224.hpExp1081781, ht := by decide },
  { original := ⟨84384, by norm_num⟩, p := 1081789, hp := Block84224.hp1081789, r := 379061, t := 929905, hrt := by decide, hc1 := Block84224.hc11081789, hpExp := Block84224.hpExp1081789, ht := by decide },
  { original := ⟨84385, by norm_num⟩, p := 1081793, hp := Block84224.hp1081793, r := 358806, t := 151170, hrt := by decide, hc1 := Block84224.hc11081793, hpExp := Block84224.hpExp1081793, ht := by decide },
  { original := ⟨84386, by norm_num⟩, p := 1081813, hp := Block84224.hp1081813, r := 960146, t := 977407, hrt := by decide, hc1 := Block84224.hc11081813, hpExp := Block84224.hpExp1081813, ht := by decide },
  { original := ⟨84387, by norm_num⟩, p := 1081823, hp := Block84224.hp1081823, r := 750414, t := 914854, hrt := by decide, hc1 := Block84224.hc11081823, hpExp := Block84224.hpExp1081823, ht := by decide },
  { original := ⟨84388, by norm_num⟩, p := 1081853, hp := Block84224.hp1081853, r := 206993, t := 991116, hrt := by decide, hc1 := Block84224.hc11081853, hpExp := Block84224.hpExp1081853, ht := by decide },
  { original := ⟨84389, by norm_num⟩, p := 1081859, hp := Block84224.hp1081859, r := 28514, t := 637862, hrt := by decide, hc1 := Block84224.hc11081859, hpExp := Block84224.hpExp1081859, ht := by decide },
  { original := ⟨84390, by norm_num⟩, p := 1081859, hp := Block84224.hp1081859, r := 272335, t := 437392, hrt := by decide, hc1 := Block84224.hc11081859, hpExp := Block84224.hpExp1081859, ht := by decide },
  { original := ⟨84391, by norm_num⟩, p := 1081859, hp := Block84224.hp1081859, r := 645103, t := 6605, hrt := by decide, hc1 := Block84224.hc11081859, hpExp := Block84224.hpExp1081859, ht := by decide },
  { original := ⟨84392, by norm_num⟩, p := 1081891, hp := Block84224.hp1081891, r := 744001, t := 831691, hrt := by decide, hc1 := Block84224.hc11081891, hpExp := Block84224.hpExp1081891, ht := by decide },
  { original := ⟨84393, by norm_num⟩, p := 1081907, hp := Block84224.hp1081907, r := 962225, t := 746117, hrt := by decide, hc1 := Block84224.hc11081907, hpExp := Block84224.hpExp1081907, ht := by decide },
  { original := ⟨84394, by norm_num⟩, p := 1081919, hp := Block84224.hp1081919, r := 191425, t := 869708, hrt := by decide, hc1 := Block84224.hc11081919, hpExp := Block84224.hpExp1081919, ht := by decide },
  { original := ⟨84395, by norm_num⟩, p := 1082017, hp := Block84224.hp1082017, r := 517244, t := 400079, hrt := by decide, hc1 := Block84224.hc11082017, hpExp := Block84224.hpExp1082017, ht := by decide },
  { original := ⟨84396, by norm_num⟩, p := 1082017, hp := Block84224.hp1082017, r := 535147, t := 550168, hrt := by decide, hc1 := Block84224.hc11082017, hpExp := Block84224.hpExp1082017, ht := by decide },
  { original := ⟨84397, by norm_num⟩, p := 1082017, hp := Block84224.hp1082017, r := 1069557, t := 131770, hrt := by decide, hc1 := Block84224.hc11082017, hpExp := Block84224.hpExp1082017, ht := by decide },
  { original := ⟨84398, by norm_num⟩, p := 1082023, hp := Block84224.hp1082023, r := 267435, t := 430991, hrt := by decide, hc1 := Block84224.hc11082023, hpExp := Block84224.hpExp1082023, ht := by decide },
  { original := ⟨84399, by norm_num⟩, p := 1082047, hp := Block84224.hp1082047, r := 530293, t := 402218, hrt := by decide, hc1 := Block84224.hc11082047, hpExp := Block84224.hpExp1082047, ht := by decide },
  { original := ⟨84400, by norm_num⟩, p := 1082047, hp := Block84224.hp1082047, r := 681720, t := 932178, hrt := by decide, hc1 := Block84224.hc11082047, hpExp := Block84224.hpExp1082047, ht := by decide },
  { original := ⟨84401, by norm_num⟩, p := 1082047, hp := Block84224.hp1082047, r := 1000271, t := 829698, hrt := by decide, hc1 := Block84224.hc11082047, hpExp := Block84224.hpExp1082047, ht := by decide },
  { original := ⟨84402, by norm_num⟩, p := 1082099, hp := Block84224.hp1082099, r := 479182, t := 643025, hrt := by decide, hc1 := Block84224.hc11082099, hpExp := Block84224.hpExp1082099, ht := by decide },
  { original := ⟨84403, by norm_num⟩, p := 1082129, hp := Block84224.hp1082129, r := 839790, t := 533419, hrt := by decide, hc1 := Block84224.hc11082129, hpExp := Block84224.hpExp1082129, ht := by decide },
  { original := ⟨84404, by norm_num⟩, p := 1082149, hp := Block84224.hp1082149, r := 176794, t := 993542, hrt := by decide, hc1 := Block84224.hc11082149, hpExp := Block84224.hpExp1082149, ht := by decide },
  { original := ⟨84405, by norm_num⟩, p := 1082153, hp := Block84224.hp1082153, r := 1029008, t := 348485, hrt := by decide, hc1 := Block84224.hc11082153, hpExp := Block84224.hpExp1082153, ht := by decide },
  { original := ⟨84406, by norm_num⟩, p := 1082161, hp := Block84224.hp1082161, r := 267243, t := 685064, hrt := by decide, hc1 := Block84224.hc11082161, hpExp := Block84224.hpExp1082161, ht := by decide },
  { original := ⟨84407, by norm_num⟩, p := 1082171, hp := Block84224.hp1082171, r := 300598, t := 871698, hrt := by decide, hc1 := Block84224.hc11082171, hpExp := Block84224.hpExp1082171, ht := by decide },
  { original := ⟨84408, by norm_num⟩, p := 1082177, hp := Block84224.hp1082177, r := 376916, t := 216993, hrt := by decide, hc1 := Block84224.hc11082177, hpExp := Block84224.hpExp1082177, ht := by decide },
  { original := ⟨84409, by norm_num⟩, p := 1082189, hp := Block84224.hp1082189, r := 63930, t := 262150, hrt := by decide, hc1 := Block84224.hc11082189, hpExp := Block84224.hpExp1082189, ht := by decide },
  { original := ⟨84410, by norm_num⟩, p := 1082189, hp := Block84224.hp1082189, r := 161741, t := 601492, hrt := by decide, hc1 := Block84224.hc11082189, hpExp := Block84224.hpExp1082189, ht := by decide },
  { original := ⟨84411, by norm_num⟩, p := 1082189, hp := Block84224.hp1082189, r := 594995, t := 218547, hrt := by decide, hc1 := Block84224.hc11082189, hpExp := Block84224.hpExp1082189, ht := by decide },
  { original := ⟨84412, by norm_num⟩, p := 1082197, hp := Block84224.hp1082197, r := 655626, t := 267249, hrt := by decide, hc1 := Block84224.hc11082197, hpExp := Block84224.hpExp1082197, ht := by decide },
  { original := ⟨84413, by norm_num⟩, p := 1082231, hp := Block84224.hp1082231, r := 248149, t := 1027548, hrt := by decide, hc1 := Block84224.hc11082231, hpExp := Block84224.hpExp1082231, ht := by decide },
  { original := ⟨84414, by norm_num⟩, p := 1082233, hp := Block84224.hp1082233, r := 543602, t := 117365, hrt := by decide, hc1 := Block84224.hc11082233, hpExp := Block84224.hpExp1082233, ht := by decide },
  { original := ⟨84415, by norm_num⟩, p := 1082317, hp := Block84224.hp1082317, r := 38922, t := 948201, hrt := by decide, hc1 := Block84224.hc11082317, hpExp := Block84224.hpExp1082317, ht := by decide },
  { original := ⟨84416, by norm_num⟩, p := 1082317, hp := Block84224.hp1082317, r := 298971, t := 514375, hrt := by decide, hc1 := Block84224.hc11082317, hpExp := Block84224.hpExp1082317, ht := by decide },
  { original := ⟨84417, by norm_num⟩, p := 1082317, hp := Block84224.hp1082317, r := 905951, t := 702058, hrt := by decide, hc1 := Block84224.hc11082317, hpExp := Block84224.hpExp1082317, ht := by decide },
  { original := ⟨84418, by norm_num⟩, p := 1082351, hp := Block84224.hp1082351, r := 595205, t := 807842, hrt := by decide, hc1 := Block84224.hc11082351, hpExp := Block84224.hpExp1082351, ht := by decide },
  { original := ⟨84419, by norm_num⟩, p := 1082369, hp := Block84224.hp1082369, r := 480339, t := 38672, hrt := by decide, hc1 := Block84224.hc11082369, hpExp := Block84224.hpExp1082369, ht := by decide },
  { original := ⟨84420, by norm_num⟩, p := 1082369, hp := Block84224.hp1082369, r := 607222, t := 920100, hrt := by decide, hc1 := Block84224.hc11082369, hpExp := Block84224.hpExp1082369, ht := by decide },
  { original := ⟨84421, by norm_num⟩, p := 1082369, hp := Block84224.hp1082369, r := 702858, t := 123597, hrt := by decide, hc1 := Block84224.hc11082369, hpExp := Block84224.hpExp1082369, ht := by decide },
  { original := ⟨84422, by norm_num⟩, p := 1082377, hp := Block84224.hp1082377, r := 33055, t := 677806, hrt := by decide, hc1 := Block84224.hc11082377, hpExp := Block84224.hpExp1082377, ht := by decide },
  { original := ⟨84423, by norm_num⟩, p := 1082387, hp := Block84224.hp1082387, r := 920763, t := 984979, hrt := by decide, hc1 := Block84224.hc11082387, hpExp := Block84224.hpExp1082387, ht := by decide },
  { original := ⟨84424, by norm_num⟩, p := 1082399, hp := Block84224.hp1082399, r := 356520, t := 877536, hrt := by decide, hc1 := Block84224.hc11082399, hpExp := Block84224.hpExp1082399, ht := by decide },
  { original := ⟨84425, by norm_num⟩, p := 1082429, hp := Block84224.hp1082429, r := 260604, t := 45873, hrt := by decide, hc1 := Block84224.hc11082429, hpExp := Block84224.hpExp1082429, ht := by decide },
  { original := ⟨84426, by norm_num⟩, p := 1082491, hp := Block84224.hp1082491, r := 40136, t := 340232, hrt := by decide, hc1 := Block84224.hc11082491, hpExp := Block84224.hpExp1082491, ht := by decide },
  { original := ⟨84427, by norm_num⟩, p := 1082491, hp := Block84224.hp1082491, r := 74305, t := 927298, hrt := by decide, hc1 := Block84224.hc11082491, hpExp := Block84224.hpExp1082491, ht := by decide },
  { original := ⟨84428, by norm_num⟩, p := 1082491, hp := Block84224.hp1082491, r := 578877, t := 897452, hrt := by decide, hc1 := Block84224.hc11082491, hpExp := Block84224.hpExp1082491, ht := by decide },
  { original := ⟨84429, by norm_num⟩, p := 1082527, hp := Block84224.hp1082527, r := 919708, t := 274016, hrt := by decide, hc1 := Block84224.hc11082527, hpExp := Block84224.hpExp1082527, ht := by decide },
  { original := ⟨84430, by norm_num⟩, p := 1082579, hp := Block84224.hp1082579, r := 204745, t := 550564, hrt := by decide, hc1 := Block84224.hc11082579, hpExp := Block84224.hpExp1082579, ht := by decide },
  { original := ⟨84431, by norm_num⟩, p := 1082581, hp := Block84224.hp1082581, r := 64016, t := 598584, hrt := by decide, hc1 := Block84224.hc11082581, hpExp := Block84224.hpExp1082581, ht := by decide },
  { original := ⟨84432, by norm_num⟩, p := 1082593, hp := Block84224.hp1082593, r := 9707, t := 981180, hrt := by decide, hc1 := Block84224.hc11082593, hpExp := Block84224.hpExp1082593, ht := by decide },
  { original := ⟨84433, by norm_num⟩, p := 1082593, hp := Block84224.hp1082593, r := 240593, t := 1075098, hrt := by decide, hc1 := Block84224.hc11082593, hpExp := Block84224.hpExp1082593, ht := by decide },
  { original := ⟨84434, by norm_num⟩, p := 1082593, hp := Block84224.hp1082593, r := 989657, t := 108908, hrt := by decide, hc1 := Block84224.hc11082593, hpExp := Block84224.hpExp1082593, ht := by decide },
  { original := ⟨84435, by norm_num⟩, p := 1082597, hp := Block84224.hp1082597, r := 305234, t := 644467, hrt := by decide, hc1 := Block84224.hc11082597, hpExp := Block84224.hpExp1082597, ht := by decide },
  { original := ⟨84436, by norm_num⟩, p := 1082621, hp := Block84224.hp1082621, r := 1044810, t := 494732, hrt := by decide, hc1 := Block84224.hc11082621, hpExp := Block84224.hpExp1082621, ht := by decide },
  { original := ⟨84437, by norm_num⟩, p := 1082629, hp := Block84224.hp1082629, r := 50996, t := 776322, hrt := by decide, hc1 := Block84224.hc11082629, hpExp := Block84224.hpExp1082629, ht := by decide },
  { original := ⟨84438, by norm_num⟩, p := 1082707, hp := Block84224.hp1082707, r := 578018, t := 954801, hrt := by decide, hc1 := Block84224.hc11082707, hpExp := Block84224.hpExp1082707, ht := by decide },
  { original := ⟨84439, by norm_num⟩, p := 1082717, hp := Block84224.hp1082717, r := 475494, t := 916889, hrt := by decide, hc1 := Block84224.hc11082717, hpExp := Block84224.hpExp1082717, ht := by decide },
  { original := ⟨84440, by norm_num⟩, p := 1082723, hp := Block84224.hp1082723, r := 103498, t := 443315, hrt := by decide, hc1 := Block84224.hc11082723, hpExp := Block84224.hpExp1082723, ht := by decide },
  { original := ⟨84441, by norm_num⟩, p := 1082743, hp := Block84224.hp1082743, r := 1004337, t := 32142, hrt := by decide, hc1 := Block84224.hc11082743, hpExp := Block84224.hpExp1082743, ht := by decide },
  { original := ⟨84442, by norm_num⟩, p := 1082761, hp := Block84224.hp1082761, r := 401879, t := 59573, hrt := by decide, hc1 := Block84224.hc11082761, hpExp := Block84224.hpExp1082761, ht := by decide },
  { original := ⟨84443, by norm_num⟩, p := 1082801, hp := Block84224.hp1082801, r := 249413, t := 107894, hrt := by decide, hc1 := Block84224.hc11082801, hpExp := Block84224.hpExp1082801, ht := by decide },
  { original := ⟨84444, by norm_num⟩, p := 1082881, hp := Block84224.hp1082881, r := 251150, t := 882978, hrt := by decide, hc1 := Block84224.hc11082881, hpExp := Block84224.hpExp1082881, ht := by decide },
  { original := ⟨84445, by norm_num⟩, p := 1082971, hp := Block84224.hp1082971, r := 371493, t := 123910, hrt := by decide, hc1 := Block84224.hc11082971, hpExp := Block84224.hpExp1082971, ht := by decide },
  { original := ⟨84446, by norm_num⟩, p := 1082989, hp := Block84224.hp1082989, r := 350255, t := 234694, hrt := by decide, hc1 := Block84224.hc11082989, hpExp := Block84224.hpExp1082989, ht := by decide },
  { original := ⟨84447, by norm_num⟩, p := 1082989, hp := Block84224.hp1082989, r := 357534, t := 1073445, hrt := by decide, hc1 := Block84224.hc11082989, hpExp := Block84224.hpExp1082989, ht := by decide },
  { original := ⟨84448, by norm_num⟩, p := 1082989, hp := Block84224.hp1082989, r := 621655, t := 857839, hrt := by decide, hc1 := Block84224.hc11082989, hpExp := Block84224.hpExp1082989, ht := by decide },
  { original := ⟨84449, by norm_num⟩, p := 1083007, hp := Block84224.hp1083007, r := 279295, t := 22288, hrt := by decide, hc1 := Block84224.hc11083007, hpExp := Block84224.hpExp1083007, ht := by decide },
  { original := ⟨84450, by norm_num⟩, p := 1083007, hp := Block84224.hp1083007, r := 633345, t := 530708, hrt := by decide, hc1 := Block84224.hc11083007, hpExp := Block84224.hpExp1083007, ht := by decide },
  { original := ⟨84451, by norm_num⟩, p := 1083007, hp := Block84224.hp1083007, r := 1037821, t := 530011, hrt := by decide, hc1 := Block84224.hc11083007, hpExp := Block84224.hpExp1083007, ht := by decide },
  { original := ⟨84452, by norm_num⟩, p := 1083037, hp := Block84224.hp1083037, r := 549028, t := 1043325, hrt := by decide, hc1 := Block84224.hc11083037, hpExp := Block84224.hpExp1083037, ht := by decide },
  { original := ⟨84453, by norm_num⟩, p := 1083077, hp := Block84224.hp1083077, r := 684079, t := 55251, hrt := by decide, hc1 := Block84224.hc11083077, hpExp := Block84224.hpExp1083077, ht := by decide },
  { original := ⟨84454, by norm_num⟩, p := 1083079, hp := Block84224.hp1083079, r := 1028493, t := 253449, hrt := by decide, hc1 := Block84224.hc11083079, hpExp := Block84224.hpExp1083079, ht := by decide },
  { original := ⟨84455, by norm_num⟩, p := 1083083, hp := Block84224.hp1083083, r := 350837, t := 509544, hrt := by decide, hc1 := Block84224.hc11083083, hpExp := Block84224.hpExp1083083, ht := by decide },
  { original := ⟨84456, by norm_num⟩, p := 1083107, hp := Block84224.hp1083107, r := 225399, t := 570415, hrt := by decide, hc1 := Block84224.hc11083107, hpExp := Block84224.hpExp1083107, ht := by decide },
  { original := ⟨84457, by norm_num⟩, p := 1083107, hp := Block84224.hp1083107, r := 417701, t := 248415, hrt := by decide, hc1 := Block84224.hc11083107, hpExp := Block84224.hpExp1083107, ht := by decide },
  { original := ⟨84458, by norm_num⟩, p := 1083107, hp := Block84224.hp1083107, r := 424145, t := 264277, hrt := by decide, hc1 := Block84224.hc11083107, hpExp := Block84224.hpExp1083107, ht := by decide },
  { original := ⟨84459, by norm_num⟩, p := 1083113, hp := Block84224.hp1083113, r := 54208, t := 727020, hrt := by decide, hc1 := Block84224.hc11083113, hpExp := Block84224.hpExp1083113, ht := by decide },
  { original := ⟨84460, by norm_num⟩, p := 1083151, hp := Block84224.hp1083151, r := 73158, t := 127028, hrt := by decide, hc1 := Block84224.hc11083151, hpExp := Block84224.hpExp1083151, ht := by decide },
  { original := ⟨84461, by norm_num⟩, p := 1083151, hp := Block84224.hp1083151, r := 121619, t := 768766, hrt := by decide, hc1 := Block84224.hc11083151, hpExp := Block84224.hpExp1083151, ht := by decide },
  { original := ⟨84462, by norm_num⟩, p := 1083151, hp := Block84224.hp1083151, r := 484549, t := 187357, hrt := by decide, hc1 := Block84224.hc11083151, hpExp := Block84224.hpExp1083151, ht := by decide },
  { original := ⟨84463, by norm_num⟩, p := 1083191, hp := Block84224.hp1083191, r := 882953, t := 424144, hrt := by decide, hc1 := Block84224.hc11083191, hpExp := Block84224.hpExp1083191, ht := by decide },
  { original := ⟨84464, by norm_num⟩, p := 1083241, hp := Block84224.hp1083241, r := 298328, t := 74798, hrt := by decide, hc1 := Block84224.hc11083241, hpExp := Block84224.hpExp1083241, ht := by decide },
  { original := ⟨84465, by norm_num⟩, p := 1083241, hp := Block84224.hp1083241, r := 520941, t := 945089, hrt := by decide, hc1 := Block84224.hc11083241, hpExp := Block84224.hpExp1083241, ht := by decide },
  { original := ⟨84466, by norm_num⟩, p := 1083241, hp := Block84224.hp1083241, r := 964753, t := 63354, hrt := by decide, hc1 := Block84224.hc11083241, hpExp := Block84224.hpExp1083241, ht := by decide },
  { original := ⟨84467, by norm_num⟩, p := 1083253, hp := Block84224.hp1083253, r := 443462, t := 4880, hrt := by decide, hc1 := Block84224.hc11083253, hpExp := Block84224.hpExp1083253, ht := by decide },
  { original := ⟨84468, by norm_num⟩, p := 1083283, hp := Block84224.hp1083283, r := 323844, t := 837892, hrt := by decide, hc1 := Block84224.hc11083283, hpExp := Block84224.hpExp1083283, ht := by decide },
  { original := ⟨84469, by norm_num⟩, p := 1083283, hp := Block84224.hp1083283, r := 477882, t := 925124, hrt := by decide, hc1 := Block84224.hc11083283, hpExp := Block84224.hpExp1083283, ht := by decide },
  { original := ⟨84470, by norm_num⟩, p := 1083283, hp := Block84224.hp1083283, r := 991191, t := 403550, hrt := by decide, hc1 := Block84224.hc11083283, hpExp := Block84224.hpExp1083283, ht := by decide },
  { original := ⟨84471, by norm_num⟩, p := 1083287, hp := Block84224.hp1083287, r := 535011, t := 566203, hrt := by decide, hc1 := Block84224.hc11083287, hpExp := Block84224.hpExp1083287, ht := by decide },
  { original := ⟨84472, by norm_num⟩, p := 1083287, hp := Block84224.hp1083287, r := 577307, t := 201205, hrt := by decide, hc1 := Block84224.hc11083287, hpExp := Block84224.hpExp1083287, ht := by decide },
  { original := ⟨84473, by norm_num⟩, p := 1083287, hp := Block84224.hp1083287, r := 993703, t := 315879, hrt := by decide, hc1 := Block84224.hc11083287, hpExp := Block84224.hpExp1083287, ht := by decide },
  { original := ⟨84474, by norm_num⟩, p := 1083301, hp := Block84224.hp1083301, r := 373176, t := 597752, hrt := by decide, hc1 := Block84224.hc11083301, hpExp := Block84224.hpExp1083301, ht := by decide },
  { original := ⟨84475, by norm_num⟩, p := 1083301, hp := Block84224.hp1083301, r := 638129, t := 832897, hrt := by decide, hc1 := Block84224.hc11083301, hpExp := Block84224.hpExp1083301, ht := by decide },
  { original := ⟨84476, by norm_num⟩, p := 1083301, hp := Block84224.hp1083301, r := 717076, t := 735953, hrt := by decide, hc1 := Block84224.hc11083301, hpExp := Block84224.hpExp1083301, ht := by decide },
  { original := ⟨84477, by norm_num⟩, p := 1083307, hp := Block84224.hp1083307, r := 937844, t := 530902, hrt := by decide, hc1 := Block84224.hc11083307, hpExp := Block84224.hpExp1083307, ht := by decide },
  { original := ⟨84478, by norm_num⟩, p := 1083317, hp := Block84224.hp1083317, r := 74775, t := 35433, hrt := by decide, hc1 := Block84224.hc11083317, hpExp := Block84224.hpExp1083317, ht := by decide },
  { original := ⟨84479, by norm_num⟩, p := 1083317, hp := Block84224.hp1083317, r := 647250, t := 575485, hrt := by decide, hc1 := Block84224.hc11083317, hpExp := Block84224.hpExp1083317, ht := by decide },
  { original := ⟨84480, by norm_num⟩, p := 1083317, hp := Block84224.hp1083317, r := 1013365, t := 472399, hrt := by decide, hc1 := Block84224.hc11083317, hpExp := Block84224.hpExp1083317, ht := by decide },
  { original := ⟨84481, by norm_num⟩, p := 1083319, hp := Block84224.hp1083319, r := 1044101, t := 712203, hrt := by decide, hc1 := Block84224.hc11083319, hpExp := Block84224.hpExp1083319, ht := by decide },
  { original := ⟨84482, by norm_num⟩, p := 1083337, hp := Block84224.hp1083337, r := 723975, t := 472697, hrt := by decide, hc1 := Block84224.hc11083337, hpExp := Block84224.hpExp1083337, ht := by decide },
  { original := ⟨84483, by norm_num⟩, p := 1083349, hp := Block84224.hp1083349, r := 270571, t := 942289, hrt := by decide, hc1 := Block84224.hc11083349, hpExp := Block84224.hpExp1083349, ht := by decide },
  { original := ⟨84484, by norm_num⟩, p := 1083371, hp := Block84224.hp1083371, r := 238156, t := 991409, hrt := by decide, hc1 := Block84224.hc11083371, hpExp := Block84224.hpExp1083371, ht := by decide },
  { original := ⟨84485, by norm_num⟩, p := 1083371, hp := Block84224.hp1083371, r := 941538, t := 560316, hrt := by decide, hc1 := Block84224.hc11083371, hpExp := Block84224.hpExp1083371, ht := by decide },
  { original := ⟨84486, by norm_num⟩, p := 1083371, hp := Block84224.hp1083371, r := 944994, t := 615017, hrt := by decide, hc1 := Block84224.hc11083371, hpExp := Block84224.hpExp1083371, ht := by decide },
  { original := ⟨84487, by norm_num⟩, p := 1083377, hp := Block84224.hp1083377, r := 672432, t := 681117, hrt := by decide, hc1 := Block84224.hc11083377, hpExp := Block84224.hpExp1083377, ht := by decide },
  { original := ⟨84488, by norm_num⟩, p := 1083431, hp := Block84224.hp1083431, r := 57309, t := 823223, hrt := by decide, hc1 := Block84224.hc11083431, hpExp := Block84224.hpExp1083431, ht := by decide },
  { original := ⟨84489, by norm_num⟩, p := 1083443, hp := Block84224.hp1083443, r := 598816, t := 529079, hrt := by decide, hc1 := Block84224.hc11083443, hpExp := Block84224.hpExp1083443, ht := by decide },
  { original := ⟨84490, by norm_num⟩, p := 1083443, hp := Block84224.hp1083443, r := 907955, t := 135437, hrt := by decide, hc1 := Block84224.hc11083443, hpExp := Block84224.hpExp1083443, ht := by decide },
  { original := ⟨84491, by norm_num⟩, p := 1083443, hp := Block84224.hp1083443, r := 984123, t := 418927, hrt := by decide, hc1 := Block84224.hc11083443, hpExp := Block84224.hpExp1083443, ht := by decide },
  { original := ⟨84492, by norm_num⟩, p := 1083451, hp := Block84224.hp1083451, r := 210066, t := 67691, hrt := by decide, hc1 := Block84224.hc11083451, hpExp := Block84224.hpExp1083451, ht := by decide },
  { original := ⟨84493, by norm_num⟩, p := 1083463, hp := Block84224.hp1083463, r := 674725, t := 993890, hrt := by decide, hc1 := Block84224.hc11083463, hpExp := Block84224.hpExp1083463, ht := by decide },
  { original := ⟨84494, by norm_num⟩, p := 1083473, hp := Block84224.hp1083473, r := 387575, t := 135487, hrt := by decide, hc1 := Block84224.hc11083473, hpExp := Block84224.hpExp1083473, ht := by decide },
  { original := ⟨84495, by norm_num⟩, p := 1083473, hp := Block84224.hp1083473, r := 571815, t := 790718, hrt := by decide, hc1 := Block84224.hc11083473, hpExp := Block84224.hpExp1083473, ht := by decide },
  { original := ⟨84496, by norm_num⟩, p := 1083473, hp := Block84224.hp1083473, r := 605433, t := 157268, hrt := by decide, hc1 := Block84224.hc11083473, hpExp := Block84224.hpExp1083473, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime84224 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert84224 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert84224_original : CertSeq 84224 cert84224 := by intro i; fin_cases i <;> rfl

theorem cert84224_rawRoot (i : Fin 256) : rawEval (cert84224 i).p (cert84224 i).r = 0 := by
  exact cert_rawRoot (cert84224 i)

@[simp] theorem prime84224_absNorm (i : Fin 256) :
    (prime84224 i).asIdeal.absNorm = (cert84224 i).p := by
  simp [prime84224]

@[simp] theorem prime84224_inertiaDeg (i : Fin 256) :
    (prime84224 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime84224]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert84224_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert84224_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime84224_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime84224_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
