import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block65792
theorem hp827347 : Nat.Prime 827347 := by norm_num
theorem hc1827347 : (K28Cubic.c1 : ZMod 827347) ≠ 0 := by decide
theorem hpExp827347 : ¬ 827347 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 827347 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp827369 : Nat.Prime 827369 := by norm_num
theorem hc1827369 : (K28Cubic.c1 : ZMod 827369) ≠ 0 := by decide
theorem hpExp827369 : ¬ 827369 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 827369 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp827389 : Nat.Prime 827389 := by norm_num
theorem hc1827389 : (K28Cubic.c1 : ZMod 827389) ≠ 0 := by decide
theorem hpExp827389 : ¬ 827389 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 827389 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp827417 : Nat.Prime 827417 := by norm_num
theorem hc1827417 : (K28Cubic.c1 : ZMod 827417) ≠ 0 := by decide
theorem hpExp827417 : ¬ 827417 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 827417 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp827423 : Nat.Prime 827423 := by norm_num
theorem hc1827423 : (K28Cubic.c1 : ZMod 827423) ≠ 0 := by decide
theorem hpExp827423 : ¬ 827423 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 827423 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp827429 : Nat.Prime 827429 := by norm_num
theorem hc1827429 : (K28Cubic.c1 : ZMod 827429) ≠ 0 := by decide
theorem hpExp827429 : ¬ 827429 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 827429 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp827443 : Nat.Prime 827443 := by norm_num
theorem hc1827443 : (K28Cubic.c1 : ZMod 827443) ≠ 0 := by decide
theorem hpExp827443 : ¬ 827443 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 827443 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp827473 : Nat.Prime 827473 := by norm_num
theorem hc1827473 : (K28Cubic.c1 : ZMod 827473) ≠ 0 := by decide
theorem hpExp827473 : ¬ 827473 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 827473 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp827521 : Nat.Prime 827521 := by norm_num
theorem hc1827521 : (K28Cubic.c1 : ZMod 827521) ≠ 0 := by decide
theorem hpExp827521 : ¬ 827521 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 827521 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp827537 : Nat.Prime 827537 := by norm_num
theorem hc1827537 : (K28Cubic.c1 : ZMod 827537) ≠ 0 := by decide
theorem hpExp827537 : ¬ 827537 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 827537 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp827549 : Nat.Prime 827549 := by norm_num
theorem hc1827549 : (K28Cubic.c1 : ZMod 827549) ≠ 0 := by decide
theorem hpExp827549 : ¬ 827549 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 827549 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp827581 : Nat.Prime 827581 := by norm_num
theorem hc1827581 : (K28Cubic.c1 : ZMod 827581) ≠ 0 := by decide
theorem hpExp827581 : ¬ 827581 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 827581 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp827591 : Nat.Prime 827591 := by norm_num
theorem hc1827591 : (K28Cubic.c1 : ZMod 827591) ≠ 0 := by decide
theorem hpExp827591 : ¬ 827591 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 827591 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp827633 : Nat.Prime 827633 := by norm_num
theorem hc1827633 : (K28Cubic.c1 : ZMod 827633) ≠ 0 := by decide
theorem hpExp827633 : ¬ 827633 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 827633 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp827639 : Nat.Prime 827639 := by norm_num
theorem hc1827639 : (K28Cubic.c1 : ZMod 827639) ≠ 0 := by decide
theorem hpExp827639 : ¬ 827639 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 827639 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp827677 : Nat.Prime 827677 := by norm_num
theorem hc1827677 : (K28Cubic.c1 : ZMod 827677) ≠ 0 := by decide
theorem hpExp827677 : ¬ 827677 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 827677 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp827681 : Nat.Prime 827681 := by norm_num
theorem hc1827681 : (K28Cubic.c1 : ZMod 827681) ≠ 0 := by decide
theorem hpExp827681 : ¬ 827681 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 827681 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp827693 : Nat.Prime 827693 := by norm_num
theorem hc1827693 : (K28Cubic.c1 : ZMod 827693) ≠ 0 := by decide
theorem hpExp827693 : ¬ 827693 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 827693 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp827699 : Nat.Prime 827699 := by norm_num
theorem hc1827699 : (K28Cubic.c1 : ZMod 827699) ≠ 0 := by decide
theorem hpExp827699 : ¬ 827699 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 827699 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp827719 : Nat.Prime 827719 := by norm_num
theorem hc1827719 : (K28Cubic.c1 : ZMod 827719) ≠ 0 := by decide
theorem hpExp827719 : ¬ 827719 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 827719 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp827741 : Nat.Prime 827741 := by norm_num
theorem hc1827741 : (K28Cubic.c1 : ZMod 827741) ≠ 0 := by decide
theorem hpExp827741 : ¬ 827741 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 827741 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp827791 : Nat.Prime 827791 := by norm_num
theorem hc1827791 : (K28Cubic.c1 : ZMod 827791) ≠ 0 := by decide
theorem hpExp827791 : ¬ 827791 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 827791 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp827803 : Nat.Prime 827803 := by norm_num
theorem hc1827803 : (K28Cubic.c1 : ZMod 827803) ≠ 0 := by decide
theorem hpExp827803 : ¬ 827803 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 827803 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp827809 : Nat.Prime 827809 := by norm_num
theorem hc1827809 : (K28Cubic.c1 : ZMod 827809) ≠ 0 := by decide
theorem hpExp827809 : ¬ 827809 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 827809 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp827821 : Nat.Prime 827821 := by norm_num
theorem hc1827821 : (K28Cubic.c1 : ZMod 827821) ≠ 0 := by decide
theorem hpExp827821 : ¬ 827821 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 827821 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp827833 : Nat.Prime 827833 := by norm_num
theorem hc1827833 : (K28Cubic.c1 : ZMod 827833) ≠ 0 := by decide
theorem hpExp827833 : ¬ 827833 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 827833 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp827843 : Nat.Prime 827843 := by norm_num
theorem hc1827843 : (K28Cubic.c1 : ZMod 827843) ≠ 0 := by decide
theorem hpExp827843 : ¬ 827843 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 827843 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp827857 : Nat.Prime 827857 := by norm_num
theorem hc1827857 : (K28Cubic.c1 : ZMod 827857) ≠ 0 := by decide
theorem hpExp827857 : ¬ 827857 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 827857 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp827873 : Nat.Prime 827873 := by norm_num
theorem hc1827873 : (K28Cubic.c1 : ZMod 827873) ≠ 0 := by decide
theorem hpExp827873 : ¬ 827873 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 827873 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp827899 : Nat.Prime 827899 := by norm_num
theorem hc1827899 : (K28Cubic.c1 : ZMod 827899) ≠ 0 := by decide
theorem hpExp827899 : ¬ 827899 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 827899 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp827903 : Nat.Prime 827903 := by norm_num
theorem hc1827903 : (K28Cubic.c1 : ZMod 827903) ≠ 0 := by decide
theorem hpExp827903 : ¬ 827903 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 827903 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp827923 : Nat.Prime 827923 := by norm_num
theorem hc1827923 : (K28Cubic.c1 : ZMod 827923) ≠ 0 := by decide
theorem hpExp827923 : ¬ 827923 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 827923 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp827927 : Nat.Prime 827927 := by norm_num
theorem hc1827927 : (K28Cubic.c1 : ZMod 827927) ≠ 0 := by decide
theorem hpExp827927 : ¬ 827927 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 827927 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp827941 : Nat.Prime 827941 := by norm_num
theorem hc1827941 : (K28Cubic.c1 : ZMod 827941) ≠ 0 := by decide
theorem hpExp827941 : ¬ 827941 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 827941 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp827969 : Nat.Prime 827969 := by norm_num
theorem hc1827969 : (K28Cubic.c1 : ZMod 827969) ≠ 0 := by decide
theorem hpExp827969 : ¬ 827969 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 827969 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp827987 : Nat.Prime 827987 := by norm_num
theorem hc1827987 : (K28Cubic.c1 : ZMod 827987) ≠ 0 := by decide
theorem hpExp827987 : ¬ 827987 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 827987 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp827989 : Nat.Prime 827989 := by norm_num
theorem hc1827989 : (K28Cubic.c1 : ZMod 827989) ≠ 0 := by decide
theorem hpExp827989 : ¬ 827989 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 827989 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp828011 : Nat.Prime 828011 := by norm_num
theorem hc1828011 : (K28Cubic.c1 : ZMod 828011) ≠ 0 := by decide
theorem hpExp828011 : ¬ 828011 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 828011 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp828013 : Nat.Prime 828013 := by norm_num
theorem hc1828013 : (K28Cubic.c1 : ZMod 828013) ≠ 0 := by decide
theorem hpExp828013 : ¬ 828013 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 828013 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp828043 : Nat.Prime 828043 := by norm_num
theorem hc1828043 : (K28Cubic.c1 : ZMod 828043) ≠ 0 := by decide
theorem hpExp828043 : ¬ 828043 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 828043 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp828067 : Nat.Prime 828067 := by norm_num
theorem hc1828067 : (K28Cubic.c1 : ZMod 828067) ≠ 0 := by decide
theorem hpExp828067 : ¬ 828067 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 828067 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp828101 : Nat.Prime 828101 := by norm_num
theorem hc1828101 : (K28Cubic.c1 : ZMod 828101) ≠ 0 := by decide
theorem hpExp828101 : ¬ 828101 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 828101 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp828109 : Nat.Prime 828109 := by norm_num
theorem hc1828109 : (K28Cubic.c1 : ZMod 828109) ≠ 0 := by decide
theorem hpExp828109 : ¬ 828109 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 828109 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp828119 : Nat.Prime 828119 := by norm_num
theorem hc1828119 : (K28Cubic.c1 : ZMod 828119) ≠ 0 := by decide
theorem hpExp828119 : ¬ 828119 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 828119 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp828127 : Nat.Prime 828127 := by norm_num
theorem hc1828127 : (K28Cubic.c1 : ZMod 828127) ≠ 0 := by decide
theorem hpExp828127 : ¬ 828127 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 828127 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp828133 : Nat.Prime 828133 := by norm_num
theorem hc1828133 : (K28Cubic.c1 : ZMod 828133) ≠ 0 := by decide
theorem hpExp828133 : ¬ 828133 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 828133 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp828169 : Nat.Prime 828169 := by norm_num
theorem hc1828169 : (K28Cubic.c1 : ZMod 828169) ≠ 0 := by decide
theorem hpExp828169 : ¬ 828169 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 828169 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp828199 : Nat.Prime 828199 := by norm_num
theorem hc1828199 : (K28Cubic.c1 : ZMod 828199) ≠ 0 := by decide
theorem hpExp828199 : ¬ 828199 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 828199 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp828209 : Nat.Prime 828209 := by norm_num
theorem hc1828209 : (K28Cubic.c1 : ZMod 828209) ≠ 0 := by decide
theorem hpExp828209 : ¬ 828209 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 828209 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp828221 : Nat.Prime 828221 := by norm_num
theorem hc1828221 : (K28Cubic.c1 : ZMod 828221) ≠ 0 := by decide
theorem hpExp828221 : ¬ 828221 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 828221 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp828239 : Nat.Prime 828239 := by norm_num
theorem hc1828239 : (K28Cubic.c1 : ZMod 828239) ≠ 0 := by decide
theorem hpExp828239 : ¬ 828239 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 828239 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp828277 : Nat.Prime 828277 := by norm_num
theorem hc1828277 : (K28Cubic.c1 : ZMod 828277) ≠ 0 := by decide
theorem hpExp828277 : ¬ 828277 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 828277 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp828371 : Nat.Prime 828371 := by norm_num
theorem hc1828371 : (K28Cubic.c1 : ZMod 828371) ≠ 0 := by decide
theorem hpExp828371 : ¬ 828371 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 828371 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp828379 : Nat.Prime 828379 := by norm_num
theorem hc1828379 : (K28Cubic.c1 : ZMod 828379) ≠ 0 := by decide
theorem hpExp828379 : ¬ 828379 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 828379 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp828383 : Nat.Prime 828383 := by norm_num
theorem hc1828383 : (K28Cubic.c1 : ZMod 828383) ≠ 0 := by decide
theorem hpExp828383 : ¬ 828383 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 828383 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp828397 : Nat.Prime 828397 := by norm_num
theorem hc1828397 : (K28Cubic.c1 : ZMod 828397) ≠ 0 := by decide
theorem hpExp828397 : ¬ 828397 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 828397 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp828407 : Nat.Prime 828407 := by norm_num
theorem hc1828407 : (K28Cubic.c1 : ZMod 828407) ≠ 0 := by decide
theorem hpExp828407 : ¬ 828407 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 828407 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp828431 : Nat.Prime 828431 := by norm_num
theorem hc1828431 : (K28Cubic.c1 : ZMod 828431) ≠ 0 := by decide
theorem hpExp828431 : ¬ 828431 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 828431 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp828449 : Nat.Prime 828449 := by norm_num
theorem hc1828449 : (K28Cubic.c1 : ZMod 828449) ≠ 0 := by decide
theorem hpExp828449 : ¬ 828449 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 828449 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp828517 : Nat.Prime 828517 := by norm_num
theorem hc1828517 : (K28Cubic.c1 : ZMod 828517) ≠ 0 := by decide
theorem hpExp828517 : ¬ 828517 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 828517 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp828547 : Nat.Prime 828547 := by norm_num
theorem hc1828547 : (K28Cubic.c1 : ZMod 828547) ≠ 0 := by decide
theorem hpExp828547 : ¬ 828547 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 828547 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp828577 : Nat.Prime 828577 := by norm_num
theorem hc1828577 : (K28Cubic.c1 : ZMod 828577) ≠ 0 := by decide
theorem hpExp828577 : ¬ 828577 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 828577 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp828587 : Nat.Prime 828587 := by norm_num
theorem hc1828587 : (K28Cubic.c1 : ZMod 828587) ≠ 0 := by decide
theorem hpExp828587 : ¬ 828587 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 828587 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp828643 : Nat.Prime 828643 := by norm_num
theorem hc1828643 : (K28Cubic.c1 : ZMod 828643) ≠ 0 := by decide
theorem hpExp828643 : ¬ 828643 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 828643 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp828677 : Nat.Prime 828677 := by norm_num
theorem hc1828677 : (K28Cubic.c1 : ZMod 828677) ≠ 0 := by decide
theorem hpExp828677 : ¬ 828677 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 828677 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp828691 : Nat.Prime 828691 := by norm_num
theorem hc1828691 : (K28Cubic.c1 : ZMod 828691) ≠ 0 := by decide
theorem hpExp828691 : ¬ 828691 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 828691 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp828697 : Nat.Prime 828697 := by norm_num
theorem hc1828697 : (K28Cubic.c1 : ZMod 828697) ≠ 0 := by decide
theorem hpExp828697 : ¬ 828697 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 828697 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp828701 : Nat.Prime 828701 := by norm_num
theorem hc1828701 : (K28Cubic.c1 : ZMod 828701) ≠ 0 := by decide
theorem hpExp828701 : ¬ 828701 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 828701 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp828703 : Nat.Prime 828703 := by norm_num
theorem hc1828703 : (K28Cubic.c1 : ZMod 828703) ≠ 0 := by decide
theorem hpExp828703 : ¬ 828703 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 828703 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp828721 : Nat.Prime 828721 := by norm_num
theorem hc1828721 : (K28Cubic.c1 : ZMod 828721) ≠ 0 := by decide
theorem hpExp828721 : ¬ 828721 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 828721 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp828757 : Nat.Prime 828757 := by norm_num
theorem hc1828757 : (K28Cubic.c1 : ZMod 828757) ≠ 0 := by decide
theorem hpExp828757 : ¬ 828757 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 828757 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp828787 : Nat.Prime 828787 := by norm_num
theorem hc1828787 : (K28Cubic.c1 : ZMod 828787) ≠ 0 := by decide
theorem hpExp828787 : ¬ 828787 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 828787 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp828797 : Nat.Prime 828797 := by norm_num
theorem hc1828797 : (K28Cubic.c1 : ZMod 828797) ≠ 0 := by decide
theorem hpExp828797 : ¬ 828797 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 828797 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp828809 : Nat.Prime 828809 := by norm_num
theorem hc1828809 : (K28Cubic.c1 : ZMod 828809) ≠ 0 := by decide
theorem hpExp828809 : ¬ 828809 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 828809 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp828811 : Nat.Prime 828811 := by norm_num
theorem hc1828811 : (K28Cubic.c1 : ZMod 828811) ≠ 0 := by decide
theorem hpExp828811 : ¬ 828811 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 828811 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp828823 : Nat.Prime 828823 := by norm_num
theorem hc1828823 : (K28Cubic.c1 : ZMod 828823) ≠ 0 := by decide
theorem hpExp828823 : ¬ 828823 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 828823 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp828833 : Nat.Prime 828833 := by norm_num
theorem hc1828833 : (K28Cubic.c1 : ZMod 828833) ≠ 0 := by decide
theorem hpExp828833 : ¬ 828833 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 828833 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp828859 : Nat.Prime 828859 := by norm_num
theorem hc1828859 : (K28Cubic.c1 : ZMod 828859) ≠ 0 := by decide
theorem hpExp828859 : ¬ 828859 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 828859 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp828871 : Nat.Prime 828871 := by norm_num
theorem hc1828871 : (K28Cubic.c1 : ZMod 828871) ≠ 0 := by decide
theorem hpExp828871 : ¬ 828871 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 828871 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp828899 : Nat.Prime 828899 := by norm_num
theorem hc1828899 : (K28Cubic.c1 : ZMod 828899) ≠ 0 := by decide
theorem hpExp828899 : ¬ 828899 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 828899 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp828901 : Nat.Prime 828901 := by norm_num
theorem hc1828901 : (K28Cubic.c1 : ZMod 828901) ≠ 0 := by decide
theorem hpExp828901 : ¬ 828901 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 828901 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp828923 : Nat.Prime 828923 := by norm_num
theorem hc1828923 : (K28Cubic.c1 : ZMod 828923) ≠ 0 := by decide
theorem hpExp828923 : ¬ 828923 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 828923 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp828941 : Nat.Prime 828941 := by norm_num
theorem hc1828941 : (K28Cubic.c1 : ZMod 828941) ≠ 0 := by decide
theorem hpExp828941 : ¬ 828941 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 828941 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp828953 : Nat.Prime 828953 := by norm_num
theorem hc1828953 : (K28Cubic.c1 : ZMod 828953) ≠ 0 := by decide
theorem hpExp828953 : ¬ 828953 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 828953 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp829069 : Nat.Prime 829069 := by norm_num
theorem hc1829069 : (K28Cubic.c1 : ZMod 829069) ≠ 0 := by decide
theorem hpExp829069 : ¬ 829069 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 829069 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp829093 : Nat.Prime 829093 := by norm_num
theorem hc1829093 : (K28Cubic.c1 : ZMod 829093) ≠ 0 := by decide
theorem hpExp829093 : ¬ 829093 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 829093 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp829097 : Nat.Prime 829097 := by norm_num
theorem hc1829097 : (K28Cubic.c1 : ZMod 829097) ≠ 0 := by decide
theorem hpExp829097 : ¬ 829097 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 829097 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp829121 : Nat.Prime 829121 := by norm_num
theorem hc1829121 : (K28Cubic.c1 : ZMod 829121) ≠ 0 := by decide
theorem hpExp829121 : ¬ 829121 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 829121 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp829187 : Nat.Prime 829187 := by norm_num
theorem hc1829187 : (K28Cubic.c1 : ZMod 829187) ≠ 0 := by decide
theorem hpExp829187 : ¬ 829187 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 829187 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp829211 : Nat.Prime 829211 := by norm_num
theorem hc1829211 : (K28Cubic.c1 : ZMod 829211) ≠ 0 := by decide
theorem hpExp829211 : ¬ 829211 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 829211 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp829223 : Nat.Prime 829223 := by norm_num
theorem hc1829223 : (K28Cubic.c1 : ZMod 829223) ≠ 0 := by decide
theorem hpExp829223 : ¬ 829223 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 829223 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp829249 : Nat.Prime 829249 := by norm_num
theorem hc1829249 : (K28Cubic.c1 : ZMod 829249) ≠ 0 := by decide
theorem hpExp829249 : ¬ 829249 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 829249 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp829267 : Nat.Prime 829267 := by norm_num
theorem hc1829267 : (K28Cubic.c1 : ZMod 829267) ≠ 0 := by decide
theorem hpExp829267 : ¬ 829267 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 829267 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp829273 : Nat.Prime 829273 := by norm_num
theorem hc1829273 : (K28Cubic.c1 : ZMod 829273) ≠ 0 := by decide
theorem hpExp829273 : ¬ 829273 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 829273 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp829289 : Nat.Prime 829289 := by norm_num
theorem hc1829289 : (K28Cubic.c1 : ZMod 829289) ≠ 0 := by decide
theorem hpExp829289 : ¬ 829289 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 829289 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp829319 : Nat.Prime 829319 := by norm_num
theorem hc1829319 : (K28Cubic.c1 : ZMod 829319) ≠ 0 := by decide
theorem hpExp829319 : ¬ 829319 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 829319 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp829349 : Nat.Prime 829349 := by norm_num
theorem hc1829349 : (K28Cubic.c1 : ZMod 829349) ≠ 0 := by decide
theorem hpExp829349 : ¬ 829349 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 829349 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp829399 : Nat.Prime 829399 := by norm_num
theorem hc1829399 : (K28Cubic.c1 : ZMod 829399) ≠ 0 := by decide
theorem hpExp829399 : ¬ 829399 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 829399 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp829457 : Nat.Prime 829457 := by norm_num
theorem hc1829457 : (K28Cubic.c1 : ZMod 829457) ≠ 0 := by decide
theorem hpExp829457 : ¬ 829457 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 829457 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp829463 : Nat.Prime 829463 := by norm_num
theorem hc1829463 : (K28Cubic.c1 : ZMod 829463) ≠ 0 := by decide
theorem hpExp829463 : ¬ 829463 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 829463 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp829501 : Nat.Prime 829501 := by norm_num
theorem hc1829501 : (K28Cubic.c1 : ZMod 829501) ≠ 0 := by decide
theorem hpExp829501 : ¬ 829501 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 829501 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp829511 : Nat.Prime 829511 := by norm_num
theorem hc1829511 : (K28Cubic.c1 : ZMod 829511) ≠ 0 := by decide
theorem hpExp829511 : ¬ 829511 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 829511 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp829537 : Nat.Prime 829537 := by norm_num
theorem hc1829537 : (K28Cubic.c1 : ZMod 829537) ≠ 0 := by decide
theorem hpExp829537 : ¬ 829537 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 829537 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp829547 : Nat.Prime 829547 := by norm_num
theorem hc1829547 : (K28Cubic.c1 : ZMod 829547) ≠ 0 := by decide
theorem hpExp829547 : ¬ 829547 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 829547 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp829561 : Nat.Prime 829561 := by norm_num
theorem hc1829561 : (K28Cubic.c1 : ZMod 829561) ≠ 0 := by decide
theorem hpExp829561 : ¬ 829561 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 829561 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp829601 : Nat.Prime 829601 := by norm_num
theorem hc1829601 : (K28Cubic.c1 : ZMod 829601) ≠ 0 := by decide
theorem hpExp829601 : ¬ 829601 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 829601 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp829637 : Nat.Prime 829637 := by norm_num
theorem hc1829637 : (K28Cubic.c1 : ZMod 829637) ≠ 0 := by decide
theorem hpExp829637 : ¬ 829637 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 829637 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp829639 : Nat.Prime 829639 := by norm_num
theorem hc1829639 : (K28Cubic.c1 : ZMod 829639) ≠ 0 := by decide
theorem hpExp829639 : ¬ 829639 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 829639 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp829643 : Nat.Prime 829643 := by norm_num
theorem hc1829643 : (K28Cubic.c1 : ZMod 829643) ≠ 0 := by decide
theorem hpExp829643 : ¬ 829643 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 829643 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp829657 : Nat.Prime 829657 := by norm_num
theorem hc1829657 : (K28Cubic.c1 : ZMod 829657) ≠ 0 := by decide
theorem hpExp829657 : ¬ 829657 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 829657 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp829687 : Nat.Prime 829687 := by norm_num
theorem hc1829687 : (K28Cubic.c1 : ZMod 829687) ≠ 0 := by decide
theorem hpExp829687 : ¬ 829687 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 829687 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp829721 : Nat.Prime 829721 := by norm_num
theorem hc1829721 : (K28Cubic.c1 : ZMod 829721) ≠ 0 := by decide
theorem hpExp829721 : ¬ 829721 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 829721 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp829723 : Nat.Prime 829723 := by norm_num
theorem hc1829723 : (K28Cubic.c1 : ZMod 829723) ≠ 0 := by decide
theorem hpExp829723 : ¬ 829723 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 829723 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp829733 : Nat.Prime 829733 := by norm_num
theorem hc1829733 : (K28Cubic.c1 : ZMod 829733) ≠ 0 := by decide
theorem hpExp829733 : ¬ 829733 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 829733 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp829811 : Nat.Prime 829811 := by norm_num
theorem hc1829811 : (K28Cubic.c1 : ZMod 829811) ≠ 0 := by decide
theorem hpExp829811 : ¬ 829811 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 829811 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp829819 : Nat.Prime 829819 := by norm_num
theorem hc1829819 : (K28Cubic.c1 : ZMod 829819) ≠ 0 := by decide
theorem hpExp829819 : ¬ 829819 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 829819 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp829841 : Nat.Prime 829841 := by norm_num
theorem hc1829841 : (K28Cubic.c1 : ZMod 829841) ≠ 0 := by decide
theorem hpExp829841 : ¬ 829841 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 829841 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp829847 : Nat.Prime 829847 := by norm_num
theorem hc1829847 : (K28Cubic.c1 : ZMod 829847) ≠ 0 := by decide
theorem hpExp829847 : ¬ 829847 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 829847 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp829849 : Nat.Prime 829849 := by norm_num
theorem hc1829849 : (K28Cubic.c1 : ZMod 829849) ≠ 0 := by decide
theorem hpExp829849 : ¬ 829849 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 829849 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp829883 : Nat.Prime 829883 := by norm_num
theorem hc1829883 : (K28Cubic.c1 : ZMod 829883) ≠ 0 := by decide
theorem hpExp829883 : ¬ 829883 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 829883 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp829967 : Nat.Prime 829967 := by norm_num
theorem hc1829967 : (K28Cubic.c1 : ZMod 829967) ≠ 0 := by decide
theorem hpExp829967 : ¬ 829967 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 829967 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp829979 : Nat.Prime 829979 := by norm_num
theorem hc1829979 : (K28Cubic.c1 : ZMod 829979) ≠ 0 := by decide
theorem hpExp829979 : ¬ 829979 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 829979 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp829987 : Nat.Prime 829987 := by norm_num
theorem hc1829987 : (K28Cubic.c1 : ZMod 829987) ≠ 0 := by decide
theorem hpExp829987 : ¬ 829987 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 829987 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp829993 : Nat.Prime 829993 := by norm_num
theorem hc1829993 : (K28Cubic.c1 : ZMod 829993) ≠ 0 := by decide
theorem hpExp829993 : ¬ 829993 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 829993 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp830017 : Nat.Prime 830017 := by norm_num
theorem hc1830017 : (K28Cubic.c1 : ZMod 830017) ≠ 0 := by decide
theorem hpExp830017 : ¬ 830017 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 830017 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp830041 : Nat.Prime 830041 := by norm_num
theorem hc1830041 : (K28Cubic.c1 : ZMod 830041) ≠ 0 := by decide
theorem hpExp830041 : ¬ 830041 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 830041 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp830051 : Nat.Prime 830051 := by norm_num
theorem hc1830051 : (K28Cubic.c1 : ZMod 830051) ≠ 0 := by decide
theorem hpExp830051 : ¬ 830051 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 830051 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp830099 : Nat.Prime 830099 := by norm_num
theorem hc1830099 : (K28Cubic.c1 : ZMod 830099) ≠ 0 := by decide
theorem hpExp830099 : ¬ 830099 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 830099 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp830111 : Nat.Prime 830111 := by norm_num
theorem hc1830111 : (K28Cubic.c1 : ZMod 830111) ≠ 0 := by decide
theorem hpExp830111 : ¬ 830111 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 830111 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp830131 : Nat.Prime 830131 := by norm_num
theorem hc1830131 : (K28Cubic.c1 : ZMod 830131) ≠ 0 := by decide
theorem hpExp830131 : ¬ 830131 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 830131 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp830143 : Nat.Prime 830143 := by norm_num
theorem hc1830143 : (K28Cubic.c1 : ZMod 830143) ≠ 0 := by decide
theorem hpExp830143 : ¬ 830143 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 830143 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp830153 : Nat.Prime 830153 := by norm_num
theorem hc1830153 : (K28Cubic.c1 : ZMod 830153) ≠ 0 := by decide
theorem hpExp830153 : ¬ 830153 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 830153 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp830173 : Nat.Prime 830173 := by norm_num
theorem hc1830173 : (K28Cubic.c1 : ZMod 830173) ≠ 0 := by decide
theorem hpExp830173 : ¬ 830173 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 830173 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp830177 : Nat.Prime 830177 := by norm_num
theorem hc1830177 : (K28Cubic.c1 : ZMod 830177) ≠ 0 := by decide
theorem hpExp830177 : ¬ 830177 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 830177 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp830191 : Nat.Prime 830191 := by norm_num
theorem hc1830191 : (K28Cubic.c1 : ZMod 830191) ≠ 0 := by decide
theorem hpExp830191 : ¬ 830191 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 830191 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp830233 : Nat.Prime 830233 := by norm_num
theorem hc1830233 : (K28Cubic.c1 : ZMod 830233) ≠ 0 := by decide
theorem hpExp830233 : ¬ 830233 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 830233 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp830237 : Nat.Prime 830237 := by norm_num
theorem hc1830237 : (K28Cubic.c1 : ZMod 830237) ≠ 0 := by decide
theorem hpExp830237 : ¬ 830237 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 830237 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp830257 : Nat.Prime 830257 := by norm_num
theorem hc1830257 : (K28Cubic.c1 : ZMod 830257) ≠ 0 := by decide
theorem hpExp830257 : ¬ 830257 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 830257 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp830327 : Nat.Prime 830327 := by norm_num
theorem hc1830327 : (K28Cubic.c1 : ZMod 830327) ≠ 0 := by decide
theorem hpExp830327 : ¬ 830327 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 830327 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp830353 : Nat.Prime 830353 := by norm_num
theorem hc1830353 : (K28Cubic.c1 : ZMod 830353) ≠ 0 := by decide
theorem hpExp830353 : ¬ 830353 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 830353 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp830363 : Nat.Prime 830363 := by norm_num
theorem hc1830363 : (K28Cubic.c1 : ZMod 830363) ≠ 0 := by decide
theorem hpExp830363 : ¬ 830363 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 830363 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp830383 : Nat.Prime 830383 := by norm_num
theorem hc1830383 : (K28Cubic.c1 : ZMod 830383) ≠ 0 := by decide
theorem hpExp830383 : ¬ 830383 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 830383 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp830387 : Nat.Prime 830387 := by norm_num
theorem hc1830387 : (K28Cubic.c1 : ZMod 830387) ≠ 0 := by decide
theorem hpExp830387 : ¬ 830387 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 830387 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp830413 : Nat.Prime 830413 := by norm_num
theorem hc1830413 : (K28Cubic.c1 : ZMod 830413) ≠ 0 := by decide
theorem hpExp830413 : ¬ 830413 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 830413 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp830419 : Nat.Prime 830419 := by norm_num
theorem hc1830419 : (K28Cubic.c1 : ZMod 830419) ≠ 0 := by decide
theorem hpExp830419 : ¬ 830419 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 830419 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp830441 : Nat.Prime 830441 := by norm_num
theorem hc1830441 : (K28Cubic.c1 : ZMod 830441) ≠ 0 := by decide
theorem hpExp830441 : ¬ 830441 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 830441 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp830449 : Nat.Prime 830449 := by norm_num
theorem hc1830449 : (K28Cubic.c1 : ZMod 830449) ≠ 0 := by decide
theorem hpExp830449 : ¬ 830449 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 830449 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp830497 : Nat.Prime 830497 := by norm_num
theorem hc1830497 : (K28Cubic.c1 : ZMod 830497) ≠ 0 := by decide
theorem hpExp830497 : ¬ 830497 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 830497 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp830513 : Nat.Prime 830513 := by norm_num
theorem hc1830513 : (K28Cubic.c1 : ZMod 830513) ≠ 0 := by decide
theorem hpExp830513 : ¬ 830513 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 830513 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp830549 : Nat.Prime 830549 := by norm_num
theorem hc1830549 : (K28Cubic.c1 : ZMod 830549) ≠ 0 := by decide
theorem hpExp830549 : ¬ 830549 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 830549 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp830561 : Nat.Prime 830561 := by norm_num
theorem hc1830561 : (K28Cubic.c1 : ZMod 830561) ≠ 0 := by decide
theorem hpExp830561 : ¬ 830561 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 830561 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp830567 : Nat.Prime 830567 := by norm_num
theorem hc1830567 : (K28Cubic.c1 : ZMod 830567) ≠ 0 := by decide
theorem hpExp830567 : ¬ 830567 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 830567 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp830587 : Nat.Prime 830587 := by norm_num
theorem hc1830587 : (K28Cubic.c1 : ZMod 830587) ≠ 0 := by decide
theorem hpExp830587 : ¬ 830587 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 830587 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp830591 : Nat.Prime 830591 := by norm_num
theorem hc1830591 : (K28Cubic.c1 : ZMod 830591) ≠ 0 := by decide
theorem hpExp830591 : ¬ 830591 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 830591 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp830597 : Nat.Prime 830597 := by norm_num
theorem hc1830597 : (K28Cubic.c1 : ZMod 830597) ≠ 0 := by decide
theorem hpExp830597 : ¬ 830597 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 830597 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp830617 : Nat.Prime 830617 := by norm_num
theorem hc1830617 : (K28Cubic.c1 : ZMod 830617) ≠ 0 := by decide
theorem hpExp830617 : ¬ 830617 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 830617 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp830639 : Nat.Prime 830639 := by norm_num
theorem hc1830639 : (K28Cubic.c1 : ZMod 830639) ≠ 0 := by decide
theorem hpExp830639 : ¬ 830639 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 830639 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp830677 : Nat.Prime 830677 := by norm_num
theorem hc1830677 : (K28Cubic.c1 : ZMod 830677) ≠ 0 := by decide
theorem hpExp830677 : ¬ 830677 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 830677 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp830729 : Nat.Prime 830729 := by norm_num
theorem hc1830729 : (K28Cubic.c1 : ZMod 830729) ≠ 0 := by decide
theorem hpExp830729 : ¬ 830729 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 830729 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp830741 : Nat.Prime 830741 := by norm_num
theorem hc1830741 : (K28Cubic.c1 : ZMod 830741) ≠ 0 := by decide
theorem hpExp830741 : ¬ 830741 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 830741 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp830743 : Nat.Prime 830743 := by norm_num
theorem hc1830743 : (K28Cubic.c1 : ZMod 830743) ≠ 0 := by decide
theorem hpExp830743 : ¬ 830743 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 830743 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp830777 : Nat.Prime 830777 := by norm_num
theorem hc1830777 : (K28Cubic.c1 : ZMod 830777) ≠ 0 := by decide
theorem hpExp830777 : ¬ 830777 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 830777 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp830789 : Nat.Prime 830789 := by norm_num
theorem hc1830789 : (K28Cubic.c1 : ZMod 830789) ≠ 0 := by decide
theorem hpExp830789 : ¬ 830789 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 830789 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp830827 : Nat.Prime 830827 := by norm_num
theorem hc1830827 : (K28Cubic.c1 : ZMod 830827) ≠ 0 := by decide
theorem hpExp830827 : ¬ 830827 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 830827 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp830833 : Nat.Prime 830833 := by norm_num
theorem hc1830833 : (K28Cubic.c1 : ZMod 830833) ≠ 0 := by decide
theorem hpExp830833 : ¬ 830833 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 830833 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp830849 : Nat.Prime 830849 := by norm_num
theorem hc1830849 : (K28Cubic.c1 : ZMod 830849) ≠ 0 := by decide
theorem hpExp830849 : ¬ 830849 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 830849 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp830861 : Nat.Prime 830861 := by norm_num
theorem hc1830861 : (K28Cubic.c1 : ZMod 830861) ≠ 0 := by decide
theorem hpExp830861 : ¬ 830861 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 830861 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp830887 : Nat.Prime 830887 := by norm_num
theorem hc1830887 : (K28Cubic.c1 : ZMod 830887) ≠ 0 := by decide
theorem hpExp830887 : ¬ 830887 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 830887 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp830891 : Nat.Prime 830891 := by norm_num
theorem hc1830891 : (K28Cubic.c1 : ZMod 830891) ≠ 0 := by decide
theorem hpExp830891 : ¬ 830891 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 830891 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp830899 : Nat.Prime 830899 := by norm_num
theorem hc1830899 : (K28Cubic.c1 : ZMod 830899) ≠ 0 := by decide
theorem hpExp830899 : ¬ 830899 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 830899 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp830911 : Nat.Prime 830911 := by norm_num
theorem hc1830911 : (K28Cubic.c1 : ZMod 830911) ≠ 0 := by decide
theorem hpExp830911 : ¬ 830911 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 830911 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp830939 : Nat.Prime 830939 := by norm_num
theorem hc1830939 : (K28Cubic.c1 : ZMod 830939) ≠ 0 := by decide
theorem hpExp830939 : ¬ 830939 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 830939 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block65792

/-- Raw-root certificates 65792 through 66047; original columns are stored explicitly. -/
def cert65792 : Fin 256 → RootCert := ![
  { original := ⟨65809, by norm_num⟩, p := 827347, hp := Block65792.hp827347, r := 821014, t := 108107, hrt := by decide, hc1 := Block65792.hc1827347, hpExp := Block65792.hpExp827347, ht := by decide },
  { original := ⟨65810, by norm_num⟩, p := 827369, hp := Block65792.hp827369, r := 337105, t := 787947, hrt := by decide, hc1 := Block65792.hc1827369, hpExp := Block65792.hpExp827369, ht := by decide },
  { original := ⟨65811, by norm_num⟩, p := 827389, hp := Block65792.hp827389, r := 108562, t := 363373, hrt := by decide, hc1 := Block65792.hc1827389, hpExp := Block65792.hpExp827389, ht := by decide },
  { original := ⟨65812, by norm_num⟩, p := 827389, hp := Block65792.hp827389, r := 149471, t := 691643, hrt := by decide, hc1 := Block65792.hc1827389, hpExp := Block65792.hpExp827389, ht := by decide },
  { original := ⟨65813, by norm_num⟩, p := 827389, hp := Block65792.hp827389, r := 222030, t := 599762, hrt := by decide, hc1 := Block65792.hc1827389, hpExp := Block65792.hpExp827389, ht := by decide },
  { original := ⟨65814, by norm_num⟩, p := 827417, hp := Block65792.hp827417, r := 122619, t := 460487, hrt := by decide, hc1 := Block65792.hc1827417, hpExp := Block65792.hpExp827417, ht := by decide },
  { original := ⟨65815, by norm_num⟩, p := 827423, hp := Block65792.hp827423, r := 158377, t := 6044, hrt := by decide, hc1 := Block65792.hc1827423, hpExp := Block65792.hpExp827423, ht := by decide },
  { original := ⟨65816, by norm_num⟩, p := 827429, hp := Block65792.hp827429, r := 78352, t := 465255, hrt := by decide, hc1 := Block65792.hc1827429, hpExp := Block65792.hpExp827429, ht := by decide },
  { original := ⟨65817, by norm_num⟩, p := 827429, hp := Block65792.hp827429, r := 494323, t := 639461, hrt := by decide, hc1 := Block65792.hc1827429, hpExp := Block65792.hpExp827429, ht := by decide },
  { original := ⟨65818, by norm_num⟩, p := 827429, hp := Block65792.hp827429, r := 554530, t := 550142, hrt := by decide, hc1 := Block65792.hc1827429, hpExp := Block65792.hpExp827429, ht := by decide },
  { original := ⟨65819, by norm_num⟩, p := 827443, hp := Block65792.hp827443, r := 242027, t := 471623, hrt := by decide, hc1 := Block65792.hc1827443, hpExp := Block65792.hpExp827443, ht := by decide },
  { original := ⟨65820, by norm_num⟩, p := 827443, hp := Block65792.hp827443, r := 656495, t := 361543, hrt := by decide, hc1 := Block65792.hc1827443, hpExp := Block65792.hpExp827443, ht := by decide },
  { original := ⟨65821, by norm_num⟩, p := 827443, hp := Block65792.hp827443, r := 820573, t := 821720, hrt := by decide, hc1 := Block65792.hc1827443, hpExp := Block65792.hpExp827443, ht := by decide },
  { original := ⟨65822, by norm_num⟩, p := 827473, hp := Block65792.hp827473, r := 138205, t := 433832, hrt := by decide, hc1 := Block65792.hc1827473, hpExp := Block65792.hpExp827473, ht := by decide },
  { original := ⟨65823, by norm_num⟩, p := 827521, hp := Block65792.hp827521, r := 110142, t := 587399, hrt := by decide, hc1 := Block65792.hc1827521, hpExp := Block65792.hpExp827521, ht := by decide },
  { original := ⟨65824, by norm_num⟩, p := 827537, hp := Block65792.hp827537, r := 599782, t := 744290, hrt := by decide, hc1 := Block65792.hc1827537, hpExp := Block65792.hpExp827537, ht := by decide },
  { original := ⟨65825, by norm_num⟩, p := 827549, hp := Block65792.hp827549, r := 103905, t := 550503, hrt := by decide, hc1 := Block65792.hc1827549, hpExp := Block65792.hpExp827549, ht := by decide },
  { original := ⟨65826, by norm_num⟩, p := 827549, hp := Block65792.hp827549, r := 171312, t := 272540, hrt := by decide, hc1 := Block65792.hc1827549, hpExp := Block65792.hpExp827549, ht := by decide },
  { original := ⟨65827, by norm_num⟩, p := 827549, hp := Block65792.hp827549, r := 201484, t := 4506, hrt := by decide, hc1 := Block65792.hc1827549, hpExp := Block65792.hpExp827549, ht := by decide },
  { original := ⟨65828, by norm_num⟩, p := 827581, hp := Block65792.hp827581, r := 211890, t := 463243, hrt := by decide, hc1 := Block65792.hc1827581, hpExp := Block65792.hpExp827581, ht := by decide },
  { original := ⟨65829, by norm_num⟩, p := 827591, hp := Block65792.hp827591, r := 708809, t := 282388, hrt := by decide, hc1 := Block65792.hc1827591, hpExp := Block65792.hpExp827591, ht := by decide },
  { original := ⟨65830, by norm_num⟩, p := 827633, hp := Block65792.hp827633, r := 774055, t := 236312, hrt := by decide, hc1 := Block65792.hc1827633, hpExp := Block65792.hpExp827633, ht := by decide },
  { original := ⟨65831, by norm_num⟩, p := 827639, hp := Block65792.hp827639, r := 334263, t := 817154, hrt := by decide, hc1 := Block65792.hc1827639, hpExp := Block65792.hpExp827639, ht := by decide },
  { original := ⟨65832, by norm_num⟩, p := 827639, hp := Block65792.hp827639, r := 623157, t := 126012, hrt := by decide, hc1 := Block65792.hc1827639, hpExp := Block65792.hpExp827639, ht := by decide },
  { original := ⟨65833, by norm_num⟩, p := 827639, hp := Block65792.hp827639, r := 783455, t := 712112, hrt := by decide, hc1 := Block65792.hc1827639, hpExp := Block65792.hpExp827639, ht := by decide },
  { original := ⟨65834, by norm_num⟩, p := 827677, hp := Block65792.hp827677, r := 711646, t := 420305, hrt := by decide, hc1 := Block65792.hc1827677, hpExp := Block65792.hpExp827677, ht := by decide },
  { original := ⟨65835, by norm_num⟩, p := 827681, hp := Block65792.hp827681, r := 106370, t := 57339, hrt := by decide, hc1 := Block65792.hc1827681, hpExp := Block65792.hpExp827681, ht := by decide },
  { original := ⟨65836, by norm_num⟩, p := 827693, hp := Block65792.hp827693, r := 732352, t := 518683, hrt := by decide, hc1 := Block65792.hc1827693, hpExp := Block65792.hpExp827693, ht := by decide },
  { original := ⟨65837, by norm_num⟩, p := 827699, hp := Block65792.hp827699, r := 477020, t := 123557, hrt := by decide, hc1 := Block65792.hc1827699, hpExp := Block65792.hpExp827699, ht := by decide },
  { original := ⟨65838, by norm_num⟩, p := 827719, hp := Block65792.hp827719, r := 135255, t := 99646, hrt := by decide, hc1 := Block65792.hc1827719, hpExp := Block65792.hpExp827719, ht := by decide },
  { original := ⟨65839, by norm_num⟩, p := 827719, hp := Block65792.hp827719, r := 451661, t := 520293, hrt := by decide, hc1 := Block65792.hc1827719, hpExp := Block65792.hpExp827719, ht := by decide },
  { original := ⟨65840, by norm_num⟩, p := 827719, hp := Block65792.hp827719, r := 788538, t := 207780, hrt := by decide, hc1 := Block65792.hc1827719, hpExp := Block65792.hpExp827719, ht := by decide },
  { original := ⟨65841, by norm_num⟩, p := 827741, hp := Block65792.hp827741, r := 232404, t := 260436, hrt := by decide, hc1 := Block65792.hc1827741, hpExp := Block65792.hpExp827741, ht := by decide },
  { original := ⟨65842, by norm_num⟩, p := 827791, hp := Block65792.hp827791, r := 661496, t := 468253, hrt := by decide, hc1 := Block65792.hc1827791, hpExp := Block65792.hpExp827791, ht := by decide },
  { original := ⟨65843, by norm_num⟩, p := 827803, hp := Block65792.hp827803, r := 174369, t := 326432, hrt := by decide, hc1 := Block65792.hc1827803, hpExp := Block65792.hpExp827803, ht := by decide },
  { original := ⟨65844, by norm_num⟩, p := 827809, hp := Block65792.hp827809, r := 107861, t := 540892, hrt := by decide, hc1 := Block65792.hc1827809, hpExp := Block65792.hpExp827809, ht := by decide },
  { original := ⟨65845, by norm_num⟩, p := 827821, hp := Block65792.hp827821, r := 113225, t := 226692, hrt := by decide, hc1 := Block65792.hc1827821, hpExp := Block65792.hpExp827821, ht := by decide },
  { original := ⟨65846, by norm_num⟩, p := 827821, hp := Block65792.hp827821, r := 302988, t := 568045, hrt := by decide, hc1 := Block65792.hc1827821, hpExp := Block65792.hpExp827821, ht := by decide },
  { original := ⟨65847, by norm_num⟩, p := 827821, hp := Block65792.hp827821, r := 485987, t := 33084, hrt := by decide, hc1 := Block65792.hc1827821, hpExp := Block65792.hpExp827821, ht := by decide },
  { original := ⟨65848, by norm_num⟩, p := 827833, hp := Block65792.hp827833, r := 775306, t := 73660, hrt := by decide, hc1 := Block65792.hc1827833, hpExp := Block65792.hpExp827833, ht := by decide },
  { original := ⟨65849, by norm_num⟩, p := 827843, hp := Block65792.hp827843, r := 382634, t := 357685, hrt := by decide, hc1 := Block65792.hc1827843, hpExp := Block65792.hpExp827843, ht := by decide },
  { original := ⟨65850, by norm_num⟩, p := 827843, hp := Block65792.hp827843, r := 433228, t := 812386, hrt := by decide, hc1 := Block65792.hc1827843, hpExp := Block65792.hpExp827843, ht := by decide },
  { original := ⟨65851, by norm_num⟩, p := 827843, hp := Block65792.hp827843, r := 709096, t := 485615, hrt := by decide, hc1 := Block65792.hc1827843, hpExp := Block65792.hpExp827843, ht := by decide },
  { original := ⟨65852, by norm_num⟩, p := 827857, hp := Block65792.hp827857, r := 459459, t := 526469, hrt := by decide, hc1 := Block65792.hc1827857, hpExp := Block65792.hpExp827857, ht := by decide },
  { original := ⟨65853, by norm_num⟩, p := 827873, hp := Block65792.hp827873, r := 338183, t := 703660, hrt := by decide, hc1 := Block65792.hc1827873, hpExp := Block65792.hpExp827873, ht := by decide },
  { original := ⟨65854, by norm_num⟩, p := 827899, hp := Block65792.hp827899, r := 817024, t := 263010, hrt := by decide, hc1 := Block65792.hc1827899, hpExp := Block65792.hpExp827899, ht := by decide },
  { original := ⟨65855, by norm_num⟩, p := 827903, hp := Block65792.hp827903, r := 552804, t := 637446, hrt := by decide, hc1 := Block65792.hc1827903, hpExp := Block65792.hpExp827903, ht := by decide },
  { original := ⟨65856, by norm_num⟩, p := 827923, hp := Block65792.hp827923, r := 580288, t := 396386, hrt := by decide, hc1 := Block65792.hc1827923, hpExp := Block65792.hpExp827923, ht := by decide },
  { original := ⟨65857, by norm_num⟩, p := 827927, hp := Block65792.hp827927, r := 571599, t := 195211, hrt := by decide, hc1 := Block65792.hc1827927, hpExp := Block65792.hpExp827927, ht := by decide },
  { original := ⟨65858, by norm_num⟩, p := 827941, hp := Block65792.hp827941, r := 792170, t := 91537, hrt := by decide, hc1 := Block65792.hc1827941, hpExp := Block65792.hpExp827941, ht := by decide },
  { original := ⟨65859, by norm_num⟩, p := 827969, hp := Block65792.hp827969, r := 31476, t := 574107, hrt := by decide, hc1 := Block65792.hc1827969, hpExp := Block65792.hpExp827969, ht := by decide },
  { original := ⟨65860, by norm_num⟩, p := 827987, hp := Block65792.hp827987, r := 24804, t := 704398, hrt := by decide, hc1 := Block65792.hc1827987, hpExp := Block65792.hpExp827987, ht := by decide },
  { original := ⟨65861, by norm_num⟩, p := 827987, hp := Block65792.hp827987, r := 523396, t := 521807, hrt := by decide, hc1 := Block65792.hc1827987, hpExp := Block65792.hpExp827987, ht := by decide },
  { original := ⟨65862, by norm_num⟩, p := 827987, hp := Block65792.hp827987, r := 662183, t := 429769, hrt := by decide, hc1 := Block65792.hc1827987, hpExp := Block65792.hpExp827987, ht := by decide },
  { original := ⟨65863, by norm_num⟩, p := 827989, hp := Block65792.hp827989, r := 97803, t := 70776, hrt := by decide, hc1 := Block65792.hc1827989, hpExp := Block65792.hpExp827989, ht := by decide },
  { original := ⟨65864, by norm_num⟩, p := 828011, hp := Block65792.hp828011, r := 515905, t := 169519, hrt := by decide, hc1 := Block65792.hc1828011, hpExp := Block65792.hpExp828011, ht := by decide },
  { original := ⟨65865, by norm_num⟩, p := 828011, hp := Block65792.hp828011, r := 608893, t := 510160, hrt := by decide, hc1 := Block65792.hc1828011, hpExp := Block65792.hpExp828011, ht := by decide },
  { original := ⟨65866, by norm_num⟩, p := 828011, hp := Block65792.hp828011, r := 742430, t := 148332, hrt := by decide, hc1 := Block65792.hc1828011, hpExp := Block65792.hpExp828011, ht := by decide },
  { original := ⟨65867, by norm_num⟩, p := 828013, hp := Block65792.hp828013, r := 733091, t := 456537, hrt := by decide, hc1 := Block65792.hc1828013, hpExp := Block65792.hpExp828013, ht := by decide },
  { original := ⟨65868, by norm_num⟩, p := 828043, hp := Block65792.hp828043, r := 265901, t := 27336, hrt := by decide, hc1 := Block65792.hc1828043, hpExp := Block65792.hpExp828043, ht := by decide },
  { original := ⟨65869, by norm_num⟩, p := 828067, hp := Block65792.hp828067, r := 172579, t := 126716, hrt := by decide, hc1 := Block65792.hc1828067, hpExp := Block65792.hpExp828067, ht := by decide },
  { original := ⟨65870, by norm_num⟩, p := 828101, hp := Block65792.hp828101, r := 550315, t := 191267, hrt := by decide, hc1 := Block65792.hc1828101, hpExp := Block65792.hpExp828101, ht := by decide },
  { original := ⟨65871, by norm_num⟩, p := 828109, hp := Block65792.hp828109, r := 153382, t := 304120, hrt := by decide, hc1 := Block65792.hc1828109, hpExp := Block65792.hpExp828109, ht := by decide },
  { original := ⟨65872, by norm_num⟩, p := 828119, hp := Block65792.hp828119, r := 809217, t := 84115, hrt := by decide, hc1 := Block65792.hc1828119, hpExp := Block65792.hpExp828119, ht := by decide },
  { original := ⟨65873, by norm_num⟩, p := 828127, hp := Block65792.hp828127, r := 388341, t := 741691, hrt := by decide, hc1 := Block65792.hc1828127, hpExp := Block65792.hpExp828127, ht := by decide },
  { original := ⟨65874, by norm_num⟩, p := 828133, hp := Block65792.hp828133, r := 96991, t := 258186, hrt := by decide, hc1 := Block65792.hc1828133, hpExp := Block65792.hpExp828133, ht := by decide },
  { original := ⟨65875, by norm_num⟩, p := 828133, hp := Block65792.hp828133, r := 542726, t := 789130, hrt := by decide, hc1 := Block65792.hc1828133, hpExp := Block65792.hpExp828133, ht := by decide },
  { original := ⟨65876, by norm_num⟩, p := 828133, hp := Block65792.hp828133, r := 638768, t := 608950, hrt := by decide, hc1 := Block65792.hc1828133, hpExp := Block65792.hpExp828133, ht := by decide },
  { original := ⟨65877, by norm_num⟩, p := 828169, hp := Block65792.hp828169, r := 344297, t := 356970, hrt := by decide, hc1 := Block65792.hc1828169, hpExp := Block65792.hpExp828169, ht := by decide },
  { original := ⟨65878, by norm_num⟩, p := 828169, hp := Block65792.hp828169, r := 497278, t := 139577, hrt := by decide, hc1 := Block65792.hc1828169, hpExp := Block65792.hpExp828169, ht := by decide },
  { original := ⟨65879, by norm_num⟩, p := 828169, hp := Block65792.hp828169, r := 507065, t := 331622, hrt := by decide, hc1 := Block65792.hc1828169, hpExp := Block65792.hpExp828169, ht := by decide },
  { original := ⟨65880, by norm_num⟩, p := 828199, hp := Block65792.hp828199, r := 183754, t := 737000, hrt := by decide, hc1 := Block65792.hc1828199, hpExp := Block65792.hpExp828199, ht := by decide },
  { original := ⟨65881, by norm_num⟩, p := 828209, hp := Block65792.hp828209, r := 40456, t := 524795, hrt := by decide, hc1 := Block65792.hc1828209, hpExp := Block65792.hpExp828209, ht := by decide },
  { original := ⟨65882, by norm_num⟩, p := 828209, hp := Block65792.hp828209, r := 112156, t := 104856, hrt := by decide, hc1 := Block65792.hc1828209, hpExp := Block65792.hpExp828209, ht := by decide },
  { original := ⟨65883, by norm_num⟩, p := 828209, hp := Block65792.hp828209, r := 528141, t := 198558, hrt := by decide, hc1 := Block65792.hc1828209, hpExp := Block65792.hpExp828209, ht := by decide },
  { original := ⟨65884, by norm_num⟩, p := 828221, hp := Block65792.hp828221, r := 722130, t := 497972, hrt := by decide, hc1 := Block65792.hc1828221, hpExp := Block65792.hpExp828221, ht := by decide },
  { original := ⟨65885, by norm_num⟩, p := 828239, hp := Block65792.hp828239, r := 251662, t := 811522, hrt := by decide, hc1 := Block65792.hc1828239, hpExp := Block65792.hpExp828239, ht := by decide },
  { original := ⟨65886, by norm_num⟩, p := 828277, hp := Block65792.hp828277, r := 723353, t := 482304, hrt := by decide, hc1 := Block65792.hc1828277, hpExp := Block65792.hpExp828277, ht := by decide },
  { original := ⟨65887, by norm_num⟩, p := 828371, hp := Block65792.hp828371, r := 360967, t := 288161, hrt := by decide, hc1 := Block65792.hc1828371, hpExp := Block65792.hpExp828371, ht := by decide },
  { original := ⟨65888, by norm_num⟩, p := 828371, hp := Block65792.hp828371, r := 531036, t := 422930, hrt := by decide, hc1 := Block65792.hc1828371, hpExp := Block65792.hpExp828371, ht := by decide },
  { original := ⟨65889, by norm_num⟩, p := 828371, hp := Block65792.hp828371, r := 772268, t := 117280, hrt := by decide, hc1 := Block65792.hc1828371, hpExp := Block65792.hpExp828371, ht := by decide },
  { original := ⟨65890, by norm_num⟩, p := 828379, hp := Block65792.hp828379, r := 544836, t := 183511, hrt := by decide, hc1 := Block65792.hc1828379, hpExp := Block65792.hpExp828379, ht := by decide },
  { original := ⟨65891, by norm_num⟩, p := 828383, hp := Block65792.hp828383, r := 761079, t := 526431, hrt := by decide, hc1 := Block65792.hc1828383, hpExp := Block65792.hpExp828383, ht := by decide },
  { original := ⟨65892, by norm_num⟩, p := 828397, hp := Block65792.hp828397, r := 158392, t := 501607, hrt := by decide, hc1 := Block65792.hc1828397, hpExp := Block65792.hpExp828397, ht := by decide },
  { original := ⟨65893, by norm_num⟩, p := 828397, hp := Block65792.hp828397, r := 392569, t := 19244, hrt := by decide, hc1 := Block65792.hc1828397, hpExp := Block65792.hpExp828397, ht := by decide },
  { original := ⟨65894, by norm_num⟩, p := 828397, hp := Block65792.hp828397, r := 523824, t := 307546, hrt := by decide, hc1 := Block65792.hc1828397, hpExp := Block65792.hpExp828397, ht := by decide },
  { original := ⟨65895, by norm_num⟩, p := 828407, hp := Block65792.hp828407, r := 368178, t := 517148, hrt := by decide, hc1 := Block65792.hc1828407, hpExp := Block65792.hpExp828407, ht := by decide },
  { original := ⟨65896, by norm_num⟩, p := 828407, hp := Block65792.hp828407, r := 425621, t := 409004, hrt := by decide, hc1 := Block65792.hc1828407, hpExp := Block65792.hpExp828407, ht := by decide },
  { original := ⟨65897, by norm_num⟩, p := 828407, hp := Block65792.hp828407, r := 558003, t := 730662, hrt := by decide, hc1 := Block65792.hc1828407, hpExp := Block65792.hpExp828407, ht := by decide },
  { original := ⟨65898, by norm_num⟩, p := 828431, hp := Block65792.hp828431, r := 408014, t := 194129, hrt := by decide, hc1 := Block65792.hc1828431, hpExp := Block65792.hpExp828431, ht := by decide },
  { original := ⟨65899, by norm_num⟩, p := 828431, hp := Block65792.hp828431, r := 607636, t := 217552, hrt := by decide, hc1 := Block65792.hc1828431, hpExp := Block65792.hpExp828431, ht := by decide },
  { original := ⟨65900, by norm_num⟩, p := 828431, hp := Block65792.hp828431, r := 617841, t := 416750, hrt := by decide, hc1 := Block65792.hc1828431, hpExp := Block65792.hpExp828431, ht := by decide },
  { original := ⟨65901, by norm_num⟩, p := 828449, hp := Block65792.hp828449, r := 700970, t := 224411, hrt := by decide, hc1 := Block65792.hc1828449, hpExp := Block65792.hpExp828449, ht := by decide },
  { original := ⟨65902, by norm_num⟩, p := 828517, hp := Block65792.hp828517, r := 815010, t := 30595, hrt := by decide, hc1 := Block65792.hc1828517, hpExp := Block65792.hpExp828517, ht := by decide },
  { original := ⟨65903, by norm_num⟩, p := 828547, hp := Block65792.hp828547, r := 184843, t := 137471, hrt := by decide, hc1 := Block65792.hc1828547, hpExp := Block65792.hpExp828547, ht := by decide },
  { original := ⟨65904, by norm_num⟩, p := 828547, hp := Block65792.hp828547, r := 224992, t := 718570, hrt := by decide, hc1 := Block65792.hc1828547, hpExp := Block65792.hpExp828547, ht := by decide },
  { original := ⟨65905, by norm_num⟩, p := 828547, hp := Block65792.hp828547, r := 233966, t := 801053, hrt := by decide, hc1 := Block65792.hc1828547, hpExp := Block65792.hpExp828547, ht := by decide },
  { original := ⟨65906, by norm_num⟩, p := 828577, hp := Block65792.hp828577, r := 252064, t := 400188, hrt := by decide, hc1 := Block65792.hc1828577, hpExp := Block65792.hpExp828577, ht := by decide },
  { original := ⟨65907, by norm_num⟩, p := 828587, hp := Block65792.hp828587, r := 429393, t := 783134, hrt := by decide, hc1 := Block65792.hc1828587, hpExp := Block65792.hpExp828587, ht := by decide },
  { original := ⟨65908, by norm_num⟩, p := 828643, hp := Block65792.hp828643, r := 310383, t := 411149, hrt := by decide, hc1 := Block65792.hc1828643, hpExp := Block65792.hpExp828643, ht := by decide },
  { original := ⟨65909, by norm_num⟩, p := 828677, hp := Block65792.hp828677, r := 577525, t := 341099, hrt := by decide, hc1 := Block65792.hc1828677, hpExp := Block65792.hpExp828677, ht := by decide },
  { original := ⟨65910, by norm_num⟩, p := 828691, hp := Block65792.hp828691, r := 627705, t := 62724, hrt := by decide, hc1 := Block65792.hc1828691, hpExp := Block65792.hpExp828691, ht := by decide },
  { original := ⟨65911, by norm_num⟩, p := 828697, hp := Block65792.hp828697, r := 39902, t := 3719, hrt := by decide, hc1 := Block65792.hc1828697, hpExp := Block65792.hpExp828697, ht := by decide },
  { original := ⟨65912, by norm_num⟩, p := 828701, hp := Block65792.hp828701, r := 704469, t := 301372, hrt := by decide, hc1 := Block65792.hc1828701, hpExp := Block65792.hpExp828701, ht := by decide },
  { original := ⟨65913, by norm_num⟩, p := 828703, hp := Block65792.hp828703, r := 568942, t := 641362, hrt := by decide, hc1 := Block65792.hc1828703, hpExp := Block65792.hpExp828703, ht := by decide },
  { original := ⟨65914, by norm_num⟩, p := 828721, hp := Block65792.hp828721, r := 725066, t := 688614, hrt := by decide, hc1 := Block65792.hc1828721, hpExp := Block65792.hpExp828721, ht := by decide },
  { original := ⟨65915, by norm_num⟩, p := 828757, hp := Block65792.hp828757, r := 199078, t := 301713, hrt := by decide, hc1 := Block65792.hc1828757, hpExp := Block65792.hpExp828757, ht := by decide },
  { original := ⟨65916, by norm_num⟩, p := 828757, hp := Block65792.hp828757, r := 262687, t := 61122, hrt := by decide, hc1 := Block65792.hc1828757, hpExp := Block65792.hpExp828757, ht := by decide },
  { original := ⟨65917, by norm_num⟩, p := 828757, hp := Block65792.hp828757, r := 554391, t := 465922, hrt := by decide, hc1 := Block65792.hc1828757, hpExp := Block65792.hpExp828757, ht := by decide },
  { original := ⟨65918, by norm_num⟩, p := 828787, hp := Block65792.hp828787, r := 598397, t := 70951, hrt := by decide, hc1 := Block65792.hc1828787, hpExp := Block65792.hpExp828787, ht := by decide },
  { original := ⟨65919, by norm_num⟩, p := 828797, hp := Block65792.hp828797, r := 240464, t := 261374, hrt := by decide, hc1 := Block65792.hc1828797, hpExp := Block65792.hpExp828797, ht := by decide },
  { original := ⟨65920, by norm_num⟩, p := 828809, hp := Block65792.hp828809, r := 329377, t := 667011, hrt := by decide, hc1 := Block65792.hc1828809, hpExp := Block65792.hpExp828809, ht := by decide },
  { original := ⟨65921, by norm_num⟩, p := 828811, hp := Block65792.hp828811, r := 252432, t := 109659, hrt := by decide, hc1 := Block65792.hc1828811, hpExp := Block65792.hpExp828811, ht := by decide },
  { original := ⟨65922, by norm_num⟩, p := 828823, hp := Block65792.hp828823, r := 101616, t := 147945, hrt := by decide, hc1 := Block65792.hc1828823, hpExp := Block65792.hpExp828823, ht := by decide },
  { original := ⟨65923, by norm_num⟩, p := 828823, hp := Block65792.hp828823, r := 226165, t := 749733, hrt := by decide, hc1 := Block65792.hc1828823, hpExp := Block65792.hpExp828823, ht := by decide },
  { original := ⟨65924, by norm_num⟩, p := 828823, hp := Block65792.hp828823, r := 727332, t := 759968, hrt := by decide, hc1 := Block65792.hc1828823, hpExp := Block65792.hpExp828823, ht := by decide },
  { original := ⟨65925, by norm_num⟩, p := 828833, hp := Block65792.hp828833, r := 55357, t := 85456, hrt := by decide, hc1 := Block65792.hc1828833, hpExp := Block65792.hpExp828833, ht := by decide },
  { original := ⟨65926, by norm_num⟩, p := 828859, hp := Block65792.hp828859, r := 593335, t := 394443, hrt := by decide, hc1 := Block65792.hc1828859, hpExp := Block65792.hpExp828859, ht := by decide },
  { original := ⟨65927, by norm_num⟩, p := 828871, hp := Block65792.hp828871, r := 153111, t := 70773, hrt := by decide, hc1 := Block65792.hc1828871, hpExp := Block65792.hpExp828871, ht := by decide },
  { original := ⟨65928, by norm_num⟩, p := 828899, hp := Block65792.hp828899, r := 289861, t := 19258, hrt := by decide, hc1 := Block65792.hc1828899, hpExp := Block65792.hpExp828899, ht := by decide },
  { original := ⟨65929, by norm_num⟩, p := 828901, hp := Block65792.hp828901, r := 502507, t := 119932, hrt := by decide, hc1 := Block65792.hc1828901, hpExp := Block65792.hpExp828901, ht := by decide },
  { original := ⟨65930, by norm_num⟩, p := 828923, hp := Block65792.hp828923, r := 669762, t := 764963, hrt := by decide, hc1 := Block65792.hc1828923, hpExp := Block65792.hpExp828923, ht := by decide },
  { original := ⟨65931, by norm_num⟩, p := 828941, hp := Block65792.hp828941, r := 795581, t := 505929, hrt := by decide, hc1 := Block65792.hc1828941, hpExp := Block65792.hpExp828941, ht := by decide },
  { original := ⟨65932, by norm_num⟩, p := 828953, hp := Block65792.hp828953, r := 16759, t := 459376, hrt := by decide, hc1 := Block65792.hc1828953, hpExp := Block65792.hpExp828953, ht := by decide },
  { original := ⟨65933, by norm_num⟩, p := 829069, hp := Block65792.hp829069, r := 347560, t := 213455, hrt := by decide, hc1 := Block65792.hc1829069, hpExp := Block65792.hpExp829069, ht := by decide },
  { original := ⟨65934, by norm_num⟩, p := 829069, hp := Block65792.hp829069, r := 664867, t := 803550, hrt := by decide, hc1 := Block65792.hc1829069, hpExp := Block65792.hpExp829069, ht := by decide },
  { original := ⟨65935, by norm_num⟩, p := 829069, hp := Block65792.hp829069, r := 720918, t := 641133, hrt := by decide, hc1 := Block65792.hc1829069, hpExp := Block65792.hpExp829069, ht := by decide },
  { original := ⟨65936, by norm_num⟩, p := 829093, hp := Block65792.hp829093, r := 175794, t := 682661, hrt := by decide, hc1 := Block65792.hc1829093, hpExp := Block65792.hpExp829093, ht := by decide },
  { original := ⟨65937, by norm_num⟩, p := 829093, hp := Block65792.hp829093, r := 363590, t := 616190, hrt := by decide, hc1 := Block65792.hc1829093, hpExp := Block65792.hpExp829093, ht := by decide },
  { original := ⟨65938, by norm_num⟩, p := 829093, hp := Block65792.hp829093, r := 708090, t := 359335, hrt := by decide, hc1 := Block65792.hc1829093, hpExp := Block65792.hpExp829093, ht := by decide },
  { original := ⟨65939, by norm_num⟩, p := 829097, hp := Block65792.hp829097, r := 556560, t := 148316, hrt := by decide, hc1 := Block65792.hc1829097, hpExp := Block65792.hpExp829097, ht := by decide },
  { original := ⟨65940, by norm_num⟩, p := 829121, hp := Block65792.hp829121, r := 353420, t := 555170, hrt := by decide, hc1 := Block65792.hc1829121, hpExp := Block65792.hpExp829121, ht := by decide },
  { original := ⟨65941, by norm_num⟩, p := 829187, hp := Block65792.hp829187, r := 88526, t := 263131, hrt := by decide, hc1 := Block65792.hc1829187, hpExp := Block65792.hpExp829187, ht := by decide },
  { original := ⟨65942, by norm_num⟩, p := 829211, hp := Block65792.hp829211, r := 320305, t := 48160, hrt := by decide, hc1 := Block65792.hc1829211, hpExp := Block65792.hpExp829211, ht := by decide },
  { original := ⟨65943, by norm_num⟩, p := 829223, hp := Block65792.hp829223, r := 288458, t := 423594, hrt := by decide, hc1 := Block65792.hc1829223, hpExp := Block65792.hpExp829223, ht := by decide },
  { original := ⟨65944, by norm_num⟩, p := 829223, hp := Block65792.hp829223, r := 468103, t := 743313, hrt := by decide, hc1 := Block65792.hc1829223, hpExp := Block65792.hpExp829223, ht := by decide },
  { original := ⟨65945, by norm_num⟩, p := 829223, hp := Block65792.hp829223, r := 497071, t := 491539, hrt := by decide, hc1 := Block65792.hc1829223, hpExp := Block65792.hpExp829223, ht := by decide },
  { original := ⟨65946, by norm_num⟩, p := 829249, hp := Block65792.hp829249, r := 424542, t := 194573, hrt := by decide, hc1 := Block65792.hc1829249, hpExp := Block65792.hpExp829249, ht := by decide },
  { original := ⟨65947, by norm_num⟩, p := 829249, hp := Block65792.hp829249, r := 585650, t := 608448, hrt := by decide, hc1 := Block65792.hc1829249, hpExp := Block65792.hpExp829249, ht := by decide },
  { original := ⟨65948, by norm_num⟩, p := 829249, hp := Block65792.hp829249, r := 816067, t := 26228, hrt := by decide, hc1 := Block65792.hc1829249, hpExp := Block65792.hpExp829249, ht := by decide },
  { original := ⟨65949, by norm_num⟩, p := 829267, hp := Block65792.hp829267, r := 16484, t := 682823, hrt := by decide, hc1 := Block65792.hc1829267, hpExp := Block65792.hpExp829267, ht := by decide },
  { original := ⟨65950, by norm_num⟩, p := 829267, hp := Block65792.hp829267, r := 111705, t := 390057, hrt := by decide, hc1 := Block65792.hc1829267, hpExp := Block65792.hpExp829267, ht := by decide },
  { original := ⟨65951, by norm_num⟩, p := 829267, hp := Block65792.hp829267, r := 529314, t := 585654, hrt := by decide, hc1 := Block65792.hc1829267, hpExp := Block65792.hpExp829267, ht := by decide },
  { original := ⟨65952, by norm_num⟩, p := 829273, hp := Block65792.hp829273, r := 391931, t := 423691, hrt := by decide, hc1 := Block65792.hc1829273, hpExp := Block65792.hpExp829273, ht := by decide },
  { original := ⟨65953, by norm_num⟩, p := 829289, hp := Block65792.hp829289, r := 557197, t := 81842, hrt := by decide, hc1 := Block65792.hc1829289, hpExp := Block65792.hpExp829289, ht := by decide },
  { original := ⟨65954, by norm_num⟩, p := 829319, hp := Block65792.hp829319, r := 336866, t := 288574, hrt := by decide, hc1 := Block65792.hc1829319, hpExp := Block65792.hpExp829319, ht := by decide },
  { original := ⟨65955, by norm_num⟩, p := 829319, hp := Block65792.hp829319, r := 604062, t := 460941, hrt := by decide, hc1 := Block65792.hc1829319, hpExp := Block65792.hpExp829319, ht := by decide },
  { original := ⟨65956, by norm_num⟩, p := 829319, hp := Block65792.hp829319, r := 786795, t := 79804, hrt := by decide, hc1 := Block65792.hc1829319, hpExp := Block65792.hpExp829319, ht := by decide },
  { original := ⟨65957, by norm_num⟩, p := 829349, hp := Block65792.hp829349, r := 538877, t := 404026, hrt := by decide, hc1 := Block65792.hc1829349, hpExp := Block65792.hpExp829349, ht := by decide },
  { original := ⟨65958, by norm_num⟩, p := 829399, hp := Block65792.hp829399, r := 33788, t := 506087, hrt := by decide, hc1 := Block65792.hc1829399, hpExp := Block65792.hpExp829399, ht := by decide },
  { original := ⟨65959, by norm_num⟩, p := 829457, hp := Block65792.hp829457, r := 630992, t := 459293, hrt := by decide, hc1 := Block65792.hc1829457, hpExp := Block65792.hpExp829457, ht := by decide },
  { original := ⟨65960, by norm_num⟩, p := 829463, hp := Block65792.hp829463, r := 372686, t := 156366, hrt := by decide, hc1 := Block65792.hc1829463, hpExp := Block65792.hpExp829463, ht := by decide },
  { original := ⟨65961, by norm_num⟩, p := 829501, hp := Block65792.hp829501, r := 331674, t := 346363, hrt := by decide, hc1 := Block65792.hc1829501, hpExp := Block65792.hpExp829501, ht := by decide },
  { original := ⟨65962, by norm_num⟩, p := 829501, hp := Block65792.hp829501, r := 486722, t := 68136, hrt := by decide, hc1 := Block65792.hc1829501, hpExp := Block65792.hpExp829501, ht := by decide },
  { original := ⟨65963, by norm_num⟩, p := 829501, hp := Block65792.hp829501, r := 620970, t := 415002, hrt := by decide, hc1 := Block65792.hc1829501, hpExp := Block65792.hpExp829501, ht := by decide },
  { original := ⟨65964, by norm_num⟩, p := 829511, hp := Block65792.hp829511, r := 86559, t := 433590, hrt := by decide, hc1 := Block65792.hc1829511, hpExp := Block65792.hpExp829511, ht := by decide },
  { original := ⟨65965, by norm_num⟩, p := 829537, hp := Block65792.hp829537, r := 18775, t := 171510, hrt := by decide, hc1 := Block65792.hc1829537, hpExp := Block65792.hpExp829537, ht := by decide },
  { original := ⟨65966, by norm_num⟩, p := 829547, hp := Block65792.hp829547, r := 720825, t := 403409, hrt := by decide, hc1 := Block65792.hc1829547, hpExp := Block65792.hpExp829547, ht := by decide },
  { original := ⟨65967, by norm_num⟩, p := 829561, hp := Block65792.hp829561, r := 122290, t := 65935, hrt := by decide, hc1 := Block65792.hc1829561, hpExp := Block65792.hpExp829561, ht := by decide },
  { original := ⟨65968, by norm_num⟩, p := 829601, hp := Block65792.hp829601, r := 183194, t := 587268, hrt := by decide, hc1 := Block65792.hc1829601, hpExp := Block65792.hpExp829601, ht := by decide },
  { original := ⟨65969, by norm_num⟩, p := 829601, hp := Block65792.hp829601, r := 309161, t := 388989, hrt := by decide, hc1 := Block65792.hc1829601, hpExp := Block65792.hpExp829601, ht := by decide },
  { original := ⟨65970, by norm_num⟩, p := 829601, hp := Block65792.hp829601, r := 768350, t := 682945, hrt := by decide, hc1 := Block65792.hc1829601, hpExp := Block65792.hpExp829601, ht := by decide },
  { original := ⟨65971, by norm_num⟩, p := 829637, hp := Block65792.hp829637, r := 758189, t := 685510, hrt := by decide, hc1 := Block65792.hc1829637, hpExp := Block65792.hpExp829637, ht := by decide },
  { original := ⟨65972, by norm_num⟩, p := 829639, hp := Block65792.hp829639, r := 172039, t := 749767, hrt := by decide, hc1 := Block65792.hc1829639, hpExp := Block65792.hpExp829639, ht := by decide },
  { original := ⟨65973, by norm_num⟩, p := 829643, hp := Block65792.hp829643, r := 554365, t := 675434, hrt := by decide, hc1 := Block65792.hc1829643, hpExp := Block65792.hpExp829643, ht := by decide },
  { original := ⟨65974, by norm_num⟩, p := 829657, hp := Block65792.hp829657, r := 699665, t := 712350, hrt := by decide, hc1 := Block65792.hc1829657, hpExp := Block65792.hpExp829657, ht := by decide },
  { original := ⟨65975, by norm_num⟩, p := 829687, hp := Block65792.hp829687, r := 49412, t := 115898, hrt := by decide, hc1 := Block65792.hc1829687, hpExp := Block65792.hpExp829687, ht := by decide },
  { original := ⟨65976, by norm_num⟩, p := 829721, hp := Block65792.hp829721, r := 515619, t := 787650, hrt := by decide, hc1 := Block65792.hc1829721, hpExp := Block65792.hpExp829721, ht := by decide },
  { original := ⟨65977, by norm_num⟩, p := 829723, hp := Block65792.hp829723, r := 565468, t := 769176, hrt := by decide, hc1 := Block65792.hc1829723, hpExp := Block65792.hpExp829723, ht := by decide },
  { original := ⟨65978, by norm_num⟩, p := 829733, hp := Block65792.hp829733, r := 538673, t := 59481, hrt := by decide, hc1 := Block65792.hc1829733, hpExp := Block65792.hpExp829733, ht := by decide },
  { original := ⟨65979, by norm_num⟩, p := 829811, hp := Block65792.hp829811, r := 250627, t := 360285, hrt := by decide, hc1 := Block65792.hc1829811, hpExp := Block65792.hpExp829811, ht := by decide },
  { original := ⟨65980, by norm_num⟩, p := 829819, hp := Block65792.hp829819, r := 271851, t := 813979, hrt := by decide, hc1 := Block65792.hc1829819, hpExp := Block65792.hpExp829819, ht := by decide },
  { original := ⟨65981, by norm_num⟩, p := 829841, hp := Block65792.hp829841, r := 79325, t := 718549, hrt := by decide, hc1 := Block65792.hc1829841, hpExp := Block65792.hpExp829841, ht := by decide },
  { original := ⟨65982, by norm_num⟩, p := 829847, hp := Block65792.hp829847, r := 33702, t := 671810, hrt := by decide, hc1 := Block65792.hc1829847, hpExp := Block65792.hpExp829847, ht := by decide },
  { original := ⟨65983, by norm_num⟩, p := 829847, hp := Block65792.hp829847, r := 150268, t := 241940, hrt := by decide, hc1 := Block65792.hc1829847, hpExp := Block65792.hpExp829847, ht := by decide },
  { original := ⟨65984, by norm_num⟩, p := 829847, hp := Block65792.hp829847, r := 387379, t := 745944, hrt := by decide, hc1 := Block65792.hc1829847, hpExp := Block65792.hpExp829847, ht := by decide },
  { original := ⟨65985, by norm_num⟩, p := 829849, hp := Block65792.hp829849, r := 147577, t := 287191, hrt := by decide, hc1 := Block65792.hc1829849, hpExp := Block65792.hpExp829849, ht := by decide },
  { original := ⟨65986, by norm_num⟩, p := 829849, hp := Block65792.hp829849, r := 331638, t := 741244, hrt := by decide, hc1 := Block65792.hc1829849, hpExp := Block65792.hpExp829849, ht := by decide },
  { original := ⟨65987, by norm_num⟩, p := 829849, hp := Block65792.hp829849, r := 504457, t := 631263, hrt := by decide, hc1 := Block65792.hc1829849, hpExp := Block65792.hpExp829849, ht := by decide },
  { original := ⟨65988, by norm_num⟩, p := 829883, hp := Block65792.hp829883, r := 54016, t := 496326, hrt := by decide, hc1 := Block65792.hc1829883, hpExp := Block65792.hpExp829883, ht := by decide },
  { original := ⟨65989, by norm_num⟩, p := 829883, hp := Block65792.hp829883, r := 174276, t := 671360, hrt := by decide, hc1 := Block65792.hc1829883, hpExp := Block65792.hpExp829883, ht := by decide },
  { original := ⟨65990, by norm_num⟩, p := 829883, hp := Block65792.hp829883, r := 183693, t := 492080, hrt := by decide, hc1 := Block65792.hc1829883, hpExp := Block65792.hpExp829883, ht := by decide },
  { original := ⟨65991, by norm_num⟩, p := 829967, hp := Block65792.hp829967, r := 671903, t := 205716, hrt := by decide, hc1 := Block65792.hc1829967, hpExp := Block65792.hpExp829967, ht := by decide },
  { original := ⟨65992, by norm_num⟩, p := 829979, hp := Block65792.hp829979, r := 795366, t := 401199, hrt := by decide, hc1 := Block65792.hc1829979, hpExp := Block65792.hpExp829979, ht := by decide },
  { original := ⟨65993, by norm_num⟩, p := 829987, hp := Block65792.hp829987, r := 14165, t := 767678, hrt := by decide, hc1 := Block65792.hc1829987, hpExp := Block65792.hpExp829987, ht := by decide },
  { original := ⟨65994, by norm_num⟩, p := 829987, hp := Block65792.hp829987, r := 290542, t := 162501, hrt := by decide, hc1 := Block65792.hc1829987, hpExp := Block65792.hpExp829987, ht := by decide },
  { original := ⟨65995, by norm_num⟩, p := 829987, hp := Block65792.hp829987, r := 458928, t := 729795, hrt := by decide, hc1 := Block65792.hc1829987, hpExp := Block65792.hpExp829987, ht := by decide },
  { original := ⟨65996, by norm_num⟩, p := 829993, hp := Block65792.hp829993, r := 450310, t := 138614, hrt := by decide, hc1 := Block65792.hc1829993, hpExp := Block65792.hpExp829993, ht := by decide },
  { original := ⟨65997, by norm_num⟩, p := 830017, hp := Block65792.hp830017, r := 527547, t := 642883, hrt := by decide, hc1 := Block65792.hc1830017, hpExp := Block65792.hpExp830017, ht := by decide },
  { original := ⟨65998, by norm_num⟩, p := 830041, hp := Block65792.hp830041, r := 535461, t := 324200, hrt := by decide, hc1 := Block65792.hc1830041, hpExp := Block65792.hpExp830041, ht := by decide },
  { original := ⟨65999, by norm_num⟩, p := 830051, hp := Block65792.hp830051, r := 700799, t := 193269, hrt := by decide, hc1 := Block65792.hc1830051, hpExp := Block65792.hpExp830051, ht := by decide },
  { original := ⟨66000, by norm_num⟩, p := 830099, hp := Block65792.hp830099, r := 88161, t := 796190, hrt := by decide, hc1 := Block65792.hc1830099, hpExp := Block65792.hpExp830099, ht := by decide },
  { original := ⟨66001, by norm_num⟩, p := 830111, hp := Block65792.hp830111, r := 69880, t := 207142, hrt := by decide, hc1 := Block65792.hc1830111, hpExp := Block65792.hpExp830111, ht := by decide },
  { original := ⟨66002, by norm_num⟩, p := 830131, hp := Block65792.hp830131, r := 237900, t := 713276, hrt := by decide, hc1 := Block65792.hc1830131, hpExp := Block65792.hpExp830131, ht := by decide },
  { original := ⟨66003, by norm_num⟩, p := 830143, hp := Block65792.hp830143, r := 315169, t := 145951, hrt := by decide, hc1 := Block65792.hc1830143, hpExp := Block65792.hpExp830143, ht := by decide },
  { original := ⟨66004, by norm_num⟩, p := 830143, hp := Block65792.hp830143, r := 467643, t := 288197, hrt := by decide, hc1 := Block65792.hc1830143, hpExp := Block65792.hpExp830143, ht := by decide },
  { original := ⟨66005, by norm_num⟩, p := 830143, hp := Block65792.hp830143, r := 735931, t := 395995, hrt := by decide, hc1 := Block65792.hc1830143, hpExp := Block65792.hpExp830143, ht := by decide },
  { original := ⟨66006, by norm_num⟩, p := 830153, hp := Block65792.hp830153, r := 17720, t := 322455, hrt := by decide, hc1 := Block65792.hc1830153, hpExp := Block65792.hpExp830153, ht := by decide },
  { original := ⟨66007, by norm_num⟩, p := 830153, hp := Block65792.hp830153, r := 29570, t := 526523, hrt := by decide, hc1 := Block65792.hc1830153, hpExp := Block65792.hpExp830153, ht := by decide },
  { original := ⟨66008, by norm_num⟩, p := 830153, hp := Block65792.hp830153, r := 377888, t := 811328, hrt := by decide, hc1 := Block65792.hc1830153, hpExp := Block65792.hpExp830153, ht := by decide },
  { original := ⟨66009, by norm_num⟩, p := 830173, hp := Block65792.hp830173, r := 266801, t := 181726, hrt := by decide, hc1 := Block65792.hc1830173, hpExp := Block65792.hpExp830173, ht := by decide },
  { original := ⟨66010, by norm_num⟩, p := 830177, hp := Block65792.hp830177, r := 48189, t := 55224, hrt := by decide, hc1 := Block65792.hc1830177, hpExp := Block65792.hpExp830177, ht := by decide },
  { original := ⟨66011, by norm_num⟩, p := 830191, hp := Block65792.hp830191, r := 443378, t := 256714, hrt := by decide, hc1 := Block65792.hc1830191, hpExp := Block65792.hpExp830191, ht := by decide },
  { original := ⟨66012, by norm_num⟩, p := 830233, hp := Block65792.hp830233, r := 482323, t := 433039, hrt := by decide, hc1 := Block65792.hc1830233, hpExp := Block65792.hpExp830233, ht := by decide },
  { original := ⟨66013, by norm_num⟩, p := 830237, hp := Block65792.hp830237, r := 469647, t := 407771, hrt := by decide, hc1 := Block65792.hc1830237, hpExp := Block65792.hpExp830237, ht := by decide },
  { original := ⟨66014, by norm_num⟩, p := 830257, hp := Block65792.hp830257, r := 76004, t := 372026, hrt := by decide, hc1 := Block65792.hc1830257, hpExp := Block65792.hpExp830257, ht := by decide },
  { original := ⟨66015, by norm_num⟩, p := 830257, hp := Block65792.hp830257, r := 572317, t := 578455, hrt := by decide, hc1 := Block65792.hc1830257, hpExp := Block65792.hpExp830257, ht := by decide },
  { original := ⟨66016, by norm_num⟩, p := 830257, hp := Block65792.hp830257, r := 751855, t := 710033, hrt := by decide, hc1 := Block65792.hc1830257, hpExp := Block65792.hpExp830257, ht := by decide },
  { original := ⟨66017, by norm_num⟩, p := 830327, hp := Block65792.hp830327, r := 545257, t := 370442, hrt := by decide, hc1 := Block65792.hc1830327, hpExp := Block65792.hpExp830327, ht := by decide },
  { original := ⟨66018, by norm_num⟩, p := 830353, hp := Block65792.hp830353, r := 656942, t := 514, hrt := by decide, hc1 := Block65792.hc1830353, hpExp := Block65792.hpExp830353, ht := by decide },
  { original := ⟨66019, by norm_num⟩, p := 830363, hp := Block65792.hp830363, r := 776122, t := 351678, hrt := by decide, hc1 := Block65792.hc1830363, hpExp := Block65792.hpExp830363, ht := by decide },
  { original := ⟨66020, by norm_num⟩, p := 830383, hp := Block65792.hp830383, r := 394474, t := 655691, hrt := by decide, hc1 := Block65792.hc1830383, hpExp := Block65792.hpExp830383, ht := by decide },
  { original := ⟨66021, by norm_num⟩, p := 830387, hp := Block65792.hp830387, r := 807546, t := 23003, hrt := by decide, hc1 := Block65792.hc1830387, hpExp := Block65792.hpExp830387, ht := by decide },
  { original := ⟨66022, by norm_num⟩, p := 830413, hp := Block65792.hp830413, r := 125201, t := 442906, hrt := by decide, hc1 := Block65792.hc1830413, hpExp := Block65792.hpExp830413, ht := by decide },
  { original := ⟨66023, by norm_num⟩, p := 830413, hp := Block65792.hp830413, r := 546971, t := 532329, hrt := by decide, hc1 := Block65792.hc1830413, hpExp := Block65792.hpExp830413, ht := by decide },
  { original := ⟨66024, by norm_num⟩, p := 830413, hp := Block65792.hp830413, r := 618535, t := 685591, hrt := by decide, hc1 := Block65792.hc1830413, hpExp := Block65792.hpExp830413, ht := by decide },
  { original := ⟨66025, by norm_num⟩, p := 830419, hp := Block65792.hp830419, r := 57441, t := 225497, hrt := by decide, hc1 := Block65792.hc1830419, hpExp := Block65792.hpExp830419, ht := by decide },
  { original := ⟨66026, by norm_num⟩, p := 830419, hp := Block65792.hp830419, r := 89105, t := 317842, hrt := by decide, hc1 := Block65792.hc1830419, hpExp := Block65792.hpExp830419, ht := by decide },
  { original := ⟨66027, by norm_num⟩, p := 830419, hp := Block65792.hp830419, r := 543491, t := 287080, hrt := by decide, hc1 := Block65792.hc1830419, hpExp := Block65792.hpExp830419, ht := by decide },
  { original := ⟨66028, by norm_num⟩, p := 830441, hp := Block65792.hp830441, r := 732219, t := 753100, hrt := by decide, hc1 := Block65792.hc1830441, hpExp := Block65792.hpExp830441, ht := by decide },
  { original := ⟨66029, by norm_num⟩, p := 830449, hp := Block65792.hp830449, r := 333599, t := 439027, hrt := by decide, hc1 := Block65792.hc1830449, hpExp := Block65792.hpExp830449, ht := by decide },
  { original := ⟨66030, by norm_num⟩, p := 830497, hp := Block65792.hp830497, r := 395929, t := 294896, hrt := by decide, hc1 := Block65792.hc1830497, hpExp := Block65792.hpExp830497, ht := by decide },
  { original := ⟨66031, by norm_num⟩, p := 830513, hp := Block65792.hp830513, r := 556387, t := 726732, hrt := by decide, hc1 := Block65792.hc1830513, hpExp := Block65792.hpExp830513, ht := by decide },
  { original := ⟨66032, by norm_num⟩, p := 830513, hp := Block65792.hp830513, r := 596339, t := 183155, hrt := by decide, hc1 := Block65792.hc1830513, hpExp := Block65792.hpExp830513, ht := by decide },
  { original := ⟨66033, by norm_num⟩, p := 830513, hp := Block65792.hp830513, r := 788676, t := 751139, hrt := by decide, hc1 := Block65792.hc1830513, hpExp := Block65792.hpExp830513, ht := by decide },
  { original := ⟨66034, by norm_num⟩, p := 830549, hp := Block65792.hp830549, r := 370705, t := 408510, hrt := by decide, hc1 := Block65792.hc1830549, hpExp := Block65792.hpExp830549, ht := by decide },
  { original := ⟨66035, by norm_num⟩, p := 830561, hp := Block65792.hp830561, r := 322831, t := 765311, hrt := by decide, hc1 := Block65792.hc1830561, hpExp := Block65792.hpExp830561, ht := by decide },
  { original := ⟨66036, by norm_num⟩, p := 830567, hp := Block65792.hp830567, r := 797028, t := 655139, hrt := by decide, hc1 := Block65792.hc1830567, hpExp := Block65792.hpExp830567, ht := by decide },
  { original := ⟨66037, by norm_num⟩, p := 830587, hp := Block65792.hp830587, r := 526605, t := 637584, hrt := by decide, hc1 := Block65792.hc1830587, hpExp := Block65792.hpExp830587, ht := by decide },
  { original := ⟨66038, by norm_num⟩, p := 830591, hp := Block65792.hp830591, r := 370753, t := 442842, hrt := by decide, hc1 := Block65792.hc1830591, hpExp := Block65792.hpExp830591, ht := by decide },
  { original := ⟨66039, by norm_num⟩, p := 830591, hp := Block65792.hp830591, r := 601051, t := 470315, hrt := by decide, hc1 := Block65792.hc1830591, hpExp := Block65792.hpExp830591, ht := by decide },
  { original := ⟨66040, by norm_num⟩, p := 830591, hp := Block65792.hp830591, r := 790904, t := 748025, hrt := by decide, hc1 := Block65792.hc1830591, hpExp := Block65792.hpExp830591, ht := by decide },
  { original := ⟨66041, by norm_num⟩, p := 830597, hp := Block65792.hp830597, r := 249643, t := 238391, hrt := by decide, hc1 := Block65792.hc1830597, hpExp := Block65792.hpExp830597, ht := by decide },
  { original := ⟨66042, by norm_num⟩, p := 830617, hp := Block65792.hp830617, r := 484483, t := 546205, hrt := by decide, hc1 := Block65792.hc1830617, hpExp := Block65792.hpExp830617, ht := by decide },
  { original := ⟨66043, by norm_num⟩, p := 830639, hp := Block65792.hp830639, r := 98719, t := 199711, hrt := by decide, hc1 := Block65792.hc1830639, hpExp := Block65792.hpExp830639, ht := by decide },
  { original := ⟨66044, by norm_num⟩, p := 830677, hp := Block65792.hp830677, r := 400967, t := 271605, hrt := by decide, hc1 := Block65792.hc1830677, hpExp := Block65792.hpExp830677, ht := by decide },
  { original := ⟨66045, by norm_num⟩, p := 830729, hp := Block65792.hp830729, r := 17542, t := 40572, hrt := by decide, hc1 := Block65792.hc1830729, hpExp := Block65792.hpExp830729, ht := by decide },
  { original := ⟨66046, by norm_num⟩, p := 830729, hp := Block65792.hp830729, r := 171411, t := 802575, hrt := by decide, hc1 := Block65792.hc1830729, hpExp := Block65792.hpExp830729, ht := by decide },
  { original := ⟨66047, by norm_num⟩, p := 830729, hp := Block65792.hp830729, r := 657226, t := 818311, hrt := by decide, hc1 := Block65792.hc1830729, hpExp := Block65792.hpExp830729, ht := by decide },
  { original := ⟨66048, by norm_num⟩, p := 830741, hp := Block65792.hp830741, r := 733075, t := 441079, hrt := by decide, hc1 := Block65792.hc1830741, hpExp := Block65792.hpExp830741, ht := by decide },
  { original := ⟨66049, by norm_num⟩, p := 830743, hp := Block65792.hp830743, r := 762014, t := 983, hrt := by decide, hc1 := Block65792.hc1830743, hpExp := Block65792.hpExp830743, ht := by decide },
  { original := ⟨66050, by norm_num⟩, p := 830777, hp := Block65792.hp830777, r := 307934, t := 551901, hrt := by decide, hc1 := Block65792.hc1830777, hpExp := Block65792.hpExp830777, ht := by decide },
  { original := ⟨66051, by norm_num⟩, p := 830789, hp := Block65792.hp830789, r := 275695, t := 282421, hrt := by decide, hc1 := Block65792.hc1830789, hpExp := Block65792.hpExp830789, ht := by decide },
  { original := ⟨66052, by norm_num⟩, p := 830827, hp := Block65792.hp830827, r := 449807, t := 79312, hrt := by decide, hc1 := Block65792.hc1830827, hpExp := Block65792.hpExp830827, ht := by decide },
  { original := ⟨66053, by norm_num⟩, p := 830833, hp := Block65792.hp830833, r := 8062, t := 819335, hrt := by decide, hc1 := Block65792.hc1830833, hpExp := Block65792.hpExp830833, ht := by decide },
  { original := ⟨66054, by norm_num⟩, p := 830849, hp := Block65792.hp830849, r := 662277, t := 739672, hrt := by decide, hc1 := Block65792.hc1830849, hpExp := Block65792.hpExp830849, ht := by decide },
  { original := ⟨66055, by norm_num⟩, p := 830861, hp := Block65792.hp830861, r := 35136, t := 761681, hrt := by decide, hc1 := Block65792.hc1830861, hpExp := Block65792.hpExp830861, ht := by decide },
  { original := ⟨66056, by norm_num⟩, p := 830861, hp := Block65792.hp830861, r := 49096, t := 326892, hrt := by decide, hc1 := Block65792.hc1830861, hpExp := Block65792.hpExp830861, ht := by decide },
  { original := ⟨66057, by norm_num⟩, p := 830861, hp := Block65792.hp830861, r := 483569, t := 573149, hrt := by decide, hc1 := Block65792.hc1830861, hpExp := Block65792.hpExp830861, ht := by decide },
  { original := ⟨66058, by norm_num⟩, p := 830887, hp := Block65792.hp830887, r := 577004, t := 649333, hrt := by decide, hc1 := Block65792.hc1830887, hpExp := Block65792.hpExp830887, ht := by decide },
  { original := ⟨66059, by norm_num⟩, p := 830891, hp := Block65792.hp830891, r := 482063, t := 611702, hrt := by decide, hc1 := Block65792.hc1830891, hpExp := Block65792.hpExp830891, ht := by decide },
  { original := ⟨66060, by norm_num⟩, p := 830891, hp := Block65792.hp830891, r := 796918, t := 463932, hrt := by decide, hc1 := Block65792.hc1830891, hpExp := Block65792.hpExp830891, ht := by decide },
  { original := ⟨66061, by norm_num⟩, p := 830891, hp := Block65792.hp830891, r := 814337, t := 586148, hrt := by decide, hc1 := Block65792.hc1830891, hpExp := Block65792.hpExp830891, ht := by decide },
  { original := ⟨66062, by norm_num⟩, p := 830899, hp := Block65792.hp830899, r := 98359, t := 322284, hrt := by decide, hc1 := Block65792.hc1830899, hpExp := Block65792.hpExp830899, ht := by decide },
  { original := ⟨66063, by norm_num⟩, p := 830911, hp := Block65792.hp830911, r := 566330, t := 418351, hrt := by decide, hc1 := Block65792.hc1830911, hpExp := Block65792.hpExp830911, ht := by decide },
  { original := ⟨66064, by norm_num⟩, p := 830939, hp := Block65792.hp830939, r := 632689, t := 562340, hrt := by decide, hc1 := Block65792.hc1830939, hpExp := Block65792.hpExp830939, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime65792 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert65792 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert65792_original : CertSeq 65792 cert65792 := by intro i; fin_cases i <;> rfl

theorem cert65792_rawRoot (i : Fin 256) : rawEval (cert65792 i).p (cert65792 i).r = 0 := by
  exact cert_rawRoot (cert65792 i)

@[simp] theorem prime65792_absNorm (i : Fin 256) :
    (prime65792 i).asIdeal.absNorm = (cert65792 i).p := by
  simp [prime65792]

@[simp] theorem prime65792_inertiaDeg (i : Fin 256) :
    (prime65792 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime65792]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert65792_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert65792_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime65792_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime65792_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
