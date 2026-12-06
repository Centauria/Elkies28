import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block37888
theorem hp453637 : Nat.Prime 453637 := by norm_num
theorem hc1453637 : (K28Cubic.c1 : ZMod 453637) ≠ 0 := by decide
theorem hpExp453637 : ¬ 453637 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 453637 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp453641 : Nat.Prime 453641 := by norm_num
theorem hc1453641 : (K28Cubic.c1 : ZMod 453641) ≠ 0 := by decide
theorem hpExp453641 : ¬ 453641 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 453641 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp453643 : Nat.Prime 453643 := by norm_num
theorem hc1453643 : (K28Cubic.c1 : ZMod 453643) ≠ 0 := by decide
theorem hpExp453643 : ¬ 453643 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 453643 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp453667 : Nat.Prime 453667 := by norm_num
theorem hc1453667 : (K28Cubic.c1 : ZMod 453667) ≠ 0 := by decide
theorem hpExp453667 : ¬ 453667 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 453667 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp453671 : Nat.Prime 453671 := by norm_num
theorem hc1453671 : (K28Cubic.c1 : ZMod 453671) ≠ 0 := by decide
theorem hpExp453671 : ¬ 453671 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 453671 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp453707 : Nat.Prime 453707 := by norm_num
theorem hc1453707 : (K28Cubic.c1 : ZMod 453707) ≠ 0 := by decide
theorem hpExp453707 : ¬ 453707 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 453707 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp453709 : Nat.Prime 453709 := by norm_num
theorem hc1453709 : (K28Cubic.c1 : ZMod 453709) ≠ 0 := by decide
theorem hpExp453709 : ¬ 453709 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 453709 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp453737 : Nat.Prime 453737 := by norm_num
theorem hc1453737 : (K28Cubic.c1 : ZMod 453737) ≠ 0 := by decide
theorem hpExp453737 : ¬ 453737 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 453737 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp453797 : Nat.Prime 453797 := by norm_num
theorem hc1453797 : (K28Cubic.c1 : ZMod 453797) ≠ 0 := by decide
theorem hpExp453797 : ¬ 453797 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 453797 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp453799 : Nat.Prime 453799 := by norm_num
theorem hc1453799 : (K28Cubic.c1 : ZMod 453799) ≠ 0 := by decide
theorem hpExp453799 : ¬ 453799 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 453799 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp453823 : Nat.Prime 453823 := by norm_num
theorem hc1453823 : (K28Cubic.c1 : ZMod 453823) ≠ 0 := by decide
theorem hpExp453823 : ¬ 453823 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 453823 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp453847 : Nat.Prime 453847 := by norm_num
theorem hc1453847 : (K28Cubic.c1 : ZMod 453847) ≠ 0 := by decide
theorem hpExp453847 : ¬ 453847 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 453847 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp453851 : Nat.Prime 453851 := by norm_num
theorem hc1453851 : (K28Cubic.c1 : ZMod 453851) ≠ 0 := by decide
theorem hpExp453851 : ¬ 453851 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 453851 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp453889 : Nat.Prime 453889 := by norm_num
theorem hc1453889 : (K28Cubic.c1 : ZMod 453889) ≠ 0 := by decide
theorem hpExp453889 : ¬ 453889 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 453889 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp453907 : Nat.Prime 453907 := by norm_num
theorem hc1453907 : (K28Cubic.c1 : ZMod 453907) ≠ 0 := by decide
theorem hpExp453907 : ¬ 453907 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 453907 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp453913 : Nat.Prime 453913 := by norm_num
theorem hc1453913 : (K28Cubic.c1 : ZMod 453913) ≠ 0 := by decide
theorem hpExp453913 : ¬ 453913 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 453913 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp453931 : Nat.Prime 453931 := by norm_num
theorem hc1453931 : (K28Cubic.c1 : ZMod 453931) ≠ 0 := by decide
theorem hpExp453931 : ¬ 453931 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 453931 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp453949 : Nat.Prime 453949 := by norm_num
theorem hc1453949 : (K28Cubic.c1 : ZMod 453949) ≠ 0 := by decide
theorem hpExp453949 : ¬ 453949 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 453949 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp453961 : Nat.Prime 453961 := by norm_num
theorem hc1453961 : (K28Cubic.c1 : ZMod 453961) ≠ 0 := by decide
theorem hpExp453961 : ¬ 453961 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 453961 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp453977 : Nat.Prime 453977 := by norm_num
theorem hc1453977 : (K28Cubic.c1 : ZMod 453977) ≠ 0 := by decide
theorem hpExp453977 : ¬ 453977 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 453977 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp453983 : Nat.Prime 453983 := by norm_num
theorem hc1453983 : (K28Cubic.c1 : ZMod 453983) ≠ 0 := by decide
theorem hpExp453983 : ¬ 453983 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 453983 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp454009 : Nat.Prime 454009 := by norm_num
theorem hc1454009 : (K28Cubic.c1 : ZMod 454009) ≠ 0 := by decide
theorem hpExp454009 : ¬ 454009 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 454009 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp454021 : Nat.Prime 454021 := by norm_num
theorem hc1454021 : (K28Cubic.c1 : ZMod 454021) ≠ 0 := by decide
theorem hpExp454021 : ¬ 454021 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 454021 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp454031 : Nat.Prime 454031 := by norm_num
theorem hc1454031 : (K28Cubic.c1 : ZMod 454031) ≠ 0 := by decide
theorem hpExp454031 : ¬ 454031 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 454031 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp454033 : Nat.Prime 454033 := by norm_num
theorem hc1454033 : (K28Cubic.c1 : ZMod 454033) ≠ 0 := by decide
theorem hpExp454033 : ¬ 454033 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 454033 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp454039 : Nat.Prime 454039 := by norm_num
theorem hc1454039 : (K28Cubic.c1 : ZMod 454039) ≠ 0 := by decide
theorem hpExp454039 : ¬ 454039 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 454039 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp454061 : Nat.Prime 454061 := by norm_num
theorem hc1454061 : (K28Cubic.c1 : ZMod 454061) ≠ 0 := by decide
theorem hpExp454061 : ¬ 454061 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 454061 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp454063 : Nat.Prime 454063 := by norm_num
theorem hc1454063 : (K28Cubic.c1 : ZMod 454063) ≠ 0 := by decide
theorem hpExp454063 : ¬ 454063 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 454063 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp454079 : Nat.Prime 454079 := by norm_num
theorem hc1454079 : (K28Cubic.c1 : ZMod 454079) ≠ 0 := by decide
theorem hpExp454079 : ¬ 454079 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 454079 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp454109 : Nat.Prime 454109 := by norm_num
theorem hc1454109 : (K28Cubic.c1 : ZMod 454109) ≠ 0 := by decide
theorem hpExp454109 : ¬ 454109 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 454109 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp454141 : Nat.Prime 454141 := by norm_num
theorem hc1454141 : (K28Cubic.c1 : ZMod 454141) ≠ 0 := by decide
theorem hpExp454141 : ¬ 454141 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 454141 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp454151 : Nat.Prime 454151 := by norm_num
theorem hc1454151 : (K28Cubic.c1 : ZMod 454151) ≠ 0 := by decide
theorem hpExp454151 : ¬ 454151 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 454151 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp454199 : Nat.Prime 454199 := by norm_num
theorem hc1454199 : (K28Cubic.c1 : ZMod 454199) ≠ 0 := by decide
theorem hpExp454199 : ¬ 454199 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 454199 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp454229 : Nat.Prime 454229 := by norm_num
theorem hc1454229 : (K28Cubic.c1 : ZMod 454229) ≠ 0 := by decide
theorem hpExp454229 : ¬ 454229 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 454229 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp454231 : Nat.Prime 454231 := by norm_num
theorem hc1454231 : (K28Cubic.c1 : ZMod 454231) ≠ 0 := by decide
theorem hpExp454231 : ¬ 454231 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 454231 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp454247 : Nat.Prime 454247 := by norm_num
theorem hc1454247 : (K28Cubic.c1 : ZMod 454247) ≠ 0 := by decide
theorem hpExp454247 : ¬ 454247 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 454247 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp454253 : Nat.Prime 454253 := by norm_num
theorem hc1454253 : (K28Cubic.c1 : ZMod 454253) ≠ 0 := by decide
theorem hpExp454253 : ¬ 454253 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 454253 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp454277 : Nat.Prime 454277 := by norm_num
theorem hc1454277 : (K28Cubic.c1 : ZMod 454277) ≠ 0 := by decide
theorem hpExp454277 : ¬ 454277 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 454277 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp454303 : Nat.Prime 454303 := by norm_num
theorem hc1454303 : (K28Cubic.c1 : ZMod 454303) ≠ 0 := by decide
theorem hpExp454303 : ¬ 454303 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 454303 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp454331 : Nat.Prime 454331 := by norm_num
theorem hc1454331 : (K28Cubic.c1 : ZMod 454331) ≠ 0 := by decide
theorem hpExp454331 : ¬ 454331 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 454331 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp454351 : Nat.Prime 454351 := by norm_num
theorem hc1454351 : (K28Cubic.c1 : ZMod 454351) ≠ 0 := by decide
theorem hpExp454351 : ¬ 454351 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 454351 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp454379 : Nat.Prime 454379 := by norm_num
theorem hc1454379 : (K28Cubic.c1 : ZMod 454379) ≠ 0 := by decide
theorem hpExp454379 : ¬ 454379 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 454379 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp454387 : Nat.Prime 454387 := by norm_num
theorem hc1454387 : (K28Cubic.c1 : ZMod 454387) ≠ 0 := by decide
theorem hpExp454387 : ¬ 454387 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 454387 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp454453 : Nat.Prime 454453 := by norm_num
theorem hc1454453 : (K28Cubic.c1 : ZMod 454453) ≠ 0 := by decide
theorem hpExp454453 : ¬ 454453 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 454453 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp454501 : Nat.Prime 454501 := by norm_num
theorem hc1454501 : (K28Cubic.c1 : ZMod 454501) ≠ 0 := by decide
theorem hpExp454501 : ¬ 454501 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 454501 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp454507 : Nat.Prime 454507 := by norm_num
theorem hc1454507 : (K28Cubic.c1 : ZMod 454507) ≠ 0 := by decide
theorem hpExp454507 : ¬ 454507 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 454507 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp454513 : Nat.Prime 454513 := by norm_num
theorem hc1454513 : (K28Cubic.c1 : ZMod 454513) ≠ 0 := by decide
theorem hpExp454513 : ¬ 454513 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 454513 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp454541 : Nat.Prime 454541 := by norm_num
theorem hc1454541 : (K28Cubic.c1 : ZMod 454541) ≠ 0 := by decide
theorem hpExp454541 : ¬ 454541 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 454541 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp454543 : Nat.Prime 454543 := by norm_num
theorem hc1454543 : (K28Cubic.c1 : ZMod 454543) ≠ 0 := by decide
theorem hpExp454543 : ¬ 454543 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 454543 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp454577 : Nat.Prime 454577 := by norm_num
theorem hc1454577 : (K28Cubic.c1 : ZMod 454577) ≠ 0 := by decide
theorem hpExp454577 : ¬ 454577 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 454577 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp454609 : Nat.Prime 454609 := by norm_num
theorem hc1454609 : (K28Cubic.c1 : ZMod 454609) ≠ 0 := by decide
theorem hpExp454609 : ¬ 454609 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 454609 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp454627 : Nat.Prime 454627 := by norm_num
theorem hc1454627 : (K28Cubic.c1 : ZMod 454627) ≠ 0 := by decide
theorem hpExp454627 : ¬ 454627 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 454627 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp454637 : Nat.Prime 454637 := by norm_num
theorem hc1454637 : (K28Cubic.c1 : ZMod 454637) ≠ 0 := by decide
theorem hpExp454637 : ¬ 454637 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 454637 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp454673 : Nat.Prime 454673 := by norm_num
theorem hc1454673 : (K28Cubic.c1 : ZMod 454673) ≠ 0 := by decide
theorem hpExp454673 : ¬ 454673 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 454673 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp454679 : Nat.Prime 454679 := by norm_num
theorem hc1454679 : (K28Cubic.c1 : ZMod 454679) ≠ 0 := by decide
theorem hpExp454679 : ¬ 454679 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 454679 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp454709 : Nat.Prime 454709 := by norm_num
theorem hc1454709 : (K28Cubic.c1 : ZMod 454709) ≠ 0 := by decide
theorem hpExp454709 : ¬ 454709 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 454709 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp454721 : Nat.Prime 454721 := by norm_num
theorem hc1454721 : (K28Cubic.c1 : ZMod 454721) ≠ 0 := by decide
theorem hpExp454721 : ¬ 454721 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 454721 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp454723 : Nat.Prime 454723 := by norm_num
theorem hc1454723 : (K28Cubic.c1 : ZMod 454723) ≠ 0 := by decide
theorem hpExp454723 : ¬ 454723 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 454723 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp454763 : Nat.Prime 454763 := by norm_num
theorem hc1454763 : (K28Cubic.c1 : ZMod 454763) ≠ 0 := by decide
theorem hpExp454763 : ¬ 454763 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 454763 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp454799 : Nat.Prime 454799 := by norm_num
theorem hc1454799 : (K28Cubic.c1 : ZMod 454799) ≠ 0 := by decide
theorem hpExp454799 : ¬ 454799 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 454799 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp454823 : Nat.Prime 454823 := by norm_num
theorem hc1454823 : (K28Cubic.c1 : ZMod 454823) ≠ 0 := by decide
theorem hpExp454823 : ¬ 454823 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 454823 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp454849 : Nat.Prime 454849 := by norm_num
theorem hc1454849 : (K28Cubic.c1 : ZMod 454849) ≠ 0 := by decide
theorem hpExp454849 : ¬ 454849 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 454849 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp454859 : Nat.Prime 454859 := by norm_num
theorem hc1454859 : (K28Cubic.c1 : ZMod 454859) ≠ 0 := by decide
theorem hpExp454859 : ¬ 454859 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 454859 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp454907 : Nat.Prime 454907 := by norm_num
theorem hc1454907 : (K28Cubic.c1 : ZMod 454907) ≠ 0 := by decide
theorem hpExp454907 : ¬ 454907 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 454907 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp454921 : Nat.Prime 454921 := by norm_num
theorem hc1454921 : (K28Cubic.c1 : ZMod 454921) ≠ 0 := by decide
theorem hpExp454921 : ¬ 454921 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 454921 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp454943 : Nat.Prime 454943 := by norm_num
theorem hc1454943 : (K28Cubic.c1 : ZMod 454943) ≠ 0 := by decide
theorem hpExp454943 : ¬ 454943 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 454943 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp454967 : Nat.Prime 454967 := by norm_num
theorem hc1454967 : (K28Cubic.c1 : ZMod 454967) ≠ 0 := by decide
theorem hpExp454967 : ¬ 454967 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 454967 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp454969 : Nat.Prime 454969 := by norm_num
theorem hc1454969 : (K28Cubic.c1 : ZMod 454969) ≠ 0 := by decide
theorem hpExp454969 : ¬ 454969 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 454969 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp454973 : Nat.Prime 454973 := by norm_num
theorem hc1454973 : (K28Cubic.c1 : ZMod 454973) ≠ 0 := by decide
theorem hpExp454973 : ¬ 454973 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 454973 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp455003 : Nat.Prime 455003 := by norm_num
theorem hc1455003 : (K28Cubic.c1 : ZMod 455003) ≠ 0 := by decide
theorem hpExp455003 : ¬ 455003 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 455003 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp455011 : Nat.Prime 455011 := by norm_num
theorem hc1455011 : (K28Cubic.c1 : ZMod 455011) ≠ 0 := by decide
theorem hpExp455011 : ¬ 455011 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 455011 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp455033 : Nat.Prime 455033 := by norm_num
theorem hc1455033 : (K28Cubic.c1 : ZMod 455033) ≠ 0 := by decide
theorem hpExp455033 : ¬ 455033 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 455033 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp455053 : Nat.Prime 455053 := by norm_num
theorem hc1455053 : (K28Cubic.c1 : ZMod 455053) ≠ 0 := by decide
theorem hpExp455053 : ¬ 455053 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 455053 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp455093 : Nat.Prime 455093 := by norm_num
theorem hc1455093 : (K28Cubic.c1 : ZMod 455093) ≠ 0 := by decide
theorem hpExp455093 : ¬ 455093 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 455093 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp455123 : Nat.Prime 455123 := by norm_num
theorem hc1455123 : (K28Cubic.c1 : ZMod 455123) ≠ 0 := by decide
theorem hpExp455123 : ¬ 455123 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 455123 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp455149 : Nat.Prime 455149 := by norm_num
theorem hc1455149 : (K28Cubic.c1 : ZMod 455149) ≠ 0 := by decide
theorem hpExp455149 : ¬ 455149 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 455149 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp455159 : Nat.Prime 455159 := by norm_num
theorem hc1455159 : (K28Cubic.c1 : ZMod 455159) ≠ 0 := by decide
theorem hpExp455159 : ¬ 455159 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 455159 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp455167 : Nat.Prime 455167 := by norm_num
theorem hc1455167 : (K28Cubic.c1 : ZMod 455167) ≠ 0 := by decide
theorem hpExp455167 : ¬ 455167 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 455167 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp455171 : Nat.Prime 455171 := by norm_num
theorem hc1455171 : (K28Cubic.c1 : ZMod 455171) ≠ 0 := by decide
theorem hpExp455171 : ¬ 455171 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 455171 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp455201 : Nat.Prime 455201 := by norm_num
theorem hc1455201 : (K28Cubic.c1 : ZMod 455201) ≠ 0 := by decide
theorem hpExp455201 : ¬ 455201 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 455201 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp455219 : Nat.Prime 455219 := by norm_num
theorem hc1455219 : (K28Cubic.c1 : ZMod 455219) ≠ 0 := by decide
theorem hpExp455219 : ¬ 455219 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 455219 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp455227 : Nat.Prime 455227 := by norm_num
theorem hc1455227 : (K28Cubic.c1 : ZMod 455227) ≠ 0 := by decide
theorem hpExp455227 : ¬ 455227 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 455227 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp455233 : Nat.Prime 455233 := by norm_num
theorem hc1455233 : (K28Cubic.c1 : ZMod 455233) ≠ 0 := by decide
theorem hpExp455233 : ¬ 455233 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 455233 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp455237 : Nat.Prime 455237 := by norm_num
theorem hc1455237 : (K28Cubic.c1 : ZMod 455237) ≠ 0 := by decide
theorem hpExp455237 : ¬ 455237 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 455237 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp455263 : Nat.Prime 455263 := by norm_num
theorem hc1455263 : (K28Cubic.c1 : ZMod 455263) ≠ 0 := by decide
theorem hpExp455263 : ¬ 455263 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 455263 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp455269 : Nat.Prime 455269 := by norm_num
theorem hc1455269 : (K28Cubic.c1 : ZMod 455269) ≠ 0 := by decide
theorem hpExp455269 : ¬ 455269 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 455269 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp455309 : Nat.Prime 455309 := by norm_num
theorem hc1455309 : (K28Cubic.c1 : ZMod 455309) ≠ 0 := by decide
theorem hpExp455309 : ¬ 455309 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 455309 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp455317 : Nat.Prime 455317 := by norm_num
theorem hc1455317 : (K28Cubic.c1 : ZMod 455317) ≠ 0 := by decide
theorem hpExp455317 : ¬ 455317 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 455317 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp455321 : Nat.Prime 455321 := by norm_num
theorem hc1455321 : (K28Cubic.c1 : ZMod 455321) ≠ 0 := by decide
theorem hpExp455321 : ¬ 455321 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 455321 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp455333 : Nat.Prime 455333 := by norm_num
theorem hc1455333 : (K28Cubic.c1 : ZMod 455333) ≠ 0 := by decide
theorem hpExp455333 : ¬ 455333 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 455333 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp455341 : Nat.Prime 455341 := by norm_num
theorem hc1455341 : (K28Cubic.c1 : ZMod 455341) ≠ 0 := by decide
theorem hpExp455341 : ¬ 455341 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 455341 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp455393 : Nat.Prime 455393 := by norm_num
theorem hc1455393 : (K28Cubic.c1 : ZMod 455393) ≠ 0 := by decide
theorem hpExp455393 : ¬ 455393 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 455393 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp455419 : Nat.Prime 455419 := by norm_num
theorem hc1455419 : (K28Cubic.c1 : ZMod 455419) ≠ 0 := by decide
theorem hpExp455419 : ¬ 455419 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 455419 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp455431 : Nat.Prime 455431 := by norm_num
theorem hc1455431 : (K28Cubic.c1 : ZMod 455431) ≠ 0 := by decide
theorem hpExp455431 : ¬ 455431 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 455431 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp455437 : Nat.Prime 455437 := by norm_num
theorem hc1455437 : (K28Cubic.c1 : ZMod 455437) ≠ 0 := by decide
theorem hpExp455437 : ¬ 455437 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 455437 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp455461 : Nat.Prime 455461 := by norm_num
theorem hc1455461 : (K28Cubic.c1 : ZMod 455461) ≠ 0 := by decide
theorem hpExp455461 : ¬ 455461 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 455461 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp455479 : Nat.Prime 455479 := by norm_num
theorem hc1455479 : (K28Cubic.c1 : ZMod 455479) ≠ 0 := by decide
theorem hpExp455479 : ¬ 455479 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 455479 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp455489 : Nat.Prime 455489 := by norm_num
theorem hc1455489 : (K28Cubic.c1 : ZMod 455489) ≠ 0 := by decide
theorem hpExp455489 : ¬ 455489 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 455489 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp455491 : Nat.Prime 455491 := by norm_num
theorem hc1455491 : (K28Cubic.c1 : ZMod 455491) ≠ 0 := by decide
theorem hpExp455491 : ¬ 455491 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 455491 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp455513 : Nat.Prime 455513 := by norm_num
theorem hc1455513 : (K28Cubic.c1 : ZMod 455513) ≠ 0 := by decide
theorem hpExp455513 : ¬ 455513 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 455513 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp455527 : Nat.Prime 455527 := by norm_num
theorem hc1455527 : (K28Cubic.c1 : ZMod 455527) ≠ 0 := by decide
theorem hpExp455527 : ¬ 455527 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 455527 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp455531 : Nat.Prime 455531 := by norm_num
theorem hc1455531 : (K28Cubic.c1 : ZMod 455531) ≠ 0 := by decide
theorem hpExp455531 : ¬ 455531 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 455531 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp455537 : Nat.Prime 455537 := by norm_num
theorem hc1455537 : (K28Cubic.c1 : ZMod 455537) ≠ 0 := by decide
theorem hpExp455537 : ¬ 455537 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 455537 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp455573 : Nat.Prime 455573 := by norm_num
theorem hc1455573 : (K28Cubic.c1 : ZMod 455573) ≠ 0 := by decide
theorem hpExp455573 : ¬ 455573 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 455573 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp455579 : Nat.Prime 455579 := by norm_num
theorem hc1455579 : (K28Cubic.c1 : ZMod 455579) ≠ 0 := by decide
theorem hpExp455579 : ¬ 455579 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 455579 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp455597 : Nat.Prime 455597 := by norm_num
theorem hc1455597 : (K28Cubic.c1 : ZMod 455597) ≠ 0 := by decide
theorem hpExp455597 : ¬ 455597 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 455597 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp455659 : Nat.Prime 455659 := by norm_num
theorem hc1455659 : (K28Cubic.c1 : ZMod 455659) ≠ 0 := by decide
theorem hpExp455659 : ¬ 455659 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 455659 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp455681 : Nat.Prime 455681 := by norm_num
theorem hc1455681 : (K28Cubic.c1 : ZMod 455681) ≠ 0 := by decide
theorem hpExp455681 : ¬ 455681 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 455681 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp455687 : Nat.Prime 455687 := by norm_num
theorem hc1455687 : (K28Cubic.c1 : ZMod 455687) ≠ 0 := by decide
theorem hpExp455687 : ¬ 455687 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 455687 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp455701 : Nat.Prime 455701 := by norm_num
theorem hc1455701 : (K28Cubic.c1 : ZMod 455701) ≠ 0 := by decide
theorem hpExp455701 : ¬ 455701 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 455701 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp455711 : Nat.Prime 455711 := by norm_num
theorem hc1455711 : (K28Cubic.c1 : ZMod 455711) ≠ 0 := by decide
theorem hpExp455711 : ¬ 455711 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 455711 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp455783 : Nat.Prime 455783 := by norm_num
theorem hc1455783 : (K28Cubic.c1 : ZMod 455783) ≠ 0 := by decide
theorem hpExp455783 : ¬ 455783 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 455783 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp455827 : Nat.Prime 455827 := by norm_num
theorem hc1455827 : (K28Cubic.c1 : ZMod 455827) ≠ 0 := by decide
theorem hpExp455827 : ¬ 455827 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 455827 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp455831 : Nat.Prime 455831 := by norm_num
theorem hc1455831 : (K28Cubic.c1 : ZMod 455831) ≠ 0 := by decide
theorem hpExp455831 : ¬ 455831 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 455831 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp455863 : Nat.Prime 455863 := by norm_num
theorem hc1455863 : (K28Cubic.c1 : ZMod 455863) ≠ 0 := by decide
theorem hpExp455863 : ¬ 455863 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 455863 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp455899 : Nat.Prime 455899 := by norm_num
theorem hc1455899 : (K28Cubic.c1 : ZMod 455899) ≠ 0 := by decide
theorem hpExp455899 : ¬ 455899 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 455899 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp455933 : Nat.Prime 455933 := by norm_num
theorem hc1455933 : (K28Cubic.c1 : ZMod 455933) ≠ 0 := by decide
theorem hpExp455933 : ¬ 455933 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 455933 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp455977 : Nat.Prime 455977 := by norm_num
theorem hc1455977 : (K28Cubic.c1 : ZMod 455977) ≠ 0 := by decide
theorem hpExp455977 : ¬ 455977 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 455977 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp455993 : Nat.Prime 455993 := by norm_num
theorem hc1455993 : (K28Cubic.c1 : ZMod 455993) ≠ 0 := by decide
theorem hpExp455993 : ¬ 455993 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 455993 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp455999 : Nat.Prime 455999 := by norm_num
theorem hc1455999 : (K28Cubic.c1 : ZMod 455999) ≠ 0 := by decide
theorem hpExp455999 : ¬ 455999 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 455999 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp456023 : Nat.Prime 456023 := by norm_num
theorem hc1456023 : (K28Cubic.c1 : ZMod 456023) ≠ 0 := by decide
theorem hpExp456023 : ¬ 456023 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 456023 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp456047 : Nat.Prime 456047 := by norm_num
theorem hc1456047 : (K28Cubic.c1 : ZMod 456047) ≠ 0 := by decide
theorem hpExp456047 : ¬ 456047 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 456047 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp456061 : Nat.Prime 456061 := by norm_num
theorem hc1456061 : (K28Cubic.c1 : ZMod 456061) ≠ 0 := by decide
theorem hpExp456061 : ¬ 456061 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 456061 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp456091 : Nat.Prime 456091 := by norm_num
theorem hc1456091 : (K28Cubic.c1 : ZMod 456091) ≠ 0 := by decide
theorem hpExp456091 : ¬ 456091 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 456091 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp456119 : Nat.Prime 456119 := by norm_num
theorem hc1456119 : (K28Cubic.c1 : ZMod 456119) ≠ 0 := by decide
theorem hpExp456119 : ¬ 456119 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 456119 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp456149 : Nat.Prime 456149 := by norm_num
theorem hc1456149 : (K28Cubic.c1 : ZMod 456149) ≠ 0 := by decide
theorem hpExp456149 : ¬ 456149 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 456149 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp456151 : Nat.Prime 456151 := by norm_num
theorem hc1456151 : (K28Cubic.c1 : ZMod 456151) ≠ 0 := by decide
theorem hpExp456151 : ¬ 456151 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 456151 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp456193 : Nat.Prime 456193 := by norm_num
theorem hc1456193 : (K28Cubic.c1 : ZMod 456193) ≠ 0 := by decide
theorem hpExp456193 : ¬ 456193 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 456193 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp456233 : Nat.Prime 456233 := by norm_num
theorem hc1456233 : (K28Cubic.c1 : ZMod 456233) ≠ 0 := by decide
theorem hpExp456233 : ¬ 456233 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 456233 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp456241 : Nat.Prime 456241 := by norm_num
theorem hc1456241 : (K28Cubic.c1 : ZMod 456241) ≠ 0 := by decide
theorem hpExp456241 : ¬ 456241 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 456241 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp456283 : Nat.Prime 456283 := by norm_num
theorem hc1456283 : (K28Cubic.c1 : ZMod 456283) ≠ 0 := by decide
theorem hpExp456283 : ¬ 456283 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 456283 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp456349 : Nat.Prime 456349 := by norm_num
theorem hc1456349 : (K28Cubic.c1 : ZMod 456349) ≠ 0 := by decide
theorem hpExp456349 : ¬ 456349 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 456349 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp456353 : Nat.Prime 456353 := by norm_num
theorem hc1456353 : (K28Cubic.c1 : ZMod 456353) ≠ 0 := by decide
theorem hpExp456353 : ¬ 456353 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 456353 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp456367 : Nat.Prime 456367 := by norm_num
theorem hc1456367 : (K28Cubic.c1 : ZMod 456367) ≠ 0 := by decide
theorem hpExp456367 : ¬ 456367 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 456367 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp456377 : Nat.Prime 456377 := by norm_num
theorem hc1456377 : (K28Cubic.c1 : ZMod 456377) ≠ 0 := by decide
theorem hpExp456377 : ¬ 456377 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 456377 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp456403 : Nat.Prime 456403 := by norm_num
theorem hc1456403 : (K28Cubic.c1 : ZMod 456403) ≠ 0 := by decide
theorem hpExp456403 : ¬ 456403 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 456403 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp456409 : Nat.Prime 456409 := by norm_num
theorem hc1456409 : (K28Cubic.c1 : ZMod 456409) ≠ 0 := by decide
theorem hpExp456409 : ¬ 456409 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 456409 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp456427 : Nat.Prime 456427 := by norm_num
theorem hc1456427 : (K28Cubic.c1 : ZMod 456427) ≠ 0 := by decide
theorem hpExp456427 : ¬ 456427 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 456427 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp456439 : Nat.Prime 456439 := by norm_num
theorem hc1456439 : (K28Cubic.c1 : ZMod 456439) ≠ 0 := by decide
theorem hpExp456439 : ¬ 456439 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 456439 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp456461 : Nat.Prime 456461 := by norm_num
theorem hc1456461 : (K28Cubic.c1 : ZMod 456461) ≠ 0 := by decide
theorem hpExp456461 : ¬ 456461 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 456461 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp456503 : Nat.Prime 456503 := by norm_num
theorem hc1456503 : (K28Cubic.c1 : ZMod 456503) ≠ 0 := by decide
theorem hpExp456503 : ¬ 456503 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 456503 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp456523 : Nat.Prime 456523 := by norm_num
theorem hc1456523 : (K28Cubic.c1 : ZMod 456523) ≠ 0 := by decide
theorem hpExp456523 : ¬ 456523 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 456523 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp456529 : Nat.Prime 456529 := by norm_num
theorem hc1456529 : (K28Cubic.c1 : ZMod 456529) ≠ 0 := by decide
theorem hpExp456529 : ¬ 456529 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 456529 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp456553 : Nat.Prime 456553 := by norm_num
theorem hc1456553 : (K28Cubic.c1 : ZMod 456553) ≠ 0 := by decide
theorem hpExp456553 : ¬ 456553 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 456553 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp456557 : Nat.Prime 456557 := by norm_num
theorem hc1456557 : (K28Cubic.c1 : ZMod 456557) ≠ 0 := by decide
theorem hpExp456557 : ¬ 456557 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 456557 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp456571 : Nat.Prime 456571 := by norm_num
theorem hc1456571 : (K28Cubic.c1 : ZMod 456571) ≠ 0 := by decide
theorem hpExp456571 : ¬ 456571 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 456571 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp456581 : Nat.Prime 456581 := by norm_num
theorem hc1456581 : (K28Cubic.c1 : ZMod 456581) ≠ 0 := by decide
theorem hpExp456581 : ¬ 456581 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 456581 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp456587 : Nat.Prime 456587 := by norm_num
theorem hc1456587 : (K28Cubic.c1 : ZMod 456587) ≠ 0 := by decide
theorem hpExp456587 : ¬ 456587 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 456587 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp456611 : Nat.Prime 456611 := by norm_num
theorem hc1456611 : (K28Cubic.c1 : ZMod 456611) ≠ 0 := by decide
theorem hpExp456611 : ¬ 456611 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 456611 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp456623 : Nat.Prime 456623 := by norm_num
theorem hc1456623 : (K28Cubic.c1 : ZMod 456623) ≠ 0 := by decide
theorem hpExp456623 : ¬ 456623 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 456623 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp456649 : Nat.Prime 456649 := by norm_num
theorem hc1456649 : (K28Cubic.c1 : ZMod 456649) ≠ 0 := by decide
theorem hpExp456649 : ¬ 456649 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 456649 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp456679 : Nat.Prime 456679 := by norm_num
theorem hc1456679 : (K28Cubic.c1 : ZMod 456679) ≠ 0 := by decide
theorem hpExp456679 : ¬ 456679 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 456679 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp456683 : Nat.Prime 456683 := by norm_num
theorem hc1456683 : (K28Cubic.c1 : ZMod 456683) ≠ 0 := by decide
theorem hpExp456683 : ¬ 456683 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 456683 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp456697 : Nat.Prime 456697 := by norm_num
theorem hc1456697 : (K28Cubic.c1 : ZMod 456697) ≠ 0 := by decide
theorem hpExp456697 : ¬ 456697 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 456697 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp456727 : Nat.Prime 456727 := by norm_num
theorem hc1456727 : (K28Cubic.c1 : ZMod 456727) ≠ 0 := by decide
theorem hpExp456727 : ¬ 456727 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 456727 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp456763 : Nat.Prime 456763 := by norm_num
theorem hc1456763 : (K28Cubic.c1 : ZMod 456763) ≠ 0 := by decide
theorem hpExp456763 : ¬ 456763 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 456763 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp456769 : Nat.Prime 456769 := by norm_num
theorem hc1456769 : (K28Cubic.c1 : ZMod 456769) ≠ 0 := by decide
theorem hpExp456769 : ¬ 456769 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 456769 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp456809 : Nat.Prime 456809 := by norm_num
theorem hc1456809 : (K28Cubic.c1 : ZMod 456809) ≠ 0 := by decide
theorem hpExp456809 : ¬ 456809 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 456809 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp456811 : Nat.Prime 456811 := by norm_num
theorem hc1456811 : (K28Cubic.c1 : ZMod 456811) ≠ 0 := by decide
theorem hpExp456811 : ¬ 456811 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 456811 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp456821 : Nat.Prime 456821 := by norm_num
theorem hc1456821 : (K28Cubic.c1 : ZMod 456821) ≠ 0 := by decide
theorem hpExp456821 : ¬ 456821 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 456821 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp456871 : Nat.Prime 456871 := by norm_num
theorem hc1456871 : (K28Cubic.c1 : ZMod 456871) ≠ 0 := by decide
theorem hpExp456871 : ¬ 456871 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 456871 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp456877 : Nat.Prime 456877 := by norm_num
theorem hc1456877 : (K28Cubic.c1 : ZMod 456877) ≠ 0 := by decide
theorem hpExp456877 : ¬ 456877 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 456877 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp456899 : Nat.Prime 456899 := by norm_num
theorem hc1456899 : (K28Cubic.c1 : ZMod 456899) ≠ 0 := by decide
theorem hpExp456899 : ¬ 456899 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 456899 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp456923 : Nat.Prime 456923 := by norm_num
theorem hc1456923 : (K28Cubic.c1 : ZMod 456923) ≠ 0 := by decide
theorem hpExp456923 : ¬ 456923 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 456923 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp456991 : Nat.Prime 456991 := by norm_num
theorem hc1456991 : (K28Cubic.c1 : ZMod 456991) ≠ 0 := by decide
theorem hpExp456991 : ¬ 456991 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 456991 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp457003 : Nat.Prime 457003 := by norm_num
theorem hc1457003 : (K28Cubic.c1 : ZMod 457003) ≠ 0 := by decide
theorem hpExp457003 : ¬ 457003 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 457003 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp457013 : Nat.Prime 457013 := by norm_num
theorem hc1457013 : (K28Cubic.c1 : ZMod 457013) ≠ 0 := by decide
theorem hpExp457013 : ¬ 457013 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 457013 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp457021 : Nat.Prime 457021 := by norm_num
theorem hc1457021 : (K28Cubic.c1 : ZMod 457021) ≠ 0 := by decide
theorem hpExp457021 : ¬ 457021 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 457021 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp457049 : Nat.Prime 457049 := by norm_num
theorem hc1457049 : (K28Cubic.c1 : ZMod 457049) ≠ 0 := by decide
theorem hpExp457049 : ¬ 457049 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 457049 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp457057 : Nat.Prime 457057 := by norm_num
theorem hc1457057 : (K28Cubic.c1 : ZMod 457057) ≠ 0 := by decide
theorem hpExp457057 : ¬ 457057 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 457057 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp457087 : Nat.Prime 457087 := by norm_num
theorem hc1457087 : (K28Cubic.c1 : ZMod 457087) ≠ 0 := by decide
theorem hpExp457087 : ¬ 457087 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 457087 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp457091 : Nat.Prime 457091 := by norm_num
theorem hc1457091 : (K28Cubic.c1 : ZMod 457091) ≠ 0 := by decide
theorem hpExp457091 : ¬ 457091 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 457091 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp457097 : Nat.Prime 457097 := by norm_num
theorem hc1457097 : (K28Cubic.c1 : ZMod 457097) ≠ 0 := by decide
theorem hpExp457097 : ¬ 457097 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 457097 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp457099 : Nat.Prime 457099 := by norm_num
theorem hc1457099 : (K28Cubic.c1 : ZMod 457099) ≠ 0 := by decide
theorem hpExp457099 : ¬ 457099 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 457099 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block37888

/-- Raw-root certificates 37888 through 38143; original columns are stored explicitly. -/
def cert37888 : Fin 256 → RootCert := ![
  { original := ⟨37905, by norm_num⟩, p := 453637, hp := Block37888.hp453637, r := 255237, t := 378393, hrt := by decide, hc1 := Block37888.hc1453637, hpExp := Block37888.hpExp453637, ht := by decide },
  { original := ⟨37906, by norm_num⟩, p := 453641, hp := Block37888.hp453641, r := 7085, t := 150711, hrt := by decide, hc1 := Block37888.hc1453641, hpExp := Block37888.hpExp453641, ht := by decide },
  { original := ⟨37907, by norm_num⟩, p := 453641, hp := Block37888.hp453641, r := 58256, t := 8900, hrt := by decide, hc1 := Block37888.hc1453641, hpExp := Block37888.hpExp453641, ht := by decide },
  { original := ⟨37908, by norm_num⟩, p := 453641, hp := Block37888.hp453641, r := 407405, t := 294030, hrt := by decide, hc1 := Block37888.hc1453641, hpExp := Block37888.hpExp453641, ht := by decide },
  { original := ⟨37909, by norm_num⟩, p := 453643, hp := Block37888.hp453643, r := 448557, t := 174705, hrt := by decide, hc1 := Block37888.hc1453643, hpExp := Block37888.hpExp453643, ht := by decide },
  { original := ⟨37910, by norm_num⟩, p := 453667, hp := Block37888.hp453667, r := 212587, t := 301264, hrt := by decide, hc1 := Block37888.hc1453667, hpExp := Block37888.hpExp453667, ht := by decide },
  { original := ⟨37911, by norm_num⟩, p := 453671, hp := Block37888.hp453671, r := 345040, t := 405637, hrt := by decide, hc1 := Block37888.hc1453671, hpExp := Block37888.hpExp453671, ht := by decide },
  { original := ⟨37912, by norm_num⟩, p := 453707, hp := Block37888.hp453707, r := 130537, t := 409996, hrt := by decide, hc1 := Block37888.hc1453707, hpExp := Block37888.hpExp453707, ht := by decide },
  { original := ⟨37913, by norm_num⟩, p := 453707, hp := Block37888.hp453707, r := 341846, t := 439216, hrt := by decide, hc1 := Block37888.hc1453707, hpExp := Block37888.hpExp453707, ht := by decide },
  { original := ⟨37914, by norm_num⟩, p := 453707, hp := Block37888.hp453707, r := 420491, t := 58202, hrt := by decide, hc1 := Block37888.hc1453707, hpExp := Block37888.hpExp453707, ht := by decide },
  { original := ⟨37915, by norm_num⟩, p := 453709, hp := Block37888.hp453709, r := 439848, t := 353916, hrt := by decide, hc1 := Block37888.hc1453709, hpExp := Block37888.hpExp453709, ht := by decide },
  { original := ⟨37916, by norm_num⟩, p := 453737, hp := Block37888.hp453737, r := 326044, t := 300442, hrt := by decide, hc1 := Block37888.hc1453737, hpExp := Block37888.hpExp453737, ht := by decide },
  { original := ⟨37917, by norm_num⟩, p := 453797, hp := Block37888.hp453797, r := 4754, t := 175737, hrt := by decide, hc1 := Block37888.hc1453797, hpExp := Block37888.hpExp453797, ht := by decide },
  { original := ⟨37918, by norm_num⟩, p := 453799, hp := Block37888.hp453799, r := 342443, t := 16049, hrt := by decide, hc1 := Block37888.hc1453799, hpExp := Block37888.hpExp453799, ht := by decide },
  { original := ⟨37919, by norm_num⟩, p := 453799, hp := Block37888.hp453799, r := 360436, t := 116150, hrt := by decide, hc1 := Block37888.hc1453799, hpExp := Block37888.hpExp453799, ht := by decide },
  { original := ⟨37920, by norm_num⟩, p := 453799, hp := Block37888.hp453799, r := 394269, t := 321600, hrt := by decide, hc1 := Block37888.hc1453799, hpExp := Block37888.hpExp453799, ht := by decide },
  { original := ⟨37921, by norm_num⟩, p := 453823, hp := Block37888.hp453823, r := 417055, t := 398168, hrt := by decide, hc1 := Block37888.hc1453823, hpExp := Block37888.hpExp453823, ht := by decide },
  { original := ⟨37922, by norm_num⟩, p := 453847, hp := Block37888.hp453847, r := 120723, t := 424789, hrt := by decide, hc1 := Block37888.hc1453847, hpExp := Block37888.hpExp453847, ht := by decide },
  { original := ⟨37923, by norm_num⟩, p := 453851, hp := Block37888.hp453851, r := 122216, t := 338462, hrt := by decide, hc1 := Block37888.hc1453851, hpExp := Block37888.hpExp453851, ht := by decide },
  { original := ⟨37924, by norm_num⟩, p := 453851, hp := Block37888.hp453851, r := 128902, t := 267662, hrt := by decide, hc1 := Block37888.hc1453851, hpExp := Block37888.hpExp453851, ht := by decide },
  { original := ⟨37925, by norm_num⟩, p := 453851, hp := Block37888.hp453851, r := 297342, t := 301578, hrt := by decide, hc1 := Block37888.hc1453851, hpExp := Block37888.hpExp453851, ht := by decide },
  { original := ⟨37926, by norm_num⟩, p := 453889, hp := Block37888.hp453889, r := 416877, t := 21330, hrt := by decide, hc1 := Block37888.hc1453889, hpExp := Block37888.hpExp453889, ht := by decide },
  { original := ⟨37927, by norm_num⟩, p := 453907, hp := Block37888.hp453907, r := 220030, t := 182279, hrt := by decide, hc1 := Block37888.hc1453907, hpExp := Block37888.hpExp453907, ht := by decide },
  { original := ⟨37928, by norm_num⟩, p := 453913, hp := Block37888.hp453913, r := 258825, t := 133342, hrt := by decide, hc1 := Block37888.hc1453913, hpExp := Block37888.hpExp453913, ht := by decide },
  { original := ⟨37929, by norm_num⟩, p := 453913, hp := Block37888.hp453913, r := 336613, t := 387500, hrt := by decide, hc1 := Block37888.hc1453913, hpExp := Block37888.hpExp453913, ht := by decide },
  { original := ⟨37930, by norm_num⟩, p := 453913, hp := Block37888.hp453913, r := 364273, t := 386984, hrt := by decide, hc1 := Block37888.hc1453913, hpExp := Block37888.hpExp453913, ht := by decide },
  { original := ⟨37931, by norm_num⟩, p := 453931, hp := Block37888.hp453931, r := 75294, t := 284556, hrt := by decide, hc1 := Block37888.hc1453931, hpExp := Block37888.hpExp453931, ht := by decide },
  { original := ⟨37932, by norm_num⟩, p := 453949, hp := Block37888.hp453949, r := 320383, t := 7557, hrt := by decide, hc1 := Block37888.hc1453949, hpExp := Block37888.hpExp453949, ht := by decide },
  { original := ⟨37933, by norm_num⟩, p := 453961, hp := Block37888.hp453961, r := 398180, t := 114290, hrt := by decide, hc1 := Block37888.hc1453961, hpExp := Block37888.hpExp453961, ht := by decide },
  { original := ⟨37934, by norm_num⟩, p := 453977, hp := Block37888.hp453977, r := 179248, t := 206479, hrt := by decide, hc1 := Block37888.hc1453977, hpExp := Block37888.hpExp453977, ht := by decide },
  { original := ⟨37935, by norm_num⟩, p := 453977, hp := Block37888.hp453977, r := 192140, t := 38123, hrt := by decide, hc1 := Block37888.hc1453977, hpExp := Block37888.hpExp453977, ht := by decide },
  { original := ⟨37936, by norm_num⟩, p := 453977, hp := Block37888.hp453977, r := 315201, t := 209375, hrt := by decide, hc1 := Block37888.hc1453977, hpExp := Block37888.hpExp453977, ht := by decide },
  { original := ⟨37937, by norm_num⟩, p := 453983, hp := Block37888.hp453983, r := 131534, t := 383080, hrt := by decide, hc1 := Block37888.hc1453983, hpExp := Block37888.hpExp453983, ht := by decide },
  { original := ⟨37938, by norm_num⟩, p := 453983, hp := Block37888.hp453983, r := 157298, t := 163453, hrt := by decide, hc1 := Block37888.hc1453983, hpExp := Block37888.hpExp453983, ht := by decide },
  { original := ⟨37939, by norm_num⟩, p := 453983, hp := Block37888.hp453983, r := 316469, t := 361433, hrt := by decide, hc1 := Block37888.hc1453983, hpExp := Block37888.hpExp453983, ht := by decide },
  { original := ⟨37940, by norm_num⟩, p := 454009, hp := Block37888.hp454009, r := 305713, t := 172538, hrt := by decide, hc1 := Block37888.hc1454009, hpExp := Block37888.hpExp454009, ht := by decide },
  { original := ⟨37941, by norm_num⟩, p := 454021, hp := Block37888.hp454021, r := 322167, t := 128213, hrt := by decide, hc1 := Block37888.hc1454021, hpExp := Block37888.hpExp454021, ht := by decide },
  { original := ⟨37942, by norm_num⟩, p := 454031, hp := Block37888.hp454031, r := 94848, t := 311589, hrt := by decide, hc1 := Block37888.hc1454031, hpExp := Block37888.hpExp454031, ht := by decide },
  { original := ⟨37943, by norm_num⟩, p := 454033, hp := Block37888.hp454033, r := 275145, t := 408971, hrt := by decide, hc1 := Block37888.hc1454033, hpExp := Block37888.hpExp454033, ht := by decide },
  { original := ⟨37944, by norm_num⟩, p := 454039, hp := Block37888.hp454039, r := 15842, t := 158550, hrt := by decide, hc1 := Block37888.hc1454039, hpExp := Block37888.hpExp454039, ht := by decide },
  { original := ⟨37945, by norm_num⟩, p := 454039, hp := Block37888.hp454039, r := 20511, t := 76604, hrt := by decide, hc1 := Block37888.hc1454039, hpExp := Block37888.hpExp454039, ht := by decide },
  { original := ⟨37946, by norm_num⟩, p := 454039, hp := Block37888.hp454039, r := 215222, t := 218885, hrt := by decide, hc1 := Block37888.hc1454039, hpExp := Block37888.hpExp454039, ht := by decide },
  { original := ⟨37947, by norm_num⟩, p := 454061, hp := Block37888.hp454061, r := 63136, t := 117895, hrt := by decide, hc1 := Block37888.hc1454061, hpExp := Block37888.hpExp454061, ht := by decide },
  { original := ⟨37948, by norm_num⟩, p := 454061, hp := Block37888.hp454061, r := 234243, t := 148763, hrt := by decide, hc1 := Block37888.hc1454061, hpExp := Block37888.hpExp454061, ht := by decide },
  { original := ⟨37949, by norm_num⟩, p := 454061, hp := Block37888.hp454061, r := 402596, t := 187403, hrt := by decide, hc1 := Block37888.hc1454061, hpExp := Block37888.hpExp454061, ht := by decide },
  { original := ⟨37950, by norm_num⟩, p := 454063, hp := Block37888.hp454063, r := 256955, t := 222942, hrt := by decide, hc1 := Block37888.hc1454063, hpExp := Block37888.hpExp454063, ht := by decide },
  { original := ⟨37951, by norm_num⟩, p := 454079, hp := Block37888.hp454079, r := 11737, t := 149648, hrt := by decide, hc1 := Block37888.hc1454079, hpExp := Block37888.hpExp454079, ht := by decide },
  { original := ⟨37952, by norm_num⟩, p := 454109, hp := Block37888.hp454109, r := 432538, t := 387364, hrt := by decide, hc1 := Block37888.hc1454109, hpExp := Block37888.hpExp454109, ht := by decide },
  { original := ⟨37953, by norm_num⟩, p := 454141, hp := Block37888.hp454141, r := 111399, t := 234974, hrt := by decide, hc1 := Block37888.hc1454141, hpExp := Block37888.hpExp454141, ht := by decide },
  { original := ⟨37954, by norm_num⟩, p := 454141, hp := Block37888.hp454141, r := 122437, t := 67008, hrt := by decide, hc1 := Block37888.hc1454141, hpExp := Block37888.hpExp454141, ht := by decide },
  { original := ⟨37955, by norm_num⟩, p := 454141, hp := Block37888.hp454141, r := 411341, t := 152159, hrt := by decide, hc1 := Block37888.hc1454141, hpExp := Block37888.hpExp454141, ht := by decide },
  { original := ⟨37956, by norm_num⟩, p := 454151, hp := Block37888.hp454151, r := 256368, t := 407238, hrt := by decide, hc1 := Block37888.hc1454151, hpExp := Block37888.hpExp454151, ht := by decide },
  { original := ⟨37957, by norm_num⟩, p := 454199, hp := Block37888.hp454199, r := 91561, t := 100725, hrt := by decide, hc1 := Block37888.hc1454199, hpExp := Block37888.hpExp454199, ht := by decide },
  { original := ⟨37958, by norm_num⟩, p := 454229, hp := Block37888.hp454229, r := 26699, t := 148470, hrt := by decide, hc1 := Block37888.hc1454229, hpExp := Block37888.hpExp454229, ht := by decide },
  { original := ⟨37959, by norm_num⟩, p := 454229, hp := Block37888.hp454229, r := 364612, t := 453364, hrt := by decide, hc1 := Block37888.hc1454229, hpExp := Block37888.hpExp454229, ht := by decide },
  { original := ⟨37960, by norm_num⟩, p := 454229, hp := Block37888.hp454229, r := 422461, t := 306624, hrt := by decide, hc1 := Block37888.hc1454229, hpExp := Block37888.hpExp454229, ht := by decide },
  { original := ⟨37961, by norm_num⟩, p := 454231, hp := Block37888.hp454231, r := 400943, t := 148578, hrt := by decide, hc1 := Block37888.hc1454231, hpExp := Block37888.hpExp454231, ht := by decide },
  { original := ⟨37962, by norm_num⟩, p := 454247, hp := Block37888.hp454247, r := 156903, t := 152068, hrt := by decide, hc1 := Block37888.hc1454247, hpExp := Block37888.hpExp454247, ht := by decide },
  { original := ⟨37963, by norm_num⟩, p := 454253, hp := Block37888.hp454253, r := 194369, t := 80286, hrt := by decide, hc1 := Block37888.hc1454253, hpExp := Block37888.hpExp454253, ht := by decide },
  { original := ⟨37964, by norm_num⟩, p := 454277, hp := Block37888.hp454277, r := 7074, t := 362278, hrt := by decide, hc1 := Block37888.hc1454277, hpExp := Block37888.hpExp454277, ht := by decide },
  { original := ⟨37965, by norm_num⟩, p := 454303, hp := Block37888.hp454303, r := 320038, t := 49655, hrt := by decide, hc1 := Block37888.hc1454303, hpExp := Block37888.hpExp454303, ht := by decide },
  { original := ⟨37966, by norm_num⟩, p := 454331, hp := Block37888.hp454331, r := 450400, t := 274389, hrt := by decide, hc1 := Block37888.hc1454331, hpExp := Block37888.hpExp454331, ht := by decide },
  { original := ⟨37967, by norm_num⟩, p := 454351, hp := Block37888.hp454351, r := 224940, t := 87437, hrt := by decide, hc1 := Block37888.hc1454351, hpExp := Block37888.hpExp454351, ht := by decide },
  { original := ⟨37968, by norm_num⟩, p := 454379, hp := Block37888.hp454379, r := 158229, t := 142075, hrt := by decide, hc1 := Block37888.hc1454379, hpExp := Block37888.hpExp454379, ht := by decide },
  { original := ⟨37969, by norm_num⟩, p := 454379, hp := Block37888.hp454379, r := 227573, t := 159752, hrt := by decide, hc1 := Block37888.hc1454379, hpExp := Block37888.hpExp454379, ht := by decide },
  { original := ⟨37970, by norm_num⟩, p := 454379, hp := Block37888.hp454379, r := 325435, t := 152552, hrt := by decide, hc1 := Block37888.hc1454379, hpExp := Block37888.hpExp454379, ht := by decide },
  { original := ⟨37971, by norm_num⟩, p := 454387, hp := Block37888.hp454387, r := 241565, t := 395915, hrt := by decide, hc1 := Block37888.hc1454387, hpExp := Block37888.hpExp454387, ht := by decide },
  { original := ⟨37972, by norm_num⟩, p := 454453, hp := Block37888.hp454453, r := 26130, t := 208865, hrt := by decide, hc1 := Block37888.hc1454453, hpExp := Block37888.hpExp454453, ht := by decide },
  { original := ⟨37973, by norm_num⟩, p := 454501, hp := Block37888.hp454501, r := 200880, t := 19883, hrt := by decide, hc1 := Block37888.hc1454501, hpExp := Block37888.hpExp454501, ht := by decide },
  { original := ⟨37974, by norm_num⟩, p := 454507, hp := Block37888.hp454507, r := 280829, t := 319560, hrt := by decide, hc1 := Block37888.hc1454507, hpExp := Block37888.hpExp454507, ht := by decide },
  { original := ⟨37975, by norm_num⟩, p := 454507, hp := Block37888.hp454507, r := 390574, t := 180236, hrt := by decide, hc1 := Block37888.hc1454507, hpExp := Block37888.hpExp454507, ht := by decide },
  { original := ⟨37976, by norm_num⟩, p := 454507, hp := Block37888.hp454507, r := 434732, t := 409218, hrt := by decide, hc1 := Block37888.hc1454507, hpExp := Block37888.hpExp454507, ht := by decide },
  { original := ⟨37977, by norm_num⟩, p := 454513, hp := Block37888.hp454513, r := 323781, t := 291210, hrt := by decide, hc1 := Block37888.hc1454513, hpExp := Block37888.hpExp454513, ht := by decide },
  { original := ⟨37978, by norm_num⟩, p := 454541, hp := Block37888.hp454541, r := 295152, t := 102393, hrt := by decide, hc1 := Block37888.hc1454541, hpExp := Block37888.hpExp454541, ht := by decide },
  { original := ⟨37979, by norm_num⟩, p := 454543, hp := Block37888.hp454543, r := 118669, t := 169253, hrt := by decide, hc1 := Block37888.hc1454543, hpExp := Block37888.hpExp454543, ht := by decide },
  { original := ⟨37980, by norm_num⟩, p := 454577, hp := Block37888.hp454577, r := 41383, t := 358819, hrt := by decide, hc1 := Block37888.hc1454577, hpExp := Block37888.hpExp454577, ht := by decide },
  { original := ⟨37981, by norm_num⟩, p := 454609, hp := Block37888.hp454609, r := 69645, t := 90728, hrt := by decide, hc1 := Block37888.hc1454609, hpExp := Block37888.hpExp454609, ht := by decide },
  { original := ⟨37982, by norm_num⟩, p := 454609, hp := Block37888.hp454609, r := 117983, t := 443704, hrt := by decide, hc1 := Block37888.hc1454609, hpExp := Block37888.hpExp454609, ht := by decide },
  { original := ⟨37983, by norm_num⟩, p := 454609, hp := Block37888.hp454609, r := 403466, t := 374786, hrt := by decide, hc1 := Block37888.hc1454609, hpExp := Block37888.hpExp454609, ht := by decide },
  { original := ⟨37984, by norm_num⟩, p := 454627, hp := Block37888.hp454627, r := 80661, t := 367049, hrt := by decide, hc1 := Block37888.hc1454627, hpExp := Block37888.hpExp454627, ht := by decide },
  { original := ⟨37985, by norm_num⟩, p := 454637, hp := Block37888.hp454637, r := 285426, t := 326617, hrt := by decide, hc1 := Block37888.hc1454637, hpExp := Block37888.hpExp454637, ht := by decide },
  { original := ⟨37986, by norm_num⟩, p := 454673, hp := Block37888.hp454673, r := 323062, t := 374784, hrt := by decide, hc1 := Block37888.hc1454673, hpExp := Block37888.hpExp454673, ht := by decide },
  { original := ⟨37987, by norm_num⟩, p := 454673, hp := Block37888.hp454673, r := 386849, t := 247632, hrt := by decide, hc1 := Block37888.hc1454673, hpExp := Block37888.hpExp454673, ht := by decide },
  { original := ⟨37988, by norm_num⟩, p := 454673, hp := Block37888.hp454673, r := 430434, t := 286930, hrt := by decide, hc1 := Block37888.hc1454673, hpExp := Block37888.hpExp454673, ht := by decide },
  { original := ⟨37989, by norm_num⟩, p := 454679, hp := Block37888.hp454679, r := 328477, t := 249040, hrt := by decide, hc1 := Block37888.hc1454679, hpExp := Block37888.hpExp454679, ht := by decide },
  { original := ⟨37990, by norm_num⟩, p := 454709, hp := Block37888.hp454709, r := 402828, t := 12562, hrt := by decide, hc1 := Block37888.hc1454709, hpExp := Block37888.hpExp454709, ht := by decide },
  { original := ⟨37991, by norm_num⟩, p := 454721, hp := Block37888.hp454721, r := 117505, t := 437575, hrt := by decide, hc1 := Block37888.hc1454721, hpExp := Block37888.hpExp454721, ht := by decide },
  { original := ⟨37992, by norm_num⟩, p := 454721, hp := Block37888.hp454721, r := 328395, t := 88452, hrt := by decide, hc1 := Block37888.hc1454721, hpExp := Block37888.hpExp454721, ht := by decide },
  { original := ⟨37993, by norm_num⟩, p := 454721, hp := Block37888.hp454721, r := 360922, t := 383415, hrt := by decide, hc1 := Block37888.hc1454721, hpExp := Block37888.hpExp454721, ht := by decide },
  { original := ⟨37994, by norm_num⟩, p := 454723, hp := Block37888.hp454723, r := 74787, t := 41810, hrt := by decide, hc1 := Block37888.hc1454723, hpExp := Block37888.hpExp454723, ht := by decide },
  { original := ⟨37995, by norm_num⟩, p := 454763, hp := Block37888.hp454763, r := 234020, t := 168321, hrt := by decide, hc1 := Block37888.hc1454763, hpExp := Block37888.hpExp454763, ht := by decide },
  { original := ⟨37996, by norm_num⟩, p := 454799, hp := Block37888.hp454799, r := 186213, t := 58828, hrt := by decide, hc1 := Block37888.hc1454799, hpExp := Block37888.hpExp454799, ht := by decide },
  { original := ⟨37997, by norm_num⟩, p := 454823, hp := Block37888.hp454823, r := 105501, t := 229427, hrt := by decide, hc1 := Block37888.hc1454823, hpExp := Block37888.hpExp454823, ht := by decide },
  { original := ⟨37998, by norm_num⟩, p := 454849, hp := Block37888.hp454849, r := 353392, t := 405107, hrt := by decide, hc1 := Block37888.hc1454849, hpExp := Block37888.hpExp454849, ht := by decide },
  { original := ⟨37999, by norm_num⟩, p := 454859, hp := Block37888.hp454859, r := 15230, t := 327902, hrt := by decide, hc1 := Block37888.hc1454859, hpExp := Block37888.hpExp454859, ht := by decide },
  { original := ⟨38000, by norm_num⟩, p := 454907, hp := Block37888.hp454907, r := 208227, t := 66775, hrt := by decide, hc1 := Block37888.hc1454907, hpExp := Block37888.hpExp454907, ht := by decide },
  { original := ⟨38001, by norm_num⟩, p := 454921, hp := Block37888.hp454921, r := 222036, t := 198172, hrt := by decide, hc1 := Block37888.hc1454921, hpExp := Block37888.hpExp454921, ht := by decide },
  { original := ⟨38002, by norm_num⟩, p := 454943, hp := Block37888.hp454943, r := 328326, t := 236189, hrt := by decide, hc1 := Block37888.hc1454943, hpExp := Block37888.hpExp454943, ht := by decide },
  { original := ⟨38003, by norm_num⟩, p := 454967, hp := Block37888.hp454967, r := 73322, t := 199469, hrt := by decide, hc1 := Block37888.hc1454967, hpExp := Block37888.hpExp454967, ht := by decide },
  { original := ⟨38004, by norm_num⟩, p := 454969, hp := Block37888.hp454969, r := 103288, t := 22266, hrt := by decide, hc1 := Block37888.hc1454969, hpExp := Block37888.hpExp454969, ht := by decide },
  { original := ⟨38005, by norm_num⟩, p := 454973, hp := Block37888.hp454973, r := 371533, t := 328879, hrt := by decide, hc1 := Block37888.hc1454973, hpExp := Block37888.hpExp454973, ht := by decide },
  { original := ⟨38006, by norm_num⟩, p := 455003, hp := Block37888.hp455003, r := 32398, t := 10080, hrt := by decide, hc1 := Block37888.hc1455003, hpExp := Block37888.hpExp455003, ht := by decide },
  { original := ⟨38007, by norm_num⟩, p := 455003, hp := Block37888.hp455003, r := 236505, t := 445931, hrt := by decide, hc1 := Block37888.hc1455003, hpExp := Block37888.hpExp455003, ht := by decide },
  { original := ⟨38008, by norm_num⟩, p := 455003, hp := Block37888.hp455003, r := 413988, t := 453995, hrt := by decide, hc1 := Block37888.hc1455003, hpExp := Block37888.hpExp455003, ht := by decide },
  { original := ⟨38009, by norm_num⟩, p := 455011, hp := Block37888.hp455011, r := 18476, t := 52934, hrt := by decide, hc1 := Block37888.hc1455011, hpExp := Block37888.hpExp455011, ht := by decide },
  { original := ⟨38010, by norm_num⟩, p := 455033, hp := Block37888.hp455033, r := 363610, t := 216260, hrt := by decide, hc1 := Block37888.hc1455033, hpExp := Block37888.hpExp455033, ht := by decide },
  { original := ⟨38011, by norm_num⟩, p := 455053, hp := Block37888.hp455053, r := 62319, t := 119950, hrt := by decide, hc1 := Block37888.hc1455053, hpExp := Block37888.hpExp455053, ht := by decide },
  { original := ⟨38012, by norm_num⟩, p := 455093, hp := Block37888.hp455093, r := 373346, t := 92496, hrt := by decide, hc1 := Block37888.hc1455093, hpExp := Block37888.hpExp455093, ht := by decide },
  { original := ⟨38013, by norm_num⟩, p := 455123, hp := Block37888.hp455123, r := 417719, t := 50507, hrt := by decide, hc1 := Block37888.hc1455123, hpExp := Block37888.hpExp455123, ht := by decide },
  { original := ⟨38014, by norm_num⟩, p := 455149, hp := Block37888.hp455149, r := 381172, t := 69610, hrt := by decide, hc1 := Block37888.hc1455149, hpExp := Block37888.hpExp455149, ht := by decide },
  { original := ⟨38015, by norm_num⟩, p := 455159, hp := Block37888.hp455159, r := 21103, t := 180173, hrt := by decide, hc1 := Block37888.hc1455159, hpExp := Block37888.hpExp455159, ht := by decide },
  { original := ⟨38016, by norm_num⟩, p := 455167, hp := Block37888.hp455167, r := 153730, t := 129306, hrt := by decide, hc1 := Block37888.hc1455167, hpExp := Block37888.hpExp455167, ht := by decide },
  { original := ⟨38017, by norm_num⟩, p := 455171, hp := Block37888.hp455171, r := 288163, t := 407070, hrt := by decide, hc1 := Block37888.hc1455171, hpExp := Block37888.hpExp455171, ht := by decide },
  { original := ⟨38018, by norm_num⟩, p := 455201, hp := Block37888.hp455201, r := 359572, t := 32278, hrt := by decide, hc1 := Block37888.hc1455201, hpExp := Block37888.hpExp455201, ht := by decide },
  { original := ⟨38019, by norm_num⟩, p := 455219, hp := Block37888.hp455219, r := 49652, t := 66973, hrt := by decide, hc1 := Block37888.hc1455219, hpExp := Block37888.hpExp455219, ht := by decide },
  { original := ⟨38020, by norm_num⟩, p := 455227, hp := Block37888.hp455227, r := 22217, t := 251844, hrt := by decide, hc1 := Block37888.hc1455227, hpExp := Block37888.hpExp455227, ht := by decide },
  { original := ⟨38021, by norm_num⟩, p := 455227, hp := Block37888.hp455227, r := 337025, t := 320627, hrt := by decide, hc1 := Block37888.hc1455227, hpExp := Block37888.hpExp455227, ht := by decide },
  { original := ⟨38022, by norm_num⟩, p := 455227, hp := Block37888.hp455227, r := 453973, t := 337983, hrt := by decide, hc1 := Block37888.hc1455227, hpExp := Block37888.hpExp455227, ht := by decide },
  { original := ⟨38023, by norm_num⟩, p := 455233, hp := Block37888.hp455233, r := 299605, t := 19078, hrt := by decide, hc1 := Block37888.hc1455233, hpExp := Block37888.hpExp455233, ht := by decide },
  { original := ⟨38024, by norm_num⟩, p := 455237, hp := Block37888.hp455237, r := 97215, t := 158559, hrt := by decide, hc1 := Block37888.hc1455237, hpExp := Block37888.hpExp455237, ht := by decide },
  { original := ⟨38025, by norm_num⟩, p := 455263, hp := Block37888.hp455263, r := 172612, t := 40652, hrt := by decide, hc1 := Block37888.hc1455263, hpExp := Block37888.hpExp455263, ht := by decide },
  { original := ⟨38026, by norm_num⟩, p := 455269, hp := Block37888.hp455269, r := 442684, t := 248330, hrt := by decide, hc1 := Block37888.hc1455269, hpExp := Block37888.hpExp455269, ht := by decide },
  { original := ⟨38027, by norm_num⟩, p := 455309, hp := Block37888.hp455309, r := 282118, t := 114913, hrt := by decide, hc1 := Block37888.hc1455309, hpExp := Block37888.hpExp455309, ht := by decide },
  { original := ⟨38028, by norm_num⟩, p := 455317, hp := Block37888.hp455317, r := 190928, t := 186847, hrt := by decide, hc1 := Block37888.hc1455317, hpExp := Block37888.hpExp455317, ht := by decide },
  { original := ⟨38029, by norm_num⟩, p := 455317, hp := Block37888.hp455317, r := 355714, t := 693, hrt := by decide, hc1 := Block37888.hc1455317, hpExp := Block37888.hpExp455317, ht := by decide },
  { original := ⟨38030, by norm_num⟩, p := 455317, hp := Block37888.hp455317, r := 395955, t := 267777, hrt := by decide, hc1 := Block37888.hc1455317, hpExp := Block37888.hpExp455317, ht := by decide },
  { original := ⟨38031, by norm_num⟩, p := 455321, hp := Block37888.hp455321, r := 48355, t := 51398, hrt := by decide, hc1 := Block37888.hc1455321, hpExp := Block37888.hpExp455321, ht := by decide },
  { original := ⟨38032, by norm_num⟩, p := 455333, hp := Block37888.hp455333, r := 45845, t := 186663, hrt := by decide, hc1 := Block37888.hc1455333, hpExp := Block37888.hpExp455333, ht := by decide },
  { original := ⟨38033, by norm_num⟩, p := 455341, hp := Block37888.hp455341, r := 6232, t := 417608, hrt := by decide, hc1 := Block37888.hc1455341, hpExp := Block37888.hpExp455341, ht := by decide },
  { original := ⟨38034, by norm_num⟩, p := 455341, hp := Block37888.hp455341, r := 47464, t := 290082, hrt := by decide, hc1 := Block37888.hc1455341, hpExp := Block37888.hpExp455341, ht := by decide },
  { original := ⟨38035, by norm_num⟩, p := 455341, hp := Block37888.hp455341, r := 162737, t := 202992, hrt := by decide, hc1 := Block37888.hc1455341, hpExp := Block37888.hpExp455341, ht := by decide },
  { original := ⟨38036, by norm_num⟩, p := 455393, hp := Block37888.hp455393, r := 18363, t := 253739, hrt := by decide, hc1 := Block37888.hc1455393, hpExp := Block37888.hpExp455393, ht := by decide },
  { original := ⟨38037, by norm_num⟩, p := 455419, hp := Block37888.hp455419, r := 231365, t := 235269, hrt := by decide, hc1 := Block37888.hc1455419, hpExp := Block37888.hpExp455419, ht := by decide },
  { original := ⟨38038, by norm_num⟩, p := 455431, hp := Block37888.hp455431, r := 141819, t := 199091, hrt := by decide, hc1 := Block37888.hc1455431, hpExp := Block37888.hpExp455431, ht := by decide },
  { original := ⟨38039, by norm_num⟩, p := 455431, hp := Block37888.hp455431, r := 260139, t := 36527, hrt := by decide, hc1 := Block37888.hc1455431, hpExp := Block37888.hpExp455431, ht := by decide },
  { original := ⟨38040, by norm_num⟩, p := 455431, hp := Block37888.hp455431, r := 308378, t := 219813, hrt := by decide, hc1 := Block37888.hc1455431, hpExp := Block37888.hpExp455431, ht := by decide },
  { original := ⟨38041, by norm_num⟩, p := 455437, hp := Block37888.hp455437, r := 437828, t := 171530, hrt := by decide, hc1 := Block37888.hc1455437, hpExp := Block37888.hpExp455437, ht := by decide },
  { original := ⟨38042, by norm_num⟩, p := 455461, hp := Block37888.hp455461, r := 244723, t := 122836, hrt := by decide, hc1 := Block37888.hc1455461, hpExp := Block37888.hpExp455461, ht := by decide },
  { original := ⟨38043, by norm_num⟩, p := 455479, hp := Block37888.hp455479, r := 316187, t := 425146, hrt := by decide, hc1 := Block37888.hc1455479, hpExp := Block37888.hpExp455479, ht := by decide },
  { original := ⟨38044, by norm_num⟩, p := 455489, hp := Block37888.hp455489, r := 10921, t := 125820, hrt := by decide, hc1 := Block37888.hc1455489, hpExp := Block37888.hpExp455489, ht := by decide },
  { original := ⟨38045, by norm_num⟩, p := 455491, hp := Block37888.hp455491, r := 436664, t := 400167, hrt := by decide, hc1 := Block37888.hc1455491, hpExp := Block37888.hpExp455491, ht := by decide },
  { original := ⟨38046, by norm_num⟩, p := 455513, hp := Block37888.hp455513, r := 162111, t := 385015, hrt := by decide, hc1 := Block37888.hc1455513, hpExp := Block37888.hpExp455513, ht := by decide },
  { original := ⟨38047, by norm_num⟩, p := 455513, hp := Block37888.hp455513, r := 322749, t := 140929, hrt := by decide, hc1 := Block37888.hc1455513, hpExp := Block37888.hpExp455513, ht := by decide },
  { original := ⟨38048, by norm_num⟩, p := 455513, hp := Block37888.hp455513, r := 449678, t := 385082, hrt := by decide, hc1 := Block37888.hc1455513, hpExp := Block37888.hpExp455513, ht := by decide },
  { original := ⟨38049, by norm_num⟩, p := 455527, hp := Block37888.hp455527, r := 300267, t := 159252, hrt := by decide, hc1 := Block37888.hc1455527, hpExp := Block37888.hpExp455527, ht := by decide },
  { original := ⟨38050, by norm_num⟩, p := 455531, hp := Block37888.hp455531, r := 246665, t := 154535, hrt := by decide, hc1 := Block37888.hc1455531, hpExp := Block37888.hpExp455531, ht := by decide },
  { original := ⟨38051, by norm_num⟩, p := 455537, hp := Block37888.hp455537, r := 125853, t := 161948, hrt := by decide, hc1 := Block37888.hc1455537, hpExp := Block37888.hpExp455537, ht := by decide },
  { original := ⟨38052, by norm_num⟩, p := 455573, hp := Block37888.hp455573, r := 352354, t := 384889, hrt := by decide, hc1 := Block37888.hc1455573, hpExp := Block37888.hpExp455573, ht := by decide },
  { original := ⟨38053, by norm_num⟩, p := 455579, hp := Block37888.hp455579, r := 151240, t := 366863, hrt := by decide, hc1 := Block37888.hc1455579, hpExp := Block37888.hpExp455579, ht := by decide },
  { original := ⟨38054, by norm_num⟩, p := 455579, hp := Block37888.hp455579, r := 293613, t := 381086, hrt := by decide, hc1 := Block37888.hc1455579, hpExp := Block37888.hpExp455579, ht := by decide },
  { original := ⟨38055, by norm_num⟩, p := 455579, hp := Block37888.hp455579, r := 399356, t := 163209, hrt := by decide, hc1 := Block37888.hc1455579, hpExp := Block37888.hpExp455579, ht := by decide },
  { original := ⟨38056, by norm_num⟩, p := 455597, hp := Block37888.hp455597, r := 112730, t := 431034, hrt := by decide, hc1 := Block37888.hc1455597, hpExp := Block37888.hpExp455597, ht := by decide },
  { original := ⟨38057, by norm_num⟩, p := 455659, hp := Block37888.hp455659, r := 67727, t := 277926, hrt := by decide, hc1 := Block37888.hc1455659, hpExp := Block37888.hpExp455659, ht := by decide },
  { original := ⟨38058, by norm_num⟩, p := 455681, hp := Block37888.hp455681, r := 427210, t := 404425, hrt := by decide, hc1 := Block37888.hc1455681, hpExp := Block37888.hpExp455681, ht := by decide },
  { original := ⟨38059, by norm_num⟩, p := 455687, hp := Block37888.hp455687, r := 156561, t := 366353, hrt := by decide, hc1 := Block37888.hc1455687, hpExp := Block37888.hpExp455687, ht := by decide },
  { original := ⟨38060, by norm_num⟩, p := 455701, hp := Block37888.hp455701, r := 285584, t := 282989, hrt := by decide, hc1 := Block37888.hc1455701, hpExp := Block37888.hpExp455701, ht := by decide },
  { original := ⟨38061, by norm_num⟩, p := 455711, hp := Block37888.hp455711, r := 407922, t := 83201, hrt := by decide, hc1 := Block37888.hc1455711, hpExp := Block37888.hpExp455711, ht := by decide },
  { original := ⟨38062, by norm_num⟩, p := 455783, hp := Block37888.hp455783, r := 272767, t := 116842, hrt := by decide, hc1 := Block37888.hc1455783, hpExp := Block37888.hpExp455783, ht := by decide },
  { original := ⟨38063, by norm_num⟩, p := 455827, hp := Block37888.hp455827, r := 110544, t := 226079, hrt := by decide, hc1 := Block37888.hc1455827, hpExp := Block37888.hpExp455827, ht := by decide },
  { original := ⟨38064, by norm_num⟩, p := 455831, hp := Block37888.hp455831, r := 431323, t := 138771, hrt := by decide, hc1 := Block37888.hc1455831, hpExp := Block37888.hpExp455831, ht := by decide },
  { original := ⟨38065, by norm_num⟩, p := 455863, hp := Block37888.hp455863, r := 429628, t := 277924, hrt := by decide, hc1 := Block37888.hc1455863, hpExp := Block37888.hpExp455863, ht := by decide },
  { original := ⟨38066, by norm_num⟩, p := 455899, hp := Block37888.hp455899, r := 113103, t := 79378, hrt := by decide, hc1 := Block37888.hc1455899, hpExp := Block37888.hpExp455899, ht := by decide },
  { original := ⟨38067, by norm_num⟩, p := 455899, hp := Block37888.hp455899, r := 167781, t := 269672, hrt := by decide, hc1 := Block37888.hc1455899, hpExp := Block37888.hpExp455899, ht := by decide },
  { original := ⟨38068, by norm_num⟩, p := 455899, hp := Block37888.hp455899, r := 414319, t := 106849, hrt := by decide, hc1 := Block37888.hc1455899, hpExp := Block37888.hpExp455899, ht := by decide },
  { original := ⟨38069, by norm_num⟩, p := 455933, hp := Block37888.hp455933, r := 51559, t := 86387, hrt := by decide, hc1 := Block37888.hc1455933, hpExp := Block37888.hpExp455933, ht := by decide },
  { original := ⟨38070, by norm_num⟩, p := 455977, hp := Block37888.hp455977, r := 361698, t := 103279, hrt := by decide, hc1 := Block37888.hc1455977, hpExp := Block37888.hpExp455977, ht := by decide },
  { original := ⟨38071, by norm_num⟩, p := 455993, hp := Block37888.hp455993, r := 81811, t := 426248, hrt := by decide, hc1 := Block37888.hc1455993, hpExp := Block37888.hpExp455993, ht := by decide },
  { original := ⟨38072, by norm_num⟩, p := 455993, hp := Block37888.hp455993, r := 158624, t := 243781, hrt := by decide, hc1 := Block37888.hc1455993, hpExp := Block37888.hpExp455993, ht := by decide },
  { original := ⟨38073, by norm_num⟩, p := 455993, hp := Block37888.hp455993, r := 409856, t := 241957, hrt := by decide, hc1 := Block37888.hc1455993, hpExp := Block37888.hpExp455993, ht := by decide },
  { original := ⟨38074, by norm_num⟩, p := 455999, hp := Block37888.hp455999, r := 139113, t := 447244, hrt := by decide, hc1 := Block37888.hc1455999, hpExp := Block37888.hpExp455999, ht := by decide },
  { original := ⟨38075, by norm_num⟩, p := 456023, hp := Block37888.hp456023, r := 15989, t := 70798, hrt := by decide, hc1 := Block37888.hc1456023, hpExp := Block37888.hpExp456023, ht := by decide },
  { original := ⟨38076, by norm_num⟩, p := 456047, hp := Block37888.hp456047, r := 336542, t := 207757, hrt := by decide, hc1 := Block37888.hc1456047, hpExp := Block37888.hpExp456047, ht := by decide },
  { original := ⟨38077, by norm_num⟩, p := 456061, hp := Block37888.hp456061, r := 139945, t := 275611, hrt := by decide, hc1 := Block37888.hc1456061, hpExp := Block37888.hpExp456061, ht := by decide },
  { original := ⟨38078, by norm_num⟩, p := 456091, hp := Block37888.hp456091, r := 43764, t := 237606, hrt := by decide, hc1 := Block37888.hc1456091, hpExp := Block37888.hpExp456091, ht := by decide },
  { original := ⟨38079, by norm_num⟩, p := 456119, hp := Block37888.hp456119, r := 188823, t := 135410, hrt := by decide, hc1 := Block37888.hc1456119, hpExp := Block37888.hpExp456119, ht := by decide },
  { original := ⟨38080, by norm_num⟩, p := 456149, hp := Block37888.hp456149, r := 260878, t := 239304, hrt := by decide, hc1 := Block37888.hc1456149, hpExp := Block37888.hpExp456149, ht := by decide },
  { original := ⟨38081, by norm_num⟩, p := 456151, hp := Block37888.hp456151, r := 314070, t := 111870, hrt := by decide, hc1 := Block37888.hc1456151, hpExp := Block37888.hpExp456151, ht := by decide },
  { original := ⟨38082, by norm_num⟩, p := 456151, hp := Block37888.hp456151, r := 319531, t := 309922, hrt := by decide, hc1 := Block37888.hc1456151, hpExp := Block37888.hpExp456151, ht := by decide },
  { original := ⟨38083, by norm_num⟩, p := 456151, hp := Block37888.hp456151, r := 344410, t := 34359, hrt := by decide, hc1 := Block37888.hc1456151, hpExp := Block37888.hpExp456151, ht := by decide },
  { original := ⟨38084, by norm_num⟩, p := 456193, hp := Block37888.hp456193, r := 322572, t := 59508, hrt := by decide, hc1 := Block37888.hc1456193, hpExp := Block37888.hpExp456193, ht := by decide },
  { original := ⟨38085, by norm_num⟩, p := 456193, hp := Block37888.hp456193, r := 352169, t := 131590, hrt := by decide, hc1 := Block37888.hc1456193, hpExp := Block37888.hpExp456193, ht := by decide },
  { original := ⟨38086, by norm_num⟩, p := 456193, hp := Block37888.hp456193, r := 362805, t := 265095, hrt := by decide, hc1 := Block37888.hc1456193, hpExp := Block37888.hpExp456193, ht := by decide },
  { original := ⟨38087, by norm_num⟩, p := 456233, hp := Block37888.hp456233, r := 123353, t := 221866, hrt := by decide, hc1 := Block37888.hc1456233, hpExp := Block37888.hpExp456233, ht := by decide },
  { original := ⟨38088, by norm_num⟩, p := 456233, hp := Block37888.hp456233, r := 306846, t := 217320, hrt := by decide, hc1 := Block37888.hc1456233, hpExp := Block37888.hpExp456233, ht := by decide },
  { original := ⟨38089, by norm_num⟩, p := 456233, hp := Block37888.hp456233, r := 432203, t := 17047, hrt := by decide, hc1 := Block37888.hc1456233, hpExp := Block37888.hpExp456233, ht := by decide },
  { original := ⟨38090, by norm_num⟩, p := 456241, hp := Block37888.hp456241, r := 228440, t := 363502, hrt := by decide, hc1 := Block37888.hc1456241, hpExp := Block37888.hpExp456241, ht := by decide },
  { original := ⟨38091, by norm_num⟩, p := 456241, hp := Block37888.hp456241, r := 339434, t := 156872, hrt := by decide, hc1 := Block37888.hc1456241, hpExp := Block37888.hpExp456241, ht := by decide },
  { original := ⟨38092, by norm_num⟩, p := 456241, hp := Block37888.hp456241, r := 365325, t := 392108, hrt := by decide, hc1 := Block37888.hc1456241, hpExp := Block37888.hpExp456241, ht := by decide },
  { original := ⟨38093, by norm_num⟩, p := 456283, hp := Block37888.hp456283, r := 6100, t := 135340, hrt := by decide, hc1 := Block37888.hc1456283, hpExp := Block37888.hpExp456283, ht := by decide },
  { original := ⟨38094, by norm_num⟩, p := 456283, hp := Block37888.hp456283, r := 202224, t := 414478, hrt := by decide, hc1 := Block37888.hc1456283, hpExp := Block37888.hpExp456283, ht := by decide },
  { original := ⟨38095, by norm_num⟩, p := 456283, hp := Block37888.hp456283, r := 305641, t := 362748, hrt := by decide, hc1 := Block37888.hc1456283, hpExp := Block37888.hpExp456283, ht := by decide },
  { original := ⟨38096, by norm_num⟩, p := 456349, hp := Block37888.hp456349, r := 432155, t := 2513, hrt := by decide, hc1 := Block37888.hc1456349, hpExp := Block37888.hpExp456349, ht := by decide },
  { original := ⟨38097, by norm_num⟩, p := 456353, hp := Block37888.hp456353, r := 325821, t := 227762, hrt := by decide, hc1 := Block37888.hc1456353, hpExp := Block37888.hpExp456353, ht := by decide },
  { original := ⟨38098, by norm_num⟩, p := 456367, hp := Block37888.hp456367, r := 183438, t := 285656, hrt := by decide, hc1 := Block37888.hc1456367, hpExp := Block37888.hpExp456367, ht := by decide },
  { original := ⟨38099, by norm_num⟩, p := 456377, hp := Block37888.hp456377, r := 116726, t := 387646, hrt := by decide, hc1 := Block37888.hc1456377, hpExp := Block37888.hpExp456377, ht := by decide },
  { original := ⟨38100, by norm_num⟩, p := 456403, hp := Block37888.hp456403, r := 164237, t := 371656, hrt := by decide, hc1 := Block37888.hc1456403, hpExp := Block37888.hpExp456403, ht := by decide },
  { original := ⟨38101, by norm_num⟩, p := 456409, hp := Block37888.hp456409, r := 336845, t := 98882, hrt := by decide, hc1 := Block37888.hc1456409, hpExp := Block37888.hpExp456409, ht := by decide },
  { original := ⟨38102, by norm_num⟩, p := 456409, hp := Block37888.hp456409, r := 369541, t := 102762, hrt := by decide, hc1 := Block37888.hc1456409, hpExp := Block37888.hpExp456409, ht := by decide },
  { original := ⟨38103, by norm_num⟩, p := 456409, hp := Block37888.hp456409, r := 385670, t := 254765, hrt := by decide, hc1 := Block37888.hc1456409, hpExp := Block37888.hpExp456409, ht := by decide },
  { original := ⟨38104, by norm_num⟩, p := 456427, hp := Block37888.hp456427, r := 430507, t := 189956, hrt := by decide, hc1 := Block37888.hc1456427, hpExp := Block37888.hpExp456427, ht := by decide },
  { original := ⟨38105, by norm_num⟩, p := 456439, hp := Block37888.hp456439, r := 297548, t := 350267, hrt := by decide, hc1 := Block37888.hc1456439, hpExp := Block37888.hpExp456439, ht := by decide },
  { original := ⟨38106, by norm_num⟩, p := 456439, hp := Block37888.hp456439, r := 357359, t := 112185, hrt := by decide, hc1 := Block37888.hc1456439, hpExp := Block37888.hpExp456439, ht := by decide },
  { original := ⟨38107, by norm_num⟩, p := 456439, hp := Block37888.hp456439, r := 409955, t := 450426, hrt := by decide, hc1 := Block37888.hc1456439, hpExp := Block37888.hpExp456439, ht := by decide },
  { original := ⟨38108, by norm_num⟩, p := 456461, hp := Block37888.hp456461, r := 245542, t := 193865, hrt := by decide, hc1 := Block37888.hc1456461, hpExp := Block37888.hpExp456461, ht := by decide },
  { original := ⟨38109, by norm_num⟩, p := 456461, hp := Block37888.hp456461, r := 247709, t := 377120, hrt := by decide, hc1 := Block37888.hc1456461, hpExp := Block37888.hpExp456461, ht := by decide },
  { original := ⟨38110, by norm_num⟩, p := 456461, hp := Block37888.hp456461, r := 274645, t := 341937, hrt := by decide, hc1 := Block37888.hc1456461, hpExp := Block37888.hpExp456461, ht := by decide },
  { original := ⟨38111, by norm_num⟩, p := 456503, hp := Block37888.hp456503, r := 435368, t := 92144, hrt := by decide, hc1 := Block37888.hc1456503, hpExp := Block37888.hpExp456503, ht := by decide },
  { original := ⟨38112, by norm_num⟩, p := 456523, hp := Block37888.hp456523, r := 208667, t := 387498, hrt := by decide, hc1 := Block37888.hc1456523, hpExp := Block37888.hpExp456523, ht := by decide },
  { original := ⟨38113, by norm_num⟩, p := 456529, hp := Block37888.hp456529, r := 152519, t := 311895, hrt := by decide, hc1 := Block37888.hc1456529, hpExp := Block37888.hpExp456529, ht := by decide },
  { original := ⟨38114, by norm_num⟩, p := 456529, hp := Block37888.hp456529, r := 272051, t := 154613, hrt := by decide, hc1 := Block37888.hc1456529, hpExp := Block37888.hpExp456529, ht := by decide },
  { original := ⟨38115, by norm_num⟩, p := 456529, hp := Block37888.hp456529, r := 452770, t := 446550, hrt := by decide, hc1 := Block37888.hc1456529, hpExp := Block37888.hpExp456529, ht := by decide },
  { original := ⟨38116, by norm_num⟩, p := 456553, hp := Block37888.hp456553, r := 57821, t := 135535, hrt := by decide, hc1 := Block37888.hc1456553, hpExp := Block37888.hpExp456553, ht := by decide },
  { original := ⟨38117, by norm_num⟩, p := 456553, hp := Block37888.hp456553, r := 180711, t := 393565, hrt := by decide, hc1 := Block37888.hc1456553, hpExp := Block37888.hpExp456553, ht := by decide },
  { original := ⟨38118, by norm_num⟩, p := 456553, hp := Block37888.hp456553, r := 351557, t := 384006, hrt := by decide, hc1 := Block37888.hc1456553, hpExp := Block37888.hpExp456553, ht := by decide },
  { original := ⟨38119, by norm_num⟩, p := 456557, hp := Block37888.hp456557, r := 311552, t := 370455, hrt := by decide, hc1 := Block37888.hc1456557, hpExp := Block37888.hpExp456557, ht := by decide },
  { original := ⟨38120, by norm_num⟩, p := 456571, hp := Block37888.hp456571, r := 379385, t := 249773, hrt := by decide, hc1 := Block37888.hc1456571, hpExp := Block37888.hpExp456571, ht := by decide },
  { original := ⟨38121, by norm_num⟩, p := 456581, hp := Block37888.hp456581, r := 6742, t := 143738, hrt := by decide, hc1 := Block37888.hc1456581, hpExp := Block37888.hpExp456581, ht := by decide },
  { original := ⟨38122, by norm_num⟩, p := 456587, hp := Block37888.hp456587, r := 106273, t := 18274, hrt := by decide, hc1 := Block37888.hc1456587, hpExp := Block37888.hpExp456587, ht := by decide },
  { original := ⟨38123, by norm_num⟩, p := 456611, hp := Block37888.hp456611, r := 386391, t := 262311, hrt := by decide, hc1 := Block37888.hc1456611, hpExp := Block37888.hpExp456611, ht := by decide },
  { original := ⟨38124, by norm_num⟩, p := 456623, hp := Block37888.hp456623, r := 91769, t := 293802, hrt := by decide, hc1 := Block37888.hc1456623, hpExp := Block37888.hpExp456623, ht := by decide },
  { original := ⟨38125, by norm_num⟩, p := 456623, hp := Block37888.hp456623, r := 235298, t := 405973, hrt := by decide, hc1 := Block37888.hc1456623, hpExp := Block37888.hpExp456623, ht := by decide },
  { original := ⟨38126, by norm_num⟩, p := 456623, hp := Block37888.hp456623, r := 305089, t := 213471, hrt := by decide, hc1 := Block37888.hc1456623, hpExp := Block37888.hpExp456623, ht := by decide },
  { original := ⟨38127, by norm_num⟩, p := 456649, hp := Block37888.hp456649, r := 246422, t := 81393, hrt := by decide, hc1 := Block37888.hc1456649, hpExp := Block37888.hpExp456649, ht := by decide },
  { original := ⟨38128, by norm_num⟩, p := 456679, hp := Block37888.hp456679, r := 261649, t := 127723, hrt := by decide, hc1 := Block37888.hc1456679, hpExp := Block37888.hpExp456679, ht := by decide },
  { original := ⟨38129, by norm_num⟩, p := 456683, hp := Block37888.hp456683, r := 114464, t := 342120, hrt := by decide, hc1 := Block37888.hc1456683, hpExp := Block37888.hpExp456683, ht := by decide },
  { original := ⟨38130, by norm_num⟩, p := 456697, hp := Block37888.hp456697, r := 386029, t := 287698, hrt := by decide, hc1 := Block37888.hc1456697, hpExp := Block37888.hpExp456697, ht := by decide },
  { original := ⟨38131, by norm_num⟩, p := 456727, hp := Block37888.hp456727, r := 199938, t := 54342, hrt := by decide, hc1 := Block37888.hc1456727, hpExp := Block37888.hpExp456727, ht := by decide },
  { original := ⟨38132, by norm_num⟩, p := 456763, hp := Block37888.hp456763, r := 97724, t := 37665, hrt := by decide, hc1 := Block37888.hc1456763, hpExp := Block37888.hpExp456763, ht := by decide },
  { original := ⟨38133, by norm_num⟩, p := 456763, hp := Block37888.hp456763, r := 278564, t := 210350, hrt := by decide, hc1 := Block37888.hc1456763, hpExp := Block37888.hpExp456763, ht := by decide },
  { original := ⟨38134, by norm_num⟩, p := 456763, hp := Block37888.hp456763, r := 306683, t := 208748, hrt := by decide, hc1 := Block37888.hc1456763, hpExp := Block37888.hpExp456763, ht := by decide },
  { original := ⟨38135, by norm_num⟩, p := 456769, hp := Block37888.hp456769, r := 127339, t := 318458, hrt := by decide, hc1 := Block37888.hc1456769, hpExp := Block37888.hpExp456769, ht := by decide },
  { original := ⟨38136, by norm_num⟩, p := 456769, hp := Block37888.hp456769, r := 230326, t := 357615, hrt := by decide, hc1 := Block37888.hc1456769, hpExp := Block37888.hpExp456769, ht := by decide },
  { original := ⟨38137, by norm_num⟩, p := 456769, hp := Block37888.hp456769, r := 285688, t := 237465, hrt := by decide, hc1 := Block37888.hc1456769, hpExp := Block37888.hpExp456769, ht := by decide },
  { original := ⟨38138, by norm_num⟩, p := 456809, hp := Block37888.hp456809, r := 398797, t := 229602, hrt := by decide, hc1 := Block37888.hc1456809, hpExp := Block37888.hpExp456809, ht := by decide },
  { original := ⟨38139, by norm_num⟩, p := 456811, hp := Block37888.hp456811, r := 140582, t := 228894, hrt := by decide, hc1 := Block37888.hc1456811, hpExp := Block37888.hpExp456811, ht := by decide },
  { original := ⟨38140, by norm_num⟩, p := 456821, hp := Block37888.hp456821, r := 310197, t := 401453, hrt := by decide, hc1 := Block37888.hc1456821, hpExp := Block37888.hpExp456821, ht := by decide },
  { original := ⟨38141, by norm_num⟩, p := 456871, hp := Block37888.hp456871, r := 49636, t := 49656, hrt := by decide, hc1 := Block37888.hc1456871, hpExp := Block37888.hpExp456871, ht := by decide },
  { original := ⟨38142, by norm_num⟩, p := 456877, hp := Block37888.hp456877, r := 412805, t := 395455, hrt := by decide, hc1 := Block37888.hc1456877, hpExp := Block37888.hpExp456877, ht := by decide },
  { original := ⟨38143, by norm_num⟩, p := 456899, hp := Block37888.hp456899, r := 271615, t := 119571, hrt := by decide, hc1 := Block37888.hc1456899, hpExp := Block37888.hpExp456899, ht := by decide },
  { original := ⟨38144, by norm_num⟩, p := 456923, hp := Block37888.hp456923, r := 353376, t := 27778, hrt := by decide, hc1 := Block37888.hc1456923, hpExp := Block37888.hpExp456923, ht := by decide },
  { original := ⟨38145, by norm_num⟩, p := 456991, hp := Block37888.hp456991, r := 57648, t := 260397, hrt := by decide, hc1 := Block37888.hc1456991, hpExp := Block37888.hpExp456991, ht := by decide },
  { original := ⟨38146, by norm_num⟩, p := 456991, hp := Block37888.hp456991, r := 60566, t := 116478, hrt := by decide, hc1 := Block37888.hc1456991, hpExp := Block37888.hpExp456991, ht := by decide },
  { original := ⟨38147, by norm_num⟩, p := 456991, hp := Block37888.hp456991, r := 90945, t := 80116, hrt := by decide, hc1 := Block37888.hc1456991, hpExp := Block37888.hpExp456991, ht := by decide },
  { original := ⟨38148, by norm_num⟩, p := 457003, hp := Block37888.hp457003, r := 93461, t := 348344, hrt := by decide, hc1 := Block37888.hc1457003, hpExp := Block37888.hpExp457003, ht := by decide },
  { original := ⟨38149, by norm_num⟩, p := 457003, hp := Block37888.hp457003, r := 127237, t := 282636, hrt := by decide, hc1 := Block37888.hc1457003, hpExp := Block37888.hpExp457003, ht := by decide },
  { original := ⟨38150, by norm_num⟩, p := 457003, hp := Block37888.hp457003, r := 341614, t := 283026, hrt := by decide, hc1 := Block37888.hc1457003, hpExp := Block37888.hpExp457003, ht := by decide },
  { original := ⟨38151, by norm_num⟩, p := 457013, hp := Block37888.hp457013, r := 114990, t := 97046, hrt := by decide, hc1 := Block37888.hc1457013, hpExp := Block37888.hpExp457013, ht := by decide },
  { original := ⟨38152, by norm_num⟩, p := 457021, hp := Block37888.hp457021, r := 130238, t := 197779, hrt := by decide, hc1 := Block37888.hc1457021, hpExp := Block37888.hpExp457021, ht := by decide },
  { original := ⟨38153, by norm_num⟩, p := 457049, hp := Block37888.hp457049, r := 208900, t := 117055, hrt := by decide, hc1 := Block37888.hc1457049, hpExp := Block37888.hpExp457049, ht := by decide },
  { original := ⟨38154, by norm_num⟩, p := 457057, hp := Block37888.hp457057, r := 408251, t := 37546, hrt := by decide, hc1 := Block37888.hc1457057, hpExp := Block37888.hpExp457057, ht := by decide },
  { original := ⟨38155, by norm_num⟩, p := 457087, hp := Block37888.hp457087, r := 198398, t := 414230, hrt := by decide, hc1 := Block37888.hc1457087, hpExp := Block37888.hpExp457087, ht := by decide },
  { original := ⟨38156, by norm_num⟩, p := 457091, hp := Block37888.hp457091, r := 53026, t := 412924, hrt := by decide, hc1 := Block37888.hc1457091, hpExp := Block37888.hpExp457091, ht := by decide },
  { original := ⟨38157, by norm_num⟩, p := 457091, hp := Block37888.hp457091, r := 131161, t := 279241, hrt := by decide, hc1 := Block37888.hc1457091, hpExp := Block37888.hpExp457091, ht := by decide },
  { original := ⟨38158, by norm_num⟩, p := 457091, hp := Block37888.hp457091, r := 392963, t := 222017, hrt := by decide, hc1 := Block37888.hc1457091, hpExp := Block37888.hpExp457091, ht := by decide },
  { original := ⟨38159, by norm_num⟩, p := 457097, hp := Block37888.hp457097, r := 107096, t := 256200, hrt := by decide, hc1 := Block37888.hc1457097, hpExp := Block37888.hpExp457097, ht := by decide },
  { original := ⟨38160, by norm_num⟩, p := 457099, hp := Block37888.hp457099, r := 175564, t := 218082, hrt := by decide, hc1 := Block37888.hc1457099, hpExp := Block37888.hpExp457099, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime37888 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert37888 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert37888_original : CertSeq 37888 cert37888 := by intro i; fin_cases i <;> rfl

theorem cert37888_rawRoot (i : Fin 256) : rawEval (cert37888 i).p (cert37888 i).r = 0 := by
  exact cert_rawRoot (cert37888 i)

@[simp] theorem prime37888_absNorm (i : Fin 256) :
    (prime37888 i).asIdeal.absNorm = (cert37888 i).p := by
  simp [prime37888]

@[simp] theorem prime37888_inertiaDeg (i : Fin 256) :
    (prime37888 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime37888]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert37888_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert37888_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime37888_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime37888_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
