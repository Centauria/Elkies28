import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block69632
theorem hp879821 : Nat.Prime 879821 := by norm_num
theorem hc1879821 : (K28Cubic.c1 : ZMod 879821) ≠ 0 := by decide
theorem hpExp879821 : ¬ 879821 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 879821 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp879839 : Nat.Prime 879839 := by norm_num
theorem hc1879839 : (K28Cubic.c1 : ZMod 879839) ≠ 0 := by decide
theorem hpExp879839 : ¬ 879839 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 879839 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp879859 : Nat.Prime 879859 := by norm_num
theorem hc1879859 : (K28Cubic.c1 : ZMod 879859) ≠ 0 := by decide
theorem hpExp879859 : ¬ 879859 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 879859 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp879863 : Nat.Prime 879863 := by norm_num
theorem hc1879863 : (K28Cubic.c1 : ZMod 879863) ≠ 0 := by decide
theorem hpExp879863 : ¬ 879863 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 879863 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp879881 : Nat.Prime 879881 := by norm_num
theorem hc1879881 : (K28Cubic.c1 : ZMod 879881) ≠ 0 := by decide
theorem hpExp879881 : ¬ 879881 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 879881 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp879917 : Nat.Prime 879917 := by norm_num
theorem hc1879917 : (K28Cubic.c1 : ZMod 879917) ≠ 0 := by decide
theorem hpExp879917 : ¬ 879917 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 879917 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp879919 : Nat.Prime 879919 := by norm_num
theorem hc1879919 : (K28Cubic.c1 : ZMod 879919) ≠ 0 := by decide
theorem hpExp879919 : ¬ 879919 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 879919 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp879941 : Nat.Prime 879941 := by norm_num
theorem hc1879941 : (K28Cubic.c1 : ZMod 879941) ≠ 0 := by decide
theorem hpExp879941 : ¬ 879941 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 879941 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp879953 : Nat.Prime 879953 := by norm_num
theorem hc1879953 : (K28Cubic.c1 : ZMod 879953) ≠ 0 := by decide
theorem hpExp879953 : ¬ 879953 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 879953 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp879961 : Nat.Prime 879961 := by norm_num
theorem hc1879961 : (K28Cubic.c1 : ZMod 879961) ≠ 0 := by decide
theorem hpExp879961 : ¬ 879961 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 879961 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp879973 : Nat.Prime 879973 := by norm_num
theorem hc1879973 : (K28Cubic.c1 : ZMod 879973) ≠ 0 := by decide
theorem hpExp879973 : ¬ 879973 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 879973 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp880001 : Nat.Prime 880001 := by norm_num
theorem hc1880001 : (K28Cubic.c1 : ZMod 880001) ≠ 0 := by decide
theorem hpExp880001 : ¬ 880001 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 880001 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp880021 : Nat.Prime 880021 := by norm_num
theorem hc1880021 : (K28Cubic.c1 : ZMod 880021) ≠ 0 := by decide
theorem hpExp880021 : ¬ 880021 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 880021 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp880057 : Nat.Prime 880057 := by norm_num
theorem hc1880057 : (K28Cubic.c1 : ZMod 880057) ≠ 0 := by decide
theorem hpExp880057 : ¬ 880057 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 880057 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp880067 : Nat.Prime 880067 := by norm_num
theorem hc1880067 : (K28Cubic.c1 : ZMod 880067) ≠ 0 := by decide
theorem hpExp880067 : ¬ 880067 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 880067 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp880091 : Nat.Prime 880091 := by norm_num
theorem hc1880091 : (K28Cubic.c1 : ZMod 880091) ≠ 0 := by decide
theorem hpExp880091 : ¬ 880091 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 880091 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp880109 : Nat.Prime 880109 := by norm_num
theorem hc1880109 : (K28Cubic.c1 : ZMod 880109) ≠ 0 := by decide
theorem hpExp880109 : ¬ 880109 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 880109 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp880151 : Nat.Prime 880151 := by norm_num
theorem hc1880151 : (K28Cubic.c1 : ZMod 880151) ≠ 0 := by decide
theorem hpExp880151 : ¬ 880151 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 880151 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp880153 : Nat.Prime 880153 := by norm_num
theorem hc1880153 : (K28Cubic.c1 : ZMod 880153) ≠ 0 := by decide
theorem hpExp880153 : ¬ 880153 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 880153 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp880211 : Nat.Prime 880211 := by norm_num
theorem hc1880211 : (K28Cubic.c1 : ZMod 880211) ≠ 0 := by decide
theorem hpExp880211 : ¬ 880211 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 880211 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp880219 : Nat.Prime 880219 := by norm_num
theorem hc1880219 : (K28Cubic.c1 : ZMod 880219) ≠ 0 := by decide
theorem hpExp880219 : ¬ 880219 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 880219 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp880223 : Nat.Prime 880223 := by norm_num
theorem hc1880223 : (K28Cubic.c1 : ZMod 880223) ≠ 0 := by decide
theorem hpExp880223 : ¬ 880223 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 880223 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp880259 : Nat.Prime 880259 := by norm_num
theorem hc1880259 : (K28Cubic.c1 : ZMod 880259) ≠ 0 := by decide
theorem hpExp880259 : ¬ 880259 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 880259 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp880283 : Nat.Prime 880283 := by norm_num
theorem hc1880283 : (K28Cubic.c1 : ZMod 880283) ≠ 0 := by decide
theorem hpExp880283 : ¬ 880283 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 880283 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp880301 : Nat.Prime 880301 := by norm_num
theorem hc1880301 : (K28Cubic.c1 : ZMod 880301) ≠ 0 := by decide
theorem hpExp880301 : ¬ 880301 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 880301 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp880303 : Nat.Prime 880303 := by norm_num
theorem hc1880303 : (K28Cubic.c1 : ZMod 880303) ≠ 0 := by decide
theorem hpExp880303 : ¬ 880303 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 880303 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp880337 : Nat.Prime 880337 := by norm_num
theorem hc1880337 : (K28Cubic.c1 : ZMod 880337) ≠ 0 := by decide
theorem hpExp880337 : ¬ 880337 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 880337 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp880343 : Nat.Prime 880343 := by norm_num
theorem hc1880343 : (K28Cubic.c1 : ZMod 880343) ≠ 0 := by decide
theorem hpExp880343 : ¬ 880343 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 880343 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp880361 : Nat.Prime 880361 := by norm_num
theorem hc1880361 : (K28Cubic.c1 : ZMod 880361) ≠ 0 := by decide
theorem hpExp880361 : ¬ 880361 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 880361 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp880367 : Nat.Prime 880367 := by norm_num
theorem hc1880367 : (K28Cubic.c1 : ZMod 880367) ≠ 0 := by decide
theorem hpExp880367 : ¬ 880367 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 880367 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp880409 : Nat.Prime 880409 := by norm_num
theorem hc1880409 : (K28Cubic.c1 : ZMod 880409) ≠ 0 := by decide
theorem hpExp880409 : ¬ 880409 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 880409 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp880423 : Nat.Prime 880423 := by norm_num
theorem hc1880423 : (K28Cubic.c1 : ZMod 880423) ≠ 0 := by decide
theorem hpExp880423 : ¬ 880423 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 880423 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp880427 : Nat.Prime 880427 := by norm_num
theorem hc1880427 : (K28Cubic.c1 : ZMod 880427) ≠ 0 := by decide
theorem hpExp880427 : ¬ 880427 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 880427 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp880487 : Nat.Prime 880487 := by norm_num
theorem hc1880487 : (K28Cubic.c1 : ZMod 880487) ≠ 0 := by decide
theorem hpExp880487 : ¬ 880487 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 880487 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp880513 : Nat.Prime 880513 := by norm_num
theorem hc1880513 : (K28Cubic.c1 : ZMod 880513) ≠ 0 := by decide
theorem hpExp880513 : ¬ 880513 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 880513 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp880519 : Nat.Prime 880519 := by norm_num
theorem hc1880519 : (K28Cubic.c1 : ZMod 880519) ≠ 0 := by decide
theorem hpExp880519 : ¬ 880519 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 880519 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp880541 : Nat.Prime 880541 := by norm_num
theorem hc1880541 : (K28Cubic.c1 : ZMod 880541) ≠ 0 := by decide
theorem hpExp880541 : ¬ 880541 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 880541 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp880543 : Nat.Prime 880543 := by norm_num
theorem hc1880543 : (K28Cubic.c1 : ZMod 880543) ≠ 0 := by decide
theorem hpExp880543 : ¬ 880543 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 880543 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp880553 : Nat.Prime 880553 := by norm_num
theorem hc1880553 : (K28Cubic.c1 : ZMod 880553) ≠ 0 := by decide
theorem hpExp880553 : ¬ 880553 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 880553 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp880559 : Nat.Prime 880559 := by norm_num
theorem hc1880559 : (K28Cubic.c1 : ZMod 880559) ≠ 0 := by decide
theorem hpExp880559 : ¬ 880559 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 880559 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp880573 : Nat.Prime 880573 := by norm_num
theorem hc1880573 : (K28Cubic.c1 : ZMod 880573) ≠ 0 := by decide
theorem hpExp880573 : ¬ 880573 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 880573 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp880661 : Nat.Prime 880661 := by norm_num
theorem hc1880661 : (K28Cubic.c1 : ZMod 880661) ≠ 0 := by decide
theorem hpExp880661 : ¬ 880661 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 880661 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp880667 : Nat.Prime 880667 := by norm_num
theorem hc1880667 : (K28Cubic.c1 : ZMod 880667) ≠ 0 := by decide
theorem hpExp880667 : ¬ 880667 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 880667 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp880673 : Nat.Prime 880673 := by norm_num
theorem hc1880673 : (K28Cubic.c1 : ZMod 880673) ≠ 0 := by decide
theorem hpExp880673 : ¬ 880673 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 880673 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp880681 : Nat.Prime 880681 := by norm_num
theorem hc1880681 : (K28Cubic.c1 : ZMod 880681) ≠ 0 := by decide
theorem hpExp880681 : ¬ 880681 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 880681 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp880703 : Nat.Prime 880703 := by norm_num
theorem hc1880703 : (K28Cubic.c1 : ZMod 880703) ≠ 0 := by decide
theorem hpExp880703 : ¬ 880703 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 880703 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp880709 : Nat.Prime 880709 := by norm_num
theorem hc1880709 : (K28Cubic.c1 : ZMod 880709) ≠ 0 := by decide
theorem hpExp880709 : ¬ 880709 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 880709 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp880723 : Nat.Prime 880723 := by norm_num
theorem hc1880723 : (K28Cubic.c1 : ZMod 880723) ≠ 0 := by decide
theorem hpExp880723 : ¬ 880723 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 880723 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp880729 : Nat.Prime 880729 := by norm_num
theorem hc1880729 : (K28Cubic.c1 : ZMod 880729) ≠ 0 := by decide
theorem hpExp880729 : ¬ 880729 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 880729 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp880751 : Nat.Prime 880751 := by norm_num
theorem hc1880751 : (K28Cubic.c1 : ZMod 880751) ≠ 0 := by decide
theorem hpExp880751 : ¬ 880751 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 880751 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp880793 : Nat.Prime 880793 := by norm_num
theorem hc1880793 : (K28Cubic.c1 : ZMod 880793) ≠ 0 := by decide
theorem hpExp880793 : ¬ 880793 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 880793 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp880801 : Nat.Prime 880801 := by norm_num
theorem hc1880801 : (K28Cubic.c1 : ZMod 880801) ≠ 0 := by decide
theorem hpExp880801 : ¬ 880801 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 880801 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp880813 : Nat.Prime 880813 := by norm_num
theorem hc1880813 : (K28Cubic.c1 : ZMod 880813) ≠ 0 := by decide
theorem hpExp880813 : ¬ 880813 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 880813 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp880819 : Nat.Prime 880819 := by norm_num
theorem hc1880819 : (K28Cubic.c1 : ZMod 880819) ≠ 0 := by decide
theorem hpExp880819 : ¬ 880819 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 880819 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp880871 : Nat.Prime 880871 := by norm_num
theorem hc1880871 : (K28Cubic.c1 : ZMod 880871) ≠ 0 := by decide
theorem hpExp880871 : ¬ 880871 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 880871 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp880883 : Nat.Prime 880883 := by norm_num
theorem hc1880883 : (K28Cubic.c1 : ZMod 880883) ≠ 0 := by decide
theorem hpExp880883 : ¬ 880883 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 880883 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp880903 : Nat.Prime 880903 := by norm_num
theorem hc1880903 : (K28Cubic.c1 : ZMod 880903) ≠ 0 := by decide
theorem hpExp880903 : ¬ 880903 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 880903 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp880907 : Nat.Prime 880907 := by norm_num
theorem hc1880907 : (K28Cubic.c1 : ZMod 880907) ≠ 0 := by decide
theorem hpExp880907 : ¬ 880907 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 880907 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp880909 : Nat.Prime 880909 := by norm_num
theorem hc1880909 : (K28Cubic.c1 : ZMod 880909) ≠ 0 := by decide
theorem hpExp880909 : ¬ 880909 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 880909 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp880939 : Nat.Prime 880939 := by norm_num
theorem hc1880939 : (K28Cubic.c1 : ZMod 880939) ≠ 0 := by decide
theorem hpExp880939 : ¬ 880939 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 880939 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp880949 : Nat.Prime 880949 := by norm_num
theorem hc1880949 : (K28Cubic.c1 : ZMod 880949) ≠ 0 := by decide
theorem hpExp880949 : ¬ 880949 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 880949 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp880951 : Nat.Prime 880951 := by norm_num
theorem hc1880951 : (K28Cubic.c1 : ZMod 880951) ≠ 0 := by decide
theorem hpExp880951 : ¬ 880951 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 880951 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp880993 : Nat.Prime 880993 := by norm_num
theorem hc1880993 : (K28Cubic.c1 : ZMod 880993) ≠ 0 := by decide
theorem hpExp880993 : ¬ 880993 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 880993 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp881029 : Nat.Prime 881029 := by norm_num
theorem hc1881029 : (K28Cubic.c1 : ZMod 881029) ≠ 0 := by decide
theorem hpExp881029 : ¬ 881029 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 881029 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp881057 : Nat.Prime 881057 := by norm_num
theorem hc1881057 : (K28Cubic.c1 : ZMod 881057) ≠ 0 := by decide
theorem hpExp881057 : ¬ 881057 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 881057 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp881099 : Nat.Prime 881099 := by norm_num
theorem hc1881099 : (K28Cubic.c1 : ZMod 881099) ≠ 0 := by decide
theorem hpExp881099 : ¬ 881099 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 881099 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp881119 : Nat.Prime 881119 := by norm_num
theorem hc1881119 : (K28Cubic.c1 : ZMod 881119) ≠ 0 := by decide
theorem hpExp881119 : ¬ 881119 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 881119 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp881141 : Nat.Prime 881141 := by norm_num
theorem hc1881141 : (K28Cubic.c1 : ZMod 881141) ≠ 0 := by decide
theorem hpExp881141 : ¬ 881141 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 881141 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp881143 : Nat.Prime 881143 := by norm_num
theorem hc1881143 : (K28Cubic.c1 : ZMod 881143) ≠ 0 := by decide
theorem hpExp881143 : ¬ 881143 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 881143 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp881147 : Nat.Prime 881147 := by norm_num
theorem hc1881147 : (K28Cubic.c1 : ZMod 881147) ≠ 0 := by decide
theorem hpExp881147 : ¬ 881147 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 881147 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp881171 : Nat.Prime 881171 := by norm_num
theorem hc1881171 : (K28Cubic.c1 : ZMod 881171) ≠ 0 := by decide
theorem hpExp881171 : ¬ 881171 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 881171 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp881191 : Nat.Prime 881191 := by norm_num
theorem hc1881191 : (K28Cubic.c1 : ZMod 881191) ≠ 0 := by decide
theorem hpExp881191 : ¬ 881191 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 881191 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp881219 : Nat.Prime 881219 := by norm_num
theorem hc1881219 : (K28Cubic.c1 : ZMod 881219) ≠ 0 := by decide
theorem hpExp881219 : ¬ 881219 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 881219 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp881249 : Nat.Prime 881249 := by norm_num
theorem hc1881249 : (K28Cubic.c1 : ZMod 881249) ≠ 0 := by decide
theorem hpExp881249 : ¬ 881249 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 881249 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp881273 : Nat.Prime 881273 := by norm_num
theorem hc1881273 : (K28Cubic.c1 : ZMod 881273) ≠ 0 := by decide
theorem hpExp881273 : ¬ 881273 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 881273 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp881311 : Nat.Prime 881311 := by norm_num
theorem hc1881311 : (K28Cubic.c1 : ZMod 881311) ≠ 0 := by decide
theorem hpExp881311 : ¬ 881311 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 881311 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp881317 : Nat.Prime 881317 := by norm_num
theorem hc1881317 : (K28Cubic.c1 : ZMod 881317) ≠ 0 := by decide
theorem hpExp881317 : ¬ 881317 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 881317 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp881327 : Nat.Prime 881327 := by norm_num
theorem hc1881327 : (K28Cubic.c1 : ZMod 881327) ≠ 0 := by decide
theorem hpExp881327 : ¬ 881327 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 881327 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp881333 : Nat.Prime 881333 := by norm_num
theorem hc1881333 : (K28Cubic.c1 : ZMod 881333) ≠ 0 := by decide
theorem hpExp881333 : ¬ 881333 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 881333 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp881351 : Nat.Prime 881351 := by norm_num
theorem hc1881351 : (K28Cubic.c1 : ZMod 881351) ≠ 0 := by decide
theorem hpExp881351 : ¬ 881351 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 881351 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp881357 : Nat.Prime 881357 := by norm_num
theorem hc1881357 : (K28Cubic.c1 : ZMod 881357) ≠ 0 := by decide
theorem hpExp881357 : ¬ 881357 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 881357 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp881369 : Nat.Prime 881369 := by norm_num
theorem hc1881369 : (K28Cubic.c1 : ZMod 881369) ≠ 0 := by decide
theorem hpExp881369 : ¬ 881369 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 881369 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp881393 : Nat.Prime 881393 := by norm_num
theorem hc1881393 : (K28Cubic.c1 : ZMod 881393) ≠ 0 := by decide
theorem hpExp881393 : ¬ 881393 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 881393 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp881411 : Nat.Prime 881411 := by norm_num
theorem hc1881411 : (K28Cubic.c1 : ZMod 881411) ≠ 0 := by decide
theorem hpExp881411 : ¬ 881411 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 881411 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp881449 : Nat.Prime 881449 := by norm_num
theorem hc1881449 : (K28Cubic.c1 : ZMod 881449) ≠ 0 := by decide
theorem hpExp881449 : ¬ 881449 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 881449 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp881471 : Nat.Prime 881471 := by norm_num
theorem hc1881471 : (K28Cubic.c1 : ZMod 881471) ≠ 0 := by decide
theorem hpExp881471 : ¬ 881471 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 881471 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp881473 : Nat.Prime 881473 := by norm_num
theorem hc1881473 : (K28Cubic.c1 : ZMod 881473) ≠ 0 := by decide
theorem hpExp881473 : ¬ 881473 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 881473 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp881479 : Nat.Prime 881479 := by norm_num
theorem hc1881479 : (K28Cubic.c1 : ZMod 881479) ≠ 0 := by decide
theorem hpExp881479 : ¬ 881479 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 881479 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp881509 : Nat.Prime 881509 := by norm_num
theorem hc1881509 : (K28Cubic.c1 : ZMod 881509) ≠ 0 := by decide
theorem hpExp881509 : ¬ 881509 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 881509 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp881527 : Nat.Prime 881527 := by norm_num
theorem hc1881527 : (K28Cubic.c1 : ZMod 881527) ≠ 0 := by decide
theorem hpExp881527 : ¬ 881527 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 881527 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp881533 : Nat.Prime 881533 := by norm_num
theorem hc1881533 : (K28Cubic.c1 : ZMod 881533) ≠ 0 := by decide
theorem hpExp881533 : ¬ 881533 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 881533 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp881539 : Nat.Prime 881539 := by norm_num
theorem hc1881539 : (K28Cubic.c1 : ZMod 881539) ≠ 0 := by decide
theorem hpExp881539 : ¬ 881539 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 881539 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp881591 : Nat.Prime 881591 := by norm_num
theorem hc1881591 : (K28Cubic.c1 : ZMod 881591) ≠ 0 := by decide
theorem hpExp881591 : ¬ 881591 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 881591 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp881597 : Nat.Prime 881597 := by norm_num
theorem hc1881597 : (K28Cubic.c1 : ZMod 881597) ≠ 0 := by decide
theorem hpExp881597 : ¬ 881597 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 881597 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp881641 : Nat.Prime 881641 := by norm_num
theorem hc1881641 : (K28Cubic.c1 : ZMod 881641) ≠ 0 := by decide
theorem hpExp881641 : ¬ 881641 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 881641 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp881663 : Nat.Prime 881663 := by norm_num
theorem hc1881663 : (K28Cubic.c1 : ZMod 881663) ≠ 0 := by decide
theorem hpExp881663 : ¬ 881663 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 881663 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp881669 : Nat.Prime 881669 := by norm_num
theorem hc1881669 : (K28Cubic.c1 : ZMod 881669) ≠ 0 := by decide
theorem hpExp881669 : ¬ 881669 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 881669 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp881681 : Nat.Prime 881681 := by norm_num
theorem hc1881681 : (K28Cubic.c1 : ZMod 881681) ≠ 0 := by decide
theorem hpExp881681 : ¬ 881681 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 881681 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp881707 : Nat.Prime 881707 := by norm_num
theorem hc1881707 : (K28Cubic.c1 : ZMod 881707) ≠ 0 := by decide
theorem hpExp881707 : ¬ 881707 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 881707 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp881711 : Nat.Prime 881711 := by norm_num
theorem hc1881711 : (K28Cubic.c1 : ZMod 881711) ≠ 0 := by decide
theorem hpExp881711 : ¬ 881711 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 881711 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp881729 : Nat.Prime 881729 := by norm_num
theorem hc1881729 : (K28Cubic.c1 : ZMod 881729) ≠ 0 := by decide
theorem hpExp881729 : ¬ 881729 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 881729 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp881743 : Nat.Prime 881743 := by norm_num
theorem hc1881743 : (K28Cubic.c1 : ZMod 881743) ≠ 0 := by decide
theorem hpExp881743 : ¬ 881743 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 881743 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp881779 : Nat.Prime 881779 := by norm_num
theorem hc1881779 : (K28Cubic.c1 : ZMod 881779) ≠ 0 := by decide
theorem hpExp881779 : ¬ 881779 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 881779 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp881833 : Nat.Prime 881833 := by norm_num
theorem hc1881833 : (K28Cubic.c1 : ZMod 881833) ≠ 0 := by decide
theorem hpExp881833 : ¬ 881833 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 881833 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp881849 : Nat.Prime 881849 := by norm_num
theorem hc1881849 : (K28Cubic.c1 : ZMod 881849) ≠ 0 := by decide
theorem hpExp881849 : ¬ 881849 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 881849 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp881899 : Nat.Prime 881899 := by norm_num
theorem hc1881899 : (K28Cubic.c1 : ZMod 881899) ≠ 0 := by decide
theorem hpExp881899 : ¬ 881899 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 881899 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp881911 : Nat.Prime 881911 := by norm_num
theorem hc1881911 : (K28Cubic.c1 : ZMod 881911) ≠ 0 := by decide
theorem hpExp881911 : ¬ 881911 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 881911 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp881917 : Nat.Prime 881917 := by norm_num
theorem hc1881917 : (K28Cubic.c1 : ZMod 881917) ≠ 0 := by decide
theorem hpExp881917 : ¬ 881917 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 881917 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp881939 : Nat.Prime 881939 := by norm_num
theorem hc1881939 : (K28Cubic.c1 : ZMod 881939) ≠ 0 := by decide
theorem hpExp881939 : ¬ 881939 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 881939 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp881983 : Nat.Prime 881983 := by norm_num
theorem hc1881983 : (K28Cubic.c1 : ZMod 881983) ≠ 0 := by decide
theorem hpExp881983 : ¬ 881983 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 881983 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp881987 : Nat.Prime 881987 := by norm_num
theorem hc1881987 : (K28Cubic.c1 : ZMod 881987) ≠ 0 := by decide
theorem hpExp881987 : ¬ 881987 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 881987 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp882017 : Nat.Prime 882017 := by norm_num
theorem hc1882017 : (K28Cubic.c1 : ZMod 882017) ≠ 0 := by decide
theorem hpExp882017 : ¬ 882017 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 882017 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp882029 : Nat.Prime 882029 := by norm_num
theorem hc1882029 : (K28Cubic.c1 : ZMod 882029) ≠ 0 := by decide
theorem hpExp882029 : ¬ 882029 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 882029 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp882031 : Nat.Prime 882031 := by norm_num
theorem hc1882031 : (K28Cubic.c1 : ZMod 882031) ≠ 0 := by decide
theorem hpExp882031 : ¬ 882031 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 882031 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp882047 : Nat.Prime 882047 := by norm_num
theorem hc1882047 : (K28Cubic.c1 : ZMod 882047) ≠ 0 := by decide
theorem hpExp882047 : ¬ 882047 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 882047 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp882061 : Nat.Prime 882061 := by norm_num
theorem hc1882061 : (K28Cubic.c1 : ZMod 882061) ≠ 0 := by decide
theorem hpExp882061 : ¬ 882061 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 882061 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp882071 : Nat.Prime 882071 := by norm_num
theorem hc1882071 : (K28Cubic.c1 : ZMod 882071) ≠ 0 := by decide
theorem hpExp882071 : ¬ 882071 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 882071 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp882103 : Nat.Prime 882103 := by norm_num
theorem hc1882103 : (K28Cubic.c1 : ZMod 882103) ≠ 0 := by decide
theorem hpExp882103 : ¬ 882103 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 882103 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp882139 : Nat.Prime 882139 := by norm_num
theorem hc1882139 : (K28Cubic.c1 : ZMod 882139) ≠ 0 := by decide
theorem hpExp882139 : ¬ 882139 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 882139 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp882169 : Nat.Prime 882169 := by norm_num
theorem hc1882169 : (K28Cubic.c1 : ZMod 882169) ≠ 0 := by decide
theorem hpExp882169 : ¬ 882169 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 882169 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp882179 : Nat.Prime 882179 := by norm_num
theorem hc1882179 : (K28Cubic.c1 : ZMod 882179) ≠ 0 := by decide
theorem hpExp882179 : ¬ 882179 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 882179 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp882187 : Nat.Prime 882187 := by norm_num
theorem hc1882187 : (K28Cubic.c1 : ZMod 882187) ≠ 0 := by decide
theorem hpExp882187 : ¬ 882187 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 882187 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp882239 : Nat.Prime 882239 := by norm_num
theorem hc1882239 : (K28Cubic.c1 : ZMod 882239) ≠ 0 := by decide
theorem hpExp882239 : ¬ 882239 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 882239 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp882247 : Nat.Prime 882247 := by norm_num
theorem hc1882247 : (K28Cubic.c1 : ZMod 882247) ≠ 0 := by decide
theorem hpExp882247 : ¬ 882247 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 882247 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp882251 : Nat.Prime 882251 := by norm_num
theorem hc1882251 : (K28Cubic.c1 : ZMod 882251) ≠ 0 := by decide
theorem hpExp882251 : ¬ 882251 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 882251 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp882263 : Nat.Prime 882263 := by norm_num
theorem hc1882263 : (K28Cubic.c1 : ZMod 882263) ≠ 0 := by decide
theorem hpExp882263 : ¬ 882263 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 882263 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp882289 : Nat.Prime 882289 := by norm_num
theorem hc1882289 : (K28Cubic.c1 : ZMod 882289) ≠ 0 := by decide
theorem hpExp882289 : ¬ 882289 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 882289 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp882313 : Nat.Prime 882313 := by norm_num
theorem hc1882313 : (K28Cubic.c1 : ZMod 882313) ≠ 0 := by decide
theorem hpExp882313 : ¬ 882313 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 882313 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp882391 : Nat.Prime 882391 := by norm_num
theorem hc1882391 : (K28Cubic.c1 : ZMod 882391) ≠ 0 := by decide
theorem hpExp882391 : ¬ 882391 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 882391 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp882433 : Nat.Prime 882433 := by norm_num
theorem hc1882433 : (K28Cubic.c1 : ZMod 882433) ≠ 0 := by decide
theorem hpExp882433 : ¬ 882433 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 882433 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp882481 : Nat.Prime 882481 := by norm_num
theorem hc1882481 : (K28Cubic.c1 : ZMod 882481) ≠ 0 := by decide
theorem hpExp882481 : ¬ 882481 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 882481 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp882491 : Nat.Prime 882491 := by norm_num
theorem hc1882491 : (K28Cubic.c1 : ZMod 882491) ≠ 0 := by decide
theorem hpExp882491 : ¬ 882491 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 882491 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp882517 : Nat.Prime 882517 := by norm_num
theorem hc1882517 : (K28Cubic.c1 : ZMod 882517) ≠ 0 := by decide
theorem hpExp882517 : ¬ 882517 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 882517 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp882571 : Nat.Prime 882571 := by norm_num
theorem hc1882571 : (K28Cubic.c1 : ZMod 882571) ≠ 0 := by decide
theorem hpExp882571 : ¬ 882571 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 882571 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp882577 : Nat.Prime 882577 := by norm_num
theorem hc1882577 : (K28Cubic.c1 : ZMod 882577) ≠ 0 := by decide
theorem hpExp882577 : ¬ 882577 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 882577 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp882593 : Nat.Prime 882593 := by norm_num
theorem hc1882593 : (K28Cubic.c1 : ZMod 882593) ≠ 0 := by decide
theorem hpExp882593 : ¬ 882593 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 882593 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp882617 : Nat.Prime 882617 := by norm_num
theorem hc1882617 : (K28Cubic.c1 : ZMod 882617) ≠ 0 := by decide
theorem hpExp882617 : ¬ 882617 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 882617 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp882631 : Nat.Prime 882631 := by norm_num
theorem hc1882631 : (K28Cubic.c1 : ZMod 882631) ≠ 0 := by decide
theorem hpExp882631 : ¬ 882631 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 882631 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp882659 : Nat.Prime 882659 := by norm_num
theorem hc1882659 : (K28Cubic.c1 : ZMod 882659) ≠ 0 := by decide
theorem hpExp882659 : ¬ 882659 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 882659 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp882697 : Nat.Prime 882697 := by norm_num
theorem hc1882697 : (K28Cubic.c1 : ZMod 882697) ≠ 0 := by decide
theorem hpExp882697 : ¬ 882697 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 882697 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp882719 : Nat.Prime 882719 := by norm_num
theorem hc1882719 : (K28Cubic.c1 : ZMod 882719) ≠ 0 := by decide
theorem hpExp882719 : ¬ 882719 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 882719 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp882727 : Nat.Prime 882727 := by norm_num
theorem hc1882727 : (K28Cubic.c1 : ZMod 882727) ≠ 0 := by decide
theorem hpExp882727 : ¬ 882727 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 882727 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp882733 : Nat.Prime 882733 := by norm_num
theorem hc1882733 : (K28Cubic.c1 : ZMod 882733) ≠ 0 := by decide
theorem hpExp882733 : ¬ 882733 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 882733 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp882751 : Nat.Prime 882751 := by norm_num
theorem hc1882751 : (K28Cubic.c1 : ZMod 882751) ≠ 0 := by decide
theorem hpExp882751 : ¬ 882751 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 882751 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp882773 : Nat.Prime 882773 := by norm_num
theorem hc1882773 : (K28Cubic.c1 : ZMod 882773) ≠ 0 := by decide
theorem hpExp882773 : ¬ 882773 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 882773 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp882779 : Nat.Prime 882779 := by norm_num
theorem hc1882779 : (K28Cubic.c1 : ZMod 882779) ≠ 0 := by decide
theorem hpExp882779 : ¬ 882779 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 882779 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp882823 : Nat.Prime 882823 := by norm_num
theorem hc1882823 : (K28Cubic.c1 : ZMod 882823) ≠ 0 := by decide
theorem hpExp882823 : ¬ 882823 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 882823 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp882863 : Nat.Prime 882863 := by norm_num
theorem hc1882863 : (K28Cubic.c1 : ZMod 882863) ≠ 0 := by decide
theorem hpExp882863 : ¬ 882863 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 882863 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp882877 : Nat.Prime 882877 := by norm_num
theorem hc1882877 : (K28Cubic.c1 : ZMod 882877) ≠ 0 := by decide
theorem hpExp882877 : ¬ 882877 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 882877 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp882881 : Nat.Prime 882881 := by norm_num
theorem hc1882881 : (K28Cubic.c1 : ZMod 882881) ≠ 0 := by decide
theorem hpExp882881 : ¬ 882881 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 882881 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp882913 : Nat.Prime 882913 := by norm_num
theorem hc1882913 : (K28Cubic.c1 : ZMod 882913) ≠ 0 := by decide
theorem hpExp882913 : ¬ 882913 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 882913 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp882943 : Nat.Prime 882943 := by norm_num
theorem hc1882943 : (K28Cubic.c1 : ZMod 882943) ≠ 0 := by decide
theorem hpExp882943 : ¬ 882943 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 882943 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp882953 : Nat.Prime 882953 := by norm_num
theorem hc1882953 : (K28Cubic.c1 : ZMod 882953) ≠ 0 := by decide
theorem hpExp882953 : ¬ 882953 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 882953 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp882961 : Nat.Prime 882961 := by norm_num
theorem hc1882961 : (K28Cubic.c1 : ZMod 882961) ≠ 0 := by decide
theorem hpExp882961 : ¬ 882961 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 882961 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp882967 : Nat.Prime 882967 := by norm_num
theorem hc1882967 : (K28Cubic.c1 : ZMod 882967) ≠ 0 := by decide
theorem hpExp882967 : ¬ 882967 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 882967 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp883061 : Nat.Prime 883061 := by norm_num
theorem hc1883061 : (K28Cubic.c1 : ZMod 883061) ≠ 0 := by decide
theorem hpExp883061 : ¬ 883061 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 883061 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp883073 : Nat.Prime 883073 := by norm_num
theorem hc1883073 : (K28Cubic.c1 : ZMod 883073) ≠ 0 := by decide
theorem hpExp883073 : ¬ 883073 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 883073 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp883087 : Nat.Prime 883087 := by norm_num
theorem hc1883087 : (K28Cubic.c1 : ZMod 883087) ≠ 0 := by decide
theorem hpExp883087 : ¬ 883087 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 883087 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp883093 : Nat.Prime 883093 := by norm_num
theorem hc1883093 : (K28Cubic.c1 : ZMod 883093) ≠ 0 := by decide
theorem hpExp883093 : ¬ 883093 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 883093 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp883117 : Nat.Prime 883117 := by norm_num
theorem hc1883117 : (K28Cubic.c1 : ZMod 883117) ≠ 0 := by decide
theorem hpExp883117 : ¬ 883117 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 883117 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp883187 : Nat.Prime 883187 := by norm_num
theorem hc1883187 : (K28Cubic.c1 : ZMod 883187) ≠ 0 := by decide
theorem hpExp883187 : ¬ 883187 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 883187 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp883193 : Nat.Prime 883193 := by norm_num
theorem hc1883193 : (K28Cubic.c1 : ZMod 883193) ≠ 0 := by decide
theorem hpExp883193 : ¬ 883193 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 883193 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp883213 : Nat.Prime 883213 := by norm_num
theorem hc1883213 : (K28Cubic.c1 : ZMod 883213) ≠ 0 := by decide
theorem hpExp883213 : ¬ 883213 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 883213 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp883217 : Nat.Prime 883217 := by norm_num
theorem hc1883217 : (K28Cubic.c1 : ZMod 883217) ≠ 0 := by decide
theorem hpExp883217 : ¬ 883217 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 883217 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp883229 : Nat.Prime 883229 := by norm_num
theorem hc1883229 : (K28Cubic.c1 : ZMod 883229) ≠ 0 := by decide
theorem hpExp883229 : ¬ 883229 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 883229 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp883231 : Nat.Prime 883231 := by norm_num
theorem hc1883231 : (K28Cubic.c1 : ZMod 883231) ≠ 0 := by decide
theorem hpExp883231 : ¬ 883231 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 883231 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp883237 : Nat.Prime 883237 := by norm_num
theorem hc1883237 : (K28Cubic.c1 : ZMod 883237) ≠ 0 := by decide
theorem hpExp883237 : ¬ 883237 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 883237 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp883241 : Nat.Prime 883241 := by norm_num
theorem hc1883241 : (K28Cubic.c1 : ZMod 883241) ≠ 0 := by decide
theorem hpExp883241 : ¬ 883241 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 883241 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block69632

/-- Raw-root certificates 69632 through 69887; original columns are stored explicitly. -/
def cert69632 : Fin 256 → RootCert := ![
  { original := ⟨69649, by norm_num⟩, p := 879821, hp := Block69632.hp879821, r := 510496, t := 500046, hrt := by decide, hc1 := Block69632.hc1879821, hpExp := Block69632.hpExp879821, ht := by decide },
  { original := ⟨69650, by norm_num⟩, p := 879839, hp := Block69632.hp879839, r := 82750, t := 799572, hrt := by decide, hc1 := Block69632.hc1879839, hpExp := Block69632.hpExp879839, ht := by decide },
  { original := ⟨69651, by norm_num⟩, p := 879859, hp := Block69632.hp879859, r := 151890, t := 474021, hrt := by decide, hc1 := Block69632.hc1879859, hpExp := Block69632.hpExp879859, ht := by decide },
  { original := ⟨69652, by norm_num⟩, p := 879863, hp := Block69632.hp879863, r := 212630, t := 550602, hrt := by decide, hc1 := Block69632.hc1879863, hpExp := Block69632.hpExp879863, ht := by decide },
  { original := ⟨69653, by norm_num⟩, p := 879881, hp := Block69632.hp879881, r := 836645, t := 630583, hrt := by decide, hc1 := Block69632.hc1879881, hpExp := Block69632.hpExp879881, ht := by decide },
  { original := ⟨69654, by norm_num⟩, p := 879917, hp := Block69632.hp879917, r := 8109, t := 499, hrt := by decide, hc1 := Block69632.hc1879917, hpExp := Block69632.hpExp879917, ht := by decide },
  { original := ⟨69655, by norm_num⟩, p := 879917, hp := Block69632.hp879917, r := 194872, t := 255714, hrt := by decide, hc1 := Block69632.hc1879917, hpExp := Block69632.hpExp879917, ht := by decide },
  { original := ⟨69656, by norm_num⟩, p := 879917, hp := Block69632.hp879917, r := 597004, t := 623704, hrt := by decide, hc1 := Block69632.hc1879917, hpExp := Block69632.hpExp879917, ht := by decide },
  { original := ⟨69657, by norm_num⟩, p := 879919, hp := Block69632.hp879919, r := 335657, t := 242089, hrt := by decide, hc1 := Block69632.hc1879919, hpExp := Block69632.hpExp879919, ht := by decide },
  { original := ⟨69658, by norm_num⟩, p := 879941, hp := Block69632.hp879941, r := 26633, t := 521892, hrt := by decide, hc1 := Block69632.hc1879941, hpExp := Block69632.hpExp879941, ht := by decide },
  { original := ⟨69659, by norm_num⟩, p := 879941, hp := Block69632.hp879941, r := 223164, t := 251813, hrt := by decide, hc1 := Block69632.hc1879941, hpExp := Block69632.hpExp879941, ht := by decide },
  { original := ⟨69660, by norm_num⟩, p := 879941, hp := Block69632.hp879941, r := 525420, t := 106236, hrt := by decide, hc1 := Block69632.hc1879941, hpExp := Block69632.hpExp879941, ht := by decide },
  { original := ⟨69661, by norm_num⟩, p := 879953, hp := Block69632.hp879953, r := 70681, t := 86580, hrt := by decide, hc1 := Block69632.hc1879953, hpExp := Block69632.hpExp879953, ht := by decide },
  { original := ⟨69662, by norm_num⟩, p := 879953, hp := Block69632.hp879953, r := 505053, t := 539702, hrt := by decide, hc1 := Block69632.hc1879953, hpExp := Block69632.hpExp879953, ht := by decide },
  { original := ⟨69663, by norm_num⟩, p := 879953, hp := Block69632.hp879953, r := 767473, t := 253671, hrt := by decide, hc1 := Block69632.hc1879953, hpExp := Block69632.hpExp879953, ht := by decide },
  { original := ⟨69664, by norm_num⟩, p := 879961, hp := Block69632.hp879961, r := 839060, t := 64922, hrt := by decide, hc1 := Block69632.hc1879961, hpExp := Block69632.hpExp879961, ht := by decide },
  { original := ⟨69665, by norm_num⟩, p := 879973, hp := Block69632.hp879973, r := 835015, t := 851051, hrt := by decide, hc1 := Block69632.hc1879973, hpExp := Block69632.hpExp879973, ht := by decide },
  { original := ⟨69666, by norm_num⟩, p := 880001, hp := Block69632.hp880001, r := 448207, t := 76988, hrt := by decide, hc1 := Block69632.hc1880001, hpExp := Block69632.hpExp880001, ht := by decide },
  { original := ⟨69667, by norm_num⟩, p := 880021, hp := Block69632.hp880021, r := 270459, t := 277364, hrt := by decide, hc1 := Block69632.hc1880021, hpExp := Block69632.hpExp880021, ht := by decide },
  { original := ⟨69668, by norm_num⟩, p := 880057, hp := Block69632.hp880057, r := 608887, t := 47800, hrt := by decide, hc1 := Block69632.hc1880057, hpExp := Block69632.hpExp880057, ht := by decide },
  { original := ⟨69669, by norm_num⟩, p := 880067, hp := Block69632.hp880067, r := 355437, t := 191419, hrt := by decide, hc1 := Block69632.hc1880067, hpExp := Block69632.hpExp880067, ht := by decide },
  { original := ⟨69670, by norm_num⟩, p := 880067, hp := Block69632.hp880067, r := 451895, t := 541532, hrt := by decide, hc1 := Block69632.hc1880067, hpExp := Block69632.hpExp880067, ht := by decide },
  { original := ⟨69671, by norm_num⟩, p := 880067, hp := Block69632.hp880067, r := 667283, t := 147116, hrt := by decide, hc1 := Block69632.hc1880067, hpExp := Block69632.hpExp880067, ht := by decide },
  { original := ⟨69672, by norm_num⟩, p := 880091, hp := Block69632.hp880091, r := 717910, t := 80426, hrt := by decide, hc1 := Block69632.hc1880091, hpExp := Block69632.hpExp880091, ht := by decide },
  { original := ⟨69673, by norm_num⟩, p := 880109, hp := Block69632.hp880109, r := 299587, t := 656569, hrt := by decide, hc1 := Block69632.hc1880109, hpExp := Block69632.hpExp880109, ht := by decide },
  { original := ⟨69674, by norm_num⟩, p := 880109, hp := Block69632.hp880109, r := 442225, t := 168638, hrt := by decide, hc1 := Block69632.hc1880109, hpExp := Block69632.hpExp880109, ht := by decide },
  { original := ⟨69675, by norm_num⟩, p := 880109, hp := Block69632.hp880109, r := 838469, t := 54902, hrt := by decide, hc1 := Block69632.hc1880109, hpExp := Block69632.hpExp880109, ht := by decide },
  { original := ⟨69676, by norm_num⟩, p := 880151, hp := Block69632.hp880151, r := 566695, t := 698740, hrt := by decide, hc1 := Block69632.hc1880151, hpExp := Block69632.hpExp880151, ht := by decide },
  { original := ⟨69677, by norm_num⟩, p := 880153, hp := Block69632.hp880153, r := 158586, t := 24281, hrt := by decide, hc1 := Block69632.hc1880153, hpExp := Block69632.hpExp880153, ht := by decide },
  { original := ⟨69678, by norm_num⟩, p := 880153, hp := Block69632.hp880153, r := 428592, t := 555189, hrt := by decide, hc1 := Block69632.hc1880153, hpExp := Block69632.hpExp880153, ht := by decide },
  { original := ⟨69679, by norm_num⟩, p := 880153, hp := Block69632.hp880153, r := 648043, t := 300683, hrt := by decide, hc1 := Block69632.hc1880153, hpExp := Block69632.hpExp880153, ht := by decide },
  { original := ⟨69680, by norm_num⟩, p := 880211, hp := Block69632.hp880211, r := 116972, t := 238962, hrt := by decide, hc1 := Block69632.hc1880211, hpExp := Block69632.hpExp880211, ht := by decide },
  { original := ⟨69681, by norm_num⟩, p := 880219, hp := Block69632.hp880219, r := 14399, t := 402894, hrt := by decide, hc1 := Block69632.hc1880219, hpExp := Block69632.hpExp880219, ht := by decide },
  { original := ⟨69682, by norm_num⟩, p := 880219, hp := Block69632.hp880219, r := 296449, t := 119102, hrt := by decide, hc1 := Block69632.hc1880219, hpExp := Block69632.hpExp880219, ht := by decide },
  { original := ⟨69683, by norm_num⟩, p := 880219, hp := Block69632.hp880219, r := 354487, t := 358223, hrt := by decide, hc1 := Block69632.hc1880219, hpExp := Block69632.hpExp880219, ht := by decide },
  { original := ⟨69684, by norm_num⟩, p := 880223, hp := Block69632.hp880223, r := 327545, t := 798188, hrt := by decide, hc1 := Block69632.hc1880223, hpExp := Block69632.hpExp880223, ht := by decide },
  { original := ⟨69685, by norm_num⟩, p := 880223, hp := Block69632.hp880223, r := 653500, t := 508033, hrt := by decide, hc1 := Block69632.hc1880223, hpExp := Block69632.hpExp880223, ht := by decide },
  { original := ⟨69686, by norm_num⟩, p := 880223, hp := Block69632.hp880223, r := 753551, t := 454225, hrt := by decide, hc1 := Block69632.hc1880223, hpExp := Block69632.hpExp880223, ht := by decide },
  { original := ⟨69687, by norm_num⟩, p := 880259, hp := Block69632.hp880259, r := 708524, t := 236352, hrt := by decide, hc1 := Block69632.hc1880259, hpExp := Block69632.hpExp880259, ht := by decide },
  { original := ⟨69688, by norm_num⟩, p := 880283, hp := Block69632.hp880283, r := 359427, t := 61074, hrt := by decide, hc1 := Block69632.hc1880283, hpExp := Block69632.hpExp880283, ht := by decide },
  { original := ⟨69689, by norm_num⟩, p := 880283, hp := Block69632.hp880283, r := 374536, t := 365838, hrt := by decide, hc1 := Block69632.hc1880283, hpExp := Block69632.hpExp880283, ht := by decide },
  { original := ⟨69690, by norm_num⟩, p := 880283, hp := Block69632.hp880283, r := 394834, t := 453371, hrt := by decide, hc1 := Block69632.hc1880283, hpExp := Block69632.hpExp880283, ht := by decide },
  { original := ⟨69691, by norm_num⟩, p := 880301, hp := Block69632.hp880301, r := 790113, t := 202770, hrt := by decide, hc1 := Block69632.hc1880301, hpExp := Block69632.hpExp880301, ht := by decide },
  { original := ⟨69692, by norm_num⟩, p := 880303, hp := Block69632.hp880303, r := 168476, t := 515523, hrt := by decide, hc1 := Block69632.hc1880303, hpExp := Block69632.hpExp880303, ht := by decide },
  { original := ⟨69693, by norm_num⟩, p := 880337, hp := Block69632.hp880337, r := 498290, t := 730212, hrt := by decide, hc1 := Block69632.hc1880337, hpExp := Block69632.hpExp880337, ht := by decide },
  { original := ⟨69694, by norm_num⟩, p := 880343, hp := Block69632.hp880343, r := 402771, t := 228606, hrt := by decide, hc1 := Block69632.hc1880343, hpExp := Block69632.hpExp880343, ht := by decide },
  { original := ⟨69695, by norm_num⟩, p := 880361, hp := Block69632.hp880361, r := 3775, t := 73803, hrt := by decide, hc1 := Block69632.hc1880361, hpExp := Block69632.hpExp880361, ht := by decide },
  { original := ⟨69696, by norm_num⟩, p := 880361, hp := Block69632.hp880361, r := 159519, t := 538175, hrt := by decide, hc1 := Block69632.hc1880361, hpExp := Block69632.hpExp880361, ht := by decide },
  { original := ⟨69697, by norm_num⟩, p := 880361, hp := Block69632.hp880361, r := 543222, t := 268383, hrt := by decide, hc1 := Block69632.hc1880361, hpExp := Block69632.hpExp880361, ht := by decide },
  { original := ⟨69698, by norm_num⟩, p := 880367, hp := Block69632.hp880367, r := 521553, t := 747864, hrt := by decide, hc1 := Block69632.hc1880367, hpExp := Block69632.hpExp880367, ht := by decide },
  { original := ⟨69699, by norm_num⟩, p := 880409, hp := Block69632.hp880409, r := 684098, t := 759196, hrt := by decide, hc1 := Block69632.hc1880409, hpExp := Block69632.hpExp880409, ht := by decide },
  { original := ⟨69700, by norm_num⟩, p := 880423, hp := Block69632.hp880423, r := 761834, t := 699116, hrt := by decide, hc1 := Block69632.hc1880423, hpExp := Block69632.hpExp880423, ht := by decide },
  { original := ⟨69701, by norm_num⟩, p := 880427, hp := Block69632.hp880427, r := 141713, t := 817995, hrt := by decide, hc1 := Block69632.hc1880427, hpExp := Block69632.hpExp880427, ht := by decide },
  { original := ⟨69702, by norm_num⟩, p := 880487, hp := Block69632.hp880487, r := 587, t := 755429, hrt := by decide, hc1 := Block69632.hc1880487, hpExp := Block69632.hpExp880487, ht := by decide },
  { original := ⟨69703, by norm_num⟩, p := 880513, hp := Block69632.hp880513, r := 200310, t := 337294, hrt := by decide, hc1 := Block69632.hc1880513, hpExp := Block69632.hpExp880513, ht := by decide },
  { original := ⟨69704, by norm_num⟩, p := 880513, hp := Block69632.hp880513, r := 520122, t := 803504, hrt := by decide, hc1 := Block69632.hc1880513, hpExp := Block69632.hpExp880513, ht := by decide },
  { original := ⟨69705, by norm_num⟩, p := 880513, hp := Block69632.hp880513, r := 576869, t := 620228, hrt := by decide, hc1 := Block69632.hc1880513, hpExp := Block69632.hpExp880513, ht := by decide },
  { original := ⟨69706, by norm_num⟩, p := 880519, hp := Block69632.hp880519, r := 359690, t := 663029, hrt := by decide, hc1 := Block69632.hc1880519, hpExp := Block69632.hpExp880519, ht := by decide },
  { original := ⟨69707, by norm_num⟩, p := 880519, hp := Block69632.hp880519, r := 676797, t := 789582, hrt := by decide, hc1 := Block69632.hc1880519, hpExp := Block69632.hpExp880519, ht := by decide },
  { original := ⟨69708, by norm_num⟩, p := 880519, hp := Block69632.hp880519, r := 712132, t := 308427, hrt := by decide, hc1 := Block69632.hc1880519, hpExp := Block69632.hpExp880519, ht := by decide },
  { original := ⟨69709, by norm_num⟩, p := 880541, hp := Block69632.hp880541, r := 187916, t := 186978, hrt := by decide, hc1 := Block69632.hc1880541, hpExp := Block69632.hpExp880541, ht := by decide },
  { original := ⟨69710, by norm_num⟩, p := 880541, hp := Block69632.hp880541, r := 314411, t := 506444, hrt := by decide, hc1 := Block69632.hc1880541, hpExp := Block69632.hpExp880541, ht := by decide },
  { original := ⟨69711, by norm_num⟩, p := 880541, hp := Block69632.hp880541, r := 628755, t := 187119, hrt := by decide, hc1 := Block69632.hc1880541, hpExp := Block69632.hpExp880541, ht := by decide },
  { original := ⟨69712, by norm_num⟩, p := 880543, hp := Block69632.hp880543, r := 801960, t := 249407, hrt := by decide, hc1 := Block69632.hc1880543, hpExp := Block69632.hpExp880543, ht := by decide },
  { original := ⟨69713, by norm_num⟩, p := 880553, hp := Block69632.hp880553, r := 174568, t := 744233, hrt := by decide, hc1 := Block69632.hc1880553, hpExp := Block69632.hpExp880553, ht := by decide },
  { original := ⟨69714, by norm_num⟩, p := 880553, hp := Block69632.hp880553, r := 496855, t := 754708, hrt := by decide, hc1 := Block69632.hc1880553, hpExp := Block69632.hpExp880553, ht := by decide },
  { original := ⟨69715, by norm_num⟩, p := 880553, hp := Block69632.hp880553, r := 795166, t := 262165, hrt := by decide, hc1 := Block69632.hc1880553, hpExp := Block69632.hpExp880553, ht := by decide },
  { original := ⟨69716, by norm_num⟩, p := 880559, hp := Block69632.hp880559, r := 343758, t := 32507, hrt := by decide, hc1 := Block69632.hc1880559, hpExp := Block69632.hpExp880559, ht := by decide },
  { original := ⟨69717, by norm_num⟩, p := 880559, hp := Block69632.hp880559, r := 368049, t := 359081, hrt := by decide, hc1 := Block69632.hc1880559, hpExp := Block69632.hpExp880559, ht := by decide },
  { original := ⟨69718, by norm_num⟩, p := 880559, hp := Block69632.hp880559, r := 710462, t := 488971, hrt := by decide, hc1 := Block69632.hc1880559, hpExp := Block69632.hpExp880559, ht := by decide },
  { original := ⟨69719, by norm_num⟩, p := 880573, hp := Block69632.hp880573, r := 2172, t := 571043, hrt := by decide, hc1 := Block69632.hc1880573, hpExp := Block69632.hpExp880573, ht := by decide },
  { original := ⟨69720, by norm_num⟩, p := 880661, hp := Block69632.hp880661, r := 42384, t := 145293, hrt := by decide, hc1 := Block69632.hc1880661, hpExp := Block69632.hpExp880661, ht := by decide },
  { original := ⟨69721, by norm_num⟩, p := 880661, hp := Block69632.hp880661, r := 646384, t := 732910, hrt := by decide, hc1 := Block69632.hc1880661, hpExp := Block69632.hpExp880661, ht := by decide },
  { original := ⟨69722, by norm_num⟩, p := 880661, hp := Block69632.hp880661, r := 649171, t := 2458, hrt := by decide, hc1 := Block69632.hc1880661, hpExp := Block69632.hpExp880661, ht := by decide },
  { original := ⟨69723, by norm_num⟩, p := 880667, hp := Block69632.hp880667, r := 369790, t := 872526, hrt := by decide, hc1 := Block69632.hc1880667, hpExp := Block69632.hpExp880667, ht := by decide },
  { original := ⟨69724, by norm_num⟩, p := 880673, hp := Block69632.hp880673, r := 22276, t := 620603, hrt := by decide, hc1 := Block69632.hc1880673, hpExp := Block69632.hpExp880673, ht := by decide },
  { original := ⟨69725, by norm_num⟩, p := 880673, hp := Block69632.hp880673, r := 491104, t := 471494, hrt := by decide, hc1 := Block69632.hc1880673, hpExp := Block69632.hpExp880673, ht := by decide },
  { original := ⟨69726, by norm_num⟩, p := 880673, hp := Block69632.hp880673, r := 632167, t := 669249, hrt := by decide, hc1 := Block69632.hc1880673, hpExp := Block69632.hpExp880673, ht := by decide },
  { original := ⟨69727, by norm_num⟩, p := 880681, hp := Block69632.hp880681, r := 189062, t := 876665, hrt := by decide, hc1 := Block69632.hc1880681, hpExp := Block69632.hpExp880681, ht := by decide },
  { original := ⟨69728, by norm_num⟩, p := 880681, hp := Block69632.hp880681, r := 289224, t := 17896, hrt := by decide, hc1 := Block69632.hc1880681, hpExp := Block69632.hpExp880681, ht := by decide },
  { original := ⟨69729, by norm_num⟩, p := 880681, hp := Block69632.hp880681, r := 551999, t := 866801, hrt := by decide, hc1 := Block69632.hc1880681, hpExp := Block69632.hpExp880681, ht := by decide },
  { original := ⟨69730, by norm_num⟩, p := 880703, hp := Block69632.hp880703, r := 365744, t := 279663, hrt := by decide, hc1 := Block69632.hc1880703, hpExp := Block69632.hpExp880703, ht := by decide },
  { original := ⟨69731, by norm_num⟩, p := 880709, hp := Block69632.hp880709, r := 90547, t := 284578, hrt := by decide, hc1 := Block69632.hc1880709, hpExp := Block69632.hpExp880709, ht := by decide },
  { original := ⟨69732, by norm_num⟩, p := 880723, hp := Block69632.hp880723, r := 183488, t := 424471, hrt := by decide, hc1 := Block69632.hc1880723, hpExp := Block69632.hpExp880723, ht := by decide },
  { original := ⟨69733, by norm_num⟩, p := 880723, hp := Block69632.hp880723, r := 236033, t := 674211, hrt := by decide, hc1 := Block69632.hc1880723, hpExp := Block69632.hpExp880723, ht := by decide },
  { original := ⟨69734, by norm_num⟩, p := 880723, hp := Block69632.hp880723, r := 628899, t := 662764, hrt := by decide, hc1 := Block69632.hc1880723, hpExp := Block69632.hpExp880723, ht := by decide },
  { original := ⟨69735, by norm_num⟩, p := 880729, hp := Block69632.hp880729, r := 703562, t := 63742, hrt := by decide, hc1 := Block69632.hc1880729, hpExp := Block69632.hpExp880729, ht := by decide },
  { original := ⟨69736, by norm_num⟩, p := 880751, hp := Block69632.hp880751, r := 659986, t := 438525, hrt := by decide, hc1 := Block69632.hc1880751, hpExp := Block69632.hpExp880751, ht := by decide },
  { original := ⟨69737, by norm_num⟩, p := 880793, hp := Block69632.hp880793, r := 807106, t := 430980, hrt := by decide, hc1 := Block69632.hc1880793, hpExp := Block69632.hpExp880793, ht := by decide },
  { original := ⟨69738, by norm_num⟩, p := 880801, hp := Block69632.hp880801, r := 274353, t := 856305, hrt := by decide, hc1 := Block69632.hc1880801, hpExp := Block69632.hpExp880801, ht := by decide },
  { original := ⟨69739, by norm_num⟩, p := 880801, hp := Block69632.hp880801, r := 722075, t := 570366, hrt := by decide, hc1 := Block69632.hc1880801, hpExp := Block69632.hpExp880801, ht := by decide },
  { original := ⟨69740, by norm_num⟩, p := 880801, hp := Block69632.hp880801, r := 871780, t := 334931, hrt := by decide, hc1 := Block69632.hc1880801, hpExp := Block69632.hpExp880801, ht := by decide },
  { original := ⟨69741, by norm_num⟩, p := 880813, hp := Block69632.hp880813, r := 337729, t := 428879, hrt := by decide, hc1 := Block69632.hc1880813, hpExp := Block69632.hpExp880813, ht := by decide },
  { original := ⟨69742, by norm_num⟩, p := 880819, hp := Block69632.hp880819, r := 467913, t := 443925, hrt := by decide, hc1 := Block69632.hc1880819, hpExp := Block69632.hpExp880819, ht := by decide },
  { original := ⟨69743, by norm_num⟩, p := 880871, hp := Block69632.hp880871, r := 354205, t := 532450, hrt := by decide, hc1 := Block69632.hc1880871, hpExp := Block69632.hpExp880871, ht := by decide },
  { original := ⟨69744, by norm_num⟩, p := 880871, hp := Block69632.hp880871, r := 524501, t := 109, hrt := by decide, hc1 := Block69632.hc1880871, hpExp := Block69632.hpExp880871, ht := by decide },
  { original := ⟨69745, by norm_num⟩, p := 880871, hp := Block69632.hp880871, r := 556571, t := 348312, hrt := by decide, hc1 := Block69632.hc1880871, hpExp := Block69632.hpExp880871, ht := by decide },
  { original := ⟨69746, by norm_num⟩, p := 880883, hp := Block69632.hp880883, r := 117675, t := 606667, hrt := by decide, hc1 := Block69632.hc1880883, hpExp := Block69632.hpExp880883, ht := by decide },
  { original := ⟨69747, by norm_num⟩, p := 880903, hp := Block69632.hp880903, r := 649254, t := 601822, hrt := by decide, hc1 := Block69632.hc1880903, hpExp := Block69632.hpExp880903, ht := by decide },
  { original := ⟨69748, by norm_num⟩, p := 880907, hp := Block69632.hp880907, r := 566700, t := 470081, hrt := by decide, hc1 := Block69632.hc1880907, hpExp := Block69632.hpExp880907, ht := by decide },
  { original := ⟨69749, by norm_num⟩, p := 880909, hp := Block69632.hp880909, r := 351921, t := 295966, hrt := by decide, hc1 := Block69632.hc1880909, hpExp := Block69632.hpExp880909, ht := by decide },
  { original := ⟨69750, by norm_num⟩, p := 880939, hp := Block69632.hp880939, r := 282666, t := 259313, hrt := by decide, hc1 := Block69632.hc1880939, hpExp := Block69632.hpExp880939, ht := by decide },
  { original := ⟨69751, by norm_num⟩, p := 880939, hp := Block69632.hp880939, r := 422938, t := 845063, hrt := by decide, hc1 := Block69632.hc1880939, hpExp := Block69632.hpExp880939, ht := by decide },
  { original := ⟨69752, by norm_num⟩, p := 880939, hp := Block69632.hp880939, r := 617869, t := 657502, hrt := by decide, hc1 := Block69632.hc1880939, hpExp := Block69632.hpExp880939, ht := by decide },
  { original := ⟨69753, by norm_num⟩, p := 880949, hp := Block69632.hp880949, r := 471448, t := 8011, hrt := by decide, hc1 := Block69632.hc1880949, hpExp := Block69632.hpExp880949, ht := by decide },
  { original := ⟨69754, by norm_num⟩, p := 880951, hp := Block69632.hp880951, r := 194568, t := 195897, hrt := by decide, hc1 := Block69632.hc1880951, hpExp := Block69632.hpExp880951, ht := by decide },
  { original := ⟨69755, by norm_num⟩, p := 880993, hp := Block69632.hp880993, r := 299943, t := 281052, hrt := by decide, hc1 := Block69632.hc1880993, hpExp := Block69632.hpExp880993, ht := by decide },
  { original := ⟨69756, by norm_num⟩, p := 880993, hp := Block69632.hp880993, r := 336595, t := 162997, hrt := by decide, hc1 := Block69632.hc1880993, hpExp := Block69632.hpExp880993, ht := by decide },
  { original := ⟨69757, by norm_num⟩, p := 880993, hp := Block69632.hp880993, r := 849355, t := 436944, hrt := by decide, hc1 := Block69632.hc1880993, hpExp := Block69632.hpExp880993, ht := by decide },
  { original := ⟨69758, by norm_num⟩, p := 881029, hp := Block69632.hp881029, r := 600854, t := 837311, hrt := by decide, hc1 := Block69632.hc1881029, hpExp := Block69632.hpExp881029, ht := by decide },
  { original := ⟨69759, by norm_num⟩, p := 881057, hp := Block69632.hp881057, r := 2578, t := 239252, hrt := by decide, hc1 := Block69632.hc1881057, hpExp := Block69632.hpExp881057, ht := by decide },
  { original := ⟨69760, by norm_num⟩, p := 881099, hp := Block69632.hp881099, r := 839191, t := 294073, hrt := by decide, hc1 := Block69632.hc1881099, hpExp := Block69632.hpExp881099, ht := by decide },
  { original := ⟨69761, by norm_num⟩, p := 881119, hp := Block69632.hp881119, r := 806738, t := 737026, hrt := by decide, hc1 := Block69632.hc1881119, hpExp := Block69632.hpExp881119, ht := by decide },
  { original := ⟨69762, by norm_num⟩, p := 881141, hp := Block69632.hp881141, r := 257346, t := 779347, hrt := by decide, hc1 := Block69632.hc1881141, hpExp := Block69632.hpExp881141, ht := by decide },
  { original := ⟨69763, by norm_num⟩, p := 881143, hp := Block69632.hp881143, r := 231168, t := 203087, hrt := by decide, hc1 := Block69632.hc1881143, hpExp := Block69632.hpExp881143, ht := by decide },
  { original := ⟨69764, by norm_num⟩, p := 881147, hp := Block69632.hp881147, r := 660430, t := 447711, hrt := by decide, hc1 := Block69632.hc1881147, hpExp := Block69632.hpExp881147, ht := by decide },
  { original := ⟨69765, by norm_num⟩, p := 881171, hp := Block69632.hp881171, r := 250387, t := 66728, hrt := by decide, hc1 := Block69632.hc1881171, hpExp := Block69632.hpExp881171, ht := by decide },
  { original := ⟨69766, by norm_num⟩, p := 881171, hp := Block69632.hp881171, r := 363852, t := 603038, hrt := by decide, hc1 := Block69632.hc1881171, hpExp := Block69632.hpExp881171, ht := by decide },
  { original := ⟨69767, by norm_num⟩, p := 881171, hp := Block69632.hp881171, r := 815398, t := 211405, hrt := by decide, hc1 := Block69632.hc1881171, hpExp := Block69632.hpExp881171, ht := by decide },
  { original := ⟨69768, by norm_num⟩, p := 881191, hp := Block69632.hp881191, r := 861245, t := 309098, hrt := by decide, hc1 := Block69632.hc1881191, hpExp := Block69632.hpExp881191, ht := by decide },
  { original := ⟨69769, by norm_num⟩, p := 881219, hp := Block69632.hp881219, r := 561018, t := 803359, hrt := by decide, hc1 := Block69632.hc1881219, hpExp := Block69632.hpExp881219, ht := by decide },
  { original := ⟨69770, by norm_num⟩, p := 881249, hp := Block69632.hp881249, r := 327703, t := 52224, hrt := by decide, hc1 := Block69632.hc1881249, hpExp := Block69632.hpExp881249, ht := by decide },
  { original := ⟨69771, by norm_num⟩, p := 881249, hp := Block69632.hp881249, r := 377140, t := 45654, hrt := by decide, hc1 := Block69632.hc1881249, hpExp := Block69632.hpExp881249, ht := by decide },
  { original := ⟨69772, by norm_num⟩, p := 881249, hp := Block69632.hp881249, r := 619379, t := 783371, hrt := by decide, hc1 := Block69632.hc1881249, hpExp := Block69632.hpExp881249, ht := by decide },
  { original := ⟨69773, by norm_num⟩, p := 881273, hp := Block69632.hp881273, r := 297834, t := 853350, hrt := by decide, hc1 := Block69632.hc1881273, hpExp := Block69632.hpExp881273, ht := by decide },
  { original := ⟨69774, by norm_num⟩, p := 881311, hp := Block69632.hp881311, r := 65370, t := 777603, hrt := by decide, hc1 := Block69632.hc1881311, hpExp := Block69632.hpExp881311, ht := by decide },
  { original := ⟨69775, by norm_num⟩, p := 881317, hp := Block69632.hp881317, r := 251552, t := 809635, hrt := by decide, hc1 := Block69632.hc1881317, hpExp := Block69632.hpExp881317, ht := by decide },
  { original := ⟨69776, by norm_num⟩, p := 881327, hp := Block69632.hp881327, r := 360922, t := 166427, hrt := by decide, hc1 := Block69632.hc1881327, hpExp := Block69632.hpExp881327, ht := by decide },
  { original := ⟨69777, by norm_num⟩, p := 881327, hp := Block69632.hp881327, r := 724014, t := 468586, hrt := by decide, hc1 := Block69632.hc1881327, hpExp := Block69632.hpExp881327, ht := by decide },
  { original := ⟨69778, by norm_num⟩, p := 881327, hp := Block69632.hp881327, r := 724678, t := 246314, hrt := by decide, hc1 := Block69632.hc1881327, hpExp := Block69632.hpExp881327, ht := by decide },
  { original := ⟨69779, by norm_num⟩, p := 881333, hp := Block69632.hp881333, r := 250238, t := 501675, hrt := by decide, hc1 := Block69632.hc1881333, hpExp := Block69632.hpExp881333, ht := by decide },
  { original := ⟨69780, by norm_num⟩, p := 881333, hp := Block69632.hp881333, r := 483669, t := 250673, hrt := by decide, hc1 := Block69632.hc1881333, hpExp := Block69632.hpExp881333, ht := by decide },
  { original := ⟨69781, by norm_num⟩, p := 881333, hp := Block69632.hp881333, r := 523418, t := 128985, hrt := by decide, hc1 := Block69632.hc1881333, hpExp := Block69632.hpExp881333, ht := by decide },
  { original := ⟨69782, by norm_num⟩, p := 881351, hp := Block69632.hp881351, r := 736508, t := 325952, hrt := by decide, hc1 := Block69632.hc1881351, hpExp := Block69632.hpExp881351, ht := by decide },
  { original := ⟨69783, by norm_num⟩, p := 881357, hp := Block69632.hp881357, r := 366084, t := 440194, hrt := by decide, hc1 := Block69632.hc1881357, hpExp := Block69632.hpExp881357, ht := by decide },
  { original := ⟨69784, by norm_num⟩, p := 881369, hp := Block69632.hp881369, r := 666639, t := 812355, hrt := by decide, hc1 := Block69632.hc1881369, hpExp := Block69632.hpExp881369, ht := by decide },
  { original := ⟨69785, by norm_num⟩, p := 881393, hp := Block69632.hp881393, r := 263544, t := 111038, hrt := by decide, hc1 := Block69632.hc1881393, hpExp := Block69632.hpExp881393, ht := by decide },
  { original := ⟨69786, by norm_num⟩, p := 881411, hp := Block69632.hp881411, r := 292134, t := 55641, hrt := by decide, hc1 := Block69632.hc1881411, hpExp := Block69632.hpExp881411, ht := by decide },
  { original := ⟨69787, by norm_num⟩, p := 881449, hp := Block69632.hp881449, r := 117050, t := 331659, hrt := by decide, hc1 := Block69632.hc1881449, hpExp := Block69632.hpExp881449, ht := by decide },
  { original := ⟨69788, by norm_num⟩, p := 881471, hp := Block69632.hp881471, r := 234248, t := 327193, hrt := by decide, hc1 := Block69632.hc1881471, hpExp := Block69632.hpExp881471, ht := by decide },
  { original := ⟨69789, by norm_num⟩, p := 881471, hp := Block69632.hp881471, r := 553894, t := 219927, hrt := by decide, hc1 := Block69632.hc1881471, hpExp := Block69632.hpExp881471, ht := by decide },
  { original := ⟨69790, by norm_num⟩, p := 881471, hp := Block69632.hp881471, r := 738122, t := 334351, hrt := by decide, hc1 := Block69632.hc1881471, hpExp := Block69632.hpExp881471, ht := by decide },
  { original := ⟨69791, by norm_num⟩, p := 881473, hp := Block69632.hp881473, r := 542829, t := 407591, hrt := by decide, hc1 := Block69632.hc1881473, hpExp := Block69632.hpExp881473, ht := by decide },
  { original := ⟨69792, by norm_num⟩, p := 881479, hp := Block69632.hp881479, r := 189572, t := 340204, hrt := by decide, hc1 := Block69632.hc1881479, hpExp := Block69632.hpExp881479, ht := by decide },
  { original := ⟨69793, by norm_num⟩, p := 881509, hp := Block69632.hp881509, r := 495873, t := 788076, hrt := by decide, hc1 := Block69632.hc1881509, hpExp := Block69632.hpExp881509, ht := by decide },
  { original := ⟨69794, by norm_num⟩, p := 881527, hp := Block69632.hp881527, r := 792546, t := 723234, hrt := by decide, hc1 := Block69632.hc1881527, hpExp := Block69632.hpExp881527, ht := by decide },
  { original := ⟨69795, by norm_num⟩, p := 881533, hp := Block69632.hp881533, r := 12317, t := 126384, hrt := by decide, hc1 := Block69632.hc1881533, hpExp := Block69632.hpExp881533, ht := by decide },
  { original := ⟨69796, by norm_num⟩, p := 881539, hp := Block69632.hp881539, r := 80747, t := 419000, hrt := by decide, hc1 := Block69632.hc1881539, hpExp := Block69632.hpExp881539, ht := by decide },
  { original := ⟨69797, by norm_num⟩, p := 881539, hp := Block69632.hp881539, r := 161835, t := 638865, hrt := by decide, hc1 := Block69632.hc1881539, hpExp := Block69632.hpExp881539, ht := by decide },
  { original := ⟨69798, by norm_num⟩, p := 881539, hp := Block69632.hp881539, r := 175415, t := 705213, hrt := by decide, hc1 := Block69632.hc1881539, hpExp := Block69632.hpExp881539, ht := by decide },
  { original := ⟨69799, by norm_num⟩, p := 881591, hp := Block69632.hp881591, r := 683749, t := 394145, hrt := by decide, hc1 := Block69632.hc1881591, hpExp := Block69632.hpExp881591, ht := by decide },
  { original := ⟨69800, by norm_num⟩, p := 881597, hp := Block69632.hp881597, r := 426024, t := 314605, hrt := by decide, hc1 := Block69632.hc1881597, hpExp := Block69632.hpExp881597, ht := by decide },
  { original := ⟨69801, by norm_num⟩, p := 881641, hp := Block69632.hp881641, r := 17266, t := 339263, hrt := by decide, hc1 := Block69632.hc1881641, hpExp := Block69632.hpExp881641, ht := by decide },
  { original := ⟨69802, by norm_num⟩, p := 881663, hp := Block69632.hp881663, r := 349048, t := 99031, hrt := by decide, hc1 := Block69632.hc1881663, hpExp := Block69632.hpExp881663, ht := by decide },
  { original := ⟨69803, by norm_num⟩, p := 881669, hp := Block69632.hp881669, r := 621144, t := 115824, hrt := by decide, hc1 := Block69632.hc1881669, hpExp := Block69632.hpExp881669, ht := by decide },
  { original := ⟨69804, by norm_num⟩, p := 881681, hp := Block69632.hp881681, r := 675999, t := 590858, hrt := by decide, hc1 := Block69632.hc1881681, hpExp := Block69632.hpExp881681, ht := by decide },
  { original := ⟨69805, by norm_num⟩, p := 881707, hp := Block69632.hp881707, r := 68978, t := 295673, hrt := by decide, hc1 := Block69632.hc1881707, hpExp := Block69632.hpExp881707, ht := by decide },
  { original := ⟨69806, by norm_num⟩, p := 881711, hp := Block69632.hp881711, r := 111006, t := 868562, hrt := by decide, hc1 := Block69632.hc1881711, hpExp := Block69632.hpExp881711, ht := by decide },
  { original := ⟨69807, by norm_num⟩, p := 881711, hp := Block69632.hp881711, r := 283626, t := 150476, hrt := by decide, hc1 := Block69632.hc1881711, hpExp := Block69632.hpExp881711, ht := by decide },
  { original := ⟨69808, by norm_num⟩, p := 881711, hp := Block69632.hp881711, r := 401714, t := 744384, hrt := by decide, hc1 := Block69632.hc1881711, hpExp := Block69632.hpExp881711, ht := by decide },
  { original := ⟨69809, by norm_num⟩, p := 881729, hp := Block69632.hp881729, r := 479147, t := 765670, hrt := by decide, hc1 := Block69632.hc1881729, hpExp := Block69632.hpExp881729, ht := by decide },
  { original := ⟨69810, by norm_num⟩, p := 881743, hp := Block69632.hp881743, r := 541261, t := 549347, hrt := by decide, hc1 := Block69632.hc1881743, hpExp := Block69632.hpExp881743, ht := by decide },
  { original := ⟨69811, by norm_num⟩, p := 881743, hp := Block69632.hp881743, r := 620561, t := 230888, hrt := by decide, hc1 := Block69632.hc1881743, hpExp := Block69632.hpExp881743, ht := by decide },
  { original := ⟨69812, by norm_num⟩, p := 881743, hp := Block69632.hp881743, r := 732040, t := 101508, hrt := by decide, hc1 := Block69632.hc1881743, hpExp := Block69632.hpExp881743, ht := by decide },
  { original := ⟨69813, by norm_num⟩, p := 881779, hp := Block69632.hp881779, r := 875225, t := 709789, hrt := by decide, hc1 := Block69632.hc1881779, hpExp := Block69632.hpExp881779, ht := by decide },
  { original := ⟨69814, by norm_num⟩, p := 881833, hp := Block69632.hp881833, r := 416100, t := 348967, hrt := by decide, hc1 := Block69632.hc1881833, hpExp := Block69632.hpExp881833, ht := by decide },
  { original := ⟨69815, by norm_num⟩, p := 881849, hp := Block69632.hp881849, r := 644336, t := 200690, hrt := by decide, hc1 := Block69632.hc1881849, hpExp := Block69632.hpExp881849, ht := by decide },
  { original := ⟨69816, by norm_num⟩, p := 881899, hp := Block69632.hp881899, r := 355920, t := 253900, hrt := by decide, hc1 := Block69632.hc1881899, hpExp := Block69632.hpExp881899, ht := by decide },
  { original := ⟨69817, by norm_num⟩, p := 881899, hp := Block69632.hp881899, r := 432424, t := 353932, hrt := by decide, hc1 := Block69632.hc1881899, hpExp := Block69632.hpExp881899, ht := by decide },
  { original := ⟨69818, by norm_num⟩, p := 881899, hp := Block69632.hp881899, r := 618549, t := 274067, hrt := by decide, hc1 := Block69632.hc1881899, hpExp := Block69632.hpExp881899, ht := by decide },
  { original := ⟨69819, by norm_num⟩, p := 881911, hp := Block69632.hp881911, r := 316415, t := 93167, hrt := by decide, hc1 := Block69632.hc1881911, hpExp := Block69632.hpExp881911, ht := by decide },
  { original := ⟨69820, by norm_num⟩, p := 881911, hp := Block69632.hp881911, r := 436316, t := 618175, hrt := by decide, hc1 := Block69632.hc1881911, hpExp := Block69632.hpExp881911, ht := by decide },
  { original := ⟨69821, by norm_num⟩, p := 881911, hp := Block69632.hp881911, r := 836693, t := 170569, hrt := by decide, hc1 := Block69632.hc1881911, hpExp := Block69632.hpExp881911, ht := by decide },
  { original := ⟨69822, by norm_num⟩, p := 881917, hp := Block69632.hp881917, r := 820280, t := 51633, hrt := by decide, hc1 := Block69632.hc1881917, hpExp := Block69632.hpExp881917, ht := by decide },
  { original := ⟨69823, by norm_num⟩, p := 881939, hp := Block69632.hp881939, r := 430164, t := 322476, hrt := by decide, hc1 := Block69632.hc1881939, hpExp := Block69632.hpExp881939, ht := by decide },
  { original := ⟨69824, by norm_num⟩, p := 881983, hp := Block69632.hp881983, r := 491666, t := 208365, hrt := by decide, hc1 := Block69632.hc1881983, hpExp := Block69632.hpExp881983, ht := by decide },
  { original := ⟨69825, by norm_num⟩, p := 881987, hp := Block69632.hp881987, r := 287899, t := 320964, hrt := by decide, hc1 := Block69632.hc1881987, hpExp := Block69632.hpExp881987, ht := by decide },
  { original := ⟨69826, by norm_num⟩, p := 882017, hp := Block69632.hp882017, r := 483082, t := 812428, hrt := by decide, hc1 := Block69632.hc1882017, hpExp := Block69632.hpExp882017, ht := by decide },
  { original := ⟨69827, by norm_num⟩, p := 882029, hp := Block69632.hp882029, r := 163897, t := 274905, hrt := by decide, hc1 := Block69632.hc1882029, hpExp := Block69632.hpExp882029, ht := by decide },
  { original := ⟨69828, by norm_num⟩, p := 882031, hp := Block69632.hp882031, r := 247487, t := 120403, hrt := by decide, hc1 := Block69632.hc1882031, hpExp := Block69632.hpExp882031, ht := by decide },
  { original := ⟨69829, by norm_num⟩, p := 882047, hp := Block69632.hp882047, r := 11706, t := 171689, hrt := by decide, hc1 := Block69632.hc1882047, hpExp := Block69632.hpExp882047, ht := by decide },
  { original := ⟨69830, by norm_num⟩, p := 882047, hp := Block69632.hp882047, r := 55578, t := 626932, hrt := by decide, hc1 := Block69632.hc1882047, hpExp := Block69632.hpExp882047, ht := by decide },
  { original := ⟨69831, by norm_num⟩, p := 882047, hp := Block69632.hp882047, r := 475256, t := 83426, hrt := by decide, hc1 := Block69632.hc1882047, hpExp := Block69632.hpExp882047, ht := by decide },
  { original := ⟨69832, by norm_num⟩, p := 882061, hp := Block69632.hp882061, r := 279801, t := 606263, hrt := by decide, hc1 := Block69632.hc1882061, hpExp := Block69632.hpExp882061, ht := by decide },
  { original := ⟨69833, by norm_num⟩, p := 882071, hp := Block69632.hp882071, r := 344963, t := 186813, hrt := by decide, hc1 := Block69632.hc1882071, hpExp := Block69632.hpExp882071, ht := by decide },
  { original := ⟨69834, by norm_num⟩, p := 882103, hp := Block69632.hp882103, r := 8764, t := 148441, hrt := by decide, hc1 := Block69632.hc1882103, hpExp := Block69632.hpExp882103, ht := by decide },
  { original := ⟨69835, by norm_num⟩, p := 882103, hp := Block69632.hp882103, r := 416466, t := 122538, hrt := by decide, hc1 := Block69632.hc1882103, hpExp := Block69632.hpExp882103, ht := by decide },
  { original := ⟨69836, by norm_num⟩, p := 882103, hp := Block69632.hp882103, r := 473230, t := 611124, hrt := by decide, hc1 := Block69632.hc1882103, hpExp := Block69632.hpExp882103, ht := by decide },
  { original := ⟨69837, by norm_num⟩, p := 882139, hp := Block69632.hp882139, r := 110431, t := 97530, hrt := by decide, hc1 := Block69632.hc1882139, hpExp := Block69632.hpExp882139, ht := by decide },
  { original := ⟨69838, by norm_num⟩, p := 882169, hp := Block69632.hp882169, r := 315422, t := 107693, hrt := by decide, hc1 := Block69632.hc1882169, hpExp := Block69632.hpExp882169, ht := by decide },
  { original := ⟨69839, by norm_num⟩, p := 882179, hp := Block69632.hp882179, r := 430841, t := 344583, hrt := by decide, hc1 := Block69632.hc1882179, hpExp := Block69632.hpExp882179, ht := by decide },
  { original := ⟨69840, by norm_num⟩, p := 882187, hp := Block69632.hp882187, r := 821981, t := 419271, hrt := by decide, hc1 := Block69632.hc1882187, hpExp := Block69632.hpExp882187, ht := by decide },
  { original := ⟨69841, by norm_num⟩, p := 882239, hp := Block69632.hp882239, r := 357440, t := 354641, hrt := by decide, hc1 := Block69632.hc1882239, hpExp := Block69632.hpExp882239, ht := by decide },
  { original := ⟨69842, by norm_num⟩, p := 882247, hp := Block69632.hp882247, r := 29950, t := 876758, hrt := by decide, hc1 := Block69632.hc1882247, hpExp := Block69632.hpExp882247, ht := by decide },
  { original := ⟨69843, by norm_num⟩, p := 882247, hp := Block69632.hp882247, r := 153399, t := 46863, hrt := by decide, hc1 := Block69632.hc1882247, hpExp := Block69632.hpExp882247, ht := by decide },
  { original := ⟨69844, by norm_num⟩, p := 882247, hp := Block69632.hp882247, r := 209894, t := 840873, hrt := by decide, hc1 := Block69632.hc1882247, hpExp := Block69632.hpExp882247, ht := by decide },
  { original := ⟨69845, by norm_num⟩, p := 882251, hp := Block69632.hp882251, r := 210606, t := 816251, hrt := by decide, hc1 := Block69632.hc1882251, hpExp := Block69632.hpExp882251, ht := by decide },
  { original := ⟨69846, by norm_num⟩, p := 882263, hp := Block69632.hp882263, r := 793219, t := 368778, hrt := by decide, hc1 := Block69632.hc1882263, hpExp := Block69632.hpExp882263, ht := by decide },
  { original := ⟨69847, by norm_num⟩, p := 882289, hp := Block69632.hp882289, r := 207566, t := 407476, hrt := by decide, hc1 := Block69632.hc1882289, hpExp := Block69632.hpExp882289, ht := by decide },
  { original := ⟨69848, by norm_num⟩, p := 882313, hp := Block69632.hp882313, r := 159330, t := 549313, hrt := by decide, hc1 := Block69632.hc1882313, hpExp := Block69632.hpExp882313, ht := by decide },
  { original := ⟨69849, by norm_num⟩, p := 882391, hp := Block69632.hp882391, r := 233591, t := 36695, hrt := by decide, hc1 := Block69632.hc1882391, hpExp := Block69632.hpExp882391, ht := by decide },
  { original := ⟨69850, by norm_num⟩, p := 882433, hp := Block69632.hp882433, r := 809902, t := 484622, hrt := by decide, hc1 := Block69632.hc1882433, hpExp := Block69632.hpExp882433, ht := by decide },
  { original := ⟨69851, by norm_num⟩, p := 882481, hp := Block69632.hp882481, r := 560721, t := 356835, hrt := by decide, hc1 := Block69632.hc1882481, hpExp := Block69632.hpExp882481, ht := by decide },
  { original := ⟨69852, by norm_num⟩, p := 882491, hp := Block69632.hp882491, r := 31925, t := 463316, hrt := by decide, hc1 := Block69632.hc1882491, hpExp := Block69632.hpExp882491, ht := by decide },
  { original := ⟨69853, by norm_num⟩, p := 882491, hp := Block69632.hp882491, r := 90730, t := 106430, hrt := by decide, hc1 := Block69632.hc1882491, hpExp := Block69632.hpExp882491, ht := by decide },
  { original := ⟨69854, by norm_num⟩, p := 882491, hp := Block69632.hp882491, r := 114224, t := 312745, hrt := by decide, hc1 := Block69632.hc1882491, hpExp := Block69632.hpExp882491, ht := by decide },
  { original := ⟨69855, by norm_num⟩, p := 882517, hp := Block69632.hp882517, r := 776827, t := 646070, hrt := by decide, hc1 := Block69632.hc1882517, hpExp := Block69632.hpExp882517, ht := by decide },
  { original := ⟨69856, by norm_num⟩, p := 882571, hp := Block69632.hp882571, r := 152959, t := 839865, hrt := by decide, hc1 := Block69632.hc1882571, hpExp := Block69632.hpExp882571, ht := by decide },
  { original := ⟨69857, by norm_num⟩, p := 882577, hp := Block69632.hp882577, r := 721853, t := 346867, hrt := by decide, hc1 := Block69632.hc1882577, hpExp := Block69632.hpExp882577, ht := by decide },
  { original := ⟨69858, by norm_num⟩, p := 882593, hp := Block69632.hp882593, r := 57764, t := 366498, hrt := by decide, hc1 := Block69632.hc1882593, hpExp := Block69632.hpExp882593, ht := by decide },
  { original := ⟨69859, by norm_num⟩, p := 882593, hp := Block69632.hp882593, r := 283042, t := 395179, hrt := by decide, hc1 := Block69632.hc1882593, hpExp := Block69632.hpExp882593, ht := by decide },
  { original := ⟨69860, by norm_num⟩, p := 882593, hp := Block69632.hp882593, r := 703169, t := 120916, hrt := by decide, hc1 := Block69632.hc1882593, hpExp := Block69632.hpExp882593, ht := by decide },
  { original := ⟨69861, by norm_num⟩, p := 882617, hp := Block69632.hp882617, r := 337080, t := 595292, hrt := by decide, hc1 := Block69632.hc1882617, hpExp := Block69632.hpExp882617, ht := by decide },
  { original := ⟨69862, by norm_num⟩, p := 882631, hp := Block69632.hp882631, r := 58773, t := 750330, hrt := by decide, hc1 := Block69632.hc1882631, hpExp := Block69632.hpExp882631, ht := by decide },
  { original := ⟨69863, by norm_num⟩, p := 882659, hp := Block69632.hp882659, r := 698613, t := 100744, hrt := by decide, hc1 := Block69632.hc1882659, hpExp := Block69632.hpExp882659, ht := by decide },
  { original := ⟨69864, by norm_num⟩, p := 882697, hp := Block69632.hp882697, r := 685030, t := 83172, hrt := by decide, hc1 := Block69632.hc1882697, hpExp := Block69632.hpExp882697, ht := by decide },
  { original := ⟨69865, by norm_num⟩, p := 882719, hp := Block69632.hp882719, r := 581470, t := 794359, hrt := by decide, hc1 := Block69632.hc1882719, hpExp := Block69632.hpExp882719, ht := by decide },
  { original := ⟨69866, by norm_num⟩, p := 882727, hp := Block69632.hp882727, r := 213516, t := 418141, hrt := by decide, hc1 := Block69632.hc1882727, hpExp := Block69632.hpExp882727, ht := by decide },
  { original := ⟨69867, by norm_num⟩, p := 882727, hp := Block69632.hp882727, r := 285042, t := 628428, hrt := by decide, hc1 := Block69632.hc1882727, hpExp := Block69632.hpExp882727, ht := by decide },
  { original := ⟨69868, by norm_num⟩, p := 882727, hp := Block69632.hp882727, r := 582999, t := 718885, hrt := by decide, hc1 := Block69632.hc1882727, hpExp := Block69632.hpExp882727, ht := by decide },
  { original := ⟨69869, by norm_num⟩, p := 882733, hp := Block69632.hp882733, r := 759147, t := 779199, hrt := by decide, hc1 := Block69632.hc1882733, hpExp := Block69632.hpExp882733, ht := by decide },
  { original := ⟨69870, by norm_num⟩, p := 882751, hp := Block69632.hp882751, r := 264644, t := 359098, hrt := by decide, hc1 := Block69632.hc1882751, hpExp := Block69632.hpExp882751, ht := by decide },
  { original := ⟨69871, by norm_num⟩, p := 882773, hp := Block69632.hp882773, r := 824806, t := 498249, hrt := by decide, hc1 := Block69632.hc1882773, hpExp := Block69632.hpExp882773, ht := by decide },
  { original := ⟨69872, by norm_num⟩, p := 882779, hp := Block69632.hp882779, r := 680458, t := 578894, hrt := by decide, hc1 := Block69632.hc1882779, hpExp := Block69632.hpExp882779, ht := by decide },
  { original := ⟨69873, by norm_num⟩, p := 882823, hp := Block69632.hp882823, r := 748377, t := 153547, hrt := by decide, hc1 := Block69632.hc1882823, hpExp := Block69632.hpExp882823, ht := by decide },
  { original := ⟨69874, by norm_num⟩, p := 882863, hp := Block69632.hp882863, r := 363450, t := 245207, hrt := by decide, hc1 := Block69632.hc1882863, hpExp := Block69632.hpExp882863, ht := by decide },
  { original := ⟨69875, by norm_num⟩, p := 882877, hp := Block69632.hp882877, r := 233907, t := 625334, hrt := by decide, hc1 := Block69632.hc1882877, hpExp := Block69632.hpExp882877, ht := by decide },
  { original := ⟨69876, by norm_num⟩, p := 882881, hp := Block69632.hp882881, r := 232720, t := 872633, hrt := by decide, hc1 := Block69632.hc1882881, hpExp := Block69632.hpExp882881, ht := by decide },
  { original := ⟨69877, by norm_num⟩, p := 882913, hp := Block69632.hp882913, r := 148522, t := 37543, hrt := by decide, hc1 := Block69632.hc1882913, hpExp := Block69632.hpExp882913, ht := by decide },
  { original := ⟨69878, by norm_num⟩, p := 882913, hp := Block69632.hp882913, r := 320712, t := 753753, hrt := by decide, hc1 := Block69632.hc1882913, hpExp := Block69632.hpExp882913, ht := by decide },
  { original := ⟨69879, by norm_num⟩, p := 882913, hp := Block69632.hp882913, r := 480412, t := 91617, hrt := by decide, hc1 := Block69632.hc1882913, hpExp := Block69632.hpExp882913, ht := by decide },
  { original := ⟨69880, by norm_num⟩, p := 882943, hp := Block69632.hp882943, r := 672458, t := 557872, hrt := by decide, hc1 := Block69632.hc1882943, hpExp := Block69632.hpExp882943, ht := by decide },
  { original := ⟨69881, by norm_num⟩, p := 882953, hp := Block69632.hp882953, r := 203133, t := 520976, hrt := by decide, hc1 := Block69632.hc1882953, hpExp := Block69632.hpExp882953, ht := by decide },
  { original := ⟨69882, by norm_num⟩, p := 882961, hp := Block69632.hp882961, r := 19468, t := 581806, hrt := by decide, hc1 := Block69632.hc1882961, hpExp := Block69632.hpExp882961, ht := by decide },
  { original := ⟨69883, by norm_num⟩, p := 882961, hp := Block69632.hp882961, r := 166546, t := 534044, hrt := by decide, hc1 := Block69632.hc1882961, hpExp := Block69632.hpExp882961, ht := by decide },
  { original := ⟨69884, by norm_num⟩, p := 882961, hp := Block69632.hp882961, r := 714580, t := 650072, hrt := by decide, hc1 := Block69632.hc1882961, hpExp := Block69632.hpExp882961, ht := by decide },
  { original := ⟨69885, by norm_num⟩, p := 882967, hp := Block69632.hp882967, r := 101778, t := 817302, hrt := by decide, hc1 := Block69632.hc1882967, hpExp := Block69632.hpExp882967, ht := by decide },
  { original := ⟨69886, by norm_num⟩, p := 882967, hp := Block69632.hp882967, r := 210087, t := 311415, hrt := by decide, hc1 := Block69632.hc1882967, hpExp := Block69632.hpExp882967, ht := by decide },
  { original := ⟨69887, by norm_num⟩, p := 882967, hp := Block69632.hp882967, r := 825060, t := 637217, hrt := by decide, hc1 := Block69632.hc1882967, hpExp := Block69632.hpExp882967, ht := by decide },
  { original := ⟨69888, by norm_num⟩, p := 883061, hp := Block69632.hp883061, r := 804239, t := 202121, hrt := by decide, hc1 := Block69632.hc1883061, hpExp := Block69632.hpExp883061, ht := by decide },
  { original := ⟨69889, by norm_num⟩, p := 883073, hp := Block69632.hp883073, r := 73536, t := 68953, hrt := by decide, hc1 := Block69632.hc1883073, hpExp := Block69632.hpExp883073, ht := by decide },
  { original := ⟨69890, by norm_num⟩, p := 883087, hp := Block69632.hp883087, r := 796398, t := 23259, hrt := by decide, hc1 := Block69632.hc1883087, hpExp := Block69632.hpExp883087, ht := by decide },
  { original := ⟨69891, by norm_num⟩, p := 883093, hp := Block69632.hp883093, r := 369299, t := 384706, hrt := by decide, hc1 := Block69632.hc1883093, hpExp := Block69632.hpExp883093, ht := by decide },
  { original := ⟨69892, by norm_num⟩, p := 883093, hp := Block69632.hp883093, r := 406038, t := 797491, hrt := by decide, hc1 := Block69632.hc1883093, hpExp := Block69632.hpExp883093, ht := by decide },
  { original := ⟨69893, by norm_num⟩, p := 883093, hp := Block69632.hp883093, r := 644370, t := 583989, hrt := by decide, hc1 := Block69632.hc1883093, hpExp := Block69632.hpExp883093, ht := by decide },
  { original := ⟨69894, by norm_num⟩, p := 883117, hp := Block69632.hp883117, r := 844948, t := 330534, hrt := by decide, hc1 := Block69632.hc1883117, hpExp := Block69632.hpExp883117, ht := by decide },
  { original := ⟨69895, by norm_num⟩, p := 883187, hp := Block69632.hp883187, r := 448952, t := 423077, hrt := by decide, hc1 := Block69632.hc1883187, hpExp := Block69632.hpExp883187, ht := by decide },
  { original := ⟨69896, by norm_num⟩, p := 883193, hp := Block69632.hp883193, r := 640858, t := 514404, hrt := by decide, hc1 := Block69632.hc1883193, hpExp := Block69632.hpExp883193, ht := by decide },
  { original := ⟨69897, by norm_num⟩, p := 883213, hp := Block69632.hp883213, r := 55935, t := 555560, hrt := by decide, hc1 := Block69632.hc1883213, hpExp := Block69632.hpExp883213, ht := by decide },
  { original := ⟨69898, by norm_num⟩, p := 883217, hp := Block69632.hp883217, r := 425918, t := 758220, hrt := by decide, hc1 := Block69632.hc1883217, hpExp := Block69632.hpExp883217, ht := by decide },
  { original := ⟨69899, by norm_num⟩, p := 883229, hp := Block69632.hp883229, r := 109541, t := 876157, hrt := by decide, hc1 := Block69632.hc1883229, hpExp := Block69632.hpExp883229, ht := by decide },
  { original := ⟨69900, by norm_num⟩, p := 883229, hp := Block69632.hp883229, r := 425895, t := 372794, hrt := by decide, hc1 := Block69632.hc1883229, hpExp := Block69632.hpExp883229, ht := by decide },
  { original := ⟨69901, by norm_num⟩, p := 883229, hp := Block69632.hp883229, r := 881972, t := 517507, hrt := by decide, hc1 := Block69632.hc1883229, hpExp := Block69632.hpExp883229, ht := by decide },
  { original := ⟨69902, by norm_num⟩, p := 883231, hp := Block69632.hp883231, r := 629746, t := 290288, hrt := by decide, hc1 := Block69632.hc1883231, hpExp := Block69632.hpExp883231, ht := by decide },
  { original := ⟨69903, by norm_num⟩, p := 883237, hp := Block69632.hp883237, r := 346314, t := 126600, hrt := by decide, hc1 := Block69632.hc1883237, hpExp := Block69632.hpExp883237, ht := by decide },
  { original := ⟨69904, by norm_num⟩, p := 883241, hp := Block69632.hp883241, r := 279602, t := 429047, hrt := by decide, hc1 := Block69632.hc1883241, hpExp := Block69632.hpExp883241, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime69632 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert69632 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert69632_original : CertSeq 69632 cert69632 := by intro i; fin_cases i <;> rfl

theorem cert69632_rawRoot (i : Fin 256) : rawEval (cert69632 i).p (cert69632 i).r = 0 := by
  exact cert_rawRoot (cert69632 i)

@[simp] theorem prime69632_absNorm (i : Fin 256) :
    (prime69632 i).asIdeal.absNorm = (cert69632 i).p := by
  simp [prime69632]

@[simp] theorem prime69632_inertiaDeg (i : Fin 256) :
    (prime69632 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime69632]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert69632_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert69632_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime69632_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime69632_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
